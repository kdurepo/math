"""Single-file Big-O benchmark of the original external ETH adapter and BigInt preprocessing.
External backend is not included; it must accept JSON on stdin and return {"count": ...}.
"""
import argparse
import json
import os
import random
import subprocess


def make_input(n):
    n = int(n)
    rng = random.Random(42)
    return [tuple(v * rng.choice((-1, 1)) for v in
                  rng.sample(range(1, n + 1), min(3, n)))
            for _ in range(4 * n)], n


def eth_count(clauses, n):
    n = int(n)
    command = os.environ.get('ETH_EXECUTABLE')
    if not command:
        raise RuntimeError('Set ETH_EXECUTABLE to a real exact counting executable with JSON protocol.')
    result = subprocess.run([command], input=json.dumps({'n': n, 'clauses': clauses}),
                            text=True, capture_output=True, check=True)
    count = int(json.loads(result.stdout)['count'])
    if not 0 <= count <= (1 << n):
        raise ValueError('Invalid model count')
    return count


def original(clauses, n):
    return eth_count(clauses, n) > 0


def reduce(clauses, n, decision_only=False):
    n = int(n)
    mask = (1 << n) - 1
    F = set()
    fixed = 0
    for clause in clauses:
        if len(clause) > 3 or any(not 1 <= abs(v) <= n for v in clause):
            raise ValueError('Expected width <=3 and valid literals')
        c = 0
        for v in clause:
            v = int(v)
            c |= 1 << (abs(v) - 1 + (n if v < 0 else 0))
        if not c & (c >> n):
            F.add(c)

    def simplify(F, fixed):
        while True:
            if 0 in F:
                return {0}, fixed
            units = 0
            for c in F:
                if c.bit_count() == 1:
                    units |= c
            if decision_only:
                pos = neg = 0
                for c in F:
                    pos |= c & mask
                    neg |= c >> n
                units |= (pos & ~neg) | ((neg & ~pos) << n)
            if not units:
                break
            opposite = ((units & mask) << n) | (units >> n)
            if units & opposite:
                return {0}, fixed
            fixed |= (units & mask) | (units >> n)
            F = {c & ~opposite for c in F if not c & units}
        # Exact subsumption: a clause has at most 7 nonempty subsets.
        out = set()
        for c in F:
            sub = (c - 1) & c
            while sub and sub not in F:
                sub = (sub - 1) & c
            if not sub:
                out.add(c)
        return out, fixed

    F, fixed = simplify(F, fixed)
    remaining = set(range(n))
    budget = n * n
    while remaining and F and 0 not in F and budget:
        counts = {}
        for c in F:
            t = c
            while t:
                b = t & -t
                t ^= b
                counts[b] = counts.get(b, 0) + 1
        choices = []
        for i in remaining:
            b, d = 1 << i, 1 << (i + n)
            cost = counts.get(b, 0) * counts.get(d, 0)
            if 0 < cost <= budget:
                choices.append((cost, i))
        if not choices:
            break
        cost, i = min(choices)
        remaining.remove(i)
        budget -= cost
        b, d = 1 << i, 1 << (i + n)
        L = [c ^ b for c in F if c & b]
        R = [c ^ d for c in F if c & d]
        resolvents = {a | c for a in L for c in R
                      if not (a | c) & ((a | c) >> n)}
        if decision_only and all(z.bit_count() <= 3 for z in resolvents) and len(resolvents) <= len(L) + len(R):
            F = {c for c in F if not c & (b | d)} | resolvents
        else:
            # Keep parents: elimination could change #SAT or increase width.
            F |= {z for z in resolvents if z.bit_count() <= 3}
        F, fixed = simplify(F, fixed)
    if 0 in F:
        return None, 0, 0
    active = 0
    for c in F:
        active |= (c & mask) | (c >> n)
    ids = [i for i in range(n) if active & (1 << i)]
    mapping = {i: j + 1 for j, i in enumerate(ids)}
    reduced = [tuple(s * mapping[i] for i in ids for s, offset in ((1, 0), (-1, n))
                     if c & (1 << (i + offset))) for c in sorted(F)]
    free = n - fixed.bit_count() - len(ids)
    return reduced, len(ids), free


def count(clauses, n, backend=eth_count):
    F, k, free = reduce(clauses, n)
    if F is None:
        return 0
    if not F:
        return 1 << free
    return backend(F, k) << free


def optimized(clauses, n, backend=eth_count):
    F, k, _ = reduce(clauses, n, decision_only=True)
    if F is None:
        return False
    return not F or backend(F, k) > 0


def measure(name, function, max_n, repeats):
    import big_o
    print("\n" + name, flush=True)
    best, others = big_o.big_o(
        lambda data: function(*data), make_input,
        min_n=8, max_n=max_n, n_measures=15, n_repeats=repeats
    )
    print("Best:", best)
    for model, error in sorted(others.items(), key=lambda item: item[1]):
        print(f"{model} | residual={error:.6g}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-n', type=int)
    parser.add_argument('--repeats', type=int, default=5)
    args = parser.parse_args()
    connected = bool(os.environ.get('ETH_EXECUTABLE'))
    max_n = args.max_n if args.max_n is not None else (32 if connected else 256)
    if max_n < 16 or args.repeats < 1:
        parser.error('max-n must be >=16 and repeats must be >=1')
    try:
        import big_o
    except ImportError:
        raise SystemExit('Install first: python -m pip install big-O')
    print('n | clauses | remaining variables | remaining clauses')
    for n in sorted({8, 16, max_n} | {2**i for i in range(5, max_n.bit_length()) if 2**i <= max_n}):
        clauses, _ = make_input(n)
        F, k, _ = reduce(clauses, n, decision_only=True)
        print(n, len(clauses), k, 'UNSAT' if F is None else len(F), sep=' | ')
    measure('BigInt preprocessing (SAT)', lambda c, n: reduce(c, n, decision_only=True), max_n, args.repeats)
    if connected:
        measure('Original external ETH backend', original, max_n, args.repeats)
        measure('BigInt + same external ETH backend', optimized, max_n, args.repeats)
    else:
        print('ETH_EXECUTABLE is not set. Only preprocessing was measured.')


if __name__ == '__main__':
    main()
