import random


def make_input(n):
    rng = random.Random(42)
    return [
        tuple(
            v * rng.choice((-1, 1))
            for v in rng.sample(
                range(1, n + 1), min(3, n)
            )
        )
        for _ in range(4 * n)
    ]


def reduce(clauses, n, decision_only=True):
    mask = (1 << n) - 1
    F = {}
    fixed = 0

    for clause in clauses:
        c = 0
        for v in clause:
            c |= 1 << (
                abs(v) - 1 + (n if v < 0 else 0)
            )
        if not c & (c >> n):
            F[c] = 1

    def simplify(F, fixed):
        while True:
            if F.get(0):
                return {0: 1}, fixed

            units = 0
            for c in F:
                if c.bit_count() == 1:
                    units |= c

            if decision_only:
                pos = neg = 0
                for c in F:
                    pos |= c & mask
                    neg |= c >> n

                units |= (
                    (pos & ~neg)
                    | ((neg & ~pos) << n)
                )

            if not units:
                break

            opposite = (
                ((units & mask) << n)
                | (units >> n)
            )

            if units & opposite:
                return {0: 1}, fixed

            fixed |= (
                (units & mask) | (units >> n)
            )

            F = {
                c & ~opposite: 1
                for c in F
                if not c & units
            }

        out = {}
        for c in F:
            sub = (c - 1) & c
            while sub and not F.get(sub):
                sub = (sub - 1) & c
            if not sub:
                out[c] = 1

        return out, fixed

    F, fixed = simplify(F, fixed)

    remaining = {i: 1 for i in range(n)}
    budget = n * n

    while remaining and F and not F.get(0) and budget:
        counts = {}
        for c in F:
            t = c
            while t:
                b = t & -t
                t ^= b
                counts[b] = counts.get(b, 0) + 1

        choices = []
        for i in remaining:
            b = 1 << i
            d = 1 << (i + n)
            cost = (
                counts.get(b, 0)
                * counts.get(d, 0)
            )
            if 0 < cost <= budget:
                choices.append((cost, i))

        if not choices:
            break

        cost, i = min(choices)
        del remaining[i]
        budget -= cost

        b = 1 << i
        d = 1 << (i + n)

        L = [c ^ b for c in F if c & b]
        R = [c ^ d for c in F if c & d]

        resolvents = {
            a | c: 1
            for a in L
            for c in R
            if not (a | c) & ((a | c) >> n)
        }

        if (
            decision_only
            and all(
                z.bit_count() <= 3
                for z in resolvents
            )
            and len(resolvents) <= len(L) + len(R)
        ):
            next_F = {
                c: 1 for c in F
                if not c & (b | d)
            }
            next_F.update(resolvents)
            F = next_F
        else:
            for z in resolvents:
                if z.bit_count() <= 3:
                    F[z] = 1

        F, fixed = simplify(F, fixed)

    if F.get(0):
        return None, 0, 0

    active = 0
    for c in F:
        active |= (c & mask) | (c >> n)

    ids = []
    temp_active = active
    while temp_active:
        lsb = temp_active & -temp_active
        ids.append(lsb.bit_length() - 1)
        temp_active ^= lsb

    mapping = {
        i: j + 1
        for j, i in enumerate(ids)
    }

    reduced = []
    for c in sorted(F):
        clause_out = []
        t = c & mask
        while t:
            lsb = t & -t
            idx = lsb.bit_length() - 1
            clause_out.append(mapping[idx])
            t ^= lsb

        t = c >> n
        while t:
            lsb = t & -t
            idx = lsb.bit_length() - 1
            clause_out.append(-mapping[idx])
            t ^= lsb

        clause_out.sort(key=lambda x: (abs(x), x < 0))
        reduced.append(tuple(clause_out))

    free = n - fixed.bit_count() - len(ids)

    return reduced, len(ids), free


def benchmark(n):
    clauses = make_input(n)
    return reduce(clauses, n)


n = 100
benchmark(n)
