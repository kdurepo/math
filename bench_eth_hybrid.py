import itertools
import random
from time import perf_counter
from eth_frontend import exact_count


def classical(n, clauses):
    return sum(
        all(
            any(
                bool(mask & (1 << (abs(x) - 1))) == (x > 0)
                for x in c
            )
            for c in clauses
        )
        for mask in range(1 << n)
    )


def independent(n, clauses):
    def solve(cs, vs):
        if () in cs:
            return 0
        if not cs:
            return 1 << len(vs)
        used = {abs(x) for c in cs for x in c}
        factor = 1 << len(vs - used)
        parent = {x: x for x in used}

        def root(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for c in cs:
            for x in c[1:]:
                parent[root(abs(x))] = root(abs(c[0]))

        groups = {}
        for c in cs:
            groups.setdefault(root(abs(c[0])), []).append(c)

        if len(groups) > 1:
            prod = 1
            for g in groups.values():
                prod *= solve(g, {abs(x) for c in g for x in c})
                if prod == 0:
                    return 0
            return factor * prod

        freq = {x: 0 for x in used}
        for c in cs:
            for x in c:
                freq[abs(x)] += 1

        units = [c[0] for c in cs if len(c) == 1]
        x = abs(units[0]) if units else max(freq, key=lambda k: (freq[k], -k))

        def branch(lit):
            return solve(
                [tuple(y for y in c if y != -lit) for c in cs if lit not in c],
                used - {x},
            )

        return factor * (branch(units[0]) if units else branch(x) + branch(-x))

    return solve([tuple(c) for c in clauses], set(range(1, n + 1)))


def instance(kind, n, structured, seed):
    rng = random.Random(seed)
    size = n // 3 if kind == "color" else n
    block = 2 if kind == "color" else 5
    groups = (
        [list(range(i, min(i + block, size))) for i in range(0, size, block)]
        if structured
        else [list(range(size))]
    )
    clauses = []
    if kind == "sat":
        for g in groups:
            for _ in range(3 * len(g)):
                clauses.append(
                    tuple(
                        (v + 1) * rng.choice([-1, 1])
                        for v in rng.sample(g, min(3, len(g)))
                    )
                )
    else:
        edges = [
            (u, v)
            for g in groups
            for u, v in itertools.combinations(g, 2)
            if rng.random() < (0.65 if structured else 0.35)
        ]
        if kind == "independent":
            clauses = [(-u - 1, -v - 1) for u, v in edges]
        else:
            for v in range(size):
                colors = [3 * v + i + 1 for i in range(3)]
                clauses.append(tuple(colors))
                clauses.extend(
                    (-x, -y) for x, y in itertools.combinations(colors, 2)
                )
            clauses.extend(
                (-3 * u - i - 1, -3 * v - i - 1)
                for u, v in edges
                for i in range(3)
            )
    return clauses


def to_zero_based(clauses):
    return [tuple((abs(x) - 1, x > 0) for x in c) for c in clauses]


def to_one_based(clauses):
    return [tuple((v + 1) if p else -(v + 1) for v, p in c) for c in clauses]


def split_and_propagate(n, clauses):
    cs = [tuple(c) for c in clauses]
    vs = set(range(1, n + 1))
    factor = 1
    while True:
        if () in cs:
            return [], 0
        if not cs:
            return [], factor * (1 << len(vs))
        units = [c[0] for c in cs if len(c) == 1]
        if not units:
            break
        lit = units[0]
        vs.discard(abs(lit))
        new_cs = []
        for c in cs:
            if lit in c:
                continue
            new_cs.append(tuple(y for y in c if y != -lit))
        cs = new_cs

    used = {abs(x) for c in cs for x in c}
    factor *= 1 << len(vs - used)
    parent = {x: x for x in used}

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for c in cs:
        r0 = root(abs(c[0]))
        for x in c[1:]:
            parent[root(abs(x))] = r0

    groups = {}
    for c in cs:
        groups.setdefault(root(abs(c[0])), []).append(c)

    parts = []
    for g in groups.values():
        g_vars = sorted({abs(x) for c in g for x in c})
        remap = {v: i + 1 for i, v in enumerate(g_vars)}
        mapped = [tuple(remap[abs(x)] * (1 if x > 0 else -1) for x in c) for c in g]
        parts.append((len(g_vars), mapped))
    return parts, factor


def fast_eth_hybrid(n, clauses):
    parts, factor = split_and_propagate(n, clauses)
    if factor == 0:
        return 0, 0, 0
    total = factor
    max_part = 0
    for size, part in parts:
        if size > max_part:
            max_part = size
        cnt = exact_count(size, to_zero_based(part), lambda sz, p: independent(sz, to_one_based(p)))
        total *= cnt
        if total == 0:
            return 0, len(parts), max_part
    return total, len(parts), max_part


if __name__ == "__main__":
    for kind in ("sat", "independent", "color"):
        n_use = 198 if kind == "color" else 200
        clauses = instance(kind, n_use, True, 42 + n_use)
        t0 = perf_counter()
        ans, parts, max_p = fast_eth_hybrid(n_use, clauses)
        dt = perf_counter() - t0
        print(f"{kind} N={n_use} parts={parts} max_part_n={max_p} time={dt:.5f}s solutions={ans}")
