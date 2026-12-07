import random
import itertools
import math
import bigO
import subprocess
import sys

from pathlib import Path
from time import perf_counter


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
            return factor * math.prod(
                solve(g, {abs(x) for c in g for x in c})
                for g in groups.values()
            )

        freq = {x: 0 for x in used}

        for c in cs:
            for x in c:
                freq[abs(x)] += 1

        units = [c[0] for c in cs if len(c) == 1]

        x = abs(units[0]) if units else max(
            freq, key=lambda x: (freq[x], -x)
        )

        def branch(l):
            return solve(
                [
                    tuple(y for y in c if y != -l)
                    for c in cs
                    if l not in c
                ],
                used - {x}
            )

        return factor * (
            branch(units[0])
            if units
            else branch(x) + branch(-x)
        )

    return solve(
        [tuple(c) for c in clauses],
        set(range(1, n + 1))
    )


def instance(kind, n, structured, seed):

    rng = random.Random(seed)
    size = n // 3 if kind == "color" else n

    block = 2 if kind == "color" else 5

    groups = (
        [
            list(range(i, min(i + block, size)))
            for i in range(0, size, block)
        ]
        if structured
        else [list(range(size))]
    )

    clauses = []

    if kind == "sat":

        for g in groups:
            for _ in range(3 * len(g)):
                clauses.append(tuple(
                    (v + 1) * rng.choice([-1, 1])
                    for v in rng.sample(g, min(3, len(g)))
                ))

    else:

        edges = [
            (u, v)
            for g in groups
            for u, v in itertools.combinations(g, 2)
            if rng.random() < (0.65 if structured else 0.35)
        ]

        if kind == "independent":

            clauses = [
                (-u - 1, -v - 1)
                for u, v in edges
            ]

        else:

            for v in range(size):

                colors = [3 * v + i + 1 for i in range(3)]

                clauses.append(tuple(colors))

                clauses.extend(
                    (-x, -y)
                    for x, y in itertools.combinations(colors, 2)
                )

            clauses.extend(
                (-3 * u - i - 1, -3 * v - i - 1)
                for u, v in edges
                for i in range(3)
            )

    return clauses


@bigO.track(lambda n, c: n)
def classical_sat(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_sat(n, c):
    return independent(n, c)


@bigO.track(lambda n, c: n)
def classical_independent(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_independent(n, c):
    return independent(n, c)


@bigO.track(lambda n, c: n)
def classical_color(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_color(n, c):
    return independent(n, c)


@bigO.track(lambda n, c: n)
def classical_structured_sat(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_structured_sat(n, c):
    return independent(n, c)


@bigO.track(lambda n, c: n)
def classical_structured_independent(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_structured_independent(n, c):
    return independent(n, c)


@bigO.track(lambda n, c: n)
def classical_structured_color(n, c):
    return classical(n, c)


@bigO.track(lambda n, c: n)
def optimized_structured_color(n, c):
    return independent(n, c)


def benchmark():

    tests = [
        ("sat", False,
         classical_sat, optimized_sat),

        ("independent", False,
         classical_independent, optimized_independent),

        ("color", False,
         classical_color, optimized_color),

        ("sat", True,
         classical_structured_sat, optimized_structured_sat),

        ("independent", True,
         classical_structured_independent,
         optimized_structured_independent),

        ("color", True,
         classical_structured_color, optimized_structured_color)
    ]

    correct = 0
    total = 0

    for kind, structured, old, new in tests:

        print(f"\n{'=' * 60}")
        print(f"Problem: {kind} | Structured: {structured}")
        print("=" * 60)

        for n in range(6, 19, 3):

            for seed in range(3):

                clauses = instance(
                    kind, n, structured, seed + n * 100
                )

                t = perf_counter()
                a = old(n, clauses)
                t1 = perf_counter() - t

                t = perf_counter()
                b = new(n, clauses)
                t2 = perf_counter() - t

                total += 1

                assert a == b, (kind, n, seed, a, b)

                correct += 1

                print(
                    f"N={n:3} | "
                    f"Solutions={a:8} | "
                    f"Classical={t1:.6f}s | "
                    f"Optimized={t2:.6f}s | "
                    f"Speedup={t1 / max(t2, 1e-12):.2f}x"
                )

    print(f"\nAccuracy: {100 * correct / total:.2f}%")
    print(f"Verified: {correct}/{total}")


if __name__ == "__main__":

    if "--measure" in sys.argv:

        benchmark()

    else:

        Path("bigO_data.json").unlink(missing_ok=True)
        Path("bigO.pdf").unlink(missing_ok=True)

        subprocess.run(
            [sys.executable, __file__, "--measure"],
            check=True
        )

        subprocess.run(
            [sys.executable, "-m", "bigO"],
            check=True
        )

        print("\nReport:", Path("bigO.pdf").resolve())