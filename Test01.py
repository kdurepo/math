import math
import random
import sys

from collections import Counter
from itertools import product, combinations

sys.setrecursionlimit(20000)

SIZES = [16, 32, 64, 128, 256, 512, 1024, 1200]
TYPES = ["CHAIN", "BLOCK", "RANDOM", "DENSE"]
TRIALS = 3


class Solver:

    def __init__(self):
        self.cache = {}
        self.events = 0
        self.nodes = 0
        self.hits = 0
        self.depth = 0

    def normalize(self, F):
        result = set()

        for c in F:
            c = frozenset(c)
            self.events += len(c)

            if not any(-v in c for v in c):
                result.add(c)

        return frozenset(result)

    def assign(self, F, literals):
        literals = frozenset(literals)
        negative = frozenset(-v for v in literals)
        result = set()

        for c in F:
            self.events += len(c) + 1

            if not c.intersection(literals):
                result.add(c - negative)

        return frozenset(result)

    def propagate(self, F, pure=True):
        model = {}

        while F:

            self.events += len(F)

            if frozenset() in F:
                return None, {}

            units = {
                next(iter(c))
                for c in F if len(c) == 1
            }

            if any(-v in units for v in units):
                return None, {}

            if not units and pure:
                literals = set()

                for c in F:
                    literals.update(c)
                    self.events += len(c)

                units = {
                    v for v in literals
                    if -v not in literals
                }

            if not units:
                break

            model.update({
                abs(v): v > 0 for v in units
            })

            F = self.assign(F, units)

        return F, model

    def subsume(self, F):
        result = set()

        for c in sorted(F, key=len):
            redundant = False

            for k in range(1, len(c)):
                for sub in combinations(c, k):
                    self.events += 1

                    if frozenset(sub) in result:
                        redundant = True
                        break

                if redundant:
                    break

            if not redundant:
                result.add(c)

        return frozenset(result)

    def frequency(self, F):
        freq = Counter()

        for c in F:
            for v in c:
                freq[abs(v)] += 1
                self.events += 1

        return freq

    def reduce(self, F):
        model = {}

        while True:

            F, fixed = self.propagate(F)
            model.update(fixed)

            if F is None or not F:
                return F, model

            F = self.subsume(F)
            freq = self.frequency(F)

            changed = False

            for v, _ in freq.most_common():

                P, pm = self.propagate(
                    self.assign(F, [v]),
                    pure=False
                )

                Q, qm = self.propagate(
                    self.assign(F, [-v]),
                    pure=False
                )

                if P is None and Q is None:
                    return None, {}

                if P is None:
                    F = Q
                    model[v] = False
                    model.update(qm)
                    changed = True
                    break

                if Q is None:
                    F = P
                    model[v] = True
                    model.update(pm)
                    changed = True
                    break

                common = {
                    x: value
                    for x, value in pm.items()
                    if x in qm and qm[x] == value
                }

                if common:
                    F = self.assign(
                        F,
                        [
                            x if value else -x
                            for x, value in common.items()
                        ]
                    )

                    model.update(common)
                    changed = True
                    break

            if not changed:
                return F, model

    def graph(self, F):
        G = {}

        for c in F:
            vs = {abs(v) for v in c}

            for v in vs:
                G.setdefault(v, set()).update(
                    vs - {v}
                )

                self.events += len(vs)

        return G

    def components(self, G, removed=None):
        removed = removed or set()
        unseen = set(G) - removed
        groups = []

        while unseen:
            v = unseen.pop()
            stack = [v]
            group = {v}

            while stack:
                v = stack.pop()

                for u in G[v]:
                    self.events += 1

                    if u in unseen:
                        unseen.remove(u)
                        group.add(u)
                        stack.append(u)

            groups.append(group)

        return groups

    def decompose(self, F, G):
        groups = self.components(G)

        if len(groups) <= 1:
            return [F]

        index = {
            v: i
            for i, group in enumerate(groups)
            for v in group
        }

        parts = [set() for _ in groups]

        for c in F:
            v = abs(next(iter(c)))
            parts[index[v]].add(c)

        return [frozenset(p) for p in parts]

    def separator(self, G, freq):
        n = len(G)
        x = (n - 1).bit_length()

        removed = set()
        best = None
        best_cost = float("inf")

        for _ in range(min(x, n)):

            candidates = set(G) - removed

            if not candidates:
                break

            v = max(
                candidates,
                key=lambda u: (
                    len(G[u] - removed),
                    freq[u],
                    -u
                )
            )

            removed.add(v)

            groups = self.components(G, removed)

            k = max(
                (len(g) for g in groups),
                default=0
            )

            cost = (
                len(removed)
                + math.log2(max(2, k)) ** 2
            )

            if len(groups) > 1 and cost < best_cost:
                best = sorted(removed)
                best_cost = cost

            if k <= n // 2:
                break

        if best:
            return best

        return [freq.most_common(1)[0][0]]

    def solve(self, F, depth=0):
        self.nodes += 1
        self.depth = max(self.depth, depth)

        F, fixed = self.reduce(F)

        if F is None:
            return False, {}

        if not F:
            return True, fixed

        if F in self.cache:
            self.hits += 1
            status, model = self.cache[F]

            if not status:
                return False, {}

            return True, {**fixed, **model}

        key = F

        G = self.graph(F)
        parts = self.decompose(F, G)

        if len(parts) > 1:
            model = {}

            for part in parts:

                status, partial = self.solve(
                    part, depth + 1
                )

                if not status:
                    self.cache[key] = (False, {})
                    return False, {}

                model.update(partial)

            self.cache[key] = (
                True, model.copy()
            )

            return True, {**fixed, **model}

        freq = self.frequency(F)
        separator = self.separator(G, freq)

        for bits in product(
            (True, False),
            repeat=len(separator)
        ):

            self.events += 1

            branch = dict(zip(separator, bits))

            literals = [
                v if value else -v
                for v, value in branch.items()
            ]

            reduced = self.assign(F, literals)

            status, model = self.solve(
                reduced, depth + 1
            )

            if status:
                result = {**branch, **model}

                self.cache[key] = (
                    True, result.copy()
                )

                return True, {**fixed, **result}

        self.cache[key] = (False, {})
        return False, {}


def generate(n, kind, trial):

    rng = random.Random(
        42 + n * 100 + trial
    )

    if kind == "CHAIN":
        return [[1]] + [
            [-i, i + 1]
            for i in range(1, n)
        ]

    if kind == "BLOCK":
        F = []

        for i in range(1, n, 2):
            F.extend([
                [i, i + 1],
                [-i, i + 1],
                [i, -(i + 1)]
            ])

        return F

    density = 2.0 if kind == "RANDOM" else 4.26

    return [
        [
            v if rng.getrandbits(1) else -v
            for v in rng.sample(
                range(1, n + 1), 3
            )
        ]
        for _ in range(round(n * density))
    ]


def verify(F, model):
    return all(
        any(
            model.get(abs(v), False) == (v > 0)
            for v in c
        )
        for c in F
    )


def exponent(n, operations):
    return (
        math.log(max(1, operations))
        / math.log(n)
    )


def regression(points):

    if len(points) < 2:
        return float("nan"), float("nan")

    xs = [math.log(n) for n, c in points]
    ys = [math.log(max(1, c)) for n, c in points]

    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)

    denominator = sum(
        (x - mx) ** 2 for x in xs
    )

    p = sum(
        (x - mx) * (y - my)
        for x, y in zip(xs, ys)
    ) / denominator

    intercept = my - p * mx

    error = sum(
        (y - (intercept + p * x)) ** 2
        for x, y in zip(xs, ys)
    )

    total = sum(
        (y - my) ** 2 for y in ys
    )

    r2 = 1 - error / total if total else 1

    return p, r2


def benchmark():

    history = {kind: [] for kind in TYPES}

    for n in SIZES:

        for kind in TYPES:

            counts = []

            for trial in range(TRIALS):

                original = generate(
                    n, kind, trial
                )

                solver = Solver()

                F = solver.normalize(original)
                status, model = solver.solve(F)

                if status:
                    assert verify(original, model)

                count = solver.events
                counts.append(count)

            mean = sum(counts) / len(counts)

            history[kind].append((n, mean))

    for kind, points in history.items():
        p, r2 = regression(points)


if __name__ == "__main__":
    benchmark()
