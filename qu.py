import random
from time import perf_counter


def solve(n, clauses, budget=300000, seed=42):
    rng = random.Random(seed)

    links = [[] for _ in range(n)]

    for j, clause in enumerate(clauses):
        for i, sign in clause:
            links[i].append((j, sign))

    x = [rng.randrange(2) for _ in range(n)]

    counts = [
        sum(x[i] == s for i, s in clause)
        for clause in clauses
    ]

    bad = {
        j for j, count in enumerate(counts)
        if count == 0
    }

    def gain(i):
        return sum(
            (counts[j] == 0)
            if x[i] != s
            else -(counts[j] == 1)
            for j, s in links[i]
        )

    def flip(i):
        x[i] ^= 1

        for j, s in links[i]:
            counts[j] += 1 if x[i] == s else -1

            if counts[j] == 0:
                bad.add(j)
            else:
                bad.discard(j)

    order = list(range(n))

    for _ in range(50):
        rng.shuffle(order)
        changed = False

        for i in order:
            if gain(i) > 0:
                flip(i)
                changed = True

        if not changed:
            break

    initial = len(bad)

    for _ in range(budget):
        if not bad:
            break

        clause = clauses[rng.choice(tuple(bad))]
        ids = [i for i, _ in clause]

        if rng.random() < 0.3:
            i = rng.choice(ids)
        else:
            i = max(ids, key=gain)

        flip(i)

    verified = sum(
        not any(x[i] == s for i, s in clause)
        for clause in clauses
    )

    return x, initial, verified


def test(n, m, seed=7):
    rng = random.Random(seed)

    witness = [
        rng.randrange(2) for _ in range(n)
    ]

    clauses = []

    for _ in range(m):
        ids = rng.sample(range(n), 3)
        signs = [rng.randrange(2) for _ in ids]

        if not any(
            witness[i] == s
            for i, s in zip(ids, signs)
        ):
            signs[0] = witness[ids[0]]

        clauses.append(list(zip(ids, signs)))

    start = perf_counter()

    x, before, after = solve(n, clauses)

    print("=" * 30)
    print("Variables:", n)
    print("Clauses:", m)
    print("Before:", before)
    print("After:", after)
    print("Verified:", after == 0)
    print("Time:", perf_counter() - start)


test(128, 500)
test(1024, 4000)
test(4096, 16000)