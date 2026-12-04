import math
import time
from itertools import permutations


def reduce_original(n, m, b):
    c = 0

    for _ in range(m):
        c += 14

    for i in range(n, 0, -1):
        for _ in range(n):
            c += 1

        for _ in range(min(i, b)):
            b -= 1
            c += 14

    for _ in range(n):
        c += 1

    return c


def reduce(n, m, b):
    return (
        14 * m + n * n + n
        + 14 * min(b, n * (n + 1) // 2)
    )


def factor_original(n):
    for p in range(2, math.isqrt(n) + 1):
        if n % p == 0:
            return p, n // p

    return 1, n


def factor(n, s):
    d = s * s - 4 * n

    if d < 0:
        return None

    r = math.isqrt(d)

    if r * r != d or (s - r) % 2:
        return None

    p = (s - r) // 2
    q = (s + r) // 2

    return (p, q) if p > 1 and p * q == n else None


def tsp_original(n, radius):
    points = [
        (
            radius * math.cos(2 * math.pi * i / n),
            radius * math.sin(2 * math.pi * i / n)
        )
        for i in range(n)
    ]

    d = [
        [math.dist(a, b) for b in points]
        for a in points
    ]

    best = math.inf

    for p in permutations(range(1, n)):
        route = (0,) + p + (0,)

        cost = sum(
            d[a][b]
            for a, b in zip(route, route[1:])
        )

        best = min(best, cost)

    return best


def tsp_regular(n, radius):
    return 2 * n * radius * math.sin(math.pi / n)


def benchmark(fn, args, repeat=1):
    start = time.perf_counter_ns()

    for _ in range(repeat):
        result = fn(*args)

    elapsed = time.perf_counter_ns() - start

    return result, elapsed / repeat / 1e9


def compare(original, optimized, args1, args2):
    a, t1 = benchmark(original, args1)
    b, t2 = benchmark(optimized, args2, 10000)

    if isinstance(a, float):
        correct = math.isclose(
            a, b, rel_tol=1e-12
        )
    else:
        correct = a == b

    assert correct

    print("일반 결과:", a)
    print("축약 결과:", b)
    print(f"일반 시간: {t1:.9f}초")
    print(f"축약 시간: {t2:.9f}초")
    print(f"속도 향상: {t1/t2:,.2f}배")
    print(f"시간 절감: {(1-t2/t1)*100:.6f}%")
    print("결과 일치:", correct)


print("=== 공유 예산 축약 ===")

for n in [100, 1000, 5000]:
    print(f"\nN: {n:,}")

    args = (n, 4*n, n*n)

    compare(
        reduce_original,
        reduce,
        args,
        args
    )


print("\n=== 인수분해 ===")

for n, s in [
    (143, 24),
    (4295229443, 131076),
    (1000036000099, 2000036),
    (1009003027, 1001012)
]:
    print(f"\nN: {n:,}")

    compare(
        factor_original,
        factor,
        (n,),
        (n, s)
    )


print("\n=== 정다각형 TSP ===")

for n in [6, 8, 10, 11]:
    print(f"\n도시 수: {n}")

    compare(
        tsp_original,
        tsp_regular,
        (n, 100),
        (n, 100)
    )


print("\n=== 초대규모 TSP ===")

for n in [1000, 1000000, 10**12]:
    result, elapsed = benchmark(
        tsp_regular,
        (n, 100),
        10000
    )

    print(f"\n도시 수: {n:,}")
    print("최적 거리:", result)
    print(f"실행시간: {elapsed:.9f}초")