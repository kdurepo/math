import random
import time


def original(n, m, budget):
    if min(n, m, budget) < 0:
        return 0

    cost = 0

    for _ in range(m):
        cost += 14

    for i in range(n, 0, -1):
        for _ in range(n):
            cost += 1

        q = min(i, budget)

        for _ in range(q):
            budget -= 1
            cost += 14

    for _ in range(n):
        cost += 1

    return cost


def optimized(n, m, budget):
    if min(n, m, budget) < 0:
        return 0

    return (
        14 * m
        + n * n
        + n
        + 14 * min(budget, n * (n + 1) // 2)
    )


def benchmark(fn, *args, repeat=1):
    start = time.perf_counter_ns()

    for _ in range(repeat):
        result = fn(*args)

    elapsed = time.perf_counter_ns() - start

    return result, elapsed / repeat / 1e9


random.seed(42)

print("=== 무작위 반환값 검증 ===")

passed = 0
total = 1000

for _ in range(total):
    n = random.randint(0, 100)
    m = random.randint(0, 400)
    b = random.randint(0, 10000)

    a = original(n, m, b)
    c = optimized(n, m, b)

    assert a == c, (n, m, b, a, c)
    passed += 1

print(f"일치율: {passed / total * 100:.2f}%")

print("\n=== 실행시간 비교 ===")

for n in [100, 500, 1000, 2000, 5000]:
    m = 4 * n
    b = n * n

    a, t1 = benchmark(original, n, m, b)
    c, t2 = benchmark(
        optimized, n, m, b, repeat=10000
    )

    assert a == c

    print(f"\nN: {n:,}")
    print(f"반환값: {c:,}")
    print(f"원본: {t1:.9f}초")
    print(f"축약: {t2:.9f}초")
    print(f"속도 향상: {t1 / t2:,.2f}배")
    print(f"시간 절감: {(1 - t2 / t1) * 100:.6f}%")
    print(f"결과 일치: {a == c}")


print("\n=== 초대규모 입력 ===")

for n in [10**6, 10**9, 10**12, 10**18, 2**1024]:
    m = 4 * n
    b = n * n

    result, elapsed = benchmark(
        optimized, n, m, b, repeat=10000
    )

    assert result == 8 * n * n + 64 * n

    print(f"\n입력 비트: {n.bit_length()}")
    print(f"결과 비트: {result.bit_length()}")
    print(f"실행시간: {elapsed:.9f}초")
    print("수식 검증: PASS")