from itertools import product


def optimize(gates):
    result = []

    for g in gates:
        if result and result[-1] == g:
            result.pop()
        else:
            result.append(g)

    return result


def run(bits, gates):
    q = list(bits)

    for *controls, target in gates:
        q[target] ^= int(all(q[i] for i in controls))

    return q


gates = [
    (0, 1, 3),
    (0, 1, 3),
    (0, 1, 3),
    (0, 2, 3),
    (1, 2, 3),
    (0, 4),
    (1, 4),
    (2, 4)
]

optimized = optimize(gates)

for a, b, c in product(range(2), repeat=3):
    bits = [a, b, c, 0, 0]

    original = run(bits, gates)
    result = run(bits, optimized)

    answer = 2 * result[3] + result[4]

    assert original == result
    assert answer == a + b + c

    print(f"{a}+{b}+{c} = {answer}")

print("기존 게이트:", len(gates))
print("최적화 게이트:", len(optimized))
print("검증: 100%")