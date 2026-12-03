from math import log2, isqrt

# ==============================
# 1. 방정식 정의
# ==============================

def equation1(x, y):
    return x + y - 24

def equation2(x, y):
    return x * y - 143

# 초기 탐색 범위
L, U = 0, 63

# ==============================
# 2. 방정식 구조 추출
# ==============================

S = -equation1(0, 0)
P = -equation2(0, 0)

initial = (U - L + 1)**2
step = 0

# ==============================
# 3. 엔트로피 수렴
# ==============================

while L <= U:

    count = (U - L + 1)**2
    H = log2(count)

    print(f"{step} | 범위: {L}~{U} | H: {H:.4f}")

    if U <= 0:
        break

    new_L = max(L, (P + U - 1) // U)
    new_U = min(U, S - new_L)

    if (L, U) == (new_L, new_U):
        break

    L, U = new_L, new_U
    step += 1

# ==============================
# 4. 관계 불변량
# ==============================

D = S**2 - 4*P
solutions = set()

if D >= 0:

    d = isqrt(D)

    if d*d == D and (S-d) % 2 == 0:

        x = (S-d)//2
        y = (S+d)//2

        for a, b in [(x, y), (y, x)]:

            if (
                L <= a <= U
                and L <= b <= U
                and equation1(a, b) == 0
                and equation2(a, b) == 0
            ):
                solutions.add((a, b))

# ==============================
# 5. 결과
# ==============================

print("------------------------------")
print("정답:", sorted(solutions))

if solutions:
    print("최종 엔트로피:", log2(len(solutions)))
    print("축약률:", 100*(1-len(solutions)/initial), "%")
else:
    print("정수해 없음")
