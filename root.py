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
    F = set()
    fixed = 0

    for clause in clauses:
        c = 0
        for v in clause:
            c |= 1 << (
                abs(v) - 1 + (n if v < 0 else 0)
            )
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
                return {0}, fixed

            fixed |= (
                (units & mask) | (units >> n)
            )

            F = {
                c & ~opposite
                for c in F
                if not c & units
            }

        out = set()
        # F가 이미 set이므로 sub in F 조회는 O(1) 해시 룩업으로 수행됨
        for c in F:
            sub = (c - 1) & c
            while sub and sub not in F:
                sub = (sub - 1) & c
            if not sub:
                out.add(c)

        return out, fixed

    F, fixed = simplify(F, fixed)

    # list 대신 set으로 관리하여 remove 및 멤버십 확인을 O(1)로 유지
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
        remaining.remove(i)
        budget -= cost

        b = 1 << i
        d = 1 << (i + n)

        L = [c ^ b for c in F if c & b]
        R = [c ^ d for c in F if c & d]

        resolvents = {
            a | c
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
            F = {
                c for c in F
                if not c & (b | d)
            } | resolvents
        else:
            F |= {
                z for z in resolvents
                if z.bit_count() <= 3
            }

        F, fixed = simplify(F, fixed)

    if 0 in F:
        return None, 0, 0

    active = 0
    for c in F:
        active |= (c & mask) | (c >> n)

    # 활성 비트만 set으로 추출 후 정렬하여 불필요한 전체 범위 스캔 방지
    active_set = set()
    temp_active = active
    while temp_active:
        lsb = temp_active & -temp_active
        active_set.add(lsb.bit_length() - 1)
        temp_active ^= lsb

    ids = sorted(active_set)
    mapping = {
        i: j + 1
        for j, i in enumerate(ids)
    }

    # reduced 생성 시 매번 전체 ids를 선형 스캔하지 않고
    # 절(c)에 실제로 포함된 비트만 추출하여 매핑 (O(|F| * |ids|) -> O(|F| * clause_len))
    reduced = []
    for c in sorted(F):
        pos_bits = c & mask
        neg_bits = c >> n
        clause_out = []
        
        t = pos_bits
        while t:
            lsb = t & -t
            idx = lsb.bit_length() - 1
            if idx in active_set:
                clause_out.append(mapping[idx])
            t ^= lsb
            
        t = neg_bits
        while t:
            lsb = t & -t
            idx = lsb.bit_length() - 1
            if idx in active_set:
                clause_out.append(-mapping[idx])
            t ^= lsb
            
        # 원래 (양수 우선, 변수 인덱스 순) 정렬 순서 유지
        clause_out.sort(key=lambda x: (abs(x), x < 0))
        reduced.append(tuple(clause_out))

    free = n - fixed.bit_count() - len(ids)

    return reduced, len(ids), free


def benchmark(n):
    clauses = make_input(n)
    return reduce(clauses, n)


n = 100
benchmark(n)
