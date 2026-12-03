import math
import time
from collections import defaultdict


def simplify_step(num_vars, clauses):
    assignment = {}
    current = [list(set(c)) for c in clauses]
    changed = True
    while changed:
        changed = False
        next_clauses = []
        units = []
        counts = defaultdict(int)
        for clause in current:
            rem = []
            sat = False
            for lit in clause:
                v = abs(lit)
                if v in assignment:
                    if (lit > 0) == assignment[v]:
                        sat = True
                        break
                else:
                    rem.append(lit)
            if sat:
                continue
            if not rem:
                return None, 0, []
            if len(rem) == 1:
                units.append(rem[0])
            for lit in rem:
                counts[lit] += 1
            next_clauses.append(rem)
        if units:
            for lit in units:
                v = abs(lit)
                val = lit > 0
                if v in assignment and assignment[v] != val:
                    return None, 0, []
                if v not in assignment:
                    assignment[v] = val
                    changed = True
            current = next_clauses
            continue
        for lit in list(counts.keys()):
            if -lit not in counts:
                v = abs(lit)
                if v not in assignment:
                    assignment[v] = lit > 0
                    changed = True
        current = next_clauses

    active = set()
    for c in current:
        for lit in c:
            active.add(abs(lit))
    free = num_vars - len(assignment) - len(active)
    return current, free, sorted(active)


def split_independent(clauses, active_vars):
    if not active_vars:
        return []
    adj = defaultdict(set)
    for c in clauses:
        vs = [abs(lit) for lit in c]
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                adj[vs[i]].add(vs[j])
                adj[vs[j]].add(vs[i])
    visited = set()
    comps = []
    for v in active_vars:
        if v not in visited:
            cv = []
            stack = [v]
            visited.add(v)
            while stack:
                u = stack.pop()
                cv.append(u)
                for w in adj[u]:
                    if w not in visited:
                        visited.add(w)
                        stack.append(w)
            cset = set(cv)
            cc = [c for c in clauses if any(abs(lit) in cset for lit in c)]
            comps.append((sorted(cv), cc))
    return comps


def restrict_clauses(clauses, fixed_map):
    out = []
    for c in clauses:
        rem = []
        sat = False
        for lit in c:
            v = abs(lit)
            if v in fixed_map:
                if (lit > 0) == fixed_map[v]:
                    sat = True
                    break
            else:
                rem.append(lit)
        if sat:
            continue
        if not rem:
            return None
        out.append(rem)
    return out


def recursive_poly_reduce_and_count(comp_vars, comp_clauses):
    n = len(comp_vars)
    if n == 0:
        return 1
    if not comp_clauses:
        return 1 << n
    if n <= 4:
        v_idx = {v: i for i, v in enumerate(comp_vars)}
        total = 0
        for mask in range(1 << n):
            ok = True
            for c in comp_clauses:
                c_ok = False
                for lit in c:
                    bit = (mask >> v_idx[abs(lit)]) & 1
                    if (lit > 0 and bit == 1) or (lit < 0 and bit == 0):
                        c_ok = True
                        break
                if not c_ok:
                    ok = False
                    break
            if ok:
                total += 1
        return total

    mid = n // 2
    left_set = set(comp_vars[:mid])
    right_set = set(comp_vars[mid:])

    freq = defaultdict(int)
    crossing = []
    for c in comp_clauses:
        vs = {abs(lit) for lit in c}
        if (vs & left_set) and (vs & right_set):
            crossing.append(c)
            for v in vs:
                freq[v] += 1

    cut_cap = max(1, int(math.log2(n + 1)))
    ranked_cut = sorted(freq.keys(), key=lambda x: (-freq[x], x))
    active_cut = ranked_cut[:cut_cap]
    cut_set = set(active_cut)

    projected_clauses = []
    for c in comp_clauses:
        vs = {abs(lit) for lit in c}
        if (vs & left_set) and (vs & right_set) and not (vs & cut_set):
            filtered = [lit for lit in c if abs(lit) in left_set]
            if filtered:
                projected_clauses.append(filtered)
        else:
            projected_clauses.append(c)

    total_models = 0
    c_len = len(active_cut)
    for mask in range(1 << c_len):
        fixed = {active_cut[i]: bool((mask >> i) & 1) for i in range(c_len)}
        sub_clauses = restrict_clauses(projected_clauses, fixed)
        if sub_clauses is None:
            continue

        rem_vars = [v for v in comp_vars if v not in cut_set]
        sub_simplified, free_sub, active_sub = simplify_step(len(rem_vars), sub_clauses)
        if sub_simplified is None:
            continue

        missing_free = len(rem_vars) - len(active_sub) - (
            len(rem_vars) - free_sub - len(active_sub)
        )
        sub_comps = split_independent(sub_simplified, active_sub)
        ways = 1 << max(0, free_sub)
        for sv, sc in sub_comps:
            ways *= recursive_poly_reduce_and_count(sv, sc)
            if ways == 0:
                break
        total_models += ways

    return total_models


def solve_poly_sat(num_vars, clauses):
    t0 = time.perf_counter()
    reduced, free, active = simplify_step(num_vars, clauses)
    if reduced is None:
        return 0, 0, [], (time.perf_counter() - t0) * 1000.0

    comps = split_independent(reduced, active)
    total = 1 << free
    sizes = []
    for cv, cc in comps:
        sizes.append(len(cv))
        total *= recursive_poly_reduce_and_count(cv, cc)
        if total == 0:
            break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return total, free, sizes, elapsed_ms


def main():
    for n in [16, 32, 64, 128]:
        clauses = []
        for i in range(1, n - 1):
            clauses.append([i, i + 1, -(i + 2)])
            if i % 3 == 0:
                clauses.append([-i, i + 2])
        count, free, sizes, ms = solve_poly_sat(n, clauses)
        print(f"N={n:3d} | FREE={free:2d} | CORES={sizes} | COUNT={count} | TIME={ms:.4f} ms")


if __name__ == "__main__":
    main()
