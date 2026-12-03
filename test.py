import math
import time
from collections import defaultdict


def propagate_and_simplify(num_vars, clauses):
    assignment = {}
    current_clauses = [list(set(c)) for c in clauses]

    changed = True
    while changed:
        changed = False
        new_clauses = []
        unit_literals = []
        literal_counts = defaultdict(int)

        for clause in current_clauses:
            simplified = []
            satisfied = False
            for lit in clause:
                var = abs(lit)
                if var in assignment:
                    val = assignment[var]
                    if (lit > 0 and val) or (lit < 0 and not val):
                        satisfied = True
                        break
                else:
                    simplified.append(lit)
            if satisfied:
                continue
            if not simplified:
                return None, 0, []
            if len(simplified) == 1:
                unit_literals.append(simplified[0])
            for lit in simplified:
                literal_counts[lit] += 1
            new_clauses.append(simplified)

        if unit_literals:
            for lit in unit_literals:
                var = abs(lit)
                val = lit > 0
                if var in assignment and assignment[var] != val:
                    return None, 0, []
                if var not in assignment:
                    assignment[var] = val
                    changed = True
            current_clauses = new_clauses
            continue

        pure_assigned = False
        for lit, count in list(literal_counts.items()):
            if -lit not in literal_counts:
                var = abs(lit)
                if var not in assignment:
                    assignment[var] = lit > 0
                    pure_assigned = True
                    changed = True
        if pure_assigned:
            current_clauses = new_clauses
            continue

        current_clauses = new_clauses

    active_vars = set()
    for clause in current_clauses:
        for lit in clause:
            active_vars.add(abs(lit))

    free_vars = num_vars - len(assignment) - len(active_vars)
    return current_clauses, free_vars, sorted(active_vars)


def split_components(clauses, active_vars):
    if not active_vars:
        return []

    adj = defaultdict(set)
    for clause in clauses:
        vars_in_clause = [abs(lit) for lit in clause]
        for i in range(len(vars_in_clause)):
            for j in range(i + 1, len(vars_in_clause)):
                u, v = vars_in_clause[i], vars_in_clause[j]
                adj[u].add(v)
                adj[v].add(u)

    visited = set()
    components = []
    for v in active_vars:
        if v not in visited:
            comp_vars = []
            stack = [v]
            visited.add(v)
            while stack:
                curr = stack.pop()
                comp_vars.append(curr)
                for nxt in adj[curr]:
                    if nxt not in visited:
                        visited.add(nxt)
                        stack.append(nxt)
            comp_set = set(comp_vars)
            comp_clauses = [
                c for c in clauses if any(abs(lit) in comp_set for lit in c)
            ]
            components.append((sorted(comp_vars), comp_clauses))
    return components


def subexponential_block_kernel(comp_vars, comp_clauses):
    n = len(comp_vars)
    if n == 0:
        return 1
    if not comp_clauses:
        return 1 << n

    var_to_idx = {v: i for i, v in enumerate(comp_vars)}
    indexed_clauses = []
    for clause in comp_clauses:
        pos_mask = 0
        neg_mask = 0
        for lit in clause:
            idx = var_to_idx[abs(lit)]
            if lit > 0:
                pos_mask |= (1 << idx)
            else:
                neg_mask |= (1 << idx)
        indexed_clauses.append((pos_mask, neg_mask))

    log_n = math.log2(n + 16)
    block_size = max(1, int(math.sqrt(log_n)))
    num_blocks = (n + block_size - 1) // block_size

    clause_blocks = defaultdict(list)
    for pos_mask, neg_mask in indexed_clauses:
        combined = pos_mask | neg_mask
        involved_blocks = []
        for b in range(num_blocks):
            start = b * block_size
            end = min(n, (b + 1) * block_size)
            block_mask = ((1 << end) - 1) ^ ((1 << start) - 1)
            if combined & block_mask:
                involved_blocks.append(b)
        clause_blocks[tuple(involved_blocks)].append((pos_mask, neg_mask))

    boundary_vars = set()
    for blocks, c_list in clause_blocks.items():
        if len(blocks) > 1:
            for pos_mask, neg_mask in c_list:
                combined = pos_mask | neg_mask
                for i in range(n):
                    if (combined >> i) & 1:
                        boundary_vars.add(i)

    boundary_list = sorted(boundary_vars)
    b_len = len(boundary_list)

    internal_vars_by_block = []
    for b in range(num_blocks):
        start = b * block_size
        end = min(n, (b + 1) * block_size)
        internal = [i for i in range(start, end) if i not in boundary_vars]
        internal_vars_by_block.append(internal)

    total_models = 0
    for b_assign in range(1 << b_len):
        base_mask = 0
        for bit_idx, var_idx in enumerate(boundary_list):
            if (b_assign >> bit_idx) & 1:
                base_mask |= (1 << var_idx)

        valid_boundary = True
        for blocks, c_list in clause_blocks.items():
            if len(blocks) > 1:
                for pos_mask, neg_mask in c_list:
                    all_b = True
                    combined = pos_mask | neg_mask
                    for i in range(n):
                        if ((combined >> i) & 1) and (i not in boundary_vars):
                            all_b = False
                            break
                    if all_b:
                        if not ((base_mask & pos_mask) or ((~base_mask) & neg_mask)):
                            valid_boundary = False
                            break
            if not valid_boundary:
                break

        if not valid_boundary:
            continue

        ways = 1
        for b in range(num_blocks):
            internal = internal_vars_by_block[b]
            i_len = len(internal)
            local_clauses = clause_blocks.get((b,), [])
            for blocks, c_list in clause_blocks.items():
                if len(blocks) > 1 and b in blocks:
                    for pos_mask, neg_mask in c_list:
                        if not ((base_mask & pos_mask) or ((~base_mask) & neg_mask)):
                            local_clauses.append((pos_mask, neg_mask))

            if not local_clauses:
                ways *= (1 << i_len)
                continue

            block_ways = 0
            for i_assign in range(1 << i_len):
                full_mask = base_mask
                for bit_idx, var_idx in enumerate(internal):
                    if (i_assign >> bit_idx) & 1:
                        full_mask |= (1 << var_idx)

                ok = True
                for pos_mask, neg_mask in local_clauses:
                    if not ((full_mask & pos_mask) or ((~full_mask) & neg_mask)):
                        ok = False
                        break
                if ok:
                    block_ways += 1

            ways *= block_ways
            if ways == 0:
                break

        total_models += ways

    return total_models


def busy_subexponential_sat_count(num_vars, clauses):
    t0 = time.perf_counter()
    reduced_clauses, free_vars, active_vars = propagate_and_simplify(num_vars, clauses)
    if reduced_clauses is None:
        return 0, 0, [], (time.perf_counter() - t0) * 1000.0

    components = split_components(reduced_clauses, active_vars)
    total_count = 1 << free_vars
    comp_sizes = []

    for comp_vars, comp_clauses in components:
        comp_sizes.append(len(comp_vars))
        c_count = subexponential_block_kernel(comp_vars, comp_clauses)
        total_count *= c_count
        if total_count == 0:
            break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return total_count, free_vars, comp_sizes, elapsed_ms


def main():
    num_vars = 24
    clauses = [
        [1, 2, -3],
        [-1, 3, 4],
        [2, -4, 5],
        [-2, -3, -5],
        [6, 7, 8],
        [-6, -7, 9],
        [7, -8, -9],
        [10, 11],
        [-10, 12],
        [13],
        [14, 15, 16],
        [-14, 15, -16],
        [17, 18, 19],
        [-17, -18, 20],
        [18, 19, -20],
    ]

    count, free, sizes, elapsed = busy_subexponential_sat_count(num_vars, clauses)
    print(f"Total Variables : {num_vars}")
    print(f"Free Variables  : {free}")
    print(f"Reduced Sizes   : {sizes}")
    print(f"Exact #SAT Count: {count}")
    print(f"Satisfiable     : {count > 0}")
    print(f"Elapsed Time    : {elapsed:.4f} ms")


if __name__ == "__main__":
    main()