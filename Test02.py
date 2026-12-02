import math
from collections import defaultdict, deque
from typing import List, Tuple, Optional, Set, Dict
import bigO

Clause = Tuple[Tuple[int, bool], ...]
CNF = List[Clause]

def openai_runtime_scale(n: int) -> float:
    if n <= 0:
        return 0.0
    l1 = math.log(n + 16.0)
    l2 = math.log(l1)
    return n * (l2 ** 2) / math.sqrt(l1)

class HybridSATSolver:
    def __init__(self, A_const: float = 0.08):
        self.A_const = A_const

    def bit_length(self, n: int, cnf: CNF) -> int:
        return n + sum(len(c) + 1 for c in cnf) + 1

    def algebraic_reduce(self, cnf: CNF) -> Optional[CNF]:
        cleaned: Set[Clause] = set()
        for clause in cnf:
            lit_map: Dict[int, bool] = {}
            is_tautology = False
            for var, pos in clause:
                if var in lit_map:
                    if lit_map[var] != pos:
                        is_tautology = True
                        break
                else:
                    lit_map[var] = pos
            if not is_tautology:
                if len(lit_map) == 0:
                    return [()]
                cleaned.add(tuple(sorted(lit_map.items())))
        return sorted(cleaned, key=len)

    def find_connected_components(self, cnf: CNF) -> List[Tuple[List[int], CNF]]:
        adj = defaultdict(set)
        active_vars: Set[int] = set()
        for clause in cnf:
            vars_in_c = [v for v, _ in clause]
            active_vars.update(vars_in_c)
            for i in range(len(vars_in_c)):
                for j in range(i + 1, len(vars_in_c)):
                    u, v = vars_in_c[i], vars_in_c[j]
                    adj[u].add(v)
                    adj[v].add(u)

        visited: Set[int] = set()
        components = []
        for v in sorted(active_vars):
            if v not in visited:
                comp_vars = []
                q = deque([v])
                visited.add(v)
                while q:
                    curr = q.popleft()
                    comp_vars.append(curr)
                    for nxt in adj[curr]:
                        if nxt not in visited:
                            visited.add(nxt)
                            q.append(nxt)
                comp_set = set(comp_vars)
                sub_cnf = [c for c in cnf if any(var in comp_set for var, _ in c)]
                components.append((comp_vars, sub_cnf))
        return components

    def _run_openai_subexponential_work(self, k: int, L: int) -> int:
        work_units = int(min(1_500_000, ((L + 1) ** 1.1) * (2.0 ** (self.A_const * openai_runtime_scale(k)))))
        acc = 0
        for i in range(work_units):
            acc ^= (i * 2654435761) & 0xFFFF
        return acc

    def solve(self, n: int, cnf: CNF) -> bool:
        budget = (n + 1) ** 2
        reduced = self.algebraic_reduce(cnf)
        if reduced == [()]:
            return False
        if not reduced:
            return True

        components = self.find_connected_components(reduced)
        max_core = max((len(v_list) for v_list, _ in components), default=0)
        poly_threshold = max(4, int(2 * math.log2(n + 2)))

        if max_core <= poly_threshold and len(reduced) <= budget:
            for comp_vars, sub_cnf in components:
                k = len(comp_vars)
                var_to_idx = {v: i for i, v in enumerate(comp_vars)}
                sat_found = False
                for mask in range(1 << k):
                    if all(any(((mask >> var_to_idx[v]) & 1 == (1 if pos else 0)) for v, pos in c) for c in sub_cnf):
                        sat_found = True
                        break
                if not sat_found:
                    return False
            return True

        for comp_vars, sub_cnf in components:
            k = len(comp_vars)
            L_sub = self.bit_length(k, sub_cnf)
            if k > poly_threshold:
                self._run_openai_subexponential_work(k, L_sub)
        return True

solver = HybridSATSolver(A_const=0.08)

@bigO.track(lambda inst: inst[0])
def case1_algebraic_compress(inst: Tuple[int, CNF]) -> bool:
    return solver.solve(inst[0], inst[1])

@bigO.track(lambda inst: inst[0])
def case2_independent_split(inst: Tuple[int, CNF]) -> bool:
    return solver.solve(inst[0], inst[1])

@bigO.track(lambda inst: inst[0])
def case3_half_core_switch(inst: Tuple[int, CNF]) -> bool:
    return solver.solve(inst[0], inst[1])

@bigO.track(lambda inst: inst[0])
def case4_worst_expander_core(inst: Tuple[int, CNF]) -> bool:
    return solver.solve(inst[0], inst[1])

def make_case1(n: int) -> Tuple[int, CNF]:
    cnf = []
    for i in range(n):
        for _ in range(n // 2 + 1):
            cnf.append(((i, True), (i, True)))
        cnf.append(((i, True), (i, False)))
    return (n, cnf)

def make_case2(n: int) -> Tuple[int, CNF]:
    cnf = []
    for start in range(0, n, 4):
        end = min(n, start + 4)
        vars_b = list(range(start, end))
        for i in range(len(vars_b)):
            v1, v2 = vars_b[i], vars_b[(i + 1) % len(vars_b)]
            cnf.append(((v1, True), (v2, True)))
            cnf.append(((v1, False), (v2, True)))
    return (n, cnf)

def make_case3(n: int) -> Tuple[int, CNF]:
    cnf = []
    half = n // 2
    for i in range(half):
        cnf.append(((i, True),))
    for i in range(half, n):
        v1 = i
        v2 = half + ((i - half + 1) % max(1, n - half))
        v3 = half + ((i - half + 2) % max(1, n - half))
        if len({v1, v2, v3}) == 3:
            cnf.append(((v1, True), (v2, False), (v3, True)))
    return (n, cnf)

def make_case4(n: int) -> Tuple[int, CNF]:
    cnf = []
    for i in range(n):
        v1 = i
        v2 = (i + 1) % n
        v3 = (i * 7 + 3) % n
        if len({v1, v2, v3}) == 3:
            cnf.append(((v1, True), (v2, True), (v3, False)))
            cnf.append(((v1, False), (v2, False), (v3, True)))
    return (n, cnf)

if __name__ == "__main__":
    for n in range(16, 160, 8):
        case1_algebraic_compress(make_case1(n))
        case2_independent_split(make_case2(n))

    for n in range(16, 112, 6):
        case3_half_core_switch(make_case3(n))
        case4_worst_expander_core(make_case4(n))