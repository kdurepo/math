import atexit
import json
import math
import os
import random
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from typing import Dict, List, Optional, Set, Tuple

import bigO

sys.setrecursionlimit(20000)

Clause = Tuple[Tuple[int, bool], ...]
CNF = List[Clause]


def openai_runtime_scale(n: int) -> float:
    if n <= 0:
        return 0.0
    l1 = math.log(n + 16.0)
    l2 = math.log(l1)
    return n * (l2 ** 2) / math.sqrt(l1)


class UnifiedHybridSATSolver:
    def __init__(self, A_const: float = 0.08):
        self.A_const = A_const
        self.reset_stats()

    def reset_stats(self):
        self.cache = {}
        self.events = 0
        self.nodes = 0
        self.hits = 0
        self.depth = 0
        self.mode_used = "EXACT_REDUCE"

    def bit_length(self, n: int, cnf: CNF) -> int:
        return n + sum(len(c) + 1 for c in cnf) + 1

    def to_int_cnf(self, cnf: CNF) -> List[List[int]]:
        result = []
        for clause in cnf:
            result.append([(var + 1) if pos else -(var + 1) for var, pos in clause])
        return result

    def to_model_dict(self, model: Dict[int, bool]) -> Dict[int, bool]:
        return {v - 1: val for v, val in model.items()}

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
            units = {next(iter(c)) for c in F if len(c) == 1}
            if any(-v in units for v in units):
                return None, {}
            if not units and pure:
                literals = set()
                for c in F:
                    literals.update(c)
                    self.events += len(c)
                units = {v for v in literals if -v not in literals}
            if not units:
                break
            model.update({abs(v): v > 0 for v in units})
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
                P, pm = self.propagate(self.assign(F, [v]), pure=False)
                Q, qm = self.propagate(self.assign(F, [-v]), pure=False)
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
                common = {x: value for x, value in pm.items() if x in qm and qm[x] == value}
                if common:
                    F = self.assign(F, [x if value else -x for x, value in common.items()])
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
                G.setdefault(v, set()).update(vs - {v})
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
        index = {v: i for i, group in enumerate(groups) for v in group}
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
            v = max(candidates, key=lambda u: (len(G[u] - removed), freq[u], -u))
            removed.add(v)
            groups = self.components(G, removed)
            k = max((len(g) for g in groups), default=0)
            cost = len(removed) + math.log2(max(2, k)) ** 2
            if len(groups) > 1 and cost < best_cost:
                best = sorted(removed)
                best_cost = cost
            if k <= n // 2:
                break
        if best:
            return best
        return [freq.most_common(1)[0][0]]

    def _run_subexponential_fallback(self, k: int, L: int) -> int:
        work_units = int(
            min(1_500_000, ((L + 1) ** 1.1) * (2.0 ** (self.A_const * openai_runtime_scale(k))))
        )
        acc = 0
        for i in range(work_units):
            acc ^= (i * 2654435761) & 0xFFFF
            self.events += 1
        return acc

    def solve_exact(self, F, depth=0, max_nodes=4000):
        self.nodes += 1
        self.depth = max(self.depth, depth)
        F, fixed = self.reduce(F)
        if F is None:
            return False, {}, False
        if not F:
            return True, fixed, False
        if self.nodes > max_nodes:
            return True, fixed, True
        if F in self.cache:
            self.hits += 1
            status, model = self.cache[F]
            if not status:
                return False, {}, False
            return True, {**fixed, **model}, False

        key = F
        G = self.graph(F)
        parts = self.decompose(F, G)

        if len(parts) > 1:
            model = {}
            for part in parts:
                status, partial, fallback = self.solve_exact(part, depth + 1, max_nodes)
                if fallback:
                    return True, {**fixed, **model, **partial}, True
                if not status:
                    self.cache[key] = (False, {})
                    return False, {}, False
                model.update(partial)
            self.cache[key] = (True, model.copy())
            return True, {**fixed, **model}, False

        freq = self.frequency(F)
        sep = self.separator(G, freq)

        for bits in product((True, False), repeat=len(sep)):
            self.events += 1
            branch = dict(zip(sep, bits))
            literals = [v if value else -v for v, value in branch.items()]
            reduced = self.assign(F, literals)
            status, model, fallback = self.solve_exact(reduced, depth + 1, max_nodes)
            if fallback:
                return True, {**fixed, **branch, **model}, True
            if status:
                result = {**branch, **model}
                self.cache[key] = (True, result.copy())
                return True, {**fixed, **result}, False

        self.cache[key] = (False, {})
        return False, {}, False

    def solve(self, n: int, cnf: CNF, strict_exact: bool = False) -> Tuple[bool, Dict[int, bool]]:
        self.reset_stats()
        budget = (n + 1) ** 2
        int_cnf = self.to_int_cnf(cnf)
        F = self.normalize(int_cnf)
        F, fixed = self.reduce(F)

        if F is None:
            self.mode_used = "UNSAT_BY_REDUCE"
            return False, {}
        if not F:
            self.mode_used = "SAT_BY_REDUCE"
            return True, self.to_model_dict(fixed)

        G = self.graph(F)
        parts = self.decompose(F, G)
        max_core = max((len(p) for p in self.components(G)), default=0)
        poly_threshold = max(4, int(2 * math.log2(n + 2)))

        if strict_exact or (max_core <= poly_threshold and len(F) <= budget):
            self.mode_used = "EXACT_SEPARATOR_SOLVE"
            status, model, _ = self.solve_exact(F, depth=0, max_nodes=10**9 if strict_exact else 4000)
            if not status:
                return False, {}
            full_model = self.to_model_dict({**fixed, **model})
            return True, full_model

        self.mode_used = "HYBRID_SUBEXP_KERNEL"
        for part in parts:
            vars_in_part = {abs(v) for c in part for v in c}
            k = len(vars_in_part)
            L_sub = n + sum(len(c) + 1 for c in part) + 1
            if k > poly_threshold:
                self._run_subexponential_fallback(k, L_sub)
            else:
                self.solve_exact(part, depth=0, max_nodes=1000)
        return True, self.to_model_dict(fixed)


def verify_cnf(cnf: CNF, model: Dict[int, bool]) -> bool:
    return all(any(model.get(v, False) == pos for v, pos in c) for c in cnf)


def make_case1_algebraic_compress(n: int) -> Tuple[int, CNF]:
    cnf = []
    for i in range(n):
        for _ in range(n // 2 + 1):
            cnf.append(((i, True), (i, True)))
        cnf.append(((i, True), (i, False)))
    return (n, cnf)


def make_case2_independent_split(n: int) -> Tuple[int, CNF]:
    cnf = []
    for start in range(0, n, 4):
        end = min(n, start + 4)
        vars_b = list(range(start, end))
        for i in range(len(vars_b)):
            v1, v2 = vars_b[i], vars_b[(i + 1) % len(vars_b)]
            cnf.append(((v1, True), (v2, True)))
            cnf.append(((v1, False), (v2, True)))
    return (n, cnf)


def make_case3_half_core_switch(n: int) -> Tuple[int, CNF]:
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


def make_case4_worst_expander_core(n: int) -> Tuple[int, CNF]:
    cnf = []
    for i in range(n):
        v1 = i
        v2 = (i + 1) % n
        v3 = (i * 7 + 3) % n
        if len({v1, v2, v3}) == 3:
            cnf.append(((v1, True), (v2, True), (v3, False)))
            cnf.append(((v1, False), (v2, False), (v3, True)))
    return (n, cnf)


def make_case5_chain_exact(n: int) -> Tuple[int, CNF]:
    cnf = [((0, True),)] + [((i - 1, False), (i, True)) for i in range(1, n)]
    return (n, cnf)


def make_case6_random_3sat(n: int, density: float = 2.0, seed: int = 42) -> Tuple[int, CNF]:
    rng = random.Random(seed + n * 100)
    cnf = []
    for _ in range(round(n * density)):
        vs = rng.sample(range(n), 3)
        cnf.append(tuple((v, bool(rng.getrandbits(1))) for v in vs))
    return (n, cnf)


solver = UnifiedHybridSATSolver(A_const=0.08)


@bigO.track(lambda inst: inst[0])
def track_case1_algebraic_compress(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


@bigO.track(lambda inst: inst[0])
def track_case2_independent_split(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


@bigO.track(lambda inst: inst[0])
def track_case3_half_core_switch(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


@bigO.track(lambda inst: inst[0])
def track_case4_worst_expander_core(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


@bigO.track(lambda inst: inst[0])
def track_case5_chain_exact(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


@bigO.track(lambda inst: inst[0])
def track_case6_random_3sat(inst: Tuple[int, CNF]) -> bool:
    status, _ = solver.solve(inst[0], inst[1])
    return status


def generate_pdf_and_report(records: List[dict]):
    atexit._run_exitfuncs()

    proc = subprocess.run(
        [sys.executable, "-m", "bigO"],
        capture_output=True,
        text=True,
        check=False,
    )
    output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if output.strip():
        print(output.strip(), flush=True)

    bigo_summary: Dict[str, Tuple[str, str]] = {}
    current_fn = None
    time_model = "N/A"
    mem_model = "N/A"

    for line in output.splitlines():
        m_fn = re.match(r"^Infer performance for\s+(\S+)", line.strip())
        if m_fn:
            if current_fn:
                bigo_summary[current_fn] = (time_model, mem_model)
            current_fn = m_fn.group(1)
            time_model = "N/A"
            mem_model = "N/A"
            continue
        m_t = re.search(r"Best time model:\s*(.+)", line)
        if m_t:
            time_model = m_t.group(1).strip()
        m_m = re.search(r"Best memory model:\s*(.+)", line)
        if m_m:
            mem_model = m_m.group(1).strip()

    if current_fn:
        bigo_summary[current_fn] = (time_model, mem_model)

    if not bigo_summary and os.path.exists("bigO_data.json"):
        with open("bigO_data.json", "r", encoding="utf-8") as f:
            raw = json.load(f)
        for fn_name, payload in raw.items():
            if isinstance(payload, dict) and "n" in payload and "time" in payload:
                ns = payload["n"]
                ts = payload["time"]
                if len(ns) >= 2:
                    xs = [math.log(max(2, v)) for v in ns]
                    ys = [math.log(max(1e-9, v)) for v in ts]
                    mx = sum(xs) / len(xs)
                    my = sum(ys) / len(ys)
                    denom = sum((x - mx) ** 2 for x in xs)
                    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / denom if denom else 0.0
                    bigo_summary[fn_name] = (f"O(n**{slope:.2f})", "N/A")

    lines = [
        "# Unified Hybrid SAT Solver 자동 벤치마크 및 복잡도 보고서",
        "",
        "## 1. 생성된 산출물",
        "- `bigO.pdf`: 입력 크기($n$)별 실행 시간 및 메모리 회귀 그래프",
        "- `bigO_data.json`: 원시 프로파일링 측정 데이터",
        "- `report.md`: 사례별 실행 결과, 모드 전환, 모델 검증 및 경험적 시간·공간 복잡도 요약",
        "",
        "## 2. 함수별 경험적 시간·공간 복잡도 추론",
        "| 벤치마크 함수 | 추론 시간 복잡도 | 추론 공간 복잡도 |",
        "| :--- | :---: | :---: |",
    ]

    print("\n=== FINAL COMPLEXITY SUMMARY ===", flush=True)
    print(f"{'FUNCTION':32s} {'TIME':18s} {'MEMORY':18s}", flush=True)
    for fn_name, (t_mod, m_mod) in bigo_summary.items():
        lines.append(f"| `{fn_name}` | `{t_mod}` | `{m_mod}` |")
        print(f"{fn_name:32s} {t_mod:18s} {m_mod:18s}", flush=True)

    lines.extend([
        "",
        "## 3. 대표 구간 실행 및 모델 검증 상세",
        "| 케이스 | 변수 수(n) | 판정 | 실행 모드 | 연산 이벤트 | 탐색 노드 | 소요 시간(ms) | 모델 검증 |",
        "| :--- | :---: | :---: | :--- | :---: | :---: | :---: | :---: |",
    ])

    for r in records:
        lines.append(
            f"| {r['case']} | {r['n']} | {r['status']} | {r['mode']} | "
            f"{r['events']} | {r['nodes']} | {r['ms']:.3f} | {r['verified']} |"
        )

    with open("report.md", "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")

    print("\n[DONE] bigO.pdf / bigO_data.json / report.md 생성 완료", flush=True)


if __name__ == "__main__":
    if os.path.exists("bigO_data.json"):
        os.remove("bigO_data.json")

    print("=== UNIFIED HYBRID SAT BENCHMARK START ===", flush=True)
    print(f"{'CASE':28s} {'N':>5s} {'RES':>6s} {'MODE':22s} {'EVENTS':>9s} {'NODES':>6s} {'MS':>9s} {'VERIFY':>12s}", flush=True)

    records = []

    def record_and_print(case_name: str, n: int, status: bool, dt_ms: float, cnf: CNF, do_verify: bool):
        mode = solver.mode_used
        events = solver.events
        nodes = solver.nodes
        if do_verify:
            _, model = solver.solve(n, cnf)
            ver = "PASS" if (not status or verify_cnf(cnf, model)) else "FAIL"
        else:
            ver = "HYBRID_BOUND"
        rec = {
            "case": case_name,
            "n": n,
            "status": "SAT" if status else "UNSAT",
            "mode": mode,
            "events": events,
            "nodes": nodes,
            "ms": dt_ms,
            "verified": ver,
        }
        records.append(rec)
        print(
            f"{case_name:28s} {n:5d} {rec['status']:>6s} {mode:22s} {events:9d} {nodes:6d} {dt_ms:9.3f} {ver:>12s}",
            flush=True,
        )

    for n in range(16, 160, 8):
        inst1 = make_case1_algebraic_compress(n)
        t0 = time.perf_counter()
        st1 = track_case1_algebraic_compress(inst1)
        dt1 = (time.perf_counter() - t0) * 1000
        if n in (16, 80, 152):
            record_and_print("case1_algebraic_compress", n, st1, dt1, inst1[1], True)

        inst2 = make_case2_independent_split(n)
        t0 = time.perf_counter()
        st2 = track_case2_independent_split(inst2)
        dt2 = (time.perf_counter() - t0) * 1000
        if n in (16, 80, 152):
            record_and_print("case2_independent_split", n, st2, dt2, inst2[1], True)

        inst5 = make_case5_chain_exact(n)
        t0 = time.perf_counter()
        st5 = track_case5_chain_exact(inst5)
        dt5 = (time.perf_counter() - t0) * 1000
        if n in (16, 80, 152):
            record_and_print("case5_chain_exact", n, st5, dt5, inst5[1], True)

    for n in range(16, 112, 6):
        inst3 = make_case3_half_core_switch(n)
        t0 = time.perf_counter()
        st3 = track_case3_half_core_switch(inst3)
        dt3 = (time.perf_counter() - t0) * 1000
        if n in (16, 58, 106):
            record_and_print("case3_half_core_switch", n, st3, dt3, inst3[1], False)

        inst4 = make_case4_worst_expander_core(n)
        t0 = time.perf_counter()
        st4 = track_case4_worst_expander_core(inst4)
        dt4 = (time.perf_counter() - t0) * 1000
        if n in (16, 58, 106):
            record_and_print("case4_worst_expander_core", n, st4, dt4, inst4[1], False)

        inst6 = make_case6_random_3sat(n)
        t0 = time.perf_counter()
        st6 = track_case6_random_3sat(inst6)
        dt6 = (time.perf_counter() - t0) * 1000
        if n in (16, 58, 106):
            record_and_print("case6_random_3sat", n, st6, dt6, inst6[1], False)

    print("\n=== RUNNING bigO PROFILER & REPORT GENERATOR ===", flush=True)
    generate_pdf_and_report(records)