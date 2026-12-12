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



sys.setrecursionlimit(20000)

Clause = Tuple[Tuple[int, bool], ...]
CNF = List[Clause]


class UnifiedHybridSATSolver:
    def __init__(self, A_const: float = 0.08, *, optimized: bool = True):
        self.optimized = optimized
        self.A_const = A_const
        self.reset_stats()

    def reset_stats(self):
        self.autarky_model = {}
        self.autarky_removed = 0
        self.unsat_core = None  # signed, 1-based clauses from the normalized input
        self.cache = {}
        self.root_variables = None
        self.root_clauses = None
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
            if self.optimized and len(c) <= 8:
                for k in range(1, len(c)):
                    for sub in combinations(c, k):
                        self.events += 1
                        if frozenset(sub) in result:
                            redundant = True
                            break
                    if redundant:
                        break
            else:
                for sub in result:
                    self.events += 1
                    if sub < c:
                        redundant = True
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
            candidates = freq.most_common(16) if self.optimized else freq.most_common()
            for v, _ in candidates:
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

    def solve_2sat(self, F):
        # Implication graph, iterative Kosaraju SCC.
        g, rev = defaultdict(list), defaultdict(list)
        for c in F:
            if not c:
                return False, {}
            a = next(iter(c))
            b = next(iter(c - {a}), a)
            for u, v in ((-a,b),(-b,a)):
                g[u].append(v)
                rev[v].append(u)
                g[v]
                rev[u]
        seen, order = set(), []
        for v in g:
            if v in seen:
                continue
            seen.add(v)
            stack = [(v, iter(g[v]))]
            while stack:
                u, edges = stack[-1]
                w = next(edges, None)
                if w is None:
                    order.append(u)
                    stack.pop()
                elif w not in seen:
                    seen.add(w)
                    stack.append((w, iter(g[w])))
        comp = {}
        for v in reversed(order):
            if v in comp:
                continue
            label = len(comp)
            comp[v] = label
            stack = [v]
            while stack:
                for w in rev[stack.pop()]:
                    if w not in comp:
                        comp[w] = label
                        stack.append(w)
        variables = {abs(v) for v in g}
        if any(comp[v] == comp[-v] for v in variables):
            return False, {}
        return True, {v: comp[v] > comp[-v] for v in variables}

    def solve_horn(self, F):
        # Least model by forward chaining, including negative-only clauses.
        waiting = defaultdict(list)
        counts, heads = [], []
        queue = deque()
        for c in F:
            i = len(counts)
            body = [-v for v in c if v < 0]
            head = next((v for v in c if v > 0), None)
            counts.append(len(body))
            heads.append(head)
            for v in body:
                waiting[v].append(i)
            if not body:
                if head is None:
                    return False, {}
                queue.append(head)
        true = set()
        while queue:
            v = queue.popleft()
            if v in true:
                continue
            true.add(v)
            for i in waiting[v]:
                counts[i] -= 1
                if counts[i] == 0:
                    if heads[i] is None:
                        return False, {}
                    queue.append(heads[i])
        return True, {abs(v): abs(v) in true for c in F for v in c}

    def polynomial_kernel(self, F):
        if all(len(c) <= 2 for c in F):
            return self.solve_2sat(F)
        if all(sum(v > 0 for v in c) <= 1 for c in F):
            return self.solve_horn(F)
        if all(sum(v < 0 for v in c) <= 1 for c in F):
            status, model = self.solve_horn(frozenset(frozenset(-v for v in c) for c in F))
            return status, {v: not b for v, b in model.items()}
        # Recognize complete parity encodings on each identical variable scope.
        groups = defaultdict(set)
        for c in F:
            scope = tuple(sorted(abs(v) for v in c))
            groups[scope].add(tuple(v in c for v in scope))
        equations = []
        for scope, patterns in groups.items():
            if not scope or len(patterns) != 1 << (len(scope)-1):
                return None
            parity = {sum(not b for b in p) % 2 for p in patterns}
            if len(parity) != 1:
                return None
            equations.append((sum(1 << (v-1) for v in scope), 1-next(iter(parity))))
        pivots = {}
        for mask, rhs in equations:
            while mask:
                p = mask.bit_length()-1
                if p not in pivots:
                    pivots[p] = (mask, rhs)
                    break
                a,b = pivots[p]
                mask ^= a
                rhs ^= b
            if not mask and rhs:
                return False, {}
        value = 0
        for p,(mask,rhs) in sorted(pivots.items()):
            if ((mask & value).bit_count() % 2) != rhs:
                value |= 1 << p
        return True, {v: bool(value & (1 << (v-1))) for scope in groups for v in scope}

    def bounded_elimination(self, F, width=4):
        # Davis-Putnam elimination with a fixed induced-width cap.
        clauses = set(F)
        history = []
        while clauses:
            if frozenset() in clauses:
                return False, {}
            graph = self.graph(clauses)
            v = min(graph, key=lambda x: (len(graph[x]), x))
            if len(graph[v]) > width:
                return None
            pos = [c for c in clauses if v in c]
            neg = [c for c in clauses if -v in c]
            history.append((v, pos, neg))
            clauses.difference_update(pos)
            clauses.difference_update(neg)
            for a in pos:
                for b in neg:
                    c = (a-{v}) | (b-{-v})
                    if not any(-x in c for x in c):
                        clauses.add(c)
        model = {}
        for v,pos,neg in reversed(history):
            need_true = any(not any(model.get(abs(x), False) == (x>0) for x in c if x != v) for c in pos)
            model[v] = need_true
        return True, model

    def _project_connectors(self, F):
        """Eliminate the matching padding in test_connector_projection.

        In those families every L/R variable has minority count t, every
        switch has count s>t, and core variables have count 3 or 6. On ties
        the majority count separates the core. Each touched clause contains
        an L and R with the same sign (up to a global flip per variable).
        Thus the parity constraints admit L=true, R=false, transformed by
        those flips. The residual has constant size for arbitrary padding.

        In general disjoint groups can be combined: every removed clause
        already has a true literal in one group, independent of all other
        values. A residual model extends using fixed; any original model
        restricts to a residual model because remaining clauses are unchanged.
        This preserves existence, not model counts or every solution.
        """
        freq = Counter(lit for c in F for lit in c)
        scores = {abs(x): min(freq[x], freq[-x]) for x in freq}
        residual, fixed = self._try_groups(F, scores)
        if fixed:
            return residual, fixed
        # Break minority-count ties without depending on literal orientation.
        refined = {v: (k, max(freq[v], freq[-v])) for v, k in scores.items()}
        residual, fixed = self._try_groups(F, refined)
        if fixed or not scores:
            return residual, fixed
        return self._binary_projection(F, freq, scores)

    def _binary_projection(self, F, freq, scores):
        """Try a coherent orientation for switches and check the rest by 2-SAT."""
        ordered = sorted(scores.values())
        group = {v for v in scores if scores[v] >= ordered[len(ordered)//2]}
        switches = {v for v in group if freq[v] == freq[-v]}
        if not switches or switches == group:
            return F, {}
        rest, touched, binary = set(), [], []
        fixed = {}
        for c in F:
            self.events += len(c)
            row = [x for x in c if abs(x) in group]
            if not row:
                rest.add(c)
                continue
            touched.append(c)
            if len(row) == 3:
                special = [x for x in row if abs(x) in switches]
                if len(special) != 1:
                    return F, {}
                x = special[0]
                row.remove(x)
                # Falsify the switch literal on the majority side.
                # On the complementary side the switch alone suffices.
                if all(freq[u] > freq[-u] for u in row):
                    fixed.setdefault(abs(x), x < 0)
            elif len(row) > 2:
                return F, {}
        if fixed.keys() != switches:
            return F, {}
        for c in touched:
            if any(fixed.get(abs(x)) == (x > 0) for x in c):
                continue
            row = frozenset(x for x in c if abs(x) in group and abs(x) not in switches)
            if not 1 <= len(row) <= 2:
                return F, {}
            binary.append(row)
        ok, partial = self.solve_2sat(binary)
        if not ok:
            return F, {}
        fixed.update(partial)
        if not all(any(fixed.get(abs(x)) == (x > 0) for x in c) for c in touched):
            return F, {}
        self.autarky_model = fixed.copy()
        self.autarky_removed = len(touched)
        return frozenset(rest), fixed

    def _try_groups(self, F, bucket):
        """Find disjoint partial assignments that satisfy every touched clause.

        Frequency is only a proposal. Only actual clause satisfaction permits
        deletion. This preserves SAT, not the number of satisfying models.
        """
        incident = defaultdict(list)
        invalid = set()
        for c in F:
            self.events += len(c)
            parts = defaultdict(list)
            for lit in c:
                parts[bucket[abs(lit)]].append(lit)
            for k, row in parts.items():
                if len(row) == 1:
                    invalid.add(k)
                else:
                    incident[k].append(row)

        fixed = {}
        for k, rows in incident.items():
            if k in invalid:
                continue
            # With two selected literals, force opposite truth values.
            # Larger intersections are checked after coloring.
            links = defaultdict(list)
            for row in rows:
                if len(row) == 2:
                    x, y = row
                    parity = (x > 0) == (y > 0)
                    links[abs(x)].append((abs(y), parity))
                    links[abs(y)].append((abs(x), parity))
            if not links:
                continue
            values = {}
            for start in links:
                if start in values:
                    continue
                values[start] = False
                stack = [start]
                while stack:
                    v = stack.pop()
                    for w, parity in links[v]:
                        if w not in values:
                            values[w] = values[v] ^ parity
                            stack.append(w)
            # Both global orientations preserve all opposite-literal edges.
            for invert in (False, True):
                candidate = {v: b ^ invert for v, b in values.items()}
                if all(any(candidate.get(abs(x)) == (x > 0) for x in row)
                       for row in rows):
                    fixed.update(candidate)
                    break
        if not fixed:
            return F, {}
        rest = set()
        for c in F:
            if not any(abs(x) in fixed for x in c):
                rest.add(c)
            elif not any(fixed.get(abs(x)) == (x > 0) for x in c):
                raise RuntimeError("Invalid SAT projection")
        self.autarky_model = fixed.copy()
        self.autarky_removed = len(F) - len(rest)
        return frozenset(rest), fixed

    def _project_root(self, F):
        if self._root_refuted(F):
            return None, {}
        residual, fixed = self._project_connectors(F)
        if fixed and residual and frozenset() not in residual:
            for part in self.decompose(residual, self.graph(residual)):
                if self._root_refuted(part):
                    return None, {}
        return residual, fixed

    def _root_refuted(self, F):
        if self._imbalanced_core(F):
            return True
        # For each signed literal l collect the binary clauses forced when l
        # is false. Each ternary clause contributes exactly three entries.
        groups = defaultdict(list)
        for clause in F:
            if len(clause) == 3:
                self.events += 3
                for lit in clause:
                    groups[lit].append(clause)
        for v, positive in groups.items():
            if v < 0:
                continue
            negative = groups.get(-v, ())
            # Two binary literals on distinct variables rule out one quarter
            # of assignments, so fewer than four clauses cannot refute a side.
            if min(len(positive), len(negative)) < 4:
                continue
            for lit, group in ((v, positive), (-v, negative)):
                self.events += len(group)
                if self.solve_2sat([c - {lit} for c in group])[0]:
                    break
            else:
                # Both values impossible. Retain original clauses for replay.
                self.unsat_core = frozenset(positive + negative)
                return True
        return self._opposite_triple_refuted(F)

    def _opposite_triple_refuted(self, F):
        # An all-positive triple and its all-negative counterpart require
        # exactly two crossing pairs. Count repeated pairs with multiplicity.
        pairs = Counter()
        triples = []
        for c in F:
            if len(c) != 3 or min(c) < 0:
                continue
            self.events += 3
            if frozenset(-v for v in c) in F:
                triples.append(c)
                pairs.update(combinations(sorted(c), 2))
        if not triples:
            return False
        vertices = {v for c in triples for v in c}
        # A bipartition cuts at most floor(n^2/4) distinct pairs.
        capacity = max(pairs.values()) * (len(vertices)**2 // 4)
        if 2 * len(triples) <= capacity:
            return False
        self.unsat_core = frozenset(triples + [frozenset(-v for v in c) for c in triples])
        return True

    def _imbalanced_core(self, F):
        """Use sign counts only to select a small candidate, never to infer UNSAT."""
        balance = Counter()
        occurrences = Counter()
        for clause in F:
            self.events += len(clause)
            for lit in clause:
                occurrences[abs(lit)] += 1
                balance[abs(lit)] += 1 if lit > 0 else -1
        peak = max(map(abs, balance.values()), default=0)
        chosen = {v for v, score in balance.items() if abs(score) == peak}
        if not peak or len(chosen) > 12:
            highest = max(occurrences.values(), default=0)
            chosen = {v for v, count in occurrences.items() if count == highest}
        if not 1 <= len(chosen) <= 12:
            return False

        # Keep entire clauses only. Projecting out individual literals is unsound.
        core = []
        for clause in F:
            self.events += len(clause)
            if all(abs(lit) in chosen for lit in clause):
                core.append(clause)
        if not core or any(not c for c in core):
            return False  # empty clause is handled by normal propagation
        variables = sorted({abs(lit) for c in core for lit in c})
        # Each bit represents one assignment. Literal masks alternate in runs
        # of 1, 2, 4, ... bits. At most 4096 bits, independent of input size.
        full = (1 << (1 << len(variables))) - 1
        masks = {}
        for i, v in enumerate(variables):
            low = full // ((1 << (1 << i)) + 1)
            masks[-v], masks[v] = low, full ^ low
        live = full
        for clause in core:
            good = 0
            self.events += len(clause)
            for lit in clause:
                good |= masks[lit]
            live &= good
            if not live:
                self.unsat_core = frozenset(core)
                return True
        return False

    def solve_exact(self, F, depth=0, max_nodes=None):
        self.nodes += 1
        self.depth = max(self.depth, depth)
        if (max_nodes is None or self.nodes <= max_nodes) and self.optimized and (all(len(c) <= 2 for c in F) or all(sum(v > 0 for v in c) <= 1 for c in F)):
            if depth == 0:
                self.root_variables = len({abs(v) for c in F for v in c})
                self.root_clauses = len(F)
            status, model = self.solve_2sat(F) if all(len(c) <= 2 for c in F) else self.solve_horn(F)
            return status, model, False
        projected = {}
        if depth == 0 and self.optimized and (max_nodes is None or self.nodes <= max_nodes):
            original = F
            F, projected = self._project_root(F)
            if F is None:
                self.root_variables = len({abs(v) for c in original for v in c})
                self.root_clauses = len(original)
                return False, {}, False
        F, fixed = self.reduce(F)
        fixed.update(projected)
        if depth == 0:
            self.root_variables = len({abs(v) for c in F for v in c}) if F is not None else None
            self.root_clauses = len(F) if F is not None else None
        if F is None:
            return False, {}, False
        if not F:
            return True, fixed, False
        if max_nodes is not None and self.nodes > max_nodes:
            return None, {}, True
        if self.optimized:
            result = self.polynomial_kernel(F)
            if result is None:
                result = self.bounded_elimination(F)
            if result is not None:
                status, model = result
                return status, {**fixed, **model} if status else {}, False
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
                    return None, {}, True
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
                return None, {}, True
            if status:
                result = {**branch, **model}
                self.cache[key] = (True, result.copy())
                return True, {**fixed, **result}, False

        self.cache[key] = (False, {})
        return False, {}, False

    def bounded_resolution(self, F, n, width=3):
        # Fixed-width closure, at most O(n**width) distinct clauses.
        clauses = set(F)
        index = defaultdict(set)
        queue = deque(F)
        for c in F:
            for v in c:
                index[v].add(c)
        while queue:
            a = queue.popleft()
            for v in a:
                for b in tuple(index[-v]):
                    c = (a-{v}) | (b-{-v})
                    if len(c)>width or any(-x in c for x in c) or c in clauses:
                        continue
                    if not c:
                        return None
                    clauses.add(c)
                    queue.append(c)
                    for x in c:
                        index[x].add(c)
        return frozenset(clauses)

    def solve_polynomial(self, n: int, cnf: CNF, *, resolution=False):
        """Branch-free decision on recognized tractable structures; otherwise UNKNOWN."""
        self.reset_stats()
        self.mode_used = "POLYNOMIAL_ONLY"
        if n < 0 or any(not isinstance(v,int) or not 0 <= v < n or not isinstance(p,bool) for c in cnf for v,p in c):
            raise ValueError("Invalid CNF")
        F = self.normalize(self.to_int_cnf(cnf))
        projected = {}
        if self.optimized:
            F, projected = self._project_root(F)
            if F is None:
                return False, {}
        F, fixed = self.propagate(F)
        fixed.update(projected)
        if F is None:
            return False, {}
        if resolution and F:
            F = self.bounded_resolution(F, n)
            if F is None:
                return False, {}
            F, extra = self.propagate(F)
            if F is None:
                return False, {}
            fixed.update(extra)
        model = dict(fixed)
        unknown = False
        if F:
            for part in self.decompose(F, self.graph(F)):
                result = self.polynomial_kernel(part)
                if result is None:
                    result = self.bounded_elimination(part, width=4)
                if result is None:
                    unknown = True
                    continue
                status, partial = result
                if not status:
                    return False, {}
                model.update(partial)
        if unknown:
            return None, {}
        full = {v: False for v in range(n)}
        full.update(self.to_model_dict(model))
        if not verify_cnf(cnf, full):
            raise RuntimeError("Internal SAT witness verification failed")
        return True, full

    def solve(self, n: int, cnf: CNF, strict_exact: bool = False, *, max_nodes: Optional[int] = None) -> Tuple[Optional[bool], Dict[int, bool]]:
        """Exact by default. Explicit node budget may return UNKNOWN (None)."""
        self.reset_stats()
        if n < 0 or any(not isinstance(v, int) or not 0 <= v < n or not isinstance(p, bool) for c in cnf for v, p in c):
            raise ValueError("Invalid CNF")
        if max_nodes is not None and max_nodes < 0:
            raise ValueError("Invalid node budget")
        F = self.normalize(self.to_int_cnf(cnf))
        self.mode_used = "EXACT_SEPARATOR_SOLVE"
        try:
            status, model, incomplete = self.solve_exact(F, max_nodes=None if strict_exact else max_nodes)
        except RecursionError:
            self.mode_used = "UNKNOWN"
            return None, {}
        if incomplete:
            self.mode_used = "UNKNOWN"
            return None, {}
        if status is False:
            return False, {}
        full_model = {v: False for v in range(n)}
        full_model.update(self.to_model_dict(model))
        if not verify_cnf(cnf, full_model):
            raise RuntimeError("Internal SAT witness verification failed")
        return True, full_model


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



def benchmark():
    import tracemalloc
    records = []
    for n in (8, 16, 32, 64):
        for generator in (make_case1_algebraic_compress, make_case2_independent_split,
                          make_case3_half_core_switch, make_case4_worst_expander_core,
                          make_case5_chain_exact, make_case6_random_3sat):
            _, cnf = generator(n)
            solver = UnifiedHybridSATSolver()
            tracemalloc.start()
            start = time.perf_counter()
            status, model = solver.solve(n, cnf, max_nodes=4000)
            elapsed = time.perf_counter() - start
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            oracle = None
            if n <= 8:
                oracle = any(verify_cnf(cnf, dict(enumerate(bits))) for bits in product((False, True), repeat=n))
                if status is not None and status != oracle:
                    raise AssertionError("Oracle mismatch")
            row = dict(case=generator.__name__, n=n, status="SAT" if status is True else "UNSAT" if status is False else "UNKNOWN",
                       seconds=elapsed, peak_bytes=peak, nodes=solver.nodes,
                       witness_verified=verify_cnf(cnf, model) if status is True else None,
                       exhaustive_oracle=oracle)
            records.append(row)
            print(row, flush=True)
    with open("benchmark_exact.json", "w", encoding="utf-8") as f:
        json.dump(records, f, indent=2)

if __name__ == "__main__":
    benchmark()
