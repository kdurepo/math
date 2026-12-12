"""Count-preserving algebraic front end for an exact #SAT backend.

Every step keeps the exact number of satisfying assignments:
    count(n, cnf) == factor * count(n', cnf')

Steps
1. Equivalent-literal substitution. Literals in one strongly connected
   component of the 2-clause implication graph are equal in every model, so
   all but one representative are substituted away (each removed variable is
   fixed by the representative, so the count does not change). A variable in
   the same component as its negation gives count 0.
2. GF(2) elimination. A scope whose clauses are exactly the 2^(k-1) clauses of
   one parity constraint is an XOR equation. Gaussian elimination over GF(2)
   finds inconsistency (count 0) and pivot variables. A pivot that occurs in
   no other clause is determined by the rest, so it and its equation are
   removed with no change in count.
3. Variables that occur in no clause contribute a factor of 2 each.

`spectral_rank` reports the real (SVD) rank of the signed clause-variable
matrix. It is a diagnostic only: truncating singular values does not preserve
the model count, so it is never used to drop variables.
"""
from collections import defaultdict
from itertools import product

try:
    import numpy as np
except ImportError:  # the diagnostic is optional
    np = None


def _check(n, cnf):
    if n < 0 or any(not isinstance(v, int) or not 0 <= v < n or not isinstance(p, bool)
                    for c in cnf for v, p in c):
        raise ValueError("Invalid CNF")


def spectral_rank(n, cnf):
    """Real rank of the signed clause-variable matrix (diagnostic)."""
    if np is None or not cnf or not n:
        return None
    M = np.zeros((len(cnf), n))
    for i, c in enumerate(cnf):
        for v, p in c:
            M[i, v] += 1.0 if p else -1.0
    s = np.linalg.svd(M, compute_uv=False)
    return int((s > 1e-9 * s[0]).sum()) if s[0] > 0 else 0


def _tarjan(nodes, adj):
    index, low, onstack, stack, comp = {}, {}, set(), [], {}
    counter = [0]
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(adj[root]))]
        index[root] = low[root] = counter[0]; counter[0] += 1
        stack.append(root); onstack.add(root)
        while work:
            node, it = work[-1]
            advanced = False
            for nxt in it:
                if nxt not in index:
                    index[nxt] = low[nxt] = counter[0]; counter[0] += 1
                    stack.append(nxt); onstack.add(nxt)
                    work.append((nxt, iter(adj[nxt])))
                    advanced = True
                    break
                if nxt in onstack:
                    low[node] = min(low[node], index[nxt])
            if advanced:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == index[node]:
                while True:
                    w = stack.pop(); onstack.discard(w)
                    comp[w] = node
                    if w == node:
                        break
    return comp


def _lit(v, p):
    return v + 1 if p else -(v + 1)


def equivalent_literals(n, clauses):
    """clauses: set of frozensets of nonzero ints. Returns (clauses', removed) or None."""
    adj = defaultdict(list)
    lits = set()
    for c in clauses:
        if len(c) == 2:
            a, b = tuple(c)
            adj[-a].append(b); adj[-b].append(a)
            lits.update((a, -a, b, -b))
    if not lits:
        return clauses, 0
    comp = _tarjan(sorted(lits), adj)
    for x in lits:
        if comp[x] == comp[-x]:
            return None
    rep = {}
    for x in lits:
        root = comp[x]
        members = [y for y in lits if comp[y] == root]
        best = min(members, key=abs)
        rep[x] = best
    sub = {}
    for x in lits:
        if x > 0 and rep[x] != x:
            sub[x] = rep[x]
    if not sub:
        return clauses, 0

    def m(l):
        v = abs(l)
        if v in sub:
            return sub[v] if l > 0 else -sub[v]
        return l
    out = set()
    for c in clauses:
        d = frozenset(m(l) for l in c)
        if any(-l in d for l in d):
            continue
        out.add(d)
    return out, len(sub)


def gf2_eliminate(clauses):
    """Remove XOR-determined pivots that occur nowhere else. Returns (clauses', removed) or None."""
    groups = defaultdict(set)
    for c in clauses:
        groups[tuple(sorted(abs(l) for l in c))].add(c)
    xors = []
    for scope, cs in groups.items():
        k = len(scope)
        if k < 2 or len(cs) != 1 << (k - 1):
            continue
        if any(len(c) != k for c in cs):
            continue
        sat_bits = [bits for bits in product((0, 1), repeat=k)
                    if all(any((dict(zip(scope, bits))[abs(l)] == 1) == (l > 0) for l in c) for c in cs)]
        if len(sat_bits) != 1 << (k - 1) or len({sum(b) % 2 for b in sat_bits}) != 1:
            continue
        rhs = sum(sat_bits[0]) % 2
        xors.append((scope, rhs, cs))
    if not xors:
        return clauses, 0
    xor_clauses = set().union(*(cs for _, _, cs in xors))
    other = clauses - xor_clauses
    occurs_elsewhere = {abs(l) for c in other for l in c}
    # Gaussian elimination on bitmasks
    rows = []
    for scope, rhs, _ in xors:
        rows.append([sum(1 << (v - 1) for v in scope), rhs])
    pivots = []
    r = 0
    variables = sorted({v for scope, _, _ in xors for v in scope},
                       key=lambda v: (v in occurs_elsewhere, v))
    for v in variables:
        bit = 1 << (v - 1)
        piv = next((i for i in range(r, len(rows)) if rows[i][0] & bit), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][0] & bit:
                rows[i][0] ^= rows[r][0]; rows[i][1] ^= rows[r][1]
        pivots.append((v, r)); r += 1
    if any(mask == 0 and rhs for mask, rhs in rows):
        return None
    # Each removable pivot is fixed by the others; keep the remaining rows as XOR clauses.
    removable = {v for v, _ in pivots if v not in occurs_elsewhere}
    kept_rows = [rows[i] for v, i in pivots if v not in removable]
    if any(mask.bit_count() > 12 for mask, _ in kept_rows):
        return clauses, 0  # re-encoding long rows would blow up the CNF
    out = set(other)
    for mask, rhs in kept_rows:
        scope = [v for v in range(1, mask.bit_length() + 1) if mask >> (v - 1) & 1]
        for bits in product((0, 1), repeat=len(scope)):
            if sum(bits) % 2 != rhs:
                out.add(frozenset(-v if b else v for v, b in zip(scope, bits)))
    # Removable pivots may still appear in the remaining kept rows only if elimination
    # left them there; reduced row echelon form guarantees it did not.
    return out, len(removable)


def algebraic_reduce(n, cnf):
    """Return (n', cnf', factor, stats) with count(n, cnf) == factor * count(n', cnf'),
    or (None, None, 0, stats) when the formula is unsatisfiable."""
    _check(n, cnf)
    stats = {"n_in": n, "spectral_rank": spectral_rank(n, cnf)}
    clauses = set()
    for c in cnf:
        d = frozenset(_lit(v, p) for v, p in c)
        if any(-l in d for l in d):
            continue
        clauses.add(d)
    if frozenset() in clauses:
        return None, None, 0, stats
    removed = 0
    while True:
        r1 = equivalent_literals(n, clauses)
        if r1 is None:
            return None, None, 0, stats
        clauses, a = r1
        r2 = gf2_eliminate(clauses)
        if r2 is None:
            return None, None, 0, stats
        clauses, b = r2
        removed += a + b
        if not a and not b:
            break
    used = sorted({abs(l) for c in clauses for l in c})
    free = n - len(used) - removed
    mapping = {v: i for i, v in enumerate(used)}
    out = [tuple((mapping[abs(l)], l > 0) for l in sorted(c, key=abs)) for c in sorted(clauses, key=sorted)]
    stats.update(n_out=len(used), substituted=removed, free=free)
    return len(used), out, 1 << free, stats


def exact_count(n, cnf, backend):
    """Algebraic front end, then the existing eth_frontend pipeline, then the backend."""
    from eth_frontend import exact_count as eth_exact_count
    m, reduced, factor, _ = algebraic_reduce(n, cnf)
    if m is None:
        return 0
    return factor * eth_exact_count(m, reduced, backend)
