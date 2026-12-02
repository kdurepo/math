"""Exact counting composition. Backend must implement the actual ETH algorithm."""
from collections import defaultdict
from main import UnifiedHybridSATSolver

def reduce_for_eth(n, cnf):
    if n < 0 or any(not isinstance(v,int) or not 0 <= v < n or not isinstance(p,bool) for c in cnf for v,p in c):
        raise ValueError("Invalid CNF")
    s = UnifiedHybridSATSolver()
    F = s.normalize(s.to_int_cnf(cnf))
    F, fixed = s.propagate(F, pure=False)
    if F is None:
        return None, 0
    F = s.bounded_resolution(F,n,width=3)
    if F is None:
        return None, 0
    F, extra = s.propagate(F,pure=False)
    if F is None:
        return None, 0
    fixed.update(extra)
    active = {abs(v) for c in F for v in c}
    free = n-len(fixed)-len(active)
    parts = []
    for part in s.decompose(F,s.graph(F)) if F else []:
        variables = sorted({abs(v) for c in part for v in c})
        mapping = {v:i for i,v in enumerate(variables)}
        parts.append((len(variables), [tuple((mapping[abs(v)],v>0) for v in c) for c in part]))
    return parts, 1 << free

def exact_count(n, cnf, backend):
    parts, factor = reduce_for_eth(n,cnf)
    if parts is None:
        return 0
    for size, part in parts:
        count = backend(size,part)
        if type(count) is not int or not 0 <= count <= 1 << size:
            raise ValueError("Backend must return an exact integer count")
        factor *= count
        if not factor:
            break
    return factor

def decide(n,cnf,backend):
    return exact_count(n,cnf,backend)>0
