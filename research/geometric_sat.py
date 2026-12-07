from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

def cnf_rows(clauses):
    rows = []
    for clause in clauses:
        literals = set(clause)
        if 0 in literals:
            raise ValueError('literal 0 is not allowed')
        if any(-l in literals for l in literals):
            continue
        rows.append((tuple(sorted((abs(l), 1 if l > 0 else -1) for l in literals)),
                     1 - sum(l < 0 for l in literals)))
    return tuple(sorted(set(rows)))

def solve_rows(rows):
    """Exact 0-1 feasibility of canonical sparse integer rows."""
    states = 0
    def normalize(rows):
        out = set()
        for terms, rhs in rows:
            if sum(max(0, c) for _, c in terms) < rhs:
                return None
            if sum(min(0, c) for _, c in terms) >= rhs:
                continue
            out.add((terms, rhs))
        return tuple(sorted(out))

    def face(rows, v, b):
        return normalize((tuple((i, c) for i, c in terms if i != v),
                          rhs - b * sum(c for i, c in terms if i == v))
                         for terms, rhs in rows)

    @lru_cache(None)
    def visit(rows):
        nonlocal states
        states += 1
        if rows is None:
            return False
        if not rows:
            return True
        frequency = Counter(i for terms, _ in rows for i, _ in terms)
        for terms, rhs in rows:
            upper = sum(max(0, c) for _, c in terms)
            for i, c in terms:
                if upper - abs(c) < rhs:
                    return visit(face(rows, i, int(c > 0)))
        signs = {}
        for terms, _ in rows:
            for i, c in terms:
                signs.setdefault(i, set()).add(c > 0)
        for i, s in signs.items():
            if len(s) == 1:
                return visit(face(rows, i, int(next(iter(s)))))
        v = max(frequency, key=lambda i: (frequency[i], -i))
        a, b = face(rows, v, 0), face(rows, v, 1)
        return visit(a) if a == b else visit(a) or visit(b)

    result = visit(normalize(rows))
    return result, states, visit.cache_info().hits

def solve(clauses):
    return solve_rows(cnf_rows(clauses))

def brute(clauses):
    vs = sorted({abs(l) for c in clauses for l in c})
    return any(all(any(a[abs(l)] == (l > 0) for l in c) for c in clauses)
               for bits in product((0, 1), repeat=len(vs))
               for a in [dict(zip(vs, bits))])

if __name__ == '__main__':
    rng = Random(42)
    cases = [[], [[]], [[1], [-1]], [[1,-1]], [[1,2],[-1,2],[1,-2],[-1,-2]]]
    for n in range(1, 11):
        for _ in range(150):
            cases.append([[rng.choice((-1,1))*rng.randint(1,n)
                           for _ in range(rng.randint(0,5))]
                          for _ in range(rng.randint(0,4*n))])
    for f in cases:
        assert solve(f)[0] == brute(f), f
    print('PASS', len(cases), 'independent CNF tests')
    f = [[1,2],[-1,2],[1,-2],[-1,-2]]
    assert solve(f)[0] is False
    print('fractional feasible (1/2,1/2); integer decision:', solve(f))
    for n in [10,20,50,100]:
        f = [[i,-i] for i in range(1,n+1)] + [[i,n+i] for i in range(1,n+1)] + [[2*n+1],[-(2*n+1)]]
        assert solve(f)[0] is False
        print('unit conflict:',2*n+1,solve(f))
