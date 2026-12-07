from itertools import product
from random import Random
from time import perf_counter

def clean(F):
    return tuple(dict.fromkeys(tuple(dict.fromkeys(c)) for c in F))

def variables(F):
    return tuple(dict.fromkeys(v for c in F for v, _ in c))

def restrict(F, v, b):
    return tuple(tuple(l for l in c if l[0] != v)
                 for c in F if (v, b) not in c)

def pick(F):
    vs = variables(F)
    for v in vs:
        if ((v, False),) in F or ((v, True),) in F:
            return v
    for v in vs:
        if all((v, True) not in c for c in F) or all((v, False) not in c for c in F):
            return v
    return vs[0] if vs else 0

def solve(F):
    """Signed integer CNF. Return (satisfiable, visited states)."""
    if any(type(l) is not int or l == 0 for c in F for l in c):
        raise ValueError('literals must be nonzero integers')
    F = clean(tuple(tuple((abs(l), l > 0) for l in c) for c in F))
    calls = 0
    def visit(G):
        nonlocal calls
        calls += 1
        if () in G:
            return False
        if not G:
            return True
        v = pick(G)
        if ((v, False),) in G or all((v, True) not in c for c in G):
            return visit(restrict(G, v, False))
        if ((v, True),) in G or all((v, False) not in c for c in G):
            return visit(restrict(G, v, True))
        A, B = restrict(G, v, False), restrict(G, v, True)
        return visit(A) if A == B else visit(A) or visit(B)
    return visit(F), calls

def brute(F):
    vs = sorted({abs(l) for c in F for l in c})
    for bits in product((False, True), repeat=len(vs)):
        a = dict(zip(vs, bits))
        if all(any(a[abs(l)] == (l > 0) for l in c) for c in F):
            return True
    return False

def tests():
    rng = Random(42)
    cases = [[], [[]], [[1], [-1]], [[1, -1]], [[1,2],[-1,2],[1,-2],[-1,-2]]]
    for n in range(1, 11):
        for _ in range(150):
            F = [[rng.choice((-1, 1))*rng.randint(1,n) for _ in range(rng.randint(1,5))] for _ in range(rng.randint(0,4*n))]
            cases.append(F)
    t=perf_counter()
    results=[solve(F)[0] == brute(F) for F in cases]
    assert all(results)
    print(f'PASS {sum(results)}/{len(results)} independent brute-force comparisons; {perf_counter()-t:.3f}s')
    for n in (10,20,50,100):
        F=[[i,-i] for i in range(1,n+1)]+[[i,n+i] for i in range(1,n+1)]+[[2*n+1],[-(2*n+1)]]
        result=solve(F)
        assert result==(False,2), result
        print(f'unit-conflict variables={2*n+1}, SAT={result[0]}, calls={result[1]}')
    for F in cases[:5]:
        print('example',F,solve(F))

if __name__ == '__main__':
    tests()
