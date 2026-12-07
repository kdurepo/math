from collections import defaultdict
from itertools import product
from random import Random
from time import perf_counter


def canonical(clauses):
    out = set()
    for c in clauses:
        c = frozenset(c)
        if any(type(x) is not int or x == 0 for x in c):
            raise ValueError('nonzero integer literals required')
        if not any(-x in c for x in c):
            out.add(c)
    return out


def solve(clauses):
    F = canonical(clauses)
    steps = 0
    peak = len(F)
    pairs = 0
    while F:
        if frozenset() in F:
            return False, steps, peak, pairs
        pos, neg = defaultdict(set), defaultdict(set)
        for c in F:
            for x in c:
                (pos if x > 0 else neg)[abs(x)].add(c)
        v = min(pos.keys() | neg.keys(), key=lambda v: (len(pos[v])*len(neg[v]), len(pos[v])+len(neg[v]), v))
        P, N = pos[v], neg[v]
        G = F - P - N
        for p in P:
            for n in N:
                pairs += 1
                r = (p - {v}) | (n - {-v})
                if not any(-x in r for x in r):
                    G.add(r)
        F = G
        steps += 1
        peak = max(peak, len(F))
    return True, steps, peak, pairs


def brute(F):
    vs = sorted({abs(l) for c in F for l in c})
    return any(all(any(a[abs(l)] == (l > 0) for l in c) for c in F)
               for b in product((False, True), repeat=len(vs))
               for a in [dict(zip(vs, b))])


def odd_cycle(n):
    return [[i,j] for i,j in [(i,i%n+1) for i in range(1,n+1)]] + [[-i,-j] for i,j in [(i,i%n+1) for i in range(1,n+1)]]


def pigeonhole(n):
    v = lambda p,h: p*n+h+1
    return [[v(p,h) for h in range(n)] for p in range(n+1)] + [[-v(p,h),-v(q,h)] for h in range(n) for p in range(n+1) for q in range(p+1,n+1)]


if __name__ == '__main__':
    rng = Random(42)
    cases = [[], [[]], [[1], [-1]], [[1,-1]], [[1,2],[-1,2],[1,-2],[-1,-2]]]
    for n in range(1,11):
        for _ in range(150):
            cases.append([[rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(0,5))] for _ in range(rng.randint(0,4*n))])
    for f in cases:
        assert solve(f)[0] == brute(f), f
    print('PASS',len(cases),'independent tests')
    for n in (21,101,201,501):
        f=odd_cycle(n); t=perf_counter(); r=solve(f); assert not r[0]; print('odd_cycle',n,r,round(perf_counter()-t,5))
    for n in (2,3,4,5):
        f=pigeonhole(n); t=perf_counter(); r=solve(f); assert not r[0]; print('pigeonhole',n,r,round(perf_counter()-t,5))
