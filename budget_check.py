"""Run beside budget_sat.py. No third-party dependencies."""
import csv
from itertools import product
from random import Random
from statistics import median
from time import perf_counter
from budget_sat import solve


def coupled(k):
    return [[1,2,3]] + [[2,3,4+i] for i in range(k)] + [
        [4+i,4+k+2*i,5+k+2*i] for i in range(k)]


def check():
    rng = Random(991)
    over = forced = 0
    for n in range(3,11):
        for _ in range(100):
            f = [[v*rng.choice([-1,1]) for v in rng.sample(range(1,n+1),3)]
                 for _ in range(rng.randint(1,3*n))]
            count = sum(all(any(a[abs(x)-1]==(x>0) for x in c) for c in f)
                        for a in product((False,True), repeat=n))
            for cap in (1,n):
                r = solve(f,n,strict=True,cap=cap)
                assert r['stats']['transitions'] <= 4*n*cap
                if r['status']=='BUDGET_EXCEEDED':
                    over += int(cap==n)
                    forced += int(cap==1)
                    assert r['count'] is None
                    r = solve(f,n,cap=cap)
                    assert r['stats']['fallback']
                assert r['count']==count and r['stats']['peak_states']<=cap
    print('800 formulas, 2 budgets each. Overflows (default, cap=1):',over,forced)
    assert forced and over


def bench():
    with open('budget_results.csv','w',newline='') as fp:
        w = csv.writer(fp)
        w.writerow(['k','variables','clauses','baseline_transitions_formula','new_transitions',
                    'new_max_table','fallback','median_ms'])
        for k in (2,4,8,12,16,18,50,100,500,1000):
            f = coupled(k)
            times = []
            for _ in range(5):
                t = perf_counter()
                r = solve(f,strict=True)
                times.append((perf_counter()-t)*1000)
                s = r['stats']
                assert r['count']==6*7**k+4**k and not s['fallback']
                assert s['transitions']==16*k+8 and s['peak_states']==3
            w.writerow([k,3*k+3,len(f),10*2**k+2*k+2,s['transitions'],s['peak_states'],
                        s['fallback'],round(median(times),5)])


if __name__=='__main__':
    check()
    bench()
