"""Run beside independent_sat.py with Python 3.10+.
python independent_complexity.py > independent_complexity.csv
Exact counts are checked on every run. Timings are medians, not complexity fits.
"""
import csv
from statistics import median
import sys
from time import perf_counter_ns
from independent_sat import solve


def independent(k):
    # k double-clause components and one single-clause component.
    f = [[1, 2, 3]]
    for v in range(4, 3*k + 4, 3):
        f.extend([[v,v+1,v+2], [-v,v+1,v+2]])
    return f, 7*6**k


def coupled(k):
    # a,b,c, x_1,...,x_k, y_1,z_1,...,y_k,z_k in solver BFS order.
    f = [[1,2,3]]
    f += [[2,3,4+i] for i in range(k)]
    f += [[4+i,4+k+2*i,5+k+2*i] for i in range(k)]
    return f, 6*7**k + 4**k


def benchmark(k, build, repeats=5):
    f, expected = build(k)
    n = 3*k+3
    assert len(f) == 2*k+1 and all(len(set(map(abs,c))) == 3 for c in f)
    times = []
    for _ in range(repeats):
        start = perf_counter_ns()
        result = solve(f, n)
        times.append((perf_counter_ns()-start)/1e6)
        assert result['count'] == expected
    s = result['stats']
    if build is coupled:
        # States before a,b,c: 1,2,3. Before x_(j+1): 2^j+1 (0<=j<k).
        # Before each remaining pair y,z: 2^r for both variables (r=k,...,1).
        # Each state tries two values, including failing transitions.
        assert s['width'] == k+1
        assert s['peak_states'] == max(3,2**k)
        assert s['transitions'] == 10*2**k + 2*k + 2
    else:
        assert s['components'] == k+1 and s['peak_states'] == 3
        assert s['transitions'] == 12*k+10
    return [build.__name__,k,n,len(f),s['components'],s['width'],s['peak_states'],
            s['transitions'],s['merges'],expected,round(median(times),5)]


if __name__ == '__main__':
    out = csv.writer(sys.stdout)
    out.writerow('family k n m components width peak_states transitions merges solutions median_ms'.split())
    for k in (1,2,3,4,6,8,10,12,14,16,18):
        for build in (independent,coupled):
            out.writerow(benchmark(k,build))
