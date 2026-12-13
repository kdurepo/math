"""Exact SAT and #SAT with independent components and clause-state merging.
Python 3.10+. Run: python independent_sat.py '[[1,2],[-1,3],[4,-5]]'
Or pipe standard DIMACS CNF or a JSON array to stdin. --table prints sign counts.
"""
import argparse
import json
import sys
from collections import Counter, defaultdict, deque
from itertools import product
from random import Random


def groups(rows):
    """Connected components of the bipartite variable/clause graph."""
    incidence = defaultdict(list)
    for i, clause in enumerate(rows):
        for x in clause:
            incidence[abs(x)].append(i)
    used = set()
    for v in sorted(incidence, key=lambda x: (len(incidence[x]), x)):
        if v in used:
            continue
        order, part = [], []
        pending = deque([v])
        used.add(v)
        seen = set()
        while pending:
            u = pending.popleft()
            order.append(u)
            for i in incidence[u]:
                if i in seen:
                    continue
                seen.add(i)
                part.append(rows[i])
                for x in rows[i]:
                    w = abs(x)
                    if w not in used:
                        used.add(w)
                        pending.append(w)
        yield order, part


def block(order, rows, stats):
    rank = {v:i for i,v in enumerate(order)}
    # Recycle bit positions after the last variable of each clause.
    begin = defaultdict(list)
    for c in rows:
        begin[min(rank[abs(x)] for x in c)].append(c)
    hits, ends = defaultdict(int), defaultdict(int)
    spare = []
    slots = 0
    states = {0: (1, 0)}  # unsatisfied open clauses -> (multiplicity, example)
    active = 0
    for i, v in enumerate(order):
        opened = 0
        for c in begin.pop(i, []):
            if spare:
                bit = spare.pop()
            else:
                bit = 1 << slots
                slots += 1
            opened |= bit
            for x in c:
                hits[x] |= bit
            ends[max(rank[abs(x)] for x in c)] |= bit
        closing = ends.pop(i, 0)
        pos, neg = hits.pop(v, 0), hits.pop(-v, 0)
        nxt = {}
        for mask, (ways, example) in states.items():
            for hit, assignment in ((neg, example), (pos, example | (1 << i))):
                stats['transitions'] += 1
                key = (mask | opened) & ~hit
                if key & closing:
                    continue
                if key in nxt:
                    count, witness = nxt[key]
                    nxt[key] = count + ways, witness
                    stats['merges'] += 1
                else:
                    nxt[key] = ways, assignment
        states = nxt
        active = (active | opened) & ~closing
        stats['width'] = max(stats['width'], active.bit_count())
        stats['peak_states'] = max(stats['peak_states'], len(states))
        if not states:
            return 0, {}
        while closing:
            bit = closing & -closing
            spare.append(bit)
            closing ^= bit
    ways, example = states[0]
    return ways, {v:bool(example >> i & 1) for i,v in enumerate(order)}


def solve(clauses, n=None, table=False):
    """Signed 1-based literals. n includes any unused variables."""
    original = [tuple(c) for c in clauses]
    freq = Counter(x for c in original for x in c)
    if any(type(x) is not int or not x for c in original for x in c):
        raise ValueError('Literals must be nonzero signed integers')
    highest = max(map(abs, freq), default=0)
    if n is None:
        n = highest
    if type(n) is not int or n < highest:
        raise ValueError('Invalid variable count')
    rows, seen = [], set()
    for c in original:
        s = frozenset(c)
        if s in seen or any(-x in s for x in s):
            continue
        seen.add(s)
        rows.append(tuple(sorted(s, key=abs)))
    stats = dict(components=0, free=0, transitions=0, merges=0, peak_states=1, width=0)
    parts = list(groups(rows))
    stats['components'] = len(parts)
    stats['free'] = n - sum(len(order) for order,_ in parts)
    count = 0 if () in rows else 1 << stats['free']
    model = {}
    for order, part in parts:
        if not count:
            break
        ways, witness = block(order, part, stats)
        count *= ways
        model.update(witness)
    if count:
        model = {i:model.get(i, False) for i in range(1,n+1)}
        if not all(any(model[abs(x)] == (x > 0) for x in c) for c in original):
            raise AssertionError('Witness failed verification')
    result = dict(status='SAT' if count else 'UNSAT', count=count,
                  model=model if count else None, stats=stats)
    if table:
        result['signs'] = {i:dict(positive=freq[i], negative=freq[-i]) for i in range(1,n+1)}
        result['clauses'] = [dict(id=i+1, literals=c) for i,c in enumerate(original)]
    return result


def solve_repo(n, cnf):
    """kdurepo/math main.py uses zero-based (variable, positive) pairs."""
    rows = [[i+1 if sign else -i-1 for i,sign in c] for c in cnf]
    result = solve(rows,n)
    return result['count'], {v-1:b for v,b in (result['model'] or {}).items()}


def parse(text):
    if text.lstrip().startswith('['):
        return json.loads(text), None
    n = None
    clauses, row = [], []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith('c'):
            continue
        if line.startswith('p'):
            fields = line.split()
            if n is not None or len(fields) != 4 or fields[:2] != ['p','cnf'] or clauses or row:
                raise ValueError('Invalid DIMACS header')
            n,m = map(int,fields[2:])
        else:
            for x in map(int,line.split()):
                if x:
                    row.append(x)
                else:
                    clauses.append(row)
                    row = []
    if n is None or row or len(clauses) != m:
        raise ValueError('Expected JSON or complete DIMACS CNF')
    return clauses,n


def self_test():
    rng = Random(71)
    tested = 0
    for n in range(9):
        for _ in range(200):
            rows = [[rng.choice((-1,1))*rng.randint(1,n)
                     for _ in range(rng.randint(1,4) if n else 0)]
                    for _ in range(rng.randrange(16))]
            expect = sum(all(any(a[abs(x)-1] == (x>0) for x in c) for c in rows)
                         for a in product((False,True), repeat=n))
            assert solve(rows,n)['count'] == expect, rows
            tested += 1
    for rows,n,expected in [([],0,1),([[]],2,0),([[1,-1],[2,2],[2]],3,4),
                            ([[1,2],[-1,3],[4,-5]],5,12),([[1],[-1]],1,0)]:
        assert solve(rows,n)['count'] == expected
        tested += 1
    assert solve(*parse("p cnf 3 2\n1 2 0\n-1 0"))['count'] == 2
    assert solve_repo(2,[[(0, True)],[(1,False)]]) == (1,{0:True,1:False})
    print(f'OK: {tested} counting cases + DIMACS and repository adapter')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('formula', nargs='?')
    p.add_argument('--table', action='store_true')
    p.add_argument('--self-test', action='store_true')
    p.add_argument('--n', type=int)
    args = p.parse_args()
    if args.self_test:
        self_test()
    else:
        try:
            rows,n = parse(args.formula if args.formula is not None else sys.stdin.read())
            if n is not None and args.n not in (None,n):
                raise ValueError('--n conflicts with DIMACS')
            result = solve(rows, args.n if args.n is not None else n, args.table)
            if result['count'].bit_length() > 13000:
                result['count'] = hex(result['count'])
            print(json.dumps(result,indent=2))
        except (ValueError,TypeError) as e:
            p.error(str(e))
