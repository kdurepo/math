"""Exact SAT and #SAT with independent components and clause-state merging.
Python 3.10+. Run: python budget_sat.py '[[1,2],[-1,3],[4,-5]]'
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


def depth_order(rows):
    """Visit nearby variables before moving to a different branch."""
    inc = defaultdict(list)
    for i, c in enumerate(rows):
        for x in c:
            inc[abs(x)].append(i)
    stack = [min(inc, key=lambda v: (-len(inc[v]), v))]
    used, done, order = set(), set(), []
    while stack:
        v = stack.pop()
        if v in used:
            continue
        used.add(v)
        order.append(v)
        for i in reversed(inc[v]):
            if i not in done:
                done.add(i)
                stack.extend(abs(x) for x in reversed(rows[i]) if abs(x) not in used)
    return order


def compile_steps(order, rows):
    rank = {v:i for i,v in enumerate(order)}
    # Recycle bit positions after the last variable of each clause.
    begin = defaultdict(list)
    for c in rows:
        begin[min(rank[abs(x)] for x in c)].append(c)
    hits, ends = defaultdict(int), defaultdict(int)
    spare = []
    slots = 0
    steps = []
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
        active = (active | opened) & ~closing
        steps.append((opened, closing, neg, pos, active.bit_count()))
        while closing:
            bit = closing & -closing
            spare.append(bit)
            closing ^= bit
    return steps


def block(order, rows, stats, batches=False):
    steps = compile_steps(order, rows)
    cap = stats['cap']
    pending = [(0, {0:(1,0)})]
    total, first = 0, None
    while pending:
        start, states = pending.pop()
        for i in range(start, len(order)):
            opened, closing, neg, pos, width = steps[i]
            stats['width'] = max(stats['width'], width)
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
                        if len(nxt) == cap:
                            if not batches:
                                return None
                            # Spill a disjoint set of prefixes. Never discard any.
                            pending.append((i+1, nxt))
                            stats['splits'] += 1
                            nxt = {}
                        nxt[key] = ways, assignment
                        stats['peak_states'] = max(stats['peak_states'],len(nxt))
            states = nxt
            if not states:
                break
        if states:
            ways, example = states[0]
            total += ways
            if first is None:
                first = example
    if not total:
        return 0, {}
    return total, {v:bool(first >> i & 1) for i,v in enumerate(order)}


def solve(clauses, n=None, table=False, *, strict=False, cap=None):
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
    if cap is None:
        cap = max(1,n)
    if type(cap) is not int or not 1 <= cap <= max(1,n):
        raise ValueError('cap must be between 1 and max(1,n)')
    stats.update(cap=cap, transition_budget=4*n*cap, retries=0, splits=0,
                 fallback=False, budget_transitions=0)
    parts = list(groups(rows))
    stats['components'] = len(parts)
    stats['free'] = n - sum(len(order) for order,_ in parts)
    count = 0 if () in rows else 1 << stats['free']
    model = {}
    for order, part in parts:
        if not count:
            break
        local = depth_order(part)
        before = stats['transitions']
        answer = block(local, part, stats)
        if answer is None and local != order:
            stats['retries'] += 1
            answer = block(order, part, stats)
        stats['budget_transitions'] += stats['transitions'] - before
        if answer is None:
            if strict:
                return dict(status='BUDGET_EXCEEDED',count=None,model=None,stats=stats)
            stats['fallback'] = True
            answer = block(local, part, stats, batches=True)
        ways, witness = answer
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
    p.add_argument('--strict', action='store_true', help='Stop before exact fallback if both orders exceed the cap')
    p.add_argument('--cap', type=int, help='Maximum entries per active state table, default n')
    p.add_argument('--n', type=int)
    args = p.parse_args()
    if args.self_test:
        self_test()
    else:
        try:
            rows,n = parse(args.formula if args.formula is not None else sys.stdin.read())
            if n is not None and args.n not in (None,n):
                raise ValueError('--n conflicts with DIMACS')
            result = solve(rows, args.n if args.n is not None else n, args.table, strict=args.strict, cap=args.cap)
            if result['count'] is not None and result['count'].bit_length() > 13000:
                result['count'] = hex(result['count'])
            print(json.dumps(result,indent=2))
        except (ValueError,TypeError) as e:
            p.error(str(e))

