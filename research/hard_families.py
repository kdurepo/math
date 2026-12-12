import sys, random, time, itertools, multiprocessing as mp, json
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from main import UnifiedHybridSATSolver

def php(n):  # n+1 pigeons, n holes
    v=lambda i,j:i*n+j; cnf=[]
    for i in range(n+1): cnf.append(tuple((v(i,j),True) for j in range(n)))
    for j in range(n):
        for a,b in itertools.combinations(range(n+1),2): cnf.append(((v(a,j),False),(v(b,j),False)))
    return (n+1)*n, cnf

def tseitin(nv, seed):
    r=random.Random(seed)
    while True:  # random 3-regular multigraph-free
        pts=[i for i in range(nv) for _ in range(3)]; r.shuffle(pts)
        edges=[tuple(sorted(pts[k:k+2])) for k in range(0,len(pts),2)]
        if all(a!=b for a,b in edges) and len(set(edges))==len(edges): break
    inc={i:[] for i in range(nv)}
    for e,(a,b) in enumerate(edges): inc[a].append(e); inc[b].append(e)
    cnf=[]
    for u in range(nv):
        ch = 1 if u==0 else 0
        es=inc[u]
        for bits in itertools.product([False,True],repeat=3):
            if sum(bits)%2 != ch:  # forbid this assignment
                cnf.append(tuple((e, not b) for e,b in zip(es,bits)))
    return len(edges), cnf

def rand3(n, ratio, seed):
    r=random.Random(seed); m=round(ratio*n)
    return n,[tuple((x,r.random()<.5) for x in r.sample(range(n),3)) for _ in range(m)]

def work(args, q):
    n,cnf=args; s=UnifiedHybridSATSolver(); t=time.time()
    st,_=s.solve(n,cnf,strict_exact=True)
    q.put((st,s.events,s.nodes,round(time.time()-t,2)))

def run(name, inst, timeout=90):
    q=mp.Queue(); p=mp.Process(target=work,args=(inst,q)); p.start(); p.join(timeout)
    if p.is_alive(): p.terminate(); print(name, 'TIMEOUT', flush=True); return False
    print(name, *q.get(), flush=True); return True

fam=sys.argv[1] if __name__=="__main__" else ""
if fam=='php':
    for n in range(3,12):
        if not run(f'php n={n}', php(n)): break
if fam=='tseitin':
    for nv in range(8,62,6):
        if not run(f'tseitin V={nv}', tseitin(nv, nv)): break
if fam=='rand':
    for n in range(20,140,10):
        ok=True
        for s in range(3):
            ok = run(f'rand3 4.26 n={n} seed={s}', rand3(n,4.26,s)) and ok
        if not ok: break
