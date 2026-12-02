import json
import multiprocessing as mp
import random
import time
import resource
from main import UnifiedHybridSATSolver, verify_cnf, make_case6_random_3sat

def instance(n, kind, seed):
    if kind == "random":
        return make_case6_random_3sat(n, 4.26, seed)[1]
    if kind == "blocks":
        rng = random.Random(seed)
        return [tuple((v, bool(rng.getrandbits(1))) for v in rng.sample(range(i, min(i+20,n)), 3))
                for i in range(0,n,20) for _ in range(60)]
    return [((0, True),)] + [((i-1, False),(i, True)) for i in range(1,n)]

def worker(q, n, cnf, engine):
    from pysat.solvers import Solver
    start = time.perf_counter()
    extra = {}
    if engine.startswith("busy"):
        s = UnifiedHybridSATSolver(optimized=engine == "busy")
        status, model = s.solve(n, cnf)
        extra = dict(nodes=s.nodes, events=s.events, root_variables=s.root_variables, root_clauses=s.root_clauses)
    else:
        with Solver(name=engine, bootstrap_with=[[v+1 if p else -v-1 for v,p in c] for c in cnf]) as s:
            status = s.solve()
            model = {abs(v)-1:v>0 for v in s.get_model()} if status else {}
    verified = verify_cnf(cnf, model) if status is True else None
    if verified is False:
        raise AssertionError("Invalid witness")
    q.put(dict(status="SAT" if status is True else "UNSAT" if status is False else "UNKNOWN",
               seconds=time.perf_counter()-start, peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
               witness_verified=verified, **extra))

def run():
    ctx = mp.get_context("spawn")
    rows = []
    for n in (100,300,1000):
        for kind in ("chain","blocks","random"):
            for seed in (42,43,44):
                cnf = instance(n,kind,seed)
                answers = set()
                for engine in ("g3","m22","busy","busy_baseline"):
                    q = ctx.Queue()
                    p = ctx.Process(target=worker,args=(q,n,cnf,engine))
                    p.start()
                    p.join(5)
                    if p.is_alive():
                        p.terminate()
                        p.join()
                        result = dict(status="TIMEOUT", seconds=None, peak_rss_kib=None)
                    elif p.exitcode != 0:
                        raise RuntimeError(f"Worker failed: {engine}")
                    else:
                        result = q.get(timeout=2)
                    q.close()
                    if result["status"] in ("SAT","UNSAT"):
                        answers.add(result["status"])
                    row = dict(n=n,kind=kind,seed=seed,engine=engine,clauses=len(cnf),**result)
                    rows.append(row)
                    print(json.dumps(row),flush=True)
                if len(answers)>1:
                    raise AssertionError("Solver disagreement")
    with open("benchmark_compare.json","w") as f:
        json.dump(rows,f,indent=2)

if __name__ == "__main__":
    run()
