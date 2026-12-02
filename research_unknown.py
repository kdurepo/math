import json
import random
import time
from itertools import product
from main import UnifiedHybridSATSolver, verify_cnf

def run():
    rng = random.Random(173)
    rows, unresolved = [], []
    for n in (6, 8, 10, 12):
        for seed in range(40):
            cnf = [tuple((v, bool(rng.getrandbits(1))) for v in rng.sample(range(n),3))
                   for _ in range(round(4.26*n))]
            oracle = any(verify_cnf(cnf,dict(enumerate(b))) for b in product((False,True),repeat=n))
            row = dict(n=n,seed=seed,oracle=oracle)
            for mode in (False,True):
                solver = UnifiedHybridSATSolver()
                start = time.perf_counter()
                status, model = solver.solve_polynomial(n,cnf,resolution=mode)
                elapsed = time.perf_counter()-start
                assert solver.nodes == 0
                assert status is None or status == oracle
                assert status is not True or verify_cnf(cnf,model)
                row["resolution" if mode else "baseline"] = dict(status=status,seconds=elapsed)
            if row["resolution"]["status"] is None:
                unresolved.append(dict(n=n,cnf=cnf,oracle=oracle))
            rows.append(row)
    with open("unknown_research.json","w") as f:
        json.dump(dict(rows=rows,unresolved=unresolved),f,indent=2)
    for n in (6,8,10,12):
        subset = [r for r in rows if r["n"]==n]
        print(json.dumps(dict(n=n,total=len(subset),baseline_unknown=sum(r["baseline"]["status"] is None for r in subset),resolution_unknown=sum(r["resolution"]["status"] is None for r in subset))),flush=True)

if __name__ == "__main__":
    run()
