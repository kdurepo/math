"""Run from repo root: python -m bounds.projection. Signed, nonzero integer CNF."""
from itertools import product
from random import Random
from main import UnifiedHybridSATSolver


def assignments(vs):
    for row in product((False, True), repeat=len(vs)):
        yield dict(zip(vs, row))


def holds(F, model):
    return all(any(model[abs(x)] == (x > 0) for x in c) for c in F)


def project(formula, shared=()):
    """Return a witness or None, local checks and an exhaustive check budget."""
    F = [tuple(c) for c in formula]
    S = set(shared)
    if any(type(x) is not int or not x for c in F for x in c) or any(
            type(v) is not int or v <= 0 for v in S):
        raise ValueError("Invalid variable")
    engine = UnifiedHybridSATSolver()
    groups = engine.components(engine.graph(F), removed=S)
    owner = {v:i for i,g in enumerate(groups) for v in g}
    groups.append(set())  # shared-only clauses, including the empty clause
    parts = [[] for _ in groups]
    for c in F:
        ids = {owner[abs(x)] for x in c if abs(x) not in S}
        assert len(ids) <= 1
        parts[next(iter(ids), -1)].append(c)
    blocks = [(sorted(g), f) for g,f in zip(groups, parts) if f]
    budget = (1 << len(S)) * sum(1 << len(g) for g,_ in blocks)
    checks = 0
    for fixed in assignments(sorted(S)):
        witness = fixed.copy()
        for g,f in blocks:
            for local in assignments(g):
                checks += 1
                if holds(f, fixed | local):
                    witness.update(local)
                    break
            else:
                break
        else:
            assert holds(F, witness)
            return witness, checks, budget
    return None, checks, budget


def hard(t):
    # t five-bit equality stars followed by all 8 sign patterns on 3 fresh bits
    F = []
    for x in range(1, 5*t+1, 5):
        for leaf in range(x+1, x+5):
            F.extend([(-x,leaf),(x,-leaf)])
    F.extend(tuple(s*(5*t+i+1) for i,s in enumerate(signs))
             for signs in product((-1,1),repeat=3))
    return F


if __name__ == "__main__":
    rng = Random(171)
    for n in range(1,9):
        vs = list(range(1,n+1))
        for _ in range(100):
            F = [tuple(rng.choice((-1,1))*v for v in rng.sample(vs,rng.randint(1,min(n,3))))
                 for _ in range(rng.randrange(22))]
            S = rng.sample(vs,rng.randrange(n+1))
            model, k, bound = project(F,S)
            assert (model is not None) == any(holds(F,a) for a in assignments(vs))
            assert k <= bound
    assert project([()])[0] is None
    assert project([])[0] == {}
    assert project([(1,2),(1,-2),(-1,3),(-1,-3)], [1])[0] is None
    print("800 seeded comparisons and 3 edge cases passed")
    print("stars,local_checks,budget,global_core_checks")
    for t in [1,5,10,15,20,100]:
        F = hard(t)
        model,k,bound = project(F)
        assert model is None and k <= bound == 32*t+8
        # Explicit baseline: enumerate valid star choices, then all core valuations.
        baseline = None
        if t <= 15:
            baseline = 0
            for choices in product((False,True),repeat=t):
                for a in assignments(range(5*t+1,5*t+4)):
                    baseline += 1
                    assert not holds(F[-8:],a)
            assert baseline == 8*2**t
        print(t,k,bound,baseline,sep=",")
