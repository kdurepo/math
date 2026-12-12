"""Regression checks for the root UNSAT filter."""
import random
import unittest
from itertools import product
from main import UnifiedHybridSATSolver, verify_cnf


def instance(t):
    """Non-2-colourable Fano plane with connected matching gadgets."""
    s = t + 10
    clauses = [tuple(sign * (1 + (i+j) % 7) for j in (0, 1, 3))
               for i in range(7) for sign in (-1, 1)]
    for j in range(s):
        left = t + 8 + j
        clauses.extend((a, left, left+s) for a in range(1, 8))
        for i in range(1, t+1):
            right = t + 8 + s + (j+i) % s
            clauses.extend([(i+7, left, right), (-i-7, -left, -right)])
    return t+7+2*s, [tuple((abs(x)-1, x > 0) for x in c) for c in clauses]


def rings(k, t):
    # Opposite pivot signs activate two disjoint odd cycles.
    clauses = []
    for sign, start in [(1,2),(-1,k+2)]:
        for i in range(k):
            u, v = start+i, start+(i+1)%k
            clauses.extend([(sign,u,v),(sign,-u,-v)])
    s = t+2*k+5
    for j in range(s):
        left = 2*k+2+t+j
        a = 2+j%(2*k)
        clauses.extend([(a,left,left+s),(-a,-left,-left-s)])
        for i in range(1,t+1):
            x, right = 2*k+1+i, 2*k+2+t+s+(j+i)%s
            clauses.extend([(x,left,right),(-x,-left,-right)])
    return 2*k+1+t+2*s,[tuple((abs(v)-1,v>0) for v in c) for c in clauses]


class TestCore(unittest.TestCase):
    def test_opposite_triple_capacity(self):
        n = 13
        triples = {tuple(sorted((i,(i+d)%n,(i+2*d)%n)))
                   for i in range(n) for d in range(1,7)}
        F = [tuple((i,b) for i in t) for t in triples for b in (True,False)]
        solver = UnifiedHybridSATSolver()
        self.assertIs(solver.solve_polynomial(n,F)[0],False)
        self.assertEqual(len(solver.unsat_core),156)
        self.assertFalse(any(verify_cnf(F,dict(enumerate(bits)))
                             for bits in product((False,True),repeat=n)))
        # Four triples on four vertices attain equality. A 2+2 split works.
        equal = frozenset(frozenset(s*i for i in range(1,5) if i != j)
                          for j in range(1,5) for s in (-1,1))
        self.assertFalse(solver._opposite_triple_refuted(equal))

    def test_balanced_rings(self):
        solver = UnifiedHybridSATSolver()
        for k, t in [(13,2),(13,4),(13,6),(13,8),(13,10),(51,12)]:
            n, cnf = rings(k,t)
            self.assertIs(solver.solve_polynomial(n,cnf)[0],False)
            self.assertIs(solver.solve(n,cnf,strict_exact=True)[0],False)
            self.assertEqual(solver.nodes,1)
            self.assertEqual(solver.unsat_core,
                             frozenset(map(frozenset,solver.to_int_cnf(cnf[:4*k]))))

    def test_one_failed_side_is_not_a_refutation(self):
        solver = UnifiedHybridSATSolver()
        for k in (5, 6, 13):
            _, cnf = rings(k,0)
            ring = cnf[:4*k]
            for candidate in (ring[1:],ring[:-1]):
                self.assertIsNot(solver.solve_polynomial(2*k+1,candidate)[0],False)
                ok, model = solver.solve(2*k+1,candidate)
                self.assertTrue(ok)
                self.assertTrue(verify_cnf(candidate,model))
                self.assertIsNone(solver.unsat_core)

    def test_random_ternary_groups(self):
        solver = UnifiedHybridSATSolver()
        rng = random.Random(594)
        for _ in range(300):
            n = rng.randrange(3,9)
            F = [((0, bool(i%2)),) + tuple((v, bool(rng.getrandbits(1)))
                 for v in rng.sample(range(1,n),2)) for i in range(rng.randrange(8,40))]
            sat = any(verify_cnf(F,dict(enumerate(bits)))
                      for bits in product((False,True),repeat=n))
            clauses = solver.normalize(solver.to_int_cnf(F))
            self.assertEqual(solver._root_refuted(clauses), not sat)

    def test_connected(self):
        rng = random.Random(57)
        solver = UnifiedHybridSATSolver()
        for t in (2, 4, 6, 8, 10, 22, 100):
            n, F = instance(t)
            order = list(range(n))
            rng.shuffle(order)
            flip = [rng.choice([False, True]) for _ in order]
            renamed = [tuple((order[v], sign ^ flip[v]) for v,sign in c) for c in F]
            balanced = F + [tuple((i, not p) for i,p in c)
                            for c in F if sum(i < 7 for i,p in c) == 1]
            for cnf in (F, renamed, balanced):
                self.assertIs(solver.solve_polynomial(n,cnf)[0], False)
                self.assertIs(solver.solve(n,cnf,strict_exact=True)[0], False)
                self.assertEqual(solver.nodes, 1)
                core = solver.unsat_core
                self.assertEqual(len(core), 14)
                self.assertLessEqual(core, set(map(frozenset,solver.to_int_cnf(cnf))))
                variables = sorted({abs(lit) for c in core for lit in c})
                self.assertEqual(len(variables), 7)
                for bits in product((False,True),repeat=7):
                    a = dict(zip(variables,bits))
                    self.assertFalse(all(any(a[abs(l)] == (l>0) for l in c) for c in core))

    def test_keep_whole_clauses(self):
        # Dropping the unselected second literal would give contradictory units.
        F = [((0,True),(1,True)), ((0,False),(1,True)),
             ((0,True),(1,False)), ((0,True),(2,True))]
        solver = UnifiedHybridSATSolver()
        solver.solve(*instance(2))
        self.assertIsNotNone(solver.unsat_core)
        status, model = solver.solve(3,F)
        self.assertTrue(status)
        self.assertTrue(verify_cnf(F, model))
        self.assertIsNone(solver.unsat_core)

    def test_connector_projection(self):
        from itertools import combinations
        rng = random.Random(83)
        for grid in (False, True):
            h = 25 if grid else 14
            if grid:
                core = [tuple(1+5*i+j for j in js)
                        for i in range(5) for js in combinations(range(5), 3)]
                core += [tuple(-1-5*j-i for j in js)
                         for i in range(5) for js in combinations(range(5), 3)]
            else:
                core = [tuple(sign*(7*b+1+(i+j)%7) for j in (0,1,3))
                        for b in (0,1) for i in range(7) for sign in (-1,1)]
            for t in (3,6,22,100):
                s = t + (32 if grid else 16)
                n = h+t+2*s
                extra = []
                for j in range(s):
                    left = h+t+1+j
                    extra.extend((v,left,left+s) for v in range(1,h+1))
                    for i in range(1,t+1):
                        right = h+t+1+s+(j+i)%s
                        extra.extend([(h+i,left,right),(-h-i,-left,-right)])
                if grid and t >= 22:
                    base = [tuple((abs(x)-1,x>0) for x in c) for c in core+extra]
                    self.assertIs(UnifiedHybridSATSolver().solve(n,base,max_nodes=100)[0],False)
                    extra.extend([(1,h+t+1,h+t+2),(-1,-h-t-1,-h-t-2)])
                ids = list(range(n))
                rng.shuffle(ids)
                flips = [rng.choice((True,False)) for _ in ids]
                F = [tuple((ids[abs(x)-1],(x > 0) ^ flips[abs(x)-1]) for x in c)
                     for c in core+extra]
                solver = UnifiedHybridSATSolver()
                self.assertIs(solver.solve(n,F,max_nodes=100)[0],False)
                self.assertEqual(solver.autarky_removed,len(extra))
                model = solver.to_model_dict(solver.autarky_model)
                for c in F[len(core):]:
                    self.assertTrue(any(model.get(i) == sign for i,sign in c))

    def test_projected_model_and_rejection(self):
        solver = UnifiedHybridSATSolver()
        # The two private variables can satisfy the first two clauses.
        F = [((0,True),(1,True),(2,True)), ((0,False),(1,False),(2,True)),
             ((2,True),(3,True),(4,True))]
        for run in (solver.solve, solver.solve_polynomial):
            ok, model = run(5,F)
            self.assertTrue(ok)
            self.assertEqual(solver.autarky_removed,2)
            self.assertTrue(verify_cnf(F,model))
        # An odd cycle cannot be colored with two opposite values.
        G = frozenset(frozenset((sign*u,sign*v))
                      for u,v in [(1,2),(2,3),(3,1)] for sign in (-1,1))
        self.assertEqual(solver._project_connectors(G),(G,{}))

    def test_exhaustive_oracle(self):
        rng = random.Random(104)
        solver = UnifiedHybridSATSolver()
        for n in range(1,9):
            for _ in range(100):
                F = [tuple((rng.randrange(n),rng.choice([False,True]))
                           for _ in range(rng.randint(1,4))) for _ in range(rng.randrange(32))]
                sat = any(verify_cnf(F,dict(enumerate(bits)))
                          for bits in product((False,True),repeat=n))
                status, model = solver.solve(n,F)
                self.assertIs(status, sat)
                if sat:
                    self.assertTrue(verify_cnf(F,model))
                poly, model = solver.solve_polynomial(n,F)
                if poly is not None:
                    self.assertIs(poly, sat)
                    if poly:
                        self.assertTrue(verify_cnf(F,model))
