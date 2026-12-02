import random
import unittest
from itertools import product
from main import UnifiedHybridSATSolver, verify_cnf

class SolverTests(unittest.TestCase):
    def check_formula(self, n, cnf):
        expected = any(verify_cnf(cnf, dict(enumerate(b))) for b in product((False, True), repeat=n))
        for strict in (False, True):
            status, model = UnifiedHybridSATSolver().solve(n, cnf, strict_exact=strict)
            self.assertIs(status, expected)
            if status:
                self.assertTrue(verify_cnf(cnf, model))
                self.assertEqual(len(model), n)

    def test_edges(self):
        for n, cnf in [(0, []), (0, [()]), (1, [((0, True), (0, False))]), (1, [((0, True),), ((0, False),)])]:
            self.check_formula(n, cnf)

    def test_connected_seven_variable_unsat(self):
        cnf = [tuple(zip((0, 1, 2), bits)) for bits in product((False, True), repeat=3)]
        cnf += [((i-1, True), (i, True), (0, False)) for i in range(3, 7)]
        self.check_formula(7, cnf)

    def test_random(self):
        rng = random.Random(42)
        for n in range(1, 9):
            for _ in range(100):
                cnf = [tuple((rng.randrange(n), bool(rng.getrandbits(1))) for _ in range(rng.randrange(1, 4))) for _ in range(rng.randrange(35))]
                self.check_formula(n, cnf)

    def test_budget(self):
        cnf = [((0, True), (1, True)), ((0, False), (1, False))]
        self.assertEqual(UnifiedHybridSATSolver().solve(2, cnf, max_nodes=0), (None, {}))

    def test_structural_kernels(self):
        rng = random.Random(91)
        for n in range(3, 9):
            for _ in range(30):
                for kind in ("horn", "dual", "xor", "width"):
                    cnf = []
                    for j in range(10):
                        scope = rng.sample(range(n), 3)
                        if kind == "xor":
                            parity = rng.randrange(2)
                            cnf.extend(tuple(zip(scope, bits)) for bits in product((False, True), repeat=3)
                                       if sum(not b for b in bits)%2 != parity)
                        elif kind == "width":
                            start = rng.randrange(n-2)
                            cnf.append(tuple((v,bool(rng.getrandbits(1))) for v in range(start,start+3)))
                        else:
                            head = rng.choice(scope)
                            cnf.append(tuple((v,(v == head) == (kind == "horn")) for v in scope))
                    self.check_formula(n, cnf)

    def test_polynomial_only(self):
        rng = random.Random(102)
        for n in range(3, 9):
            for _ in range(100):
                cnf = [tuple((v,bool(rng.getrandbits(1))) for v in rng.sample(range(n),3)) for j in range(rng.randrange(30))]
                expected = any(verify_cnf(cnf,dict(enumerate(b))) for b in product((False,True),repeat=n))
                solver = UnifiedHybridSATSolver()
                status, model = solver.solve_polynomial(n,cnf)
                self.assertEqual(solver.nodes,0)
                if status is not None:
                    self.assertIs(status,expected)
                    if status:
                        self.assertTrue(verify_cnf(cnf,model))

if __name__ == "__main__":
    unittest.main()
