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

if __name__ == "__main__":
    unittest.main()
