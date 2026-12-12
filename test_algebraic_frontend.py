import random
import unittest
from itertools import product
from main import verify_cnf
from algebraic_frontend import algebraic_reduce, exact_count


def oracle(n, cnf):
    return sum(verify_cnf(cnf, dict(enumerate(b))) for b in product((False, True), repeat=n))


def xor_clauses(scope, rhs):
    return [tuple((v, not b) for v, b in zip(scope, bits))
            for bits in product((False, True), repeat=len(scope)) if sum(bits) % 2 != rhs]


class AlgebraicFrontendTests(unittest.TestCase):
    def check(self, n, cnf):
        m, red, factor, _ = algebraic_reduce(n, cnf)
        expected = oracle(n, cnf)
        got = 0 if m is None else factor * oracle(m, red)
        self.assertEqual(got, expected, (n, cnf))
        self.assertEqual(exact_count(n, cnf, oracle), expected)

    def test_random_mixed(self):
        rng = random.Random(7)
        for n in range(1, 10):
            for _ in range(150):
                cnf = [tuple((rng.randrange(n), bool(rng.getrandbits(1)))
                             for _ in range(rng.choice((1, 2, 2, 3))))
                       for _ in range(rng.randrange(1, 14))]
                self.check(n, cnf)

    def test_xor_systems(self):
        rng = random.Random(11)
        for n in range(3, 10):
            for _ in range(80):
                cnf = []
                for _ in range(rng.randrange(1, 5)):
                    scope = rng.sample(range(n), rng.choice((2, 3)))
                    cnf += xor_clauses(scope, rng.randrange(2))
                for _ in range(rng.randrange(0, 3)):
                    cnf.append(tuple((rng.randrange(n), bool(rng.getrandbits(1))) for _ in range(3)))
                self.check(n, cnf)

    def test_unsat_and_empty(self):
        self.check(1, [((0, True),), ((0, False),)])
        self.check(2, [((0, True), (1, True)), ((0, False), (1, False)),
                       ((0, True), (1, False)), ((0, False), (1, True))])
        self.check(3, [])


if __name__ == "__main__":
    unittest.main()
