import random
import unittest
from itertools import product
from main import verify_cnf
from eth_frontend import exact_count
from bench_eth_hybrid import classical, fast_eth_hybrid, instance


def oracle(n, cnf):
    return sum(verify_cnf(cnf, dict(enumerate(b))) for b in product((False, True), repeat=n))


class FrontendTests(unittest.TestCase):
    def test_count_preservation(self):
        rng = random.Random(190)
        for n in range(9):
            for _ in range(100):
                cnf = [
                    tuple((rng.randrange(n), bool(rng.getrandbits(1))) for _ in range(rng.randrange(4)))
                    for _ in range(rng.randrange(20))
                ] if n else []
                self.assertEqual(exact_count(n, cnf, oracle), oracle(n, cnf))
        self.assertEqual(exact_count(0, [()], oracle), 0)

    def test_bench_eth_hybrid_exactness(self):
        for kind in ("sat", "independent", "color"):
            for structured in (False, True):
                for n in range(6, 16, 3):
                    for seed in range(2):
                        clauses = instance(kind, n, structured, seed + n * 100)
                        ans, _, _ = fast_eth_hybrid(n, clauses)
                        self.assertEqual(ans, classical(n, clauses))

    def test_bench_eth_hybrid_structured_scaling(self):
        for kind, n_use in (("sat", 200), ("independent", 200), ("color", 198)):
            clauses = instance(kind, n_use, True, 42 + n_use)
            _, parts, max_part = fast_eth_hybrid(n_use, clauses)
            self.assertGreater(parts, 10)
            self.assertLessEqual(max_part, 6)


if __name__ == "__main__":
    unittest.main()
