import random
import unittest
from itertools import product
from main import verify_cnf
from eth_frontend import exact_count

def oracle(n,cnf):
    return sum(verify_cnf(cnf,dict(enumerate(b))) for b in product((False,True),repeat=n))

class FrontendTests(unittest.TestCase):
    def test_count_preservation(self):
        rng = random.Random(190)
        for n in range(9):
            for _ in range(100):
                cnf = [tuple((rng.randrange(n),bool(rng.getrandbits(1))) for _ in range(rng.randrange(4))) for j in range(rng.randrange(20))] if n else []
                self.assertEqual(exact_count(n,cnf,oracle),oracle(n,cnf))
        self.assertEqual(exact_count(0,[()],oracle),0)

if __name__ == "__main__":
    unittest.main()
