import random
import time
import statistics
import big_o
from pysat.solvers import Solver

def make_random_3sat(n, seed=42):
    rng = random.Random(int(seed) + n)
    clauses = []

    for _ in range(4 * n):
        variables = rng.sample(range(1, n + 1), 3)
        clauses.append([
            v if rng.random() < 0.5 else -v
            for v in variables
        ])

    return clauses

def sat_solver(clauses):
    with Solver(name="g3", bootstrap_with=clauses) as solver:
        return solver.solve()

def benchmark(n):
    clauses = make_random_3sat(n)
    start = time.perf_counter()
    result = sat_solver(clauses)
    return time.perf_counter() - start

def input_generator(n):
    n = int(n)
    return make_random_3sat(n)

def tested_function(clauses):
    return sat_solver(clauses)

def measure():
    sizes = [20, 40, 60, 80, 100, 150, 200, 300]

    print("=== SAT runtime measurements ===")

    for n in sizes:
        measurements = [benchmark(n) for _ in range(5)]
        print(
            f"n={n:4d} | "
            f"median={statistics.median(measurements):.6f}s | "
            f"runs={[round(x, 6) for x in measurements]}"
        )

    print("\n=== Big-O curve fitting ===")

    best, others = big_o.big_o(
        tested_function,
        input_generator,
        min_n=20,
        max_n=300,
        n_measures=8,
        n_repeats=3
    )

    print("Best fitted complexity:", best)

    for model in others:
        print(model)

if __name__ == "__main__":
    measure()
