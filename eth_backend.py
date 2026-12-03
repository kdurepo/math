"""Process adapter for an independently supplied exact-count executable.
This adapter is not an implementation of the OpenAI ETH algorithm.
"""
import argparse
import json
import subprocess
from eth_frontend import exact_count

def process_backend(command, timeout=60):
    if not command:
        raise ValueError("An actual backend executable is required")
    def count(n, cnf):
        if any(len(c) > 3 for c in cnf):
            raise ValueError("Backend protocol currently supports width <= 3")
        result = subprocess.run(command, input=json.dumps({"n": n, "cnf": cnf}),
                                text=True, capture_output=True, timeout=timeout,
                                check=True)
        reply = json.loads(result.stdout)
        value = reply["count"]
        if type(value) is not int or not 0 <= value <= (1 << n):
            raise ValueError("Invalid exact-count response")
        return value
    return count

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--backend", nargs="+", required=True)
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    import sys
    request = json.load(sys.stdin)
    count = exact_count(request["n"], request["cnf"],
                        process_backend(args.backend, args.timeout))
    print(json.dumps({"count": count, "sat": count > 0}))

if __name__ == "__main__":
    main()
