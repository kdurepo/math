# Exact residual tables and existential projection for SAT

**Research contribution for review** · Related target [ComplexityTheory.P_ne_NP](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP) · Standalone Lean 4.33.1 / Mathlib

[Single-file proof](SATResearch.lean) · [Lean and projection CI](https://github.com/kdurepo/math/actions/runs/48967276264) · [Solver tests](https://github.com/kdurepo/math/actions/runs/48967276336)

## Abstract

A fixed-order table preserving every continuation can require superpolynomially many distinct keys even for a satisfiable monotone 3-CNF family with an immediate all-true witness. In contrast, an existential solver can combine block witnesses at a common separator assignment. We prove the distinction, a conditional bound on local predicate evaluations, and a separate example where changing the order reduces the key space to four at pair boundaries.

## Main result

For each m take 2m vertex variables and a separate variable for every ordered pair of distinct vertices. Include the clause (xᵤ ∨ xᵥ ∨ yᵤᵥ) per ordered pair. Allowing unused diagonal positions gives N = 2m + 4m². Every assignment order has a cut just after m vertex bits. Pair the m earlier vertices with the m later ones. Fix all matching edge bits to false and all others to true, on whichever side they occur. Any earlier vertex bit is recovered by assigning false to its partner and true to the other later vertices. Two differing earlier strings must therefore have different keys. The number of keys is at least 2^m and eventually exceeds C N^d for each fixed C,d. Setting every bit true satisfies every clause.

The combined theorem is `SATResearch.separation`. A key space lower bound does not imply that a decision procedure must enumerate those keys. It places no lower bound on general SAT solvers. The formula is monotone and pure literals suffice.

## Positive result

For blocks whose scopes intersect only within a shared set, `Projection.glue` proves that local witnesses agreeing on that set combine into a global witness. With s shared bits, private widths bᵢ ≤ w and at most N blocks, the assignment-test budget is 2^s Σᵢ 2^bᵢ ≤ N 2^(s+w). If 2^(s+w) ≤ N^d, this is at most N^(d+1). This estimate excludes finding a separator and the implementation cost of each test. No universal width guarantee is assumed to have been proved.

## Reproduction and evidence

Run `lake env lean SATResearch.lean` in a Mathlib checkout matching Lean 4.33.1. The standalone file carries 18 axiom reports. The modular CI covers 17 component results. The eighteenth combines two of them. The allowed dependencies are propext, Classical.choice and Quot.sound.

From repository root run `python3 -m bounds.projection`. The seeded run compared 800 cases with exhaustive search and checked three edge cases. The synthetic UNSAT benchmark uses independent five-variable equality stars and an eight-clause contradictory core.

| Stars | Local tests | Upper budget | Explicit baseline core checks |
|---:|---:|---:|---:|
| 5 | 13 | 168 | 256 |
| 10 | 18 | 328 | 8192 |
| 15 | 23 | 488 | 262144 |
| 100 | 108 | 3208 | skipped |

These columns count different predicate evaluations. They do not measure a wall-clock speedup. [Source and benchmark](../bounds/projection.py).

## Submission boundary

This document is a partial research report. The official target requires either a proof of P ≠ NP or a proof of its negation. The remaining P = NP route requires construction of a uniform machine deciding witness existence for arbitrary polynomial verifiers and a polynomial time certificate. The present results establish neither direction. No proof of the official target or accepted submission is claimed.
