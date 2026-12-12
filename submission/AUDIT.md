# Audit (2026-12-12): what is and is not proved

**P = NP is not proved here. `OMA.disproof` is open and `proofs/ComplexityTheory.P_ne_NP.lean` does not compile.**

## Green CI means
`SAT correctness` / `OMA.proof witness equivalence` check Python solver tests and
auxiliary Lean lemmas (equivalences, bounds for restricted families). None is a
polynomial-time algorithm for SAT.

## Known non-proofs (do not cite as evidence)
- `checks/SATPolyBound.lean` (branch `gate-sat-generalized`, merged to `main`):
  `maxUniqueStates := (m+1)*8^3` is a constant defined by hand, so
  `poly_state_bound` is arithmetic about that definition, not about any algorithm;
  `wht_convolution` is a stub returning 0; `wht_convolution_complexity` is only
  `2^n*n^2 <= (2n)^n`, not an O(n^2 log n) claim.
- `AlgebraTheory.timeCost n = (log2 n)^3`: no machine that reads its input
  meets this, so `busy_witness_time_certificate` cannot be instantiated.
- Solver counterexample (signed Fano construction, N=3t+46 variables): measured
  search nodes doubled every 3 variables (49->64 vars: 20->640). The lower bound
  2^floor((N-46)/6) is an analysis, not yet formalized.

## Open obligation
For every NP language L: a deterministic TM with time <= poly(n). Equivalent to P = NP.
