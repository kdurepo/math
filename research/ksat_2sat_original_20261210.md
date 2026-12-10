# k-SAT branching with a 2-SAT terminal case

Original research result from the conversation, 2026-12-10. The algorithm and mathematical claims below are preserved; this is a research submission, not a claim of an unconditional proof of P=NP.

## Branching rule

For a normalized 3-SAT clause a OR b OR c, branch into the mutually exclusive cases:

1. a = 1
2. a = 0, b = 1
3. a = 0, b = 0, c = 1

For a clause with r distinct literals, use the analogous r branches, setting all preceding literals false and the chosen literal true. Restrict the entire formula in each branch. If every remaining clause has width at most two, use the 2-SAT implication-graph decision algorithm; an empty clause is UNSAT. Remove tautological clauses and duplicate literals before branching.

## Generalization

For k-SAT, with n variables and input size N, the branching upper bound is

    T(n) <= sum_{i=1}^k T(n-i) + O(N)

where a clause of width r <= k needs only the first r terms. The characteristic root satisfies sum_{i=1}^k alpha^(-i) = 1.

| Problem | Original exhaustive search | Improved upper bound |
|---|---|---|
| 2-SAT | 2^n | O(N) |
| 3-SAT | 2^n | O(N * 1.8393^n) (rounded root) |
| 4-SAT | 2^n | O(N * 1.9276^n) (rounded root) |
| 5-SAT | 2^n | O(N * 1.9659^n) (rounded root) |

The rounded bases are illustrative approximations; the rigorous bound uses the exact characteristic root.

## Shared graph / hash compression

Deduplicate identical residual formulas and reuse their answers. The remaining question is whether the number of unique reachable states and their construction cost are polynomially bounded on every input.

    SAT in P => P = NP

This implication is the known Cook-Levin consequence. The universal polynomial bound has not been established here. The preceding conversation reported 3,000 tests, but no execution log was retained or verified in that turn; that number is not submitted as independently verified evidence.

No existing Lean source, theorem, algorithm or PR is modified by this archival submission.
