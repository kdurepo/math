# Exact residuals under every fixed order

For 2m vertex bits, include one clause (x_u ∨ x_v ∨ y_uv) for every ordered pair u ≠ v. The 2m diagonal edge bits are unused padding. The number of positions is 2m + 4m² and there are 2m(2m−1) clauses.

Cut any order just after the m-th vertex. Label the first m vertices L and the last m R in order. The permutation p assigns their actual names. The mask early records which edge bits preceded the cut. The proof allows every such mask.

Fix y to false on the matching (L_i,R_i) and true elsewhere, on each side of the cut independently. Reading an arbitrary bit string on L leaves m binary clauses. Completing R with only R_i false recovers bit i. Hence all 2^m prefixes require distinct keys if equal keys imply identical truth values for every continuation. Cut.noPolyKeys compares that count against every fixed polynomial envelope. Distinct keys need not be materialized by a decision algorithm.

Cut.easyDecision witnesses satisfiability directly. Pure literal elimination can also solve the entire family. The result rules out a universal polynomial bound on explicit, fully faithful residual tables for a fixed order chosen separately per formula. It does not rule out projection, adaptive decisions, compressed data structures, or P = NP. No OMA submission is implied.

Run lake env lean on AllOrders.lean in the Formal Conjectures checkout pinned in cut-bounds.yml. The separate OMA disproof job still requires a machine, a polynomial and a time guarantee.
