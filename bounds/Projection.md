# Shared-variable projection

Run `python3 -m bounds.projection` from the repository root. Use project(F, shared) with signed integer clauses and positive separator indices. This is an independent reference implementation using the repository's graph partitioner. It does not change solve_exact.

For each assignment to the shared variables, each block may select its own witness. Projection.glue proves these witnesses combine if distinct blocks overlap only on shared variables and each predicate reads only its own scope. The same assignment must work for every block. The count is not preserved by this decision procedure.

With s shared bits and block sizes b_i, the maximum local checks are 2^s times the sum of 2^b_i. The Lean bound counts predicate evaluations only. It assumes a partition, not an efficient way to find an optimal one. A large block can still require exponential enumeration.

The benchmark enumerates the two consistent assignments per equality star in the baseline, then checks every core assignment. Projection checks each star separately and tests the core once. These are logical check counts, not equal-cost CPU operations or timings of the production solver. Local counts depend on ordering. The baseline is skipped above 15 stars.
