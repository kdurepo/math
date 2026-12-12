# Representative lists and construction cost

For every fixed input, the Boolean function f maps candidate words to the verifier's answer. A cover contains only bounded words and includes a positive word whenever one exists.

* pickSpec and compress show how to extract a cover of size at most one from any cover by scanning it.
* oneRepresentative applies this to all words of length at most n.
* copyBarrier shows why bounding the number of retained words differs from bounding their length. If the sole valid witness is the input x, the list [x] suffices but no list of all words of length at most k < |x| suffices.
* buildCost proves the exact recurrence for the scan on a constantly false response table, counting one invocation per visited word. For bound n the scan needs 2^(n+1) - 1 calls before returning the empty list. The cost model excludes generating the list.

This upper bound on representative count does not provide a polynomial-time constructor. No proof of WitnessMachines is asserted.
