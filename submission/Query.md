# Bounded witness queries

For a fixed input x set n = p(|x|). A query asks for one Boolean value R(x,w). The next query can depend on all previous answers. The proof counts calls, excluding construction, memory and verification costs.

* OMA.Query.scanDecides works for every Boolean verifier. The tree checks witnesses up to length n.
* OMA.Query.tight characterizes the optimal worst-case query budget for one tree required to handle every answer function at this length. It is 2^(n+1) - 1, counting the empty word. If the all-false path skips a candidate, flip only its answer. The path cannot distinguish the two cases.
* OMA.Query.coverDecides permits verifier-specific representative lists preserving existence. Finding such a short list efficiently is an additional obligation.
* OMA.Query.prefixCover constructs a list when truncating each witness to k bits preserves the verifier response. OMA.Query.prefixBudget gives a polynomial call bound when 2^(k+1) is bounded by a fixed polynomial in the input length.

The lower bound quantifies over a common tree before the answer function. OMA.WitnessMachines permits a different machine per verifier. A machine that inspects code need not treat a verifier as a query interface. Neither a TM2 time bound for arbitrary verifiers nor a P versus NP separation follows.
