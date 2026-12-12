# Local time certificates

For a fixed verifier R and witness bound p, LocalMachines asks for one finite TM2 machine M and one natural-coefficient polynomial q, both chosen before seeing x. The initial budget is q evaluated at the encoded input length. An invariant may depend on the input and target. Every covered configuration either equals the required output configuration or makes one actual TM2 transition with a strictly smaller natural budget.

Local.budget_iff constructs a bounded trace by strong induction. Conversely, the invariant “the target is reachable in at most k steps” yields the local rule. Local.certificate_iff packages the traces for all inputs using the same machine and polynomial. local_copy instantiates this for a verifier whose witness must equal its input, given a polynomial gate.

local_target is an equivalence, not an inhabitant of LocalMachines. It does not turn arbitrary local search heuristics into a uniform machine. In particular, a state count or a list of representative words supplies neither a TM2 transition nor the encoded output condition.
