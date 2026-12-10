# BB(1): independent partial results across seven conjectures

This note contains classical deductions and research targets, not new resolutions of the conjectures. No full conjecture is claimed to reduce effectively to one state.

## Common exact machine model

Let L be the one-state two-symbol blank-tape machine with transition (A,0) -> (A,0,R) and the same action on symbol 1. After t steps the head is at t and the tape is blank; induction proves nonhalting. Let H instead halt at its first step. For a predicate Q independently proved true on a domain D, L faithfully represents Q restricted to D. This representation adds no proof power: for a fixed proposition P, proving P iff L never halts is equivalent to proving P. For a computational reduction the encoder must be effective without deciding P beforehand. The first transition decides halting for the usual one-state model. A uniform effective reduction of arbitrary halting to this model contradicts undecidability.

## Goldbach / Legendre: a joint unbounded witness family

For every prime p, 2p = p+p is a Goldbach witness. For any bound B choose a prime p > max(B, (B+1)^2), by Euclid. Put n=floor(sqrt(p)). Since a prime is not a perfect square, n^2 < p < (n+1)^2 and n>B. Thus both predicates have arbitrarily large certified inputs, and the same prime gives witnesses to both. This does not cover every even integer or every square interval.

## Collatz: a closed form family

For k>=1 let a=(4^k-1)/3. Since 4^k=1 mod 3, a is an odd positive integer, and 3a+1=2^(2k). For every m>=0, 2^m*a reaches a by m halving steps, reaches 2^(2k) by one odd step, and then reaches 1 by 2k halving steps. This gives a witness of m+1+2k steps (not necessarily the first hitting time). It does not establish a covering of all positive integers.

## Andrica: arbitrarily late successful gaps

Let p_j be consecutive primes. Suppose sqrt(p_(j+1))-sqrt(p_j)>=1 for every j>=J. Telescoping gives sqrt(p_(J+k))>=sqrt(p_J)+k, so for k>=1, 1/p_(J+k)<=1/k^2. Comparison makes the tail sum of reciprocal primes finite, contradicting Euler's divergence theorem. Hence for every J, some j>=J satisfies Andrica. This is not the universal conjecture.
Source: https://www.sciencedirect.com/science/article/pii/S0022314X26000740

## Twin primes: finite disjunction of infinite alternatives

The established Polymath8b bound gives infinitely many consecutive prime pairs with gap <=246. Except for the pair (2,3), the gap is even. By the finite pigeonhole principle, at least one d in {2,4,...,246} is a gap infinitely often. This does not identify d=2. Any such gap also gives Andrica for sufficiently large p because sqrt(p+d)-sqrt(p)=d/(sqrt(p+d)+sqrt(p)).
Source: https://arxiv.org/abs/1409.8361

## P vs NP: a restricted algorithmic result

For a 2-CNF clause (a or b), insert implication edges not-a -> b and not-b -> a. A 2-CNF is satisfiable iff no variable and its negation belong to the same strongly connected component. SCC decomposition gives O(n+m) time in the usual adjacency-list model. A pointwise BB(1) encoder can represent this result, but the SCC work occurs before the machine is selected. No corresponding general SAT polynomial decision algorithm is established.
Source: https://algorithm.tamnd.com/reductions-for-algorithms/

## Riemann hypothesis

Hardy's theorem supplies infinitely many zeros on the critical line. It does not exclude off-line nontrivial zeros. A BB(1) encoding of the unrestricted assertion would need a proof of the global equivalence independent of the assertion.
Source: https://dlmf.nist.gov/25.10

## Submission status

No new full solution or independently verified Lean proof is claimed here. This is a research note. Existing Left to Solve submissions are distinct from proofs of the conjectures. Do not submit this note as a completed solution.
