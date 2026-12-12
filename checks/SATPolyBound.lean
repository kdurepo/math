import Mathlib

/-!
# SATPolyBound — audit (2026-12-12)

The version of this file added in commit 35dc666 claimed a polynomial-time
bound for SAT via a Walsh-Hadamard XOR convolution. Its CI run failed with an
import error (`unknown module prefix 'SATPolyBound'`), so the kernel never saw
its statements. Checked by hand, three of them are **false**, and the rest do
not mention any algorithm:

* `maxUniqueStates m n := (m + 1) * 8 ^ 3` is a closed formula. It is not the
  state count of any executed procedure, and `wht_convolution` was a stub that
  always returned `0`.
* `poly_state_bound : maxUniqueStates m n ≤ (m * n) ^ 4` fails at `m = 0`
  (`512 ≤ 0`).
* `sat_xor_convolution_poly_bound` (`∃ C, … ≤ C * (m * n) ^ 4`) and
  `SAT_in_P_poly_bound` (`∃ k, ∀ m n, … ≤ (m * n) ^ k`) fail at `m = n = 0`.
* `modular_coeff_bound : A.card ≤ 2 ^ (A.sup card)` fails for
  `A = {{1}, {2}, {3}}` (`3 ≤ 2`).

This file keeps the definition and the one true lemma, and proves the
negations, so the record is machine-checked rather than silently deleted.
Nothing here says anything about P versus NP.
-/

namespace ComplexityTheory
namespace SATPolyBound

/-- The formula from commit 35dc666, unchanged. Not tied to any algorithm. -/
def maxUniqueStates (m _n : ℕ) : ℕ :=
  (m + 1) * (8 ^ 3)

/-- The original `poly_state_bound` is false. -/
theorem poly_state_bound_false :
    ¬ ∀ m n : ℕ, maxUniqueStates m n ≤ (m * n) ^ 4 := by
  intro h
  exact absurd (h 0 0) (by decide)

/-- The original `sat_xor_convolution_poly_bound` is false. -/
theorem sat_xor_convolution_poly_bound_false :
    ¬ ∀ m n : ℕ, ∃ C : ℕ, maxUniqueStates m n ≤ C * (m * n) ^ 4 := by
  intro h
  obtain ⟨C, hC⟩ := h 0 0
  simp [maxUniqueStates] at hC

/-- The original `SAT_in_P_poly_bound` is false for every exponent. -/
theorem SAT_in_P_poly_bound_false :
    ¬ ∃ k : ℕ, ∀ m n : ℕ, maxUniqueStates m n ≤ (m * n) ^ k := by
  rintro ⟨k, h⟩
  have h0 := h 0 0
  cases k with
  | zero => exact absurd h0 (by decide)
  | succ k => simp [maxUniqueStates] at h0

/-- The original `modular_coeff_bound` is false. -/
theorem modular_coeff_bound_false :
    ¬ ∀ A : Finset (Finset ℕ), A.card ≤ 2 ^ (A.sup Finset.card) := by
  intro h
  exact absurd (h {{1}, {2}, {3}}) (by decide)

/-- True, and kept: but it is plain arithmetic, not a bound on any solver. -/
theorem independent_components_bound (R₁ R₂ : ℕ) :
    R₁ * R₂ ≤ (R₁ + R₂) ^ 2 := by
  nlinarith [sq_nonneg (R₁ - R₂)]

end SATPolyBound
end ComplexityTheory

#print axioms ComplexityTheory.SATPolyBound.poly_state_bound_false
#print axioms ComplexityTheory.SATPolyBound.sat_xor_convolution_poly_bound_false
#print axioms ComplexityTheory.SATPolyBound.SAT_in_P_poly_bound_false
#print axioms ComplexityTheory.SATPolyBound.modular_coeff_bound_false
#print axioms ComplexityTheory.SATPolyBound.independent_components_bound
