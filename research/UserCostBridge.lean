import FormalConjectures.Millennium.PvsNP
import Mathlib

open ComplexityTheory

namespace FinalProof

def CostCondition (n k c t : ℤ) : Prop :=
  1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ t ∧
  k ≤ n ^ 3 ∧ c ≤ n ^ 4 ∧ t ≤ k * c

theorem poly_time_n7 (n k c t : ℤ) (h : CostCondition n k c t) :
    t ≤ n ^ 7 := by
  rcases h with ⟨hn, _, hc, _, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  calc
    t ≤ k * c := htc
    _ ≤ n ^ 3 * c := mul_le_mul_of_nonneg_right hkn hc
    _ ≤ n ^ 3 * n ^ 4 := mul_le_mul_of_nonneg_left hcn (pow_nonneg hn0 3)
    _ = n ^ 7 := by ring

theorem p_eq_np_of_universal
    (h_bridge : (∀ n k c t, CostCondition n k c t → t ≤ n ^ 7) → P = NP) :
    P = NP :=
  h_bridge poly_time_n7

/-- The remaining bridge is logically equivalent to the target. -/
theorem bridge_iff_target :
    ((∀ n k c t, CostCondition n k c t → t ≤ n ^ 7) → P = NP) ↔ P = NP :=
  ⟨p_eq_np_of_universal, fun h _ => h⟩

/-- The arithmetic condition admits zero costs regardless of the computation. -/
theorem zero_cost (n : ℤ) (hn : 1 ≤ n) : CostCondition n 0 0 0 := by
  have hn0 : 0 ≤ n := by omega
  exact ⟨hn, le_rfl, le_rfl, le_rfl, pow_nonneg hn0 3,
    pow_nonneg hn0 4, by norm_num⟩

/-- Conditional form only; not an accepted OMA.disproof. -/
theorem conditional_disproof
    (h_bridge : (∀ n k c t, CostCondition n k c t → t ≤ n ^ 7) → P = NP) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro h_ne
  exact h_ne (p_eq_np_of_universal h_bridge)

#print axioms poly_time_n7
#print axioms p_eq_np_of_universal
#print axioms bridge_iff_target
#print axioms zero_cost
#print axioms conditional_disproof

end FinalProof
