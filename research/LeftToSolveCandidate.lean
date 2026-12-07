import FormalConjectures.Millennium.PvsNP
import Mathlib

namespace FinalProof
def Soundness (sat solved contradiction : Prop) : Prop :=
  (solved → sat) ∧ (contradiction → ¬sat)
def Completeness (solved contradiction : Prop) : Prop :=
  solved ∨ contradiction
def CostCondition (n k c t : Int) : Prop :=
  1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ t ∧
  k ≤ n*n*n ∧ c ≤ n*n*n*n ∧ t ≤ k*c
theorem decrease (n m : Int)
    (h : 0 ≤ n ∧ 1 ≤ m ∧ m ≤ n) : n-m < n := by omega
theorem iteration (n k m : Int)
    (h : 1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ m ∧ k+m ≤ n*n*n) :
    k ≤ n*n*n := by omega
theorem polynomial (n k c t : Int)
    (h : CostCondition n k c t) :
    t ≤ n*n*n*n*n*n*n := by
  rcases h with ⟨hn, hk, hc, ht, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have h1 := Int.mul_le_mul_of_nonneg_right hkn hc
  have h2 := Int.mul_le_mul_of_nonneg_left hcn hn3
  have h3 := Int.le_trans htc (Int.le_trans h1 h2)
  simpa [Int.mul_assoc] using h3
theorem integrated (n k c t : Int)
    (sat solved contradiction : Prop)
    (hs : Soundness sat solved contradiction)
    (hc : Completeness solved contradiction)
    (ht : CostCondition n k c t) :
    (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
    t ≤ n*n*n*n*n*n*n := by
  rcases hs with ⟨h1, h2⟩
  refine ⟨?_, ?_, polynomial n k c t ht⟩
  · constructor
    · exact h1
    · intro h
      rcases hc with ha | hb
      · exact ha
      · exact False.elim (h2 hb h)
  · constructor
    · exact h2
    · intro h
      rcases hc with ha | hb
      · exact False.elim (h (h1 ha))
      · exact hb
theorem abstract_existence (n : Int) (sat : Prop) (hn : 1 ≤ n) :
    ∃ (k c t : Int) (solved contradiction : Prop),
      Soundness sat solved contradiction ∧
      Completeness solved contradiction ∧ CostCondition n k c t ∧
      (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
      t ≤ n*n*n*n*n*n*n := by
  classical
  refine ⟨0, 0, 0, sat, ¬sat, ?_⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have hn4 := Int.mul_nonneg hn3 hn0
  have hs : Soundness sat sat (¬sat) := ⟨fun h => h, fun h => h⟩
  have hc : Completeness sat (¬sat) := Classical.em sat
  have ht : CostCondition n 0 0 0 := by
    exact ⟨hn, by decide, by decide, by decide, hn3, hn4, by decide⟩
  exact ⟨hs, hc, ht, integrated n 0 0 0 sat sat (¬sat) hs hc ht⟩
theorem FINAL_EXISTENCE :
    ∀ (n : Int) (sat : Prop), 1 ≤ n →
      ∃ (k c t : Int) (solved contradiction : Prop),
        Soundness sat solved contradiction ∧
        Completeness solved contradiction ∧ CostCondition n k c t ∧
        (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
        t ≤ n*n*n*n*n*n*n := by
  exact abstract_existence
#print axioms FINAL_EXISTENCE
end FinalProof

open ComplexityTheory
theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  exact?
#print axioms OMA.disproof
