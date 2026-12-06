import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib

namespace StructuralPNP
open ComplexityTheory

/-- Exact disjoint decomposition by the empty word and the two first-bit cases. -/
def count : Nat → (List Bool → Bool) → Nat
  | 0, R => if R [] then 1 else 0
  | n + 1, R =>
    (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w))

theorem count_split (n : Nat) (R : List Bool → Bool) :
    count (n + 1) R =
      (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w)) := rfl

theorem count_pos (n : Nat) (R : List Bool → Bool) :
    0 < count n R ↔ ∃ w : List Bool, w.length ≤ n ∧ R w = true := by
  induction n generalizing R with
  | zero =>
    constructor
    · intro h
      refine ⟨[], by simp, ?_⟩
      cases hR : R [] <;> simp [count, hR] at h ⊢
    · rintro ⟨w, hw, hR⟩
      have hw' : w = [] := by
        cases w with
        | nil => rfl
        | cons b w => simp at hw
      subst w
      simp [count, hR]
  | succ n ih =>
    have hroot : 0 < (if R [] then 1 else 0 : Nat) ↔ R [] = true := by
      cases h : R [] <;> simp [h]
    have hfalse := ih (fun w => R (false :: w))
    have htrue := ih (fun w => R (true :: w))
    rw [count_split]
    constructor
    · intro h
      have hcases :
          0 < (if R [] then 1 else 0 : Nat) ∨
          0 < count n (fun w => R (false :: w)) ∨
          0 < count n (fun w => R (true :: w)) := by omega
      rcases hcases with h | h | h
      · exact ⟨[], by simp, hroot.mp h⟩
      · obtain ⟨w, hw, hr⟩ := hfalse.mp h
        exact ⟨false :: w, by simp only [List.length_cons]; omega, hr⟩
      · obtain ⟨w, hw, hr⟩ := htrue.mp h
        exact ⟨true :: w, by simp only [List.length_cons]; omega, hr⟩
    · rintro ⟨w, hw, hr⟩
      cases w with
      | nil =>
        have h := hroot.mpr hr
        omega
      | cons b w =>
        simp only [List.length_cons] at hw
        have hlen : w.length ≤ n := by omega
        cases b with
        | false =>
          have h := hfalse.mpr ⟨w, hlen, hr⟩
          omega
        | true =>
          have h := htrue.mpr ⟨w, hlen, hr⟩
          omega

/-- The unresolved computational requirement, stated in the original Turing-machine model. -/
def UniversalPolyDecision : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w))))

/-- Exact witness decision is enough; a bound on the cost is not inferred from exactness. -/
theorem np_subset_p (h : UniversalPolyDecision) : NP ⊆ P := by
  intro L hL
  rcases hL with ⟨p, R, hpoly, hR⟩
  have heq : L = (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))) := by
    funext x
    have hi : (L x = true) ↔ 0 < count (p.eval x.length) (fun w => R (x, w)) := by
      rw [count_pos]
      exact hR x
    by_cases hl : L x = true
    · have hp := hi.mp hl
      simp [hl, hp]
    · have hp : ¬ 0 < count (p.eval x.length) (fun w => R (x, w)) :=
        fun hp => hl (hi.mpr hp)
      have hf : L x = false := by
        cases hb : L x <;> simp_all
      simp [hf, hp]
  change IsPolyTime L
  rw [heq]
  exact h p R hpoly

/-- Conditional bridge only; neither hypothesis is introduced as an axiom. -/
theorem conditional_collapse (hPN : P ⊆ NP) (h : UniversalPolyDecision) :
    P = NP := le_antisymm hPN (np_subset_p h)

#print axioms count_split
#print axioms count_pos
#print axioms np_subset_p
#print axioms conditional_collapse

end StructuralPNP
