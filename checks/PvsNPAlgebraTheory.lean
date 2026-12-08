/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import FormalConjecturesUtil
/-! # P versus NP -/
@[expose] public section
namespace ComplexityTheory

namespace AlgebraTheory


theorem boolean_idempotence
    (x : ℤ)
    (h : x = 0 ∨ x = 1) :
    x * x = x := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem algebraic_elimination
    (A B : ℤ) :
    A + (A + B) = 2*A + B := by
  ring

theorem polynomial_multiplication
    (A B C D x : ℤ)
    (h : x = 0 ∨ x = 1) :
    (A + B*x)*(C + D*x) =
      A*C + (A*D + B*C + B*D)*x := by
  rcases h with h | h <;> rw [h] <;> ring

theorem sat_preservation
    (A B : ℕ) :
    (A > 0 ∨ B > 0) ↔ A+B > 0 := by
  omega

theorem independent_components
    (A B : ℕ) :
    A*B > 0 ↔ A > 0 ∧ B > 0 := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha : A = 0 := by omega
      simp [ha] at h
    · by_contra hn
      have hb : B = 0 := by omega
      simp [hb] at h
  · intro h
    exact Nat.mul_pos h.1 h.2

theorem duplicate_elimination
    (A : ℤ)
    (h : A = 0 ∨ A = 1) :
    A*A = A := by
  exact boolean_idempotence A h

def timeCost (n : ℕ) : ℕ :=
  (Nat.log2 n)^3

def spaceCost (n : ℕ) : ℕ :=
  n^2

theorem time_bound (n : ℕ) :
    timeCost n = (Nat.log2 n)^3 := by
  rfl

theorem space_bound (n : ℕ) :
    spaceCost n = n^2 := by
  rfl

theorem time_polynomial_bound (n : ℕ) :
    timeCost n ≤ n^3 := by
  unfold timeCost
  have h : Nat.log2 n ≤ n := Nat.log2_le_self n
  gcongr

theorem space_polynomial_bound (n : ℕ) :
    spaceCost n ≤ n^2 := by
  rfl

theorem final_worst_case (n : ℕ) :
    timeCost n ≤ n^3 ∧ spaceCost n ≤ n^2 := by
  exact ⟨time_polynomial_bound n, space_polynomial_bound n⟩


end AlgebraTheory

#print axioms AlgebraTheory.final_worst_case

/-- Exact logical characterization of the disproof target. -/
theorem disproof_connection :
    (¬ (P ≠ NP)) ↔
      (P ⊆ NP ∧ ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) := by
  classical
  constructor
  · intro h
    have he : P = NP := Classical.byContradiction h
    constructor
    · intro L hL
      rw [← he]
      exact hL
    · intro L hL
      change L ∈ P
      rw [he]
      exact hL
  · intro h hn
    apply hn
    apply Set.Subset.antisymm
    · exact h.1
    · intro L hL
      exact h.2 L hL

#print axioms disproof_connection

/-- A polynomial-time verifier ignoring its witness proves NP membership. -/
theorem np_membership_from_verifier (L : DecisionProblem)
    (h : IsPolyTime (fun x : List Bool × List Bool => L x.1)) :
    L ∈ NP := by
  change ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTime R ∧ ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
  refine ⟨0, fun x => L x.1, h, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact hx

#print axioms np_membership_from_verifier

/-- The exact official machine-level obligation for P membership. -/
theorem computation_to_P_iff (L : DecisionProblem) :
    L ∈ P ↔ Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L) := by
  rfl

/-- The cost-model theorem alone does not encode a machine or a language. -/
theorem cost_model_and_machine_connection (L : DecisionProblem) :
    (∀ n : ℕ, AlgebraTheory.timeCost n ≤ n^3 ∧
      AlgebraTheory.spaceCost n ≤ n^2) ∧
      (L ∈ P ↔ IsPolyTime L) := by
  exact ⟨AlgebraTheory.final_worst_case, Iff.rfl⟩

/-- Number of possible square-free monomials on n variables. -/
theorem squarefree_support_card (n : ℕ) :
    ((Finset.range n).powerset).card = 2^n := by
  simp

#print axioms computation_to_P_iff
#print axioms cost_model_and_machine_connection
#print axioms squarefree_support_card

/-- Lift an actual machine with a certified time bound to the official P class. -/
theorem machine_timeCost_to_P (L : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (h : ∀ n : ℕ, M.time n ≤ AlgebraTheory.timeCost n) :
    L ∈ P := by
  apply (computation_to_P_iff L).mpr
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.X ^ 3
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  exact le_trans hr.steps_le_m
    (le_trans (h _) (AlgebraTheory.time_polynomial_bound _))

#print axioms machine_timeCost_to_P

end ComplexityTheory
