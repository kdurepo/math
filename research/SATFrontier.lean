import Mathlib

namespace SATFrontier

theorem eliminateAll {I J : Type} (P : I → Prop) (Q : J → Prop) (R : Prop) :
    (∃ x : Bool, (∀ i, x = true ∨ P i) ∧ (∀ j, x = false ∨ Q j) ∧ R) ↔
    (∀ i j, P i ∨ Q j) ∧ R := by
  classical
  constructor
  · rintro ⟨x, h, k, r⟩
    refine ⟨?_, r⟩
    intro i j
    cases x
    · exact Or.inl ((h i).resolve_left (by decide))
    · exact Or.inr ((k j).resolve_left (by decide))
  · rintro ⟨h, r⟩
    by_cases a : ∀ i, P i
    · exact ⟨false, fun i => Or.inr (a i), fun _ => Or.inl rfl, r⟩
    · push Not at a
      obtain ⟨i, hi⟩ := a
      exact ⟨true, fun _ => Or.inl rfl, fun j => Or.inr ((h i j).resolve_left hi), r⟩

-- A representative may replace a prefix for every continuation.
theorem merge {A B : Type} (F : A → B → Prop) (rep : A → A)
    (same : ∀ a b, F a b ↔ F (rep a) b) :
    (∃ a b, F a b) ↔ ∃ a ∈ Set.range rep, ∃ b, F a b := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨rep a, ⟨a,rfl⟩, b, (same a b).mp h⟩
  · rintro ⟨a,_,b,h⟩
    exact ⟨a,b,h⟩

-- Connected exact 3-CNF: NAE(x_i,y_i,z) encoded by two opposite clauses.
def residual {n : ℕ} (x : Fin n → Bool) (s : (Fin n → Bool) × Bool) : Prop :=
  ∀ i, (x i = true ∨ s.1 i = true ∨ s.2 = true) ∧
    (x i = false ∨ s.1 i = false ∨ s.2 = false)

theorem distinct (n : ℕ) : Function.Injective (@residual n) := by
  intro x y eq
  have test (a : Fin n → Bool) (i : Fin n) :
      residual a ((fun j => decide (j ≠ i)), false) ↔ a i = true := by
    constructor
    · intro h
      simpa using h i
    · intro h j
      refine ⟨?_, Or.inr (Or.inr rfl)⟩
      by_cases e : j = i
      · exact Or.inl (e.symm ▸ h)
      · exact Or.inr (Or.inl (by simp [e]))
  funext i
  have h := (test x i).symm.trans (by rw [eq, test y i])
  cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.false_eq_true, iff_false, iff_true, not_true_eq_false]

theorem keyBound (n : ℕ) {K : Type} [Fintype K] (key : (Fin n → Bool) → K)
    (sound : ∀ x y, key x = key y → residual x = residual y) :
    2^n ≤ Fintype.card K := by
  have inj : Function.Injective key := fun x y e => distinct n (sound x y e)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective key inj

theorem polyBudget (n w a b work : ℕ)
    (states : 2^w ≤ (n+1)^a) (cost : work ≤ 2^w * (n+1)^b) :
    work ≤ (n+1)^(a+b) := by
  rw [pow_add]
  exact cost.trans (Nat.mul_le_mul_right _ states)


-- With pairs processed together, only the two possible values of z matter.
def pairKey (xs : List (Bool × Bool)) (z : Bool) : Bool :=
  xs.all fun p => !(p.1 == z && p.2 == z)

theorem pairMerge (a b : List (Bool × Bool)) (h : pairKey a = pairKey b)
    (tail : List (Bool × Bool)) (z : Bool) :
    pairKey (a ++ tail) z = pairKey (b ++ tail) z := by
  have he := congrFun h z
  simp only [pairKey, List.all_append] at he ⊢
  rw [he]

theorem pairCard : Fintype.card (Bool → Bool) = 4 := by
  simp

theorem pairCorrect {n : ℕ} (x y : Fin n → Bool) (z : Bool) :
    pairKey (List.ofFn fun i => (x i, y i)) z = true ↔ residual x (y,z) := by
  simp [pairKey, List.all_eq_true, List.mem_ofFn, residual]
  apply forall_congr'
  intro i
  cases x i <;> cases y i <;> cases z <;> decide

end SATFrontier
#print axioms SATFrontier.eliminateAll
#print axioms SATFrontier.merge
#print axioms SATFrontier.distinct
#print axioms SATFrontier.keyBound
#print axioms SATFrontier.polyBudget
#print axioms SATFrontier.pairMerge
#print axioms SATFrontier.pairCard
#print axioms SATFrontier.pairCorrect
