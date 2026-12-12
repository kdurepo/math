import Mathlib

namespace Projection

-- For fixed shared bits, local witnesses may depend on the component.
theorem split {I S : Type} {X : I → Type} (ok : S → ∀ i, X i → Prop) :
    (∃ s, ∃ x : ∀ i, X i, ∀ i, ok s i (x i)) ↔
    ∃ s, ∀ i, ∃ y, ok s i y := by
  constructor
  · rintro ⟨s, x, h⟩
    exact ⟨s, fun i => ⟨x i, h i⟩⟩
  · rintro ⟨s, h⟩
    choose x hx using h
    exact ⟨s, x, hx⟩

-- Agreement is required only on the variables read by each block.
theorem glue {V I : Type} (scope : I → Set V) (shared : Set V)
    (overlap : ∀ i j v, v ∈ scope i → v ∈ scope j → v ∉ shared → i = j)
    (ok : I → (V → Bool) → Prop)
    (locality : ∀ i a b, Set.EqOn a b (scope i) → ok i a → ok i b) :
    (∃ a, ∀ i, ok i a) ↔
    ∃ s : V → Bool, ∀ i, ∃ a, Set.EqOn a s shared ∧ ok i a := by
  classical
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a, fun i => ⟨a, fun _ _ => rfl, h i⟩⟩
  · rintro ⟨s,h⟩
    choose a agree good using h
    let b := fun v : V => if v ∈ shared then s v else
      if hv : ∃ i, v ∈ scope i then a hv.choose v else false
    refine ⟨b, fun i => locality i (a i) b ?_ (good i)⟩
    intro v hv
    by_cases hs : v ∈ shared
    · simpa [b,hs] using agree i hs
    · have ex : ∃ j, v ∈ scope j := ⟨i,hv⟩
      simp [b,hs,ex,overlap ex.choose i v ex.choose_spec hv hs]

-- Counts local predicate evaluations, excluding partitioning and bit costs.
theorem checks (s w : ℕ) {I : Type} [Fintype I] (bits : I → ℕ)
    (h : ∀ i, bits i ≤ w) :
    2^s * (∑ i, 2^(bits i) : ℕ) ≤ Fintype.card I * 2^(s+w) := by
  have t : (∑ i, 2^(bits i) : ℕ) ≤ ∑ _i : I, 2^w :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (h i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at t
  rw [pow_add, mul_left_comm (Fintype.card I)]
  exact Nat.mul_le_mul_left _ t

theorem logBudget (s w N d : ℕ) {I : Type} [Fintype I] (bits : I → ℕ)
    (h : ∀ i, bits i ≤ w) (count : Fintype.card I ≤ N)
    (width : 2^(s+w) ≤ N^d) :
    2^s * (∑ i, 2^(bits i) : ℕ) ≤ N^(d+1) := by
  rw [pow_succ, mul_comm (N^d) N]
  exact (checks s w bits h).trans (Nat.mul_le_mul count width)

end Projection

#print axioms Projection.split
#print axioms Projection.glue
#print axioms Projection.checks
#print axioms Projection.logBudget
