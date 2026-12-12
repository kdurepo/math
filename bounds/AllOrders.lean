import Mathlib

/- Exact residual functions in a fixed variable order. This theorem concerns
   truth tables, not existential projection, DPLL time or P versus NP. -/
namespace Cut
open Filter
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n ⊕ Fin n
abbrev Val (n : ℕ) := (V n → Bool) × (V n → V n → Bool)

-- One distinct edge variable per ordered pair. Diagonal positions are unused.
def cnf (a : Val n) : Prop :=
  ∀ u v, u ≠ v → a.1 u = true ∨ a.1 v = true ∨ a.2 u v = true

-- p labels the first n vertices in order on the left and the rest on the right.
-- early records precisely those edge variables read before this cut.
def joinAt (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    (a b : Val n) : Val n :=
  (fun v => Sum.elim (fun _ => a.1 v) (fun _ => b.1 v) (p.symm v),
   fun u v => if early u v then a.2 u v else b.2 u v)

def mask (p : Equiv.Perm (V n)) (u v : V n) : Bool :=
  decide (¬ ∃ i : Fin n, u = p (.inl i) ∧ v = p (.inr i))

def encode (p : Equiv.Perm (V n)) (x : Fin n → Bool) : Val n :=
  (fun u => Sum.elim x (fun _ => true) (p.symm u), mask p)

def probe (p : Equiv.Perm (V n)) (i : Fin n) : Val n :=
  (fun v => decide (v ≠ p (.inr i)), mask p)

theorem recover (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    (x : Fin n → Bool) (i : Fin n) :
    cnf (joinAt p early (encode p x) (probe p i)) ↔ x i = true := by
  classical
  constructor
  · intro h
    have z := h (p (.inl i)) (p (.inr i)) (by simp)
    simpa [joinAt, encode, probe, mask] using z
  · intro h u v _
    by_cases e : ∃ j : Fin n, u = p (.inl j) ∧ v = p (.inr j)
    · obtain ⟨j, rfl, rfl⟩ := e
      by_cases eq : j = i
      · subst j
        left
        simp [joinAt, encode, h]
      · right; left
        simp [joinAt, probe, eq]
    · right; right
      have ok : mask p u v = true := decide_eq_true e
      simp [joinAt, encode, probe, ok]

theorem allOrders (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    {K : Type} [Fintype K] (key : Val n → K)
    (sound : ∀ a b, key a = key b → ∀ t,
      cnf (joinAt p early a t) ↔ cnf (joinAt p early b t)) :
    2^n ≤ Fintype.card K := by
  have inj : Function.Injective (fun x => key (encode p x)) := by
    intro x y e
    funext i
    have h := sound _ _ e (probe p i)
    rw [recover, recover] at h
    exact Bool.eq_iff_iff.mpr h
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem dominates (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * m^d < 2^m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with m hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hm
  exact_mod_cast hm

-- There are 2m vertices and at most 4m^2 edge positions.
theorem noPolyKeys (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (p : Equiv.Perm (V m)) (early : V m → V m → Bool)
    (K : Type) [Fintype K] (key : Val m → K),
    (∀ a b, key a = key b → ∀ t,
      cnf (joinAt p early a t) ↔ cnf (joinAt p early b t)) →
    C * (2*m + 4*m^2)^d < Fintype.card K := by
  filter_upwards [dominates (C*6^d) (2*d), eventually_ge_atTop 1] with m h hm
  intro p early K inst key sound
  have e : 2*m + 4*m^2 ≤ 6*m^2 := by nlinarith
  calc
    _ ≤ C * (6*m^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = C*6^d * m^(2*d) := by rw [mul_pow, pow_mul, mul_assoc]
    _ < _ := h.trans_le (allOrders p early key sound)

theorem easyDecision (m : ℕ) : ∃ a : Val m, cnf a :=
  ⟨(fun _ => true, fun _ _ => true), fun _ _ _ => Or.inl rfl⟩

end Cut

#print axioms Cut.recover
#print axioms Cut.allOrders
#print axioms Cut.dominates
#print axioms Cut.noPolyKeys
#print axioms Cut.easyDecision
