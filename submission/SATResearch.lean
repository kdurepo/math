import Mathlib
/- Standalone research companion for ComplexityTheory.P_ne_NP.
   Scope: residual representations and existential projection.
   No claim about the separation or equality of complexity classes. -/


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

/-- One family is satisfiable but admits no polynomial-size table of
faithful residual keys at the indicated cut, in any fixed order. -/
theorem SATResearch.separation (C d : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, (∃ a : Cut.Val m, Cut.cnf a) ∧
    ∀ (p : Equiv.Perm (Cut.V m)) (early : Cut.V m → Cut.V m → Bool)
    (K : Type) [Fintype K] (key : Cut.Val m → K),
    (∀ a b, key a = key b → ∀ t,
      Cut.cnf (Cut.joinAt p early a t) ↔ Cut.cnf (Cut.joinAt p early b t)) →
    C * (2*m + 4*m^2)^d < Fintype.card K := by
  filter_upwards [Cut.noPolyKeys C d] with m h
  exact ⟨Cut.easyDecision m, h⟩

#print axioms SATResearch.separation
