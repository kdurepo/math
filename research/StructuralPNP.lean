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

/-- Complete bounded witness enumeration, used only as a specification. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (fun w => false :: w) ++
                    (words n).map (fun w => true :: w))

theorem count_exact (n : Nat) (R : List Bool → Bool) :
    count n R = (words n).countP R := by
  induction n generalizing R with
  | zero => simp [count, words]
  | succ n ih =>
    simp only [count, words, List.countP_cons, List.countP_append,
      List.countP_map, Function.comp_def]
    rw [ih, ih]
    omega

/-- A finite residual-state machine: equal states share all suffix computations. -/
def accepts {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (s : Fin k) (w : List Bool) : Bool :=
  out (w.foldl step s)

/-- Materialized dynamic programming table; each layer is built once. -/
def table {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) : Nat → Vector Nat k
  | 0 => Vector.ofFn (fun s => if out s then 1 else 0)
  | n + 1 =>
    let prev := table step out n
    Vector.ofFn (fun s =>
      (if out s then 1 else 0) +
      prev[(step s false).val] + prev[(step s true).val])

theorem table_correct {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    (table step out n)[s.val] = count n (accepts step out s) := by
  induction n generalizing s with
  | zero =>
    cases hs : out s <;> simp [table, count, accepts, hs]
  | succ n ih =>
    simp only [table, Vector.getElem_ofFn, count]
    change (if out s then 1 else 0) +
      (table step out n)[(step s false).val] +
      (table step out n)[(step s true).val] =
      (if out s then 1 else 0) +
      count n (accepts step out (step s false)) +
      count n (accepts step out (step s true))
    rw [ih, ih]

theorem table_decision {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    0 < (table step out n)[s.val] ↔
      ∃ w : List Bool, w.length ≤ n ∧ accepts step out s w = true := by
  rw [table_correct, count_pos]

/-- Number of table cells evaluated (not a Turing-machine time bound). -/
def cells (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => cells k n + k

theorem cells_exact (k n : Nat) : cells k n = k * (n + 1) := by
  induction n with
  | zero => simp [cells]
  | succ n ih => simp only [cells, ih, Nat.mul_succ]

/-- Uncompressed enumeration evaluates one node for each bounded word. -/
def treeNodes : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 2 * treeNodes n

theorem treeNodes_exact (n : Nat) : treeNodes n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [treeNodes, pow_succ]
    omega

/-- The universal computational requirement is precisely NP contained in P. -/
theorem universal_iff : UniversalPolyDecision ↔ NP ⊆ P := by
  constructor
  · exact np_subset_p
  · intro h p R hp
    let D : DecisionProblem := fun x =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))
    have hD : D ∈ NP := by
      refine ⟨p, R, hp, fun x => ?_⟩
      change (decide (0 < count (p.eval x.length) (fun w => R (x, w))) = true) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
      rw [decide_eq_true_eq, count_pos]
    exact h hD

#print axioms count_exact
#print axioms table_correct
#print axioms table_decision
#print axioms cells_exact
#print axioms treeNodes_exact
#print axioms universal_iff

#print axioms count_split
#print axioms count_pos
#print axioms np_subset_p
#print axioms conditional_collapse

end StructuralPNP
