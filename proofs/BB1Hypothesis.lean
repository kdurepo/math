import PSubsetNP
import FormalConjectures.Millennium.PvsNP
import Mathlib
import FormalConjectures.Wikipedia.GoldbachConjecture

/-! BB(1) blank-tape decision and the conditional reduction hypothesis.
The reduction hypothesis is not an axiom or an unconditional P = NP proof. -/

namespace BB1

structure Command where
  write : Bool
  right : Bool
  stop : Bool
  deriving DecidableEq, Repr

structure Machine where
  onZero : Command
  onOne : Command
  deriving DecidableEq, Repr

structure Config where
  head : Int
  tape : Int → Bool
  halted : Bool

def initial : Config := ⟨0, fun _ => false, false⟩

def step (M : Machine) (c : Config) : Config :=
  if c.halted then c else
    let a := if c.tape c.head then M.onOne else M.onZero
    ⟨c.head + (if a.right then 1 else -1),
      fun i => if i = c.head then a.write else c.tape i, a.stop⟩

def run (M : Machine) : Nat → Config
  | 0 => initial
  | k+1 => step M (run M k)

def ahead (M : Machine) (c : Config) : Prop :=
  c.halted = false ∧
  ∀ i : Int, (if M.onZero.right then c.head ≤ i else i ≤ c.head) →
    c.tape i = false

theorem initial_ahead (M : Machine) : ahead M initial := by
  exact ⟨rfl, fun _ _ => rfl⟩

theorem step_ahead (M : Machine) (h : M.onZero.stop = false)
    (c : Config) (hc : ahead M c) : ahead M (step M c) := by
  rcases hc with ⟨hh, hb⟩
  have hz : c.tape c.head = false := by
    apply hb
    split <;> omega
  simp only [step, hh, Bool.false_eq_true, if_false, hz]
  refine ⟨h, ?_⟩
  intro i hi
  by_cases hd : M.onZero.right = true
  · simp [hd] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hd]
    omega
  · have hf : M.onZero.right = false := by
      cases he : M.onZero.right <;> simp_all
    simp [hf] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hf]
    omega

theorem run_ahead (M : Machine) (h : M.onZero.stop = false)
    (k : Nat) : ahead M (run M k) := by
  induction k with
  | zero => exact initial_ahead M
  | succ k ih => exact step_ahead M h _ ih

def accepts (M : Machine) : Bool := M.onZero.stop

theorem accepts_correct (M : Machine) :
    accepts M = true ↔ ∃ k : Nat, (run M k).halted = true := by
  constructor
  · intro h
    exact ⟨1, by simpa [run, step, initial, accepts] using h⟩
  · rintro ⟨k, hk⟩
    cases h : M.onZero.stop with
    | false =>
      have hh := (run_ahead M h k).1
      rw [hh] at hk
      contradiction
    | true => exact h

def encode (b : Bool) : Machine :=
  ⟨⟨true, true, b⟩, ⟨true, true, false⟩⟩

theorem encode_correct (b : Bool) : accepts (encode b) = b := rfl

open ComplexityTheory

/-- The missing hypothesis: a uniform polynomial-time producer of the
halt bit of the encoded BB(1) machine for every NP language. -/
def Hypothesis : Prop :=
  ∀ L : DecisionProblem, L ∈ NP →
    ∃ r : List Bool → Bool, IsPolyTime r ∧
      ∀ x, L x = accepts (encode (r x))

theorem reverse_inclusion (h : Hypothesis) : NP ⊆ P := by
  intro L hL
  obtain ⟨r, hr, he⟩ := h L hL
  have eq : L = r := funext (fun x => by
    simpa only [encode_correct] using he x)
  change IsPolyTime L
  rw [eq]
  exact hr

theorem p_eq_np (h : Hypothesis) : P = NP := by
  exact Set.Subset.antisymm ComplexityTheory.P_subset_NP' (reverse_inclusion h)

/-- For this two-machine encoding, the hypothesis is equivalent to the
reverse inclusion, rather than an independently established shortcut. -/
theorem hypothesis_iff : Hypothesis ↔ P = NP := by
  constructor
  · exact p_eq_np
  · intro h L hL
    refine ⟨L, ?_, fun x => (encode_correct (L x)).symm⟩
    change L ∈ P
    rw [h]
    exact hL

/-- First entry into the halting state, measured in transitions. -/
def FirstHaltsAt (M : Machine) (k : Nat) : Prop :=
  (run M k).halted = true ∧
    ∀ j : Nat, j < k → (run M j).halted = false

/-- Every halting one-state, two-symbol blank-tape machine stops at step 1. -/
theorem first_halt_iff (M : Machine) (k : Nat) :
    FirstHaltsAt M k ↔ k = 1 ∧ accepts M = true := by
  constructor
  · rintro ⟨hh, hb⟩
    have ha := (accepts_correct M).mpr ⟨k, hh⟩
    have h1 : (run M 1).halted = true := by
      simpa [run, step, initial, accepts] using ha
    have hk0 : k ≠ 0 := by
      intro hz
      subst k
      simp [run, initial] at hh
    have hle : k ≤ 1 := by
      by_contra hn
      have hf := hb 1 (by omega)
      simp [h1] at hf
    exact ⟨by omega, ha⟩
  · rintro ⟨rfl, ha⟩
    refine ⟨?_, ?_⟩
    · simpa [run, step, initial, accepts] using ha
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      rfl

/-- The maximum first-halting time is exactly 1: both attainment and upper bound. -/
theorem busy_beaver_one :
    (∃ M : Machine, FirstHaltsAt M 1) ∧
    ∀ (M : Machine) (k : Nat), FirstHaltsAt M k → k ≤ 1 := by
  constructor
  · exact ⟨encode true, (first_halt_iff (encode true) 1).mpr ⟨rfl, rfl⟩⟩
  · intro M k h
    exact le_of_eq ((first_halt_iff M k).mp h).1

end BB1

#print axioms BB1.accepts_correct
#print axioms BB1.p_eq_np
#print axioms BB1.hypothesis_iff

#print axioms BB1.first_halt_iff
#print axioms BB1.busy_beaver_one

/-! Goldbach counterexample scanner: the BB(1) classifier is reused for
each even input. The global nonhalting claim remains the open problem. -/
namespace GoldbachBB

def pairExists (n : Nat) : Bool :=
  decide (∃ p : Fin (n + 1), ∃ q : Fin (n + 1),
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ n = p.val + q.val)

theorem pair_correct (n : Nat) :
    pairExists n = true ↔ ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  unfold pairExists
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨p.val, q.val, hp, hq, he⟩
  · rintro ⟨p, q, hp, hq, he⟩
    exact ⟨⟨p, by omega⟩, ⟨q, by omega⟩, hp, hq, he⟩

def machine (k : Nat) : BB1.Machine :=
  BB1.encode (!pairExists (2 * k + 4))

theorem machine_nonhalt (k : Nat) :
    (¬ ∃ t : Nat, (BB1.run (machine k) t).halted = true) ↔
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ 2 * k + 4 = p + q := by
  rw [← BB1.accepts_correct, machine, BB1.encode_correct, ← pair_correct]
  cases pairExists (2 * k + 4) <;> decide

/-- A scanner halts by stage k iff a counterexample was found among
the first k+1 even inputs. This is a finite executable decision. -/
def haltedBy (k : Nat) : Bool :=
  decide (∃ i : Fin (k + 1), BB1.accepts (machine i.val) = true)

theorem scanner_nonhalt :
    (∀ k : Nat, haltedBy k = false) ↔
    (∀ k : Nat, ¬ ∃ t : Nat, (BB1.run (machine k) t).halted = true) := by
  constructor
  · intro h k ht
    have ha := (BB1.accepts_correct (machine k)).mpr ht
    have hd : haltedBy k = true := by
      unfold haltedBy
      exact decide_eq_true ⟨⟨k, Nat.lt_succ_self k⟩, ha⟩
    have hf := h k
    rw [hd] at hf
    contradiction
  · intro h k
    cases he : haltedBy k with
    | false => rfl
    | true =>
      have hx : ∃ i : Fin (k + 1), BB1.accepts (machine i.val) = true := by
        simpa only [haltedBy, decide_eq_true_eq] using he
      obtain ⟨i, hi⟩ := hx
      exact False.elim (h i.val ((BB1.accepts_correct (machine i.val)).mp hi))

theorem official_goldbach_iff :
    (∀ k : Nat, haltedBy k = false) ↔ type_of% @GoldbachConjecture.goldbach := by
  rw [scanner_nonhalt]
  constructor
  · intro h n hn he
    obtain ⟨a, ha⟩ := he
    have hn' : n = 2 * (a - 2) + 4 := by omega
    rw [hn']
    exact (machine_nonhalt (a - 2)).mp (h (a - 2))
  · intro h k
    apply (machine_nonhalt k).mpr
    apply h (2 * k + 4)
    · omega
    · exact ⟨k + 2, by omega⟩

end GoldbachBB

#print axioms GoldbachBB.pair_correct
#print axioms GoldbachBB.machine_nonhalt
#print axioms GoldbachBB.scanner_nonhalt
#print axioms GoldbachBB.official_goldbach_iff
