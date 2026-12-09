import PSubsetNP
import FormalConjectures.Millennium.PvsNP
import Mathlib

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

end BB1

#print axioms BB1.accepts_correct
#print axioms BB1.p_eq_np
#print axioms BB1.hypothesis_iff
