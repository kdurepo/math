import PSubsetNP
import Mathlib
import SATResearch

/- A characterization of P = NP for the Formal Conjectures definitions.
   OMA.proof is an equivalence. Neither implication supplies its own premise.
   Compile with the pinned PSubsetNP certificate as in oma-proof.yml. -/

namespace OMA
open ComplexityTheory

def busyWitnessWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((busyWitnessWords n).map (List.cons false) ++
                    (busyWitnessWords n).map (List.cons true))

theorem busy_mem_witness_words (n : Nat) (w : List Bool) :
    w ∈ busyWitnessWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [busyWitnessWords]
  | succ n ih =>
    cases w with
    | nil => simp [busyWitnessWords]
    | cons b w =>
      cases b <;> simp [busyWitnessWords, List.mem_map, ih]

/-- The explicit verifier-count problem, on the original input encoding. -/
def busyWitnessCount (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) : Nat :=
  ((busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))).length

theorem busy_witness_count_pos (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) :
    0 < busyWitnessCount p R x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  unfold busyWitnessCount
  let xs := (busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))
  have hn : 0 < xs.length ↔ ∃ w, w ∈ xs := by
    constructor
    · intro h
      cases he : xs with
      | nil => simp [he] at h
      | cons a l => exact ⟨a, by simp [he]⟩
    · rintro ⟨a, ha⟩
      cases he : xs with
      | nil => simp [he] at ha
      | cons b l => simp
  change 0 < xs.length ↔ _
  rw [hn]
  simp only [xs, List.mem_filter, busy_mem_witness_words]


-- Enumerating all candidates is expensive even if the language is easy.
theorem enumeration_size (n : ℕ) :
    (busyWitnessWords n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [busyWitnessWords, List.length_cons, List.length_append, List.length_map]
    rw [pow_succ 2 (n+1)]
    omega

def accepts (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : DecisionProblem :=
  fun x => decide (0 < busyWitnessCount p R x)

theorem accepts_spec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (x : List Bool) :
    accepts p R x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  simp only [accepts, decide_eq_true_eq, busy_witness_count_pos]

-- The machine may implement any extensionally correct decision algorithm.
def WitnessMachines : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R))

theorem proof : (¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)) ↔ WitnessMachines := by
  constructor
  · intro h p R hR
    have eq : ComplexityTheory.P = ComplexityTheory.NP := Classical.byContradiction h
    have mem : accepts p R ∈ ComplexityTheory.NP := ⟨p, R, hR, accepts_spec p R⟩
    have poly : accepts p R ∈ ComplexityTheory.P := eq.symm ▸ mem
    exact poly
  · intro machines neq
    apply neq
    refine Set.Subset.antisymm ComplexityTheory.P_subset_NP' ?_
    intro L hL
    obtain ⟨p, R, hR, spec⟩ := hL
    have eq : L = accepts p R := by
      funext x
      apply Bool.eq_iff_iff.mpr
      exact (spec x).trans (accepts_spec p R x).symm
    rw [eq]
    exact machines p R hR

/- A direct, unconditional bound on the list enumerator. It does not bound
   every implementation of the same decision function. -/
theorem explicitEnumerationBarrier (C d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * n^d < (busyWitnessWords n).length := by
  filter_upwards [Cut.dominates C d] with n h
  have e := enumeration_size n
  rw [pow_succ] at e
  omega

-- For each x, a Boolean gate is necessary for acceptance. A bounded witness
-- for the residual predicate must exist whenever that gate is true.
theorem gatedMachine (p : Polynomial ℕ) (gate : DecisionProblem)
    (fast : IsPolyTime gate) (test : List Bool × List Bool → Bool)
    (live : ∀ x, gate x = true → ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ test (x,w) = true) :
    IsPolyTime (accepts p (fun z => gate z.1 && test z)) := by
  have eq : accepts p (fun z => gate z.1 && test z) = gate := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [accepts_spec]
    constructor
    · rintro ⟨w, _, hw⟩
      exact (Bool.and_eq_true_iff.mp hw).1
    · intro hx
      obtain ⟨w, hw, ht⟩ := live x hx
      exact ⟨w, hw, Bool.and_eq_true_iff.mpr ⟨hx, ht⟩⟩
  rw [eq]
  exact fast

-- Concrete residual test: the witness must equal the input.
theorem copyWitness (gate : DecisionProblem) (fast : IsPolyTime gate) :
    IsPolyTime (accepts Polynomial.X
      (fun z => gate z.1 && decide (z.2 = z.1))) := by
  apply gatedMachine Polynomial.X gate fast (fun z => decide (z.2 = z.1))
  intro x _
  exact ⟨x, by simp, by simp⟩

-- Transfer an actual decision machine through a faithful block encoding.
theorem projectedMachine {V I : Type} (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (scope : I → Set V) (shared : Set V)
    (overlap : ∀ i j v, v ∈ scope i → v ∈ scope j → v ∉ shared → i = j)
    (ok : List Bool → I → (V → Bool) → Prop)
    (locality : ∀ x i a b, Set.EqOn a b (scope i) → ok x i a → ok x i b)
    (encode : ∀ x, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
      ↔ ∃ a, ∀ i, ok x i a)
    (D : DecisionProblem) (fast : IsPolyTime D)
    (correct : ∀ x, D x = true ↔ ∃ s : V → Bool,
      ∀ i, ∃ a, Set.EqOn a s shared ∧ ok x i a) :
    IsPolyTime (accepts p R) := by
  have eq : accepts p R = D := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (accepts_spec p R x).trans ((encode x).trans
      ((Projection.glue scope shared overlap (ok x) (locality x)).trans (correct x).symm))
  rw [eq]
  exact fast

#print axioms OMA.explicitEnumerationBarrier
#print axioms OMA.gatedMachine
#print axioms OMA.copyWitness
#print axioms OMA.projectedMachine
#print axioms OMA.enumeration_size
#print axioms OMA.accepts_spec
#print axioms OMA.proof
end OMA
