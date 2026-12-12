import PSubsetNP
import Mathlib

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

#print axioms OMA.enumeration_size
#print axioms OMA.accepts_spec
#print axioms OMA.proof
end OMA
