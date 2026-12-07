/-! Companion to StructuralPNP.lean and the pinned accepted mo-448115
proof. The Actions workflow checks the upstream proof body unchanged before
checking this bridge. No unproved complexity assertion is introduced. -/

namespace StructuralPNP
open ComplexityTheory
open OMA.S_mo_448115

abbrev MatchingQuery := Σ n : Nat, SimpleGraph (Fin n)

noncomputable def matchingOracle (q : MatchingQuery) : Nat :=
  Nat.card (PerfectMatchings q.2)

noncomputable def subdividedOracle (q : MatchingQuery) : Nat :=
  Nat.card (PerfectMatchings (doubleSubdivision q.2))

theorem matching_oracles_equal : subdividedOracle = matchingOracle := by
  funext q
  exact OMA.solution (Fin q.1) q.2

theorem matching_decoder_preservation
    (D : (MatchingQuery → Nat) → List Bool → Bool) :
    D subdividedOracle = D matchingOracle := by
  rw [matching_oracles_equal]

theorem matching_decoder_polytime_iff
    (D : (MatchingQuery → Nat) → List Bool → Bool) :
    IsPolyTime (D subdividedOracle) ↔ IsPolyTime (D matchingOracle) := by
  rw [matching_decoder_preservation D]

theorem matching_verifier_transport
    (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool)
    (D : (MatchingQuery → Nat) → List Bool → Bool)
    (hcorrect : ∀ x, D matchingOracle x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (htime : IsPolyTime (D subdividedOracle)) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R (D matchingOracle)
  · exact (matching_decoder_polytime_iff D).mp htime
  · exact hcorrect

def MatchingPolyCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ D : (MatchingQuery → Nat) → List Bool → Bool,
      (∀ x, D matchingOracle x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (D subdividedOracle)

theorem matching_certificate_to_universal
    (h : MatchingPolyCertificate) : UniversalPolyDecision := by
  intro p R hR
  obtain ⟨D, hc, ht⟩ := h p R hR
  exact matching_verifier_transport p R D hc ht

theorem matching_certificate_to_p_eq_np
    (h : MatchingPolyCertificate) : P = NP :=
  final_collapse_iff.mpr (matching_certificate_to_universal h)

#print axioms matching_oracles_equal
#print axioms matching_decoder_preservation
#print axioms matching_decoder_polytime_iff
#print axioms matching_verifier_transport
#print axioms matching_certificate_to_universal
#print axioms matching_certificate_to_p_eq_np

/-! Direct reuse of the original general CNF transport theorem.
The encoded CNF correctness and its machine time are kept as explicit
obligations, exactly as in prior_general_cnf_decider_transport. -/
def PriorGeneralCNFCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => paperReuseGeneralSAT (encode x))

theorem matching_certificate_from_prior_general_cnf
    (h : PriorGeneralCNFCertificate) : MatchingPolyCertificate := by
  intro p R hR
  obtain ⟨encode, hc, ht⟩ := h p R hR
  have htime := prior_general_cnf_decider_transport p R encode hc ht
  refine ⟨(fun _ x => decide (0 < count (p.eval x.length)
    (fun w => R (x,w)))), ?_, htime⟩
  intro x
  rw [decide_eq_true_eq, count_pos]

/-- The original universal theorem also transfers directly. The decoder
may ignore the oracle; this is a logical implication, not a Valiant reduction. -/
theorem matching_certificate_from_prior_universal
    (h : UniversalPolyDecision) : MatchingPolyCertificate := by
  intro p R hR
  refine ⟨(fun _ x => decide (0 < count (p.eval x.length)
    (fun w => R (x,w)))), ?_, h p R hR⟩
  intro x
  rw [decide_eq_true_eq, count_pos]

theorem matching_certificate_iff_prior_universal :
    MatchingPolyCertificate ↔ UniversalPolyDecision :=
  ⟨matching_certificate_to_universal, matching_certificate_from_prior_universal⟩

#print axioms matching_certificate_from_prior_general_cnf
#print axioms matching_certificate_from_prior_universal
#print axioms matching_certificate_iff_prior_universal


/-! Separate the remaining runtime obligation from exactness.
This is an explicit, executable witness-enumeration encoding, NOT a
polynomial-time Cook-Levin reduction. Its construction already computes
the witness count, and that cost is included in the remaining obligation. -/
def priorWitnessCNF (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool) (x : List Bool) :
    List (RClause Nat) :=
  if 0 < count (p.eval x.length) (fun w => R (x,w)) then [] else [[]]

theorem prior_witness_cnf_correct (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool) (x : List Bool) :
    (∃ a : Nat → Bool, cnfHolds a (priorWitnessCNF p R x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  rw [← count_pos (p.eval x.length) (fun w => R (x,w))]
  by_cases h : 0 < count (p.eval x.length) (fun w => R (x,w))
  · rw [priorWitnessCNF, if_pos h]
    exact ⟨fun _ => h, fun _ => ⟨fun _ => false, by simp [cnfHolds]⟩⟩
  · rw [priorWitnessCNF, if_neg h]
    constructor
    · rintro ⟨a, ha⟩
      have he := ha [] (by simp)
      have hf : False := by simpa [clauseHolds] using he
      exact hf.elim
    · intro hc
      exact False.elim (h hc)

theorem prior_witness_cnf_decision (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool) :
    (fun x => paperReuseGeneralSAT (priorWitnessCNF p R x)) =
    (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  funext x
  have ht : paperReuseGeneralSAT ([] : List (RClause Nat)) = true := by decide
  have hf : paperReuseGeneralSAT ([[]] : List (RClause Nat)) = false := by decide
  by_cases h : 0 < count (p.eval x.length) (fun w => R (x,w))
  · simp [priorWitnessCNF, h, ht]
  · simp [priorWitnessCNF, h, hf]

def PriorWitnessRuntime : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    IsPolyTime (fun x => paperReuseGeneralSAT (priorWitnessCNF p R x))

theorem prior_witness_runtime_iff :
    PriorWitnessRuntime ↔ UniversalPolyDecision := by
  constructor
  · intro h p R hR
    have ht := h p R hR
    rw [prior_witness_cnf_decision p R] at ht
    exact ht
  · intro h p R hR
    rw [prior_witness_cnf_decision p R]
    exact h p R hR

theorem prior_general_cnf_from_witness_runtime
    (h : PriorWitnessRuntime) : PriorGeneralCNFCertificate := by
  intro p R hR
  exact ⟨priorWitnessCNF p R, prior_witness_cnf_correct p R, h p R hR⟩

theorem prior_witness_runtime_to_p_eq_np
    (h : PriorWitnessRuntime) : P = NP :=
  matching_certificate_to_p_eq_np
    (matching_certificate_from_prior_general_cnf
      (prior_general_cnf_from_witness_runtime h))

#print axioms prior_witness_cnf_correct
#print axioms prior_witness_cnf_decision
#print axioms prior_witness_runtime_iff
#print axioms prior_general_cnf_from_witness_runtime
#print axioms prior_witness_runtime_to_p_eq_np


/-! Executable decision path: avoid counting after a witness is found.
This changes the actual algorithm, not just the name of the open goal. -/
def finalWitnessDecision : Nat → (List Bool → Bool) → Bool
  | 0, R => R []
  | n+1, R =>
    R [] || finalWitnessDecision n (fun w => R (false :: w)) ||
      finalWitnessDecision n (fun w => R (true :: w))

theorem final_witness_decision_eq (n : Nat) (R : List Bool → Bool) :
    finalWitnessDecision n R = decide (0 < count n R) := by
  induction n generalizing R with
  | zero => cases h : R [] <;> simp [finalWitnessDecision, count, h]
  | succ n ih =>
    rw [finalWitnessDecision, count_split, ih, ih]
    cases h : R []
    <;> by_cases h0 : 0 < count n (fun w => R (false :: w))
    <;> by_cases h1 : 0 < count n (fun w => R (true :: w))
    <;> simp only [h, h0, h1, decide_true, decide_false, Bool.false_eq_true,
        if_false, if_true, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true]
    <;> first | rfl | (symm; apply decide_eq_true_eq.mpr; omega) |
      (symm; apply decide_eq_false_iff_not.mpr; omega)

theorem final_witness_decision_correct (n : Nat) (R : List Bool → Bool) :
    finalWitnessDecision n R = true ↔
      ∃ w : List Bool, w.length ≤ n ∧ R w = true := by
  rw [final_witness_decision_eq, decide_eq_true_eq, count_pos]

def finalWitnessCalls : Nat → (List Bool → Bool) → Nat
  | 0, _ => 1
  | n+1, R =>
    if R [] then 1 else
      1 + finalWitnessCalls n (fun w => R (false :: w)) +
        (if finalWitnessDecision n (fun w => R (false :: w)) then 0
         else finalWitnessCalls n (fun w => R (true :: w)))

theorem final_witness_false_decision (n : Nat) :
    finalWitnessDecision n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finalWitnessDecision, ih]

theorem final_witness_calls_false (n : Nat) :
    finalWitnessCalls n (fun _ => false) + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [finalWitnessCalls, Bool.false_eq_true, if_false,
      final_witness_false_decision, pow_succ]
    omega

theorem final_short_circuit_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (htime : IsPolyTime (fun x : List Bool =>
      finalWitnessDecision (p.eval x.length) (fun w => R (x,w)))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ htime
  intro x
  exact final_witness_decision_correct _ _

#print axioms final_witness_decision_eq
#print axioms final_witness_decision_correct
#print axioms final_witness_false_decision
#print axioms final_witness_calls_false
#print axioms final_short_circuit_transport

end StructuralPNP
