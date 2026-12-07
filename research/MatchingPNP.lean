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

end StructuralPNP
