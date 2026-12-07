
namespace IntegratedResearch
open ComplexityTheory StructuralPNP Turing

/-- Exact positive counterpart of the first remaining official step. -/
def FixedLengthDecision : Prop :=
  ∀ (d : Nat) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R →
    (∀ x w : List Bool, R (x,w) = true → w.length = x.length ^ d + d) →
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x,w) = true) →
    IsPolyTime L

theorem fixed_length_positive_iff :
    FixedLengthDecision ↔ ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  classical
  constructor
  · intro h
    rintro ⟨d,R,L,hR,hlen,hL,hn⟩
    exact hn (h d R L hR hlen hL)
  · intro h d R L hR hlen hL
    by_contra hn
    exact h ⟨d,R,L,hR,hlen,hL,hn⟩

theorem streaming_positive_iff :
    PositiveB ↔ ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  classical
  constructor
  · exact positive_b_excludes_r2
  · intro h eval ht
    by_contra hn
    exact h ⟨eval,ht,hn⟩

/-- The inversion conclusion alone refutes the exact one-way existence claim. -/
theorem inversion_positive_excludes_one_way (hc : PositiveC) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨f, hf, security⟩
  obtain ⟨invert, hi, correct⟩ := hc f hf
  obtain ⟨N, _, negligible⟩ := security invert 0 hi 0
  have bad := negligible N le_rfl
  have allSamples (z : (Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool)) :
      f (invert (N, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    have empty : List.ofFn z.2 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [empty]
    exact correct N z.1
  rw [Finset.filter_true_of_mem (fun z _ => allSamples z)] at bad
  simp at bad

/-- Seven positions, preserving the four proven original steps and replacing
the other three by positive decision, streaming and inversion conditions.
The latter are not asserted unconditionally. -/
def SevenPositiveSteps : Prop :=
  OMA.R_ComplexityTheory_P_ne_NP_R1.H1 ∧
  FixedLengthDecision ∧
  OMA.R_ComplexityTheory_P_ne_NP_R2.H1 ∧
  OMA.R_ComplexityTheory_P_ne_NP_R2.H2 ∧
  PositiveB ∧ PositiveC ∧
  OMA.R_ComplexityTheory_P_ne_NP_R4.H2

theorem seven_steps_from_a (ha : PositiveA) : SevenPositiveSteps :=
  ⟨r1_h1, fixed_length_positive_iff.mpr (positive_a_excludes_r1 ha),
   r2_h1, r2_h2, positive_b_from_a ha, positive_c_from_a ha, r4_h2⟩

theorem seven_steps_exclude_routes (h : SevenPositiveSteps) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  obtain ⟨_,a,_,_,b,c,_⟩ := h
  exact ⟨fixed_length_positive_iff.mp a, streaming_positive_iff.mp b,
    inversion_positive_excludes_one_way c⟩

#print axioms fixed_length_positive_iff
#print axioms streaming_positive_iff
#print axioms inversion_positive_excludes_one_way
#print axioms seven_steps_from_a
#print axioms seven_steps_exclude_routes
end IntegratedResearch
