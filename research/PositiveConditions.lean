
namespace IntegratedResearch
open ComplexityTheory StructuralPNP Turing

/-- Positive decision condition, strengthened to all polynomial witness bounds. -/
def PositiveA : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ D : List Bool → Bool, IsPolyTime D ∧
      ∀ x, D x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true

/-- Exact positive conclusion of official R2.H2. -/
def PositiveB : Prop :=
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

/-- Exact positive conclusion of official R4.H2. -/
def PositiveC : Prop :=
  ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
      ∃ invert : ℕ × List Bool × List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
          id invert) ∧ ∀ (n : ℕ) (x : Fin n → Bool),
            f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x)

theorem positive_a_iff : PositiveA ↔ P = NP :=
  final_integrated_complexity_iff.symm

theorem np_decision_from_a (ha : PositiveA) :
    ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L := by
  intro L hL
  change L ∈ P
  rw [positive_a_iff.mp ha]
  exact hL

theorem positive_b_from_a (ha : PositiveA) : PositiveB :=
  r2_h2 (r2_h1 (np_decision_from_a ha))

theorem positive_c_from_a (ha : PositiveA) : PositiveC :=
  r4_h2 (np_decision_from_a ha)

theorem positive_a_excludes_r1 (ha : PositiveA) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h
  exact (OMA.R_ComplexityTheory_P_ne_NP_R1.main r1_h1 h)
    (positive_a_iff.mp ha)

theorem positive_b_excludes_r2 (hb : PositiveB) :
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  rintro ⟨eval, ht, hn⟩
  exact hn (hb eval ht)

theorem positive_conditions_iff_collapse :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔ P = NP := by
  constructor
  · intro h
    exact positive_a_iff.mp h.1
  · intro h
    have ha := positive_a_iff.mpr h
    exact ⟨ha, positive_b_from_a ha, positive_c_from_a ha⟩

theorem positive_conditions_iff_certificate :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔ ProjectedUniformCertificate :=
  positive_conditions_iff_collapse.trans FINAL_PNP_IFF_PROJECTED_CERTIFICATE

theorem positive_from_certificate (h : ProjectedUniformCertificate) :
    PositiveA ∧ PositiveB ∧ PositiveC :=
  positive_conditions_iff_certificate.mpr h

#print axioms positive_a_iff
#print axioms np_decision_from_a
#print axioms positive_b_from_a
#print axioms positive_c_from_a
#print axioms positive_a_excludes_r1
#print axioms positive_b_excludes_r2
#print axioms positive_conditions_iff_collapse
#print axioms positive_conditions_iff_certificate
#print axioms positive_from_certificate
end IntegratedResearch

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem FINAL_FROM_13 :
    ProjectedUniformCertificate ↔
    (P = NP ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1) := by
  constructor
  · intro h
    exact ⟨PNP_FROM_PROJECTED_CERTIFICATE h,
           all_remaining_steps_excluded h⟩
  · intro h
    exact FINAL_PNP_IFF_PROJECTED_CERTIFICATE.mp h.1

theorem final_positive_and_routes :
    (PositiveA ∧ PositiveB ∧ PositiveC) ↔
    (P = NP ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R1.H2 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R2.H3 ∧
    ¬ OMA.R_ComplexityTheory_P_ne_NP_R4.H1) :=
  positive_conditions_iff_certificate.trans FINAL_FROM_13

#print axioms FINAL_FROM_13
#print axioms final_positive_and_routes
end IntegratedResearch
