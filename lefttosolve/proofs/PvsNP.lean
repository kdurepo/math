/-!
  Left To Solve submission tail — P vs NP. kdurepo/math, branch research/p-vs-np.

  This file is the last segment of the verified artifact. `lefttosolve/sources.txt`
  lists the `research/` modules that are concatenated, in order, before this file;
  `lefttosolve/tools/check.sh` assembles and compiles that artifact against
  formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

  What it states
  --------------
  The official target `type_of% @ComplexityTheory.P_ne_NP` (i.e. `P ≠ NP`)
  is stated only in the two honest conditional forms that are actually proved,
  plus their disjunction. Nothing here asserts the target itself.

  What it does not state
  ----------------------
  `theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := ...`
  — the unconditional shape upstream `tools/lint.py` expects — is absent on
  purpose. P vs NP is open: such a declaration at this pin would only be
  closable with `sorry` or a custom `axiom`, and `tools/lint.py` rejects both.
  The gate therefore requires the conditional forms below and rejects the
  unconditional one.

  Boundary: `ProjectedUniformCertificate` is not proved. The theorems here
  say what follows *if* it (or the three positive conditions) holds.
-/

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

/-- Conditional disproof through the projected uniform certificate. -/
theorem conditional_disproof_projected_certificate :
    ProjectedUniformCertificate → ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  official_target_iff_certificate.mpr

/-- Conditional disproof through the three positive conditions. -/
theorem conditional_disproof_positive_conditions :
    (PositiveA ∧ PositiveB ∧ PositiveC) → ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  fun h => official_target_iff_certificate.mpr (positive_conditions_iff_certificate.mp h)

/-- Both premises at once, in one statement. -/
theorem conditional_disproof_summary :
    (ProjectedUniformCertificate ∨ (PositiveA ∧ PositiveB ∧ PositiveC)) →
      ¬ (type_of% @ComplexityTheory.P_ne_NP) :=
  fun h => h.elim conditional_disproof_projected_certificate
    conditional_disproof_positive_conditions

end IntegratedResearch
