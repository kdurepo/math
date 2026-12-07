namespace StructuralPNP
open ComplexityTheory

def finalSAT (F : List (RClause Nat)) : Bool :=
  paperReuseGeneralSAT F

theorem final_sat_exact (F : List (RClause Nat)) :
    finalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  paper_reuse_general_correct F

theorem final_unsat_exact (F : List (RClause Nat)) :
    finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F :=
  (paper_general_final F).2.1

theorem final_sat_geometric (F : List (RClause Nat)) :
    finalSAT F = true ↔ geoFeasible F :=
  (final_sat_exact F).trans (geo_cnf_iff F).symm

theorem final_sat_adaptive (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = finalSAT F :=
  adaptive_agrees_with_original F

theorem final_sat_visit_bound (F : List (RClause Nat)) :
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) := by
  calc
    _ ≤ treeNodes (dpVariables F).length + 1 :=
      Nat.add_le_add_right
        ((paper_reuse_visits_le_branch _ _).trans (branch_visits_bound _ _)) 1
    _ = _ := treeNodes_exact _

theorem final_sat_charge_bound (F : List (RClause Nat)) :
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  (paper_general_final F).2.2.2.2

/-- Polynomial size-charge on any class with a proven polynomial visit bound.
This does not assert such a bound for unrestricted CNF, nor a TM2 runtime. -/
theorem final_sat_polynomial_charge_of_visits
    (F : List (RClause Nat)) (d : Nat)
    (h : paperReuseVisits (dpVariables F) F ≤ (cnfMass F + 1)^d) :
    paperReuseCharge (dpVariables F) F ≤
      (cnfMass F + 1)^d * massCost (cnfMass F) :=
  (paper_reuse_charge_bound _ _).trans (Nat.mul_le_mul_right _ h)

theorem final_sat_all_guarantees (F : List (RClause Nat)) :
    (finalSAT F = true ↔ geoFeasible F) ∧
    (finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    adaptiveGeneralSAT F = finalSAT F ∧
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) ∧
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  ⟨final_sat_geometric F, final_unsat_exact F, final_sat_adaptive F,
    final_sat_visit_bound F, final_sat_charge_bound F⟩

theorem final_sat_pnp_connection (h : GeoUniformCertificate) : P = NP :=
  GEO_P_EQ_NP_FROM_CERTIFICATE h

#print axioms final_sat_exact
#print axioms final_unsat_exact
#print axioms final_sat_geometric
#print axioms final_sat_adaptive
#print axioms final_sat_visit_bound
#print axioms final_sat_charge_bound
#print axioms final_sat_polynomial_charge_of_visits
#print axioms final_sat_all_guarantees
#print axioms final_sat_pnp_connection
end StructuralPNP
