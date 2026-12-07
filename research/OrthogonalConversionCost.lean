
namespace StructuralPNP

/-- Each clause is a sparse vector with one entry per literal occurrence.
A valid Boolean assignment is evaluated using its complementary coordinates. -/
def orthogonalCheck (a : Nat → Bool) : List (RClause Nat) → Bool
  | [] => true
  | c :: F => decide (1 ≤ geoScore a c) && orthogonalCheck a F

/-- Candidate verification, not existential search. -/
theorem orthogonal_check_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    orthogonalCheck a F = true ↔ cnfHolds a F := by
  induction F with
  | nil => simp [orthogonalCheck, cnfHolds]
  | cons c F ih =>
    simp only [orthogonalCheck, Bool.and_eq_true, decide_eq_true_eq,
      geo_score_positive, ih]
    constructor
    · rintro ⟨hc, hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hc
      · exact hF d h
    · intro h
      exact ⟨h c (by simp), fun d hd => h d (List.mem_cons_of_mem c hd)⟩

def orthLiteralCount : List (RClause Nat) → Nat
  | [] => 0
  | c :: F => c.length + orthLiteralCount F

/-- Structural full-scan cost: one charge per clause and literal. -/
def orthCheckCost : List (RClause Nat) → Nat
  | [] => 0
  | c :: F => 1 + c.length + orthCheckCost F

def orthConversionCost (n : Nat) (F : List (RClause Nat)) : Nat :=
  2*n + F.length + orthLiteralCount F

theorem orth_check_cost_exact (F : List (RClause Nat)) :
    orthCheckCost F = F.length + orthLiteralCount F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [orthCheckCost, orthLiteralCount, List.length_cons, ih]
    omega

theorem conversion_ge_check (n m r : Nat) :
    m+r ≤ 2*n+m+r := by omega

theorem conversion_ge_actual_scan (n : Nat) (F : List (RClause Nat)) :
    orthCheckCost F ≤ orthConversionCost n F := by
  rw [orth_check_cost_exact]
  exact conversion_ge_check n F.length (orthLiteralCount F)

theorem orthogonal_exists_exact (F : List (RClause Nat)) :
    (∃ a, orthogonalCheck a F = true) ↔ geoFeasible F := by
  rw [geo_cnf_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(orthogonal_check_exact a F).mp h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(orthogonal_check_exact a F).mpr h⟩

/-- If a genuine decision algorithm has this bound, the combined
structural charge is linear. This does not establish that premise. -/
theorem conversion_decision_linear (n m r t : Nat)
    (h : t ≤ 2*n+m+r) :
    (2*n+m+r)+t ≤ 4*(n+m+r+1) := by omega

/-- The full enumeration charge need not be dominated by conversion. -/
theorem exhaustive_charge_not_dominated :
    ¬ (∀ n m r : Nat, 2^n*(m+r) ≤ 2*n+m+r) := by
  intro h
  have hh := h 4 1 4
  norm_num at hh

#print axioms orthogonal_check_exact
#print axioms orth_check_cost_exact
#print axioms conversion_ge_check
#print axioms conversion_ge_actual_scan
#print axioms orthogonal_exists_exact
#print axioms conversion_decision_linear
#print axioms exhaustive_charge_not_dominated

end StructuralPNP
