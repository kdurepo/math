
namespace StructuralPNP

/-- A forbidden orthogonal subspace restricted to Boolean cube vertices. -/
noncomputable def forbiddenVertices {n : Nat} (C : RClause (Fin n)) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun a => ¬ clauseHolds a C)

noncomputable def forbiddenUnion {n : Nat} :
    List (RClause (Fin n)) → Finset (Fin n → Bool)
  | [] => ∅
  | C :: F => forbiddenVertices C ∪ forbiddenUnion F

noncomputable def forbiddenBudget {n : Nat} :
    List (RClause (Fin n)) → Nat
  | [] => 0
  | C :: F => (forbiddenVertices C).card + forbiddenBudget F

theorem forbidden_vertex_exact {n : Nat} (C : RClause (Fin n))
    (a : Fin n → Bool) :
    a ∈ forbiddenVertices C ↔ ¬ clauseHolds a C := by
  classical
  simp [forbiddenVertices]

theorem forbidden_union_exact {n : Nat} (F : List (RClause (Fin n)))
    (a : Fin n → Bool) :
    a ∉ forbiddenUnion F ↔ cnfHolds a F := by
  classical
  induction F with
  | nil => simp [forbiddenUnion,cnfHolds]
  | cons C F ih =>
    rw [forbiddenUnion, Finset.mem_union, not_or, forbidden_vertex_exact,
      not_not, ih]
    constructor
    · rintro ⟨hC,hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hC
      · exact hF d h
    · intro h
      exact ⟨h C (by simp), fun d hd => h d (List.mem_cons_of_mem C hd)⟩

theorem forbidden_union_card_bound {n : Nat} (F : List (RClause (Fin n))) :
    (forbiddenUnion F).card ≤ forbiddenBudget F := by
  classical
  induction F with
  | nil => simp [forbiddenUnion,forbiddenBudget]
  | cons C F ih =>
    rw [forbiddenUnion,forbiddenBudget]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Sufficient existence criterion: a strict upper bound on the union
of orthogonal forbidden vertices is smaller than the Boolean cube.
No assignment is required in the hypothesis. -/
theorem existence_from_forbidden_budget {n : Nat}
    (F : List (RClause (Fin n)))
    (h : forbiddenBudget F < 2^n) :
    ∃ a : Fin n → Bool, cnfHolds a F := by
  classical
  by_contra hn
  have hall : forbiddenUnion F = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true]
    by_contra ha
    exact hn ⟨a,(forbidden_union_exact F a).mp ha⟩
  have hsize : (forbiddenUnion F).card = 2^n := by
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hb := forbidden_union_card_bound F
  omega

/-- Exact coverage equivalence, independent of the sufficient budget. -/
theorem existence_iff_noncoverage {n : Nat} (F : List (RClause (Fin n))) :
    (∃ a : Fin n → Bool, cnfHolds a F) ↔
    forbiddenUnion F ≠ Finset.univ := by
  classical
  constructor
  · rintro ⟨a,ha⟩ h
    have hm : a ∉ forbiddenUnion F := (forbidden_union_exact F a).mpr ha
    rw [h] at hm
    exact hm (Finset.mem_univ a)
  · intro h
    by_contra hn
    apply h
    ext a
    simp only [Finset.mem_univ, iff_true]
    by_contra ha
    exact hn ⟨a,(forbidden_union_exact F a).mp ha⟩

#print axioms forbidden_vertex_exact
#print axioms forbidden_union_exact
#print axioms forbidden_union_card_bound
#print axioms existence_from_forbidden_budget
#print axioms existence_iff_noncoverage

end StructuralPNP
