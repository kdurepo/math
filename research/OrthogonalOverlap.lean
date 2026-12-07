namespace StructuralPNP

/-- Exact overlap accounting; no disjointness hypothesis. -/
theorem forbidden_overlap_recurrence {n : Nat}
    (C : RClause (Fin n)) (F : List (RClause (Fin n))) :
    (forbiddenUnion (C :: F)).card +
      (forbiddenVertices C ∩ forbiddenUnion F).card =
      (forbiddenVertices C).card + (forbiddenUnion F).card := by
  classical
  rw [forbiddenUnion]
  exact Finset.card_union_add_card_inter _ _

/-- Every intersection of forbidden clause regions is precisely the
conjunction of their false-literal constraints. -/
theorem forbidden_intersection_exact {n : Nat}
    (C D : RClause (Fin n)) (a : Fin n → Bool) :
    a ∈ forbiddenVertices C ∩ forbiddenVertices D ↔
      ∀ l ∈ C ++ D, a l.1 ≠ l.2 := by
  classical
  rw [Finset.mem_inter, forbidden_vertex_exact, forbidden_vertex_exact]
  simp only [clauseHolds, not_exists, not_and, List.mem_append]
  constructor
  · rintro ⟨hc, hd⟩ l (hl | hl)
    · exact hc l hl
    · exact hd l hl
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩

#print axioms forbidden_overlap_recurrence
#print axioms forbidden_intersection_exact
end StructuralPNP
