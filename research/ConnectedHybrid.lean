namespace StructuralPNP

/-- Exact uncompressed inclusion-exclusion recurrence. The Python implementation
compresses equal terms; this is its finite-set reference model. -/
def connectedRemaining {A : Type} [DecidableEq A] (U : Finset A) :
    List (Finset A) → Finset A
  | [] => U
  | B :: bs => connectedRemaining U bs \ B

def connectedOverlapCount {A : Type} [DecidableEq A] (U : Finset A) :
    List (Finset A) → Nat
  | [] => U.card
  | B :: bs => connectedOverlapCount U bs -
      connectedOverlapCount (U ∩ B) bs

theorem connected_remaining_inter {A : Type} [DecidableEq A]
    (U B : Finset A) (bs : List (Finset A)) :
    connectedRemaining (U ∩ B) bs = connectedRemaining U bs ∩ B := by
  induction bs with
  | nil => rfl
  | cons C bs ih =>
    simp only [connectedRemaining, ih]
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto

theorem connected_overlap_count_exact {A : Type} [DecidableEq A]
    (bs : List (Finset A)) (U : Finset A) :
    connectedOverlapCount U bs = (connectedRemaining U bs).card := by
  induction bs generalizing U with
  | nil => rfl
  | cons B bs ih =>
    simp only [connectedOverlapCount, connectedRemaining, ih,
      connected_remaining_inter]
    let S := connectedRemaining U bs
    have hu : (S \ B) ∪ (S ∩ B) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hi : (S \ B) ∩ (S ∩ B) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]
      tauto
    have h := Finset.card_union_add_card_inter (S \ B) (S ∩ B)
    rw [hu, hi, Finset.card_empty, Nat.add_zero] at h
    change S.card - (S ∩ B).card = (S \ B).card
    omega

noncomputable def connectedRegionCount {n : Nat} (F : PriorFiniteCNF n) : Nat := by
  classical
  exact connectedOverlapCount Finset.univ (F.map forbiddenVertices)

theorem connected_region_count_exact {n : Nat} (F : PriorFiniteCNF n) :
    connectedRegionCount F = priorFiniteCount F := by
  classical
  unfold connectedRegionCount priorFiniteCount
  rw [connected_overlap_count_exact]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  induction F with
  | nil => simp [connectedRemaining, priorFiniteEval]
  | cons C F ih =>
    simp only [List.map_cons, connectedRemaining, Finset.mem_sdiff, ih,
      forbidden_vertex_exact, not_not]
    change priorFiniteEval F a = true ∧ clauseHolds a C ↔
      (C.any (fun l => a l.1 == l.2) && priorFiniteEval F a) = true
    simp [clauseHolds, and_comm]

/-- Choose the clause-based recurrence or the assignment-count reference.
The optimized Python dictionary and traversal are not defined by this model. -/
noncomputable def connectedHybridCount {n : Nat} (F : PriorFiniteCNF n) : Nat :=
  if F.length ≤ n then connectedRegionCount F else priorFiniteCount F

theorem connected_hybrid_count_exact {n : Nat} (F : PriorFiniteCNF n) :
    connectedHybridCount F = priorFiniteCount F := by
  unfold connectedHybridCount
  split
  · exact connected_region_count_exact F
  · rfl

theorem connected_hybrid_decision_exact {n : Nat} (F : PriorFiniteCNF n) :
    0 < connectedHybridCount F ↔ geoFeasible (priorNatCNF F) := by
  rw [connected_hybrid_count_exact, prior_finite_count_pos, geo_cnf_iff]

/-- Disjoint components and unconstrained variables multiply the exact count. -/
theorem connected_independent_free_count {A B : Type} [Finite A] [Finite B]
    (P : A → Prop) (Q : B → Prop) (f : Nat) :
    Nat.card {z : (A × B) × (Fin f → Bool) // P z.1.1 ∧ Q z.1.2} =
      Nat.card {a : A // P a} * Nat.card {b : B // Q b} * 2^f := by
  rw [free_block_count (fun z : A × B => P z.1 ∧ Q z.2) f,
    independent_count P Q]

end StructuralPNP

namespace ConnectedReduction
open StructuralPNP

def encodeLit (l : StrongReduction.Lit) : Nat × Bool :=
  (l.var, l.pol)

def encodeCNF (F : StrongReduction.CNF) : List (RClause Nat) :=
  F.map (fun c => c.map encodeLit)

theorem encoded_clause_exact (a : Nat → Bool) (C : StrongReduction.Clause) :
    StrongReduction.evalClause a C = true ↔ clauseHolds a (C.map encodeLit) := by
  induction C with
  | nil => simp [StrongReduction.evalClause, clauseHolds]
  | cons l C ih =>
    rw [StrongReduction.evalClause, StrongReduction.or_eq_true, ih]
    change (l.eval a = true ∨ clauseHolds a (C.map encodeLit)) ↔
      clauseHolds a ([encodeLit l] ++ C.map encodeLit)
    rw [clause_append_iff]
    have hl : l.eval a = true ↔ clauseHolds a [encodeLit l] := by
      cases l <;> simp [StrongReduction.Lit.eval, StrongReduction.Lit.var,
        StrongReduction.Lit.pol, encodeLit, clauseHolds]
    rw [hl]

theorem encoded_cnf_exact (a : Nat → Bool) (F : StrongReduction.CNF) :
    StrongReduction.evalFormula a F = true ↔ cnfHolds a (encodeCNF F) := by
  induction F with
  | nil => simp [StrongReduction.evalFormula, encodeCNF, cnfHolds]
  | cons C F ih =>
    rw [StrongReduction.evalFormula, StrongReduction.and_eq_true, encoded_clause_exact, ih]
    change (clauseHolds a (C.map encodeLit) ∧ cnfHolds a (encodeCNF F)) ↔
      cnfHolds a (C.map encodeLit :: encodeCNF F)
    constructor
    · rintro ⟨hc,hF⟩ d hd
      rcases List.mem_cons.mp hd with h | h
      · subst d
        exact hc
      · exact hF d h
    · intro h
      exact ⟨h _ (by simp), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

/-- The original strong reduction is reused without modifying its source.
The reduced exact-count predicate is transported to the original formula. -/
theorem connected_reduced_count_decision (F : StrongReduction.CNF) :
    (0 < count (dpVariables (encodeCNF (StrongReduction.strongReduce F))).length
      (cnfWord (encodeCNF (StrongReduction.strongReduce F)))) ↔
        StrongReduction.Satisfiable F := by
  rw [cnf_word_count_pos, StrongReduction.strongReduce_sat F]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(encoded_cnf_exact a _).mpr ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(encoded_cnf_exact a _).mp ha⟩

end ConnectedReduction
