namespace StructuralPNP

/-- A tautological row imposes no constraint on the Boolean cube. -/
def projectionClean (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fun c => !(c.any (fun l => decide ((l.1,!l.2) ∈ c))))

theorem projection_clean_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (projectionClean F) ↔ cnfHolds a F := by
  unfold projectionClean
  constructor
  · intro h c hc
    by_cases ht : c.any (fun l => decide ((l.1,!l.2) ∈ c)) = true
    · have hx : ∃ l ∈ c, (l.1,!l.2) ∈ c := by simpa using ht
      obtain ⟨⟨i,b⟩,hl,hr⟩ := hx
      by_cases hb : a i = b
      · exact ⟨(i,b),hl,hb⟩
      · have hn : a i = !b := by
          cases b <;> cases ha : a i <;> simp_all
        exact ⟨(i,!b),hr,hn⟩
    · exact h c (List.mem_filter.mpr ⟨hc,by simp [ht]⟩)
  · intro h c hc
    exact h c (List.mem_filter.mp hc).1

def projectionStep (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  projectionClean (dpEliminate v F)

theorem projection_pointwise (a : Nat → Bool) (v : Nat) (F : List (RClause Nat)) :
    cnfHolds a (projectionStep v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F :=
  (projection_clean_exact a (dpEliminate v F)).trans
    ((dp_clean_correct a (dpRaw v F)).trans (dp_raw_pointwise a v F))

theorem projection_step_exact (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (projectionStep v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (projection_pointwise a v F).mp ha
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(projection_pointwise a v F).mpr ⟨a v,by simpa using ha⟩⟩

theorem projection_geo_exact (v : Nat) (F : List (RClause Nat)) :
    geoFeasible (projectionStep v F) ↔ geoFeasible F :=
  (geo_cnf_iff _).trans ((projection_step_exact v F).trans (geo_cnf_iff F).symm)

theorem projection_cover (v : Nat) (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ v::vs) :
    ∀ c ∈ projectionStep v F, ∀ l ∈ c, l.1 ∈ vs := by
  intro c hc l hl
  unfold projectionStep projectionClean at hc
  exact dp_eliminate_cover v vs F h c (List.mem_filter.mp hc).1 l hl

def projectionSolve : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F => if [] ∈ F then false else projectionSolve vs (projectionStep v F)

theorem projection_solve_exact (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    projectionSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    cases F with
    | nil => simp [projectionSolve, cnfHolds]
    | cons c cs =>
      constructor
      · simp [projectionSolve]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        simp at hh
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [projectionSolve,he,hn]
    · rw [projectionSolve,if_neg he,ih _ (projection_cover v vs F h),projection_step_exact]

def projectedGeneralSAT (F : List (RClause Nat)) : Bool :=
  projectionSolve (dpVariables F) F

theorem projected_general_exact (F : List (RClause Nat)) :
    projectedGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply projection_solve_exact
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem projected_agrees_original (F : List (RClause Nat)) :
    projectedGeneralSAT F = paperReuseGeneralSAT F := by
  have h := (projected_general_exact F).trans (paper_reuse_general_correct F).symm
  cases hp : projectedGeneralSAT F <;> cases ho : paperReuseGeneralSAT F <;> simp_all

theorem projected_geometric_exact (F : List (RClause Nat)) :
    projectedGeneralSAT F = true ↔ geoFeasible F :=
  (projected_general_exact F).trans (geo_cnf_iff F).symm

#print axioms projection_clean_exact
#print axioms projection_pointwise
#print axioms projection_step_exact
#print axioms projection_geo_exact
#print axioms projection_cover
#print axioms projection_solve_exact
#print axioms projected_general_exact
#print axioms projected_agrees_original
#print axioms projected_geometric_exact

end StructuralPNP
