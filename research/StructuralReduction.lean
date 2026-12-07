namespace StructuralPNP
open ComplexityTheory

theorem structural_unit_exact (F : List (RClause Nat)) (v : Nat) (b : Bool)
    (hu : [(v,b)] ∈ F) :
    (∃ a : Nat → Bool, cnfHolds a (restrictCNF v b F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Function.update a v b, (restrict_cnf_correct a v b F).mp ha⟩
  · rintro ⟨a, ha⟩
    have hb : a v = b := by simpa [clauseHolds] using ha _ hu
    have hupdate : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    exact ⟨a, (restrict_cnf_correct a v b F).mpr (by simpa [hb] using hupdate)⟩

theorem structural_pure_exact (F : List (RClause Nat)) (v : Nat) (b : Bool)
    (hp : ∀ c ∈ F, (v,!b) ∉ c) :
    (∃ a : Nat → Bool, cnfHolds a (restrictCNF v b F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Function.update a v b, (restrict_cnf_correct a v b F).mp ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (restrict_cnf_correct a v b F).mpr ?_⟩
    intro c hc
    obtain ⟨⟨u,s⟩, hm, hs⟩ := ha c hc
    by_cases huv : u = v
    · subst u
      have hnot := hp c hc
      have hsign : s = b := by
        cases s <;> cases b <;> simp_all
      subst s
      exact ⟨(v,b), hm, by simp⟩
    · exact ⟨(u,s), hm, by simpa [Function.update_of_ne huv] using hs⟩

theorem structural_branch_exact (F : List (RClause Nat)) (v : Nat) :
    ((∃ a : Nat → Bool, cnfHolds a (restrictCNF v false F)) ∨
      (∃ a : Nat → Bool, cnfHolds a (restrictCNF v true F))) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · exact ⟨Function.update a v false, (restrict_cnf_correct a v false F).mp ha⟩
    · exact ⟨Function.update a v true, (restrict_cnf_correct a v true F).mp ha⟩
  · rintro ⟨a,ha⟩
    have hu : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    cases hb : a v
    · left
      exact ⟨a, (restrict_cnf_correct a v false F).mpr (by simpa [hb] using hu)⟩
    · right
      exact ⟨a, (restrict_cnf_correct a v true F).mpr (by simpa [hb] using hu)⟩

/-- Structural decision: forced values, pure signs, then residual merging.
The base case uses the previously verified complete solver. -/
def structuralSolve : List Nat → List (RClause Nat) → Bool
  | [], F => paperReuseGeneralSAT F
  | v::vs, F =>
    if [(v,false)] ∈ F then structuralSolve vs (restrictCNF v false F)
    else if [(v,true)] ∈ F then structuralSolve vs (restrictCNF v true F)
    else if F.all (fun c => decide ((v,true) ∉ c)) then
      structuralSolve vs (restrictCNF v false F)
    else if F.all (fun c => decide ((v,false) ∉ c)) then
      structuralSolve vs (restrictCNF v true F)
    else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then structuralSolve vs A
      else structuralSolve vs A || structuralSolve vs B

theorem structural_solve_correct (vs : List Nat) (F : List (RClause Nat)) :
    structuralSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil => exact paper_reuse_general_correct F
  | cons v vs ih =>
    by_cases h0 : [(v,false)] ∈ F
    · simpa only [structuralSolve, if_pos h0, ih] using structural_unit_exact F v false h0
    · by_cases h1 : [(v,true)] ∈ F
      · simpa only [structuralSolve, if_neg h0, if_pos h1, ih] using structural_unit_exact F v true h1
      · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
        · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
          simpa only [structuralSolve, if_neg h0, if_neg h1, if_pos hp0, ih] using structural_pure_exact F v false hp
        · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
          · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
            simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_pos hp1, ih] using structural_pure_exact F v true hp
          · by_cases he : restrictCNF v false F = restrictCNF v true F
            · have hb := structural_branch_exact F v
              rw [← he, or_self] at hb
              simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_pos he, ih] using hb
            · simpa only [structuralSolve, if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_neg he, Bool.or_eq_true, ih] using structural_branch_exact F v

def structuralGeneralSAT (F : List (RClause Nat)) : Bool :=
  let G := dpClean F
  structuralSolve (dpVariables G) G

theorem structural_general_correct (F : List (RClause Nat)) :
    structuralGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold structuralGeneralSAT
  rw [structural_solve_correct]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mpr ha⟩

theorem structural_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => structuralGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (structural_general_correct (encode x)).trans (hc x)

#print axioms structural_unit_exact
#print axioms structural_pure_exact
#print axioms structural_branch_exact
#print axioms structural_solve_correct
#print axioms structural_general_correct
#print axioms structural_final_transport

end StructuralPNP
