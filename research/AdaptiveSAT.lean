namespace StructuralPNP
open ComplexityTheory

/-- Recompute the pivot at every residual: unit literals first, then pure
literals, then a remaining variable. This avoids the old fixed-order delay. -/
def adaptivePivot (F : List (RClause Nat)) : Nat :=
  let vs := dpVariables F
  let unit := vs.find? (fun v => decide ([(v,false)] ∈ F ∨ [(v,true)] ∈ F))
  let pure := vs.find? (fun v =>
    F.all (fun c => decide ((v,true) ∉ c)) ||
    F.all (fun c => decide ((v,false) ∉ c)))
  unit.getD (pure.getD (vs.headD 0))

def adaptiveStep (v : Nat) (go : List (RClause Nat) → Bool)
    (F : List (RClause Nat)) : Bool :=
  if [] ∈ F then false
  else if F.isEmpty then true
  else if [(v,false)] ∈ F then go (restrictCNF v false F)
  else if [(v,true)] ∈ F then go (restrictCNF v true F)
  else if F.all (fun c => decide ((v,true) ∉ c)) then
    go (restrictCNF v false F)
  else if F.all (fun c => decide ((v,false) ∉ c)) then
    go (restrictCNF v true F)
  else
    let A := restrictCNF v false F
    let B := restrictCNF v true F
    if A = B then go A else go A || go B

/-- One step preserves exact SAT decision for every pivot, not just the
heuristic choice. No complexity bound is inferred from this identity. -/
theorem adaptive_step_correct (v : Nat) (go : List (RClause Nat) → Bool)
    (F : List (RClause Nat))
    (ih : ∀ G, go G = true ↔ ∃ a : Nat → Bool, cnfHolds a G) :
    adaptiveStep v go F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  by_cases he : [] ∈ F
  · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
      rintro ⟨a, ha⟩
      simpa [clauseHolds] using ha [] he
    simp [adaptiveStep, he, hn]
  · by_cases hz : F.isEmpty = true
    · cases F <;> simp_all [adaptiveStep, cnfHolds]
    · simp only [adaptiveStep, if_neg he, if_neg hz]
      by_cases h0 : [(v,false)] ∈ F
      · simpa only [if_pos h0, ih] using structural_unit_exact F v false h0
      · by_cases h1 : [(v,true)] ∈ F
        · simpa only [if_neg h0, if_pos h1, ih] using structural_unit_exact F v true h1
        · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
          · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
            simpa only [if_neg h0, if_neg h1, if_pos hp0, ih] using structural_pure_exact F v false hp
          · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
            · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
              simpa only [if_neg h0, if_neg h1, if_neg hp0, if_pos hp1, ih] using structural_pure_exact F v true hp
            · by_cases hEq : restrictCNF v false F = restrictCNF v true F
              · have hb := structural_branch_exact F v
                rw [← hEq, or_self] at hb
                simpa only [if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_pos hEq, ih] using hb
              · simpa only [if_neg h0, if_neg h1, if_neg hp0, if_neg hp1, if_neg hEq, Bool.or_eq_true, ih] using structural_branch_exact F v

/-- Explicit termination fuel; the existing exact solver is a safe fallback
if fuel is exhausted. Correctness holds even for arbitrary fuel. -/
def adaptiveSolve : Nat → List (RClause Nat) → Bool
  | 0, F => paperReuseGeneralSAT F
  | n+1, F => adaptiveStep (adaptivePivot F) (adaptiveSolve n) F

theorem adaptive_solve_correct (fuel : Nat) (F : List (RClause Nat)) :
    adaptiveSolve fuel F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction fuel generalizing F with
  | zero => exact paper_reuse_general_correct F
  | succ n ih =>
    exact adaptive_step_correct (adaptivePivot F) (adaptiveSolve n) F ih

def adaptiveGeneralSAT (F : List (RClause Nat)) : Bool :=
  let G := dpClean F
  adaptiveSolve (dpVariables G).length G

theorem adaptive_general_correct (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold adaptiveGeneralSAT
  rw [adaptive_solve_correct]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(dp_clean_correct a F).mpr ha⟩

theorem adaptive_agrees_with_original (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = paperReuseGeneralSAT F := by
  have h := (adaptive_general_correct F).trans (paper_reuse_general_correct F).symm
  cases ha : adaptiveGeneralSAT F <;> cases hb : paperReuseGeneralSAT F <;> simp_all

theorem adaptive_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => adaptiveGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (adaptive_general_correct (encode x)).trans (hc x)

def AdaptiveUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => adaptiveGeneralSAT (encode x))

theorem adaptive_conditional_collapse (h : AdaptiveUniformCertificate) :
    P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact adaptive_final_transport p R encode hc ht

example : adaptiveGeneralSAT [] = true := by decide
example : adaptiveGeneralSAT [[]] = false := by decide
example : adaptiveGeneralSAT [[(1,true)],[(1,false)]] = false := by decide
example : adaptiveGeneralSAT [[(1,true),(1,false)]] = true := by decide
example : adaptiveGeneralSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(1,true),(2,false)],[(1,false),(2,false)]] = false := by decide

#print axioms adaptive_step_correct
#print axioms adaptive_solve_correct
#print axioms adaptive_general_correct
#print axioms adaptive_agrees_with_original
#print axioms adaptive_final_transport
#print axioms adaptive_conditional_collapse

end StructuralPNP
