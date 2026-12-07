namespace StructuralPNP

def hemiPos : RClause Nat → Int
  | [] => 0
  | (_,b)::cs => (if b then 1 else 0) + hemiPos cs

def hemiDot (d : Nat → Bool) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if b then -geoBit d i else geoBit d i) + hemiDot d cs

def hemiComplement (d : Nat → Bool) : Nat → Bool := fun i => !d i

/-- The affine inequality in the supplied code, with literal occurrences
counted correctly even when a clause contains duplicate variables. -/
theorem hemi_dot_score (d : Nat → Bool) (c : RClause Nat) :
    hemiDot d c + hemiPos c = geoScore (hemiComplement d) c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    cases b <;> cases h : d i <;>
      simp [hemiDot,hemiPos,geoScore,geoBit,hemiComplement,h] <;> omega

theorem hemi_clause_exact (d : Nat → Bool) (c : RClause Nat) :
    1 - hemiPos c ≤ hemiDot d c ↔ clauseHolds (hemiComplement d) c := by
  rw [← geo_score_positive (hemiComplement d) c]
  have h := hemi_dot_score d c
  omega

def hemiCheck (d : Nat → Bool) (F : LCFormula) : Bool :=
  F.all (fun c => decide (1 - hemiPos c ≤ hemiDot d c))

theorem hemi_check_exact (d : Nat → Bool) (F : LCFormula) :
    hemiCheck d F = true ↔ cnfHolds (hemiComplement d) F := by
  simp only [hemiCheck,List.all_eq_true,decide_eq_true_eq,cnfHolds]
  exact ⟨fun h c hc => (hemi_clause_exact d c).mp (h c hc),
    fun h c hc => (hemi_clause_exact d c).mpr (h c hc)⟩

/-- A finite candidate search is a sound SAT certificate, not a
complete UNSAT certificate. -/
def hemiSearch (ds : List (Nat → Bool)) (F : LCFormula) : Bool :=
  ds.any (fun d => hemiCheck d F)

theorem hemi_search_sound (ds : List (Nat → Bool)) (F : LCFormula)
    (h : hemiSearch ds F = true) : lcSat F := by
  have hh : ∃ d ∈ ds, hemiCheck d F = true := by simpa [hemiSearch] using h
  obtain ⟨d,_,hd⟩ := hh
  exact ⟨hemiComplement d,(hemi_check_exact d F).mp hd⟩

/-- Safe fixed-budget heuristic plus exact complete fallback. -/
def hemiHybrid (ds : List (Nat → Bool)) (F : LCFormula) : Bool :=
  if hemiSearch ds F then true else optimizedKSAT F

theorem hemi_hybrid_exact (ds : List (Nat → Bool)) (F : LCFormula) :
    hemiHybrid ds F = true ↔ lcSat F := by
  by_cases h : hemiSearch ds F = true
  · simp [hemiHybrid,h,hemi_search_sound ds F h]
  · simpa only [hemiHybrid,if_neg h,lcSat] using optimized_ksat_exact F

def hemiFlipClause (c : RClause Nat) : RClause Nat :=
  c.map (fun l => (l.1,!l.2))

theorem hemi_flip_clause (a : Nat → Bool) (c : RClause Nat) :
    clauseHolds (hemiComplement a) c ↔ clauseHolds a (hemiFlipClause c) := by
  constructor
  · rintro ⟨⟨i,b⟩,hl,he⟩
    refine ⟨(i,!b),List.mem_map.mpr ⟨(i,b),hl,rfl⟩,?_⟩
    cases b <;> cases ha : a i <;> simp_all [hemiComplement]
  · rintro ⟨l,hl,he⟩
    obtain ⟨⟨i,b⟩,hm,hr⟩ := List.mem_map.mp hl
    subst l
    refine ⟨(i,b),hm,?_⟩
    cases b <;> cases ha : a i <;> simp_all [hemiComplement]

def hemiSymmetric (F : LCFormula) : Bool :=
  F.all (fun c => decide (hemiFlipClause c ∈ F))

theorem hemi_symmetry_preserves (F : LCFormula) (a : Nat → Bool)
    (h : hemiSymmetric F = true) (ha : cnfHolds a F) :
    cnfHolds (hemiComplement a) F := by
  have hs : ∀ c ∈ F, hemiFlipClause c ∈ F := by
    simpa [hemiSymmetric] using h
  intro c hc
  exact (hemi_flip_clause a c).mpr (ha _ (hs c hc))

/-- Complement symmetry permits fixing one coordinate, but only when
the formula is invariant under the complement. -/
theorem hemi_fix_exact (F : LCFormula) (v : Nat)
    (hs : hemiSymmetric F = true) :
    lcSat (restrictCNF v false F) ↔ lcSat F := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨Function.update a v false,(restrict_cnf_correct a v false F).mp ha⟩
  · rintro ⟨a,ha⟩
    have hx : ∃ b : Nat → Bool, cnfHolds b F ∧ b v = false := by
      cases h : a v
      · exact ⟨a,ha,h⟩
      · exact ⟨hemiComplement a,hemi_symmetry_preserves F a hs ha,by simp [hemiComplement,h]⟩
    obtain ⟨b,hb,hv⟩ := hx
    have hu : cnfHolds (Function.update b v (b v)) F := by simpa using hb
    exact ⟨b,(restrict_cnf_correct b v false F).mpr (by simpa [hv] using hu)⟩

/-- Symmetry is used before the previously verified size-budget plan.
The guard never permits increased materialized weight. -/
def hemiPlan (F : LCFormula) : List LCFormula :=
  let H := fastClean (restrictCNF ((dpVariables F).headD 0) false F)
  if hemiSymmetric F = true ∧ cnfMass H < cnfMass F then [H]
  else lcPlan F

theorem hemi_plan_exact (F : LCFormula) :
    (∀ G ∈ hemiPlan F, lcSat G) ↔ lcSat F := by
  unfold hemiPlan
  dsimp only
  split
  · rename_i h
    have he : lcSat (fastClean (restrictCNF ((dpVariables F).headD 0) false F)) ↔
        lcSat (restrictCNF ((dpVariables F).headD 0) false F) := fast_clean_sat _
    simpa only [List.mem_singleton,forall_eq] using
      he.trans (hemi_fix_exact F _ h.1)
  · exact lc_plan_exact F

theorem hemi_plan_mass (F : LCFormula) :
    lcMass (hemiPlan F) ≤ lcWeight F := by
  unfold hemiPlan
  dsimp only
  split
  · rename_i h
    simp [lcMass,lcWeight]
    have hh := h.2
    omega
  · exact lc_plan_mass F

-- Counterexample to unconditional complement symmetry.
example : hemiSymmetric [[(0,true)]] = false := by decide
example : hemiSymmetric [[(0,true),(1,true)],[(0,false),(1,false)]] = true := by decide

#print axioms hemi_dot_score
#print axioms hemi_clause_exact
#print axioms hemi_check_exact
#print axioms hemi_search_sound
#print axioms hemi_hybrid_exact
#print axioms hemi_flip_clause
#print axioms hemi_symmetry_preserves
#print axioms hemi_fix_exact
#print axioms hemi_plan_exact
#print axioms hemi_plan_mass
end StructuralPNP
