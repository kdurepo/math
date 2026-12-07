namespace StructuralPNP
open ComplexityTheory

/-- Integer coordinates of a Boolean cube vertex. -/
def geoBit (a : Nat → Bool) (i : Nat) : Int :=
  if a i then 1 else 0

/-- Signed left side of the clause's linear inequality. -/
def geoAffine (x : Nat → Int) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if b then x i else -x i) + geoAffine x cs

/-- Number of negative literal occurrences, as an integer. -/
def geoNeg : RClause Nat → Int
  | [] => 0
  | (_,b)::cs => (if b then 0 else 1) + geoNeg cs

def geoScore (a : Nat → Bool) : RClause Nat → Int
  | [] => 0
  | (i,b)::cs => (if a i = b then 1 else 0) + geoScore a cs

theorem geo_score_nonnegative (a : Nat → Bool) (c : RClause Nat) :
    0 ≤ geoScore a c := by
  induction c with
  | nil => simp [geoScore]
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    by_cases h : a i = b <;> simp [geoScore,h] <;> omega

theorem geo_score_positive (a : Nat → Bool) (c : RClause Nat) :
    1 ≤ geoScore a c ↔ clauseHolds a c := by
  induction c with
  | nil => simp [geoScore,clauseHolds]
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    have hm : clauseHolds a ((i,b)::cs) ↔ a i = b ∨ clauseHolds a cs := by
      simp [clauseHolds]
    rw [hm, ← ih]
    have hn := geo_score_nonnegative a cs
    by_cases h : a i = b
    · simp [geoScore,h] <;> omega
    · simp [geoScore,h]

theorem geo_affine_score (a : Nat → Bool) (c : RClause Nat) :
    geoAffine (geoBit a) c + geoNeg c = geoScore a c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    obtain ⟨i,b⟩ := l
    cases b <;> cases h : a i <;>
      simp [geoAffine,geoNeg,geoScore,geoBit,h] <;> omega

theorem geo_clause_iff (a : Nat → Bool) (c : RClause Nat) :
    1 - geoNeg c ≤ geoAffine (geoBit a) c ↔ clauseHolds a c := by
  rw [← geo_score_positive a c]
  have h := geo_affine_score a c
  omega

/-- Only integer cube vertices count; fractional LP feasibility is not used. -/
def geoFeasible (F : List (RClause Nat)) : Prop :=
  ∃ x : Nat → Int, (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ c ∈ F, 1 - geoNeg c ≤ geoAffine x c

theorem geo_cnf_iff (F : List (RClause Nat)) :
    geoFeasible F ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨x,hb,hr⟩
    let a : Nat → Bool := fun i => decide (x i = 1)
    have hx : geoBit a = x := by
      funext i
      rcases hb i with h | h <;> simp [geoBit,a,h]
    refine ⟨a,?_⟩
    intro c hc
    apply (geo_clause_iff a c).mp
    rw [hx]
    exact hr c hc
  · rintro ⟨a,ha⟩
    refine ⟨geoBit a,?_,?_⟩
    · intro i
      cases h : a i <;> simp [geoBit,h]
    · intro c hc
      exact (geo_clause_iff a c).mpr (ha c hc)

/-- Fixing a coordinate is exactly the original residual CNF restriction. -/
theorem geo_face_exact (F : List (RClause Nat)) (v : Nat) (b : Bool) :
    geoFeasible (restrictCNF v b F) ↔
      ∃ a : Nat → Bool, cnfHolds a F ∧ a v = b := by
  rw [geo_cnf_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨Function.update a v b,(restrict_cnf_correct a v b F).mp ha,by simp⟩
  · rintro ⟨a,ha,hb⟩
    have hu : cnfHolds (Function.update a v (a v)) F := by simpa using ha
    exact ⟨a,(restrict_cnf_correct a v b F).mpr (by simpa [hb] using hu)⟩

theorem geo_split_exact (F : List (RClause Nat)) (v : Nat) :
    (geoFeasible (restrictCNF v false F) ∨
      geoFeasible (restrictCNF v true F)) ↔ geoFeasible F := by
  rw [geo_cnf_iff,geo_cnf_iff,geo_cnf_iff]
  exact structural_branch_exact F v

theorem geo_adaptive_correct (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = true ↔ geoFeasible F :=
  (adaptive_general_correct F).trans (geo_cnf_iff F).symm

/-- Connect an actual polynomial-time geometric decision procedure, if
provided, directly to the existing P=NP characterization. -/
theorem geo_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, geoFeasible (encode x) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => adaptiveGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (geo_adaptive_correct (encode x)).trans (hc x)

def GeoUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, geoFeasible (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => adaptiveGeneralSAT (encode x))

theorem geo_certificate_from_adaptive
    (h : AdaptiveUniformCertificate) : GeoUniformCertificate := by
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact ⟨encode,fun x => (geo_cnf_iff (encode x)).trans (hc x),ht⟩

theorem GEO_P_EQ_NP_FROM_CERTIFICATE (h : GeoUniformCertificate) : P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact geo_decider_transport p R encode hc ht

#print axioms geo_score_nonnegative
#print axioms geo_score_positive
#print axioms geo_affine_score
#print axioms geo_clause_iff
#print axioms geo_cnf_iff
#print axioms geo_face_exact
#print axioms geo_split_exact
#print axioms geo_adaptive_correct
#print axioms geo_decider_transport
#print axioms geo_certificate_from_adaptive
#print axioms GEO_P_EQ_NP_FROM_CERTIFICATE
end StructuralPNP
