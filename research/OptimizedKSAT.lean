namespace StructuralPNP

/-- Subsumption, exact on every assignment. -/
def fastSubsumes (c d : RClause Nat) : Bool :=
  c.all (fun l => decide (l ∈ d))

theorem fast_subsumes_sound (a : Nat → Bool) (c d : RClause Nat)
    (h : fastSubsumes c d = true) :
    clauseHolds a c → clauseHolds a d := by
  have hs : ∀ l ∈ c, l ∈ d := by simpa [fastSubsumes] using h
  rintro ⟨l,hl,he⟩
  exact ⟨l,hs l hl,he⟩

def fastInsert (c : RClause Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  if F.any (fun d => fastSubsumes d c) then F
  else c :: F.filter (fun d => !(fastSubsumes c d))

theorem fast_insert_exact (a : Nat → Bool) (c : RClause Nat) (F : List (RClause Nat)) :
    cnfHolds a (fastInsert c F) ↔ cnfHolds a (c::F) := by
  by_cases h : F.any (fun d => fastSubsumes d c) = true
  · have hex : ∃ d ∈ F, fastSubsumes d c = true := by simpa using h
    obtain ⟨d,hd,hsub⟩ := hex
    simp only [fastInsert,if_pos h]
    constructor
    · intro hf e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact fast_subsumes_sound a d c hsub (hf d hd)
      · exact hf e he
    · intro hf e he
      exact hf e (List.mem_cons.mpr (Or.inr he))
  · simp only [fastInsert,if_neg h]
    constructor
    · intro hf e he
      have hc := hf c (by simp)
      rcases List.mem_cons.mp he with he | he
      · simpa [he] using hc
      · by_cases hs : fastSubsumes c e = true
        · exact fast_subsumes_sound a c e hs hc
        · exact hf e (List.mem_cons.mpr (Or.inr
            (List.mem_filter.mpr ⟨he,by simp [hs]⟩)))
    · intro hf e he
      rcases List.mem_cons.mp he with he | he
      · exact hf e (List.mem_cons.mpr (Or.inl he))
      · exact hf e (List.mem_cons.mpr (Or.inr (List.mem_filter.mp he).1))

def fastReduce (F : List (RClause Nat)) : List (RClause Nat) :=
  F.foldr fastInsert []

theorem fast_reduce_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (fastReduce F) ↔ cnfHolds a F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change cnfHolds a (fastInsert c (fastReduce F)) ↔ cnfHolds a (c::F)
    rw [fast_insert_exact]
    constructor
    · intro h e he
      rcases List.mem_cons.mp he with he | he
      · exact h e (List.mem_cons.mpr (Or.inl he))
      · have ht : cnfHolds a (fastReduce F) := fun d hd =>
          h d (List.mem_cons.mpr (Or.inr hd))
        exact ih.mp ht e he
    · intro h e he
      rcases List.mem_cons.mp he with he | he
      · exact h e (List.mem_cons.mpr (Or.inl he))
      · have ht : cnfHolds a F := fun d hd =>
          h d (List.mem_cons.mpr (Or.inr hd))
        exact ih.mpr ht e he

def fastClean (F : List (RClause Nat)) : List (RClause Nat) :=
  fastReduce (projectionClean (dpClean F))

theorem fast_clean_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (fastClean F) ↔ cnfHolds a F :=
  (fast_reduce_exact _ _).trans ((projection_clean_exact _ _).trans (dp_clean_correct _ _))

theorem fast_clean_sat (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (fastClean F)) ↔
    ∃ a : Nat → Bool, cnfHolds a F :=
  ⟨fun ⟨a,h⟩ => ⟨a,(fast_clean_exact a F).mp h⟩,
   fun ⟨a,h⟩ => ⟨a,(fast_clean_exact a F).mpr h⟩⟩

/-- Connected components in the clause-variable incidence graph.
The disjointness check below is independently sufficient for correctness. -/
def fastTouches (S : List Nat) (c : RClause Nat) : Bool :=
  c.any (fun l => decide (l.1 ∈ S))

def fastReach (F : List (RClause Nat)) (S : List Nat) : List Nat :=
  (S ++ dpVariables (F.filter (fastTouches S))).eraseDups

def fastSeed (F : List (RClause Nat)) : List Nat :=
  (F.headD []).map Prod.fst

def fastCut (F : List (RClause Nat)) : List Nat :=
  (List.range F.length).foldl (fun S _ => fastReach F S) (fastSeed F)

def fastLeft (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fastTouches (fastCut F))

def fastRight (F : List (RClause Nat)) : List (RClause Nat) :=
  F.filter (fun c => !(fastTouches (fastCut F) c))

def fastDisjoint (A B : List (RClause Nat)) : Bool :=
  (dpVariables A).all (fun v => decide (v ∉ dpVariables B))

theorem fast_mem_vars (F : List (RClause Nat)) (c : RClause Nat)
    (hc : c ∈ F) (l : Nat × Bool) (hl : l ∈ c) :
    l.1 ∈ dpVariables F := by
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem fast_partition_exact (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a F ↔ cnfHolds a (fastLeft F) ∧ cnfHolds a (fastRight F) := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_filter.mp hc).1,
      fun c hc => h c (List.mem_filter.mp hc).1⟩
  · rintro ⟨hA,hB⟩ c hc
    by_cases ht : fastTouches (fastCut F) c = true
    · exact hA c (List.mem_filter.mpr ⟨hc,ht⟩)
    · exact hB c (List.mem_filter.mpr ⟨hc,by simp [ht]⟩)

theorem fast_components_exact (A B : List (RClause Nat))
    (hd : fastDisjoint A B = true) :
    ((∃ a : Nat → Bool, cnfHolds a A) ∧
     (∃ b : Nat → Bool, cnfHolds b B)) ↔
      ∃ a : Nat → Bool, cnfHolds a A ∧ cnfHolds a B := by
  have hdis : ∀ v ∈ dpVariables A, v ∉ dpVariables B := by
    simpa [fastDisjoint] using hd
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let x : Nat → Bool := fun v => if v ∈ dpVariables A then a v else b v
    refine ⟨x,?_,?_⟩
    · intro c hc
      obtain ⟨l,hl,he⟩ := ha c hc
      refine ⟨l,hl,?_⟩
      change (if l.1 ∈ dpVariables A then a l.1 else b l.1) = l.2
      rw [if_pos (fast_mem_vars A c hc l hl)]
      exact he
    · intro c hc
      obtain ⟨l,hl,he⟩ := hb c hc
      have hn : l.1 ∉ dpVariables A := fun hm =>
        hdis l.1 hm (fast_mem_vars B c hc l hl)
      refine ⟨l,hl,?_⟩
      change (if l.1 ∈ dpVariables A then a l.1 else b l.1) = l.2
      rw [if_neg hn]
      exact he
  · rintro ⟨a,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨a,hb⟩⟩

theorem fast_cut_exact (F : List (RClause Nat))
    (hd : fastDisjoint (fastLeft F) (fastRight F) = true) :
    ((∃ a : Nat → Bool, cnfHolds a (fastLeft F)) ∧
      (∃ b : Nat → Bool, cnfHolds b (fastRight F))) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  rw [fast_components_exact _ _ hd]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,(fast_partition_exact a F).mpr h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(fast_partition_exact a F).mp h⟩

/-- Prioritize units, then minimize the number of positive-negative pairs.
A pure variable has zero pairs. -/
def fastPairs (v : Nat) (F : List (RClause Nat)) : Nat :=
  (dpSide v true F).length * (dpSide v false F).length

def fastScore (F : List (RClause Nat)) (v : Nat) : Nat :=
  if [(v,false)] ∈ F ∨ [(v,true)] ∈ F then 0 else fastPairs v F + 1

def fastPivot (F : List (RClause Nat)) : Nat :=
  let vs := dpVariables F
  vs.foldl (fun best v => if fastScore F v < fastScore F best then v else best)
    (vs.headD 0)

def fastElim (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  if [(v,false)] ∈ F then restrictCNF v false F
  else if [(v,true)] ∈ F then restrictCNF v true F
  else if F.all (fun c => decide ((v,true) ∉ c)) then restrictCNF v false F
  else if F.all (fun c => decide ((v,false) ∉ c)) then restrictCNF v true F
  else projectionStep v F

theorem fast_elim_exact (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (fastElim v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  by_cases h0 : [(v,false)] ∈ F
  · simpa only [fastElim,if_pos h0] using structural_unit_exact F v false h0
  · by_cases h1 : [(v,true)] ∈ F
    · simpa only [fastElim,if_neg h0,if_pos h1] using structural_unit_exact F v true h1
    · by_cases hp0 : F.all (fun c => decide ((v,true) ∉ c)) = true
      · have hp : ∀ c ∈ F, (v,!false) ∉ c := by simpa using hp0
        simpa only [fastElim,if_neg h0,if_neg h1,if_pos hp0] using structural_pure_exact F v false hp
      · by_cases hp1 : F.all (fun c => decide ((v,false) ∉ c)) = true
        · have hp : ∀ c ∈ F, (v,!true) ∉ c := by simpa using hp1
          simpa only [fastElim,if_neg h0,if_neg h1,if_neg hp0,if_pos hp1] using structural_pure_exact F v true hp
        · simpa only [fastElim,if_neg h0,if_neg h1,if_neg hp0,if_neg hp1] using projection_step_exact v F

def fastSplitOK (A B : List (RClause Nat)) : Bool :=
  !A.isEmpty && !B.isEmpty && fastDisjoint A B

/-- Exact decision. Fuel is a structural termination device; the fallback
is exact variable elimination, not an oracle or an approximate answer. -/
def fastSolve : Nat → List (RClause Nat) → Bool
  | 0, F => projectedGeneralSAT F
  | n+1, F =>
    let G := fastClean F
    if [] ∈ G then false else if G.isEmpty then true else
      let A := fastLeft G
      let B := fastRight G
      if fastSplitOK A B then fastSolve n A && fastSolve n B
      else fastSolve n (fastElim (fastPivot G) G)

theorem fast_solve_exact (fuel : Nat) (F : List (RClause Nat)) :
    fastSolve fuel F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction fuel generalizing F with
  | zero => exact projected_general_exact F
  | succ n ih =>
    let G := fastClean F
    rw [← fast_clean_sat F]
    change (if [] ∈ G then false else if G.isEmpty then true else
      if fastSplitOK (fastLeft G) (fastRight G) then
        fastSolve n (fastLeft G) && fastSolve n (fastRight G)
      else fastSolve n (fastElim (fastPivot G) G)) = true ↔
        ∃ a : Nat → Bool, cnfHolds a G
    by_cases he : [] ∈ G
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a G := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [he,hn]
    · by_cases hz : G.isEmpty = true
      · have hg : G = [] := by
          cases hG : G with
          | nil => rfl
          | cons c cs => simp [hG] at hz
        simp [hg,cnfHolds]
      · by_cases hs : fastSplitOK (fastLeft G) (fastRight G) = true
        · have hd : fastDisjoint (fastLeft G) (fastRight G) = true := by
            simp only [fastSplitOK,Bool.and_eq_true] at hs
            tauto
          simpa only [if_neg he,if_neg hz,if_pos hs,Bool.and_eq_true,ih] using fast_cut_exact G hd
        · simpa only [if_neg he,if_neg hz,if_neg hs,ih] using fast_elim_exact (fastPivot G) G

def optimizedKSAT (F : List (RClause Nat)) : Bool :=
  fastSolve (2 * (dpVariables F).length + 1) F

theorem optimized_ksat_exact (F : List (RClause Nat)) :
    optimizedKSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  fast_solve_exact _ F

theorem optimized_ksat_original (F : List (RClause Nat)) :
    optimizedKSAT F = paperReuseGeneralSAT F := by
  have h := (optimized_ksat_exact F).trans (paper_reuse_general_correct F).symm
  cases ha : optimizedKSAT F <;> cases hb : paperReuseGeneralSAT F <;> simp_all

theorem optimized_ksat_geometry (F : List (RClause Nat)) :
    optimizedKSAT F = true ↔ geoFeasible F :=
  (optimized_ksat_exact F).trans (geo_cnf_iff F).symm

/-- Exact raw clause accounting: the number of pair combinations is at
most the square of the current clause count. No global polynomial claim. -/
theorem fast_side_bound (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    (dpSide v b F).length ≤ F.length := by
  simp only [dpSide,List.length_map]
  exact List.length_filter_le _ _

theorem fast_pairs_bound (v : Nat) (F : List (RClause Nat)) :
    fastPairs v F ≤ F.length * F.length :=
  Nat.mul_le_mul (fast_side_bound v true F) (fast_side_bound v false F)

theorem fast_raw_bound (v : Nat) (F : List (RClause Nat)) :
    (dpRaw v F).length ≤ F.length + F.length * F.length := by
  rw [dp_raw_size]
  have hz : (dpNeutral v F).length ≤ F.length := by
    simp only [dpNeutral,List.length_map]
    exact List.length_filter_le _ _
  exact Nat.add_le_add hz (fast_pairs_bound v F)

example : optimizedKSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(1,true),(2,false)],[(1,false),(2,false)]] = false := by decide
example : optimizedKSAT [[(1,true),(2,true)],[(1,false),(2,true)],
    [(3,true)],[(4,false)]] = true := by decide

#print axioms fast_subsumes_sound
#print axioms fast_insert_exact
#print axioms fast_reduce_exact
#print axioms fast_clean_exact
#print axioms fast_components_exact
#print axioms fast_cut_exact
#print axioms fast_elim_exact
#print axioms fast_solve_exact
#print axioms optimized_ksat_exact
#print axioms optimized_ksat_original
#print axioms optimized_ksat_geometry
#print axioms fast_pairs_bound
#print axioms fast_raw_bound
/-- Subsumption never increases clause count by more than the inserted clause. -/
theorem fast_insert_length_le (c : RClause Nat) (F : List (RClause Nat)) :
    (fastInsert c F).length ≤ F.length + 1 := by
  by_cases h : F.any (fun d => fastSubsumes d c) = true
  · simp [fastInsert,h]
  · simp only [fastInsert,if_neg h,List.length_cons]
    exact Nat.add_le_add_right (List.length_filter_le _ _) 1

theorem fast_reduce_length_le (F : List (RClause Nat)) :
    (fastReduce F).length ≤ F.length := by
  induction F with
  | nil => simp [fastReduce]
  | cons c F ih =>
    change (fastInsert c (fastReduce F)).length ≤ F.length + 1
    exact (fast_insert_length_le _ _).trans (Nat.add_le_add_right ih 1)

/-- Upper accounting for the two scans in every subsumption insertion.
Counts clause-pair comparisons, not the cost of comparing literals. -/
def fastReduceChecks : List (RClause Nat) → Nat
  | [] => 0
  | _::F => fastReduceChecks F + 2 * (fastReduce F).length

theorem fast_reduce_checks_bound (F : List (RClause Nat)) :
    fastReduceChecks F ≤ F.length * F.length := by
  induction F with
  | nil => simp [fastReduceChecks]
  | cons c F ih =>
    have h := fast_reduce_length_le F
    calc
      fastReduceChecks (c::F) ≤ F.length * F.length + 2 * F.length :=
        Nat.add_le_add ih (Nat.mul_le_mul_left 2 h)
      _ ≤ (c::F).length * (c::F).length := by
        simp only [List.length_cons]
        nlinarith

/-- Positive and negative non-tautological pivot sides are disjoint. -/
theorem fast_side_sum_bound (v : Nat) (F : List (RClause Nat)) :
    (dpSide v true F).length + (dpSide v false F).length ≤ F.length := by
  induction F with
  | nil => simp [dpSide]
  | cons c F ih =>
    by_cases ht : (v,true) ∈ c <;> by_cases hf : (v,false) ∈ c <;>
      simp [dpSide,ht,hf] at ih ⊢ <;> omega

theorem fast_pairs_quarter_bound (v : Nat) (F : List (RClause Nat)) :
    4 * fastPairs v F ≤ F.length * F.length := by
  let p := (dpSide v true F).length
  let q := (dpSide v false F).length
  have h : p+q ≤ F.length := fast_side_sum_bound v F
  have hsq : (p+q)*(p+q) ≤ F.length*F.length := Nat.mul_le_mul h h
  change 4 * (p*q) ≤ F.length*F.length
  have hmid : 4 * (p*q) ≤ (p+q)*(p+q) := by
    rcases le_total p q with hle | hle
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      nlinarith
  exact hmid.trans hsq

#print axioms fast_insert_length_le
#print axioms fast_reduce_length_le
#print axioms fast_reduce_checks_bound
#print axioms fast_side_sum_bound
#print axioms fast_pairs_quarter_bound

end StructuralPNP
