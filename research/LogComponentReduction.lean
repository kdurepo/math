namespace StructuralPNP

abbrev LCFormula := List (RClause Nat)
def lcSat (F : LCFormula) : Prop := ∃ a : Nat → Bool, cnfHolds a F
def lcWeight (F : LCFormula) : Nat := max 1 (cnfMass F)
def lcMass (Fs : List LCFormula) : Nat := (Fs.map lcWeight).sum

/-- Budgeted preprocessing: no unrestricted resolution. The weight
guard bounds the total materialized size, even after component splits. -/
def lcPlan (F : LCFormula) : List LCFormula :=
  let G := fastClean F
  if cnfMass G < cnfMass F then [G] else
  let A := fastLeft F
  let B := fastRight F
  if fastSplitOK A B = true ∧ lcWeight A + lcWeight B ≤ lcWeight F then [A,B]
  else
    let v := fastPivot F
    if fastPairs v F ≤ F.length then
      let H := fastClean (fastElim v F)
      if cnfMass H < cnfMass F ∧ H.all (fun c => decide (c.length ≤ 3)) = true then [H]
      else [F]
    else [F]

theorem lc_plan_exact (F : LCFormula) :
    (∀ G ∈ lcPlan F, lcSat G) ↔ lcSat F := by
  unfold lcPlan
  dsimp only
  split
  · simpa only [lcSat, List.mem_singleton, forall_eq] using fast_clean_sat F
  · split
    · rename_i h
      have hs := h.1
      have hd : fastDisjoint (fastLeft F) (fastRight F) = true := by
        simp only [fastSplitOK,Bool.and_eq_true] at hs
        tauto
      simpa [lcSat] using fast_cut_exact F hd
    · split
      · split
        · simpa only [lcSat, List.mem_singleton, forall_eq] using
            (fast_clean_sat (fastElim (fastPivot F) F)).trans
              (fast_elim_exact (fastPivot F) F)
        · simp
      · simp

theorem lc_plan_mass (F : LCFormula) : lcMass (lcPlan F) ≤ lcWeight F := by
  unfold lcPlan
  dsimp only
  split
  · rename_i h
    simp [lcMass,lcWeight]
    omega
  · split
    · rename_i h
      simpa [lcMass] using h.2
    · split
      · split
        · rename_i h
          simp [lcMass,lcWeight]
          have hh := h.1
          omega
        · simp [lcMass]
      · simp [lcMass]

def lcRound (Fs : List LCFormula) : List LCFormula := Fs.flatMap lcPlan

theorem lc_round_exact (Fs : List LCFormula) :
    (∀ G ∈ lcRound Fs, lcSat G) ↔ (∀ F ∈ Fs, lcSat F) := by
  constructor
  · intro h F hF
    apply (lc_plan_exact F).mp
    intro G hG
    exact h G (List.mem_flatMap.mpr ⟨F,hF,hG⟩)
  · intro h G hG
    obtain ⟨F,hF,hFG⟩ := List.mem_flatMap.mp hG
    exact (lc_plan_exact F).mpr (h F hF) G hFG

theorem lc_round_mass (Fs : List LCFormula) :
    lcMass (lcRound Fs) ≤ lcMass Fs := by
  induction Fs with
  | nil => simp [lcRound,lcMass]
  | cons F Fs ih =>
    simp only [lcRound,List.flatMap_cons,lcMass,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (lc_plan_mass F) ih

def lcReduce : Nat → List LCFormula → List LCFormula
  | 0, Fs => Fs
  | n+1, Fs => lcReduce n (lcRound Fs)

theorem lc_reduce_exact (n : Nat) (Fs : List LCFormula) :
    (∀ G ∈ lcReduce n Fs, lcSat G) ↔ (∀ F ∈ Fs, lcSat F) := by
  induction n generalizing Fs with
  | zero => rfl
  | succ n ih => exact (ih (lcRound Fs)).trans (lc_round_exact Fs)

theorem lc_reduce_mass (n : Nat) (Fs : List LCFormula) :
    lcMass (lcReduce n Fs) ≤ lcMass Fs := by
  induction n generalizing Fs with
  | zero => exact le_rfl
  | succ n ih => exact (ih (lcRound Fs)).trans (lc_round_mass Fs)

def lcOutput (F : LCFormula) : List LCFormula :=
  lcReduce (dpVariables F).length [F]

theorem lc_output_exact (F : LCFormula) :
    (∀ G ∈ lcOutput F, lcSat G) ↔ lcSat F := by
  simpa only [lcOutput,List.mem_singleton,forall_eq] using
    lc_reduce_exact (dpVariables F).length [F]

theorem lc_output_mass (F : LCFormula) :
    lcMass (lcOutput F) ≤ lcWeight F := by
  simpa [lcOutput,lcMass] using lc_reduce_mass (dpVariables F).length [F]

/-- Aggregate materialized input weight scanned over all rounds.
This is a size accounting model, not a Turing machine step count. -/
def lcScan : Nat → List LCFormula → Nat
  | 0, _ => 0
  | n+1, Fs => lcMass Fs + lcScan n (lcRound Fs)

theorem lc_scan_bound (n : Nat) (Fs : List LCFormula) :
    lcScan n Fs ≤ n * lcMass Fs := by
  induction n generalizing Fs with
  | zero => simp [lcScan]
  | succ n ih =>
    calc
      lcScan (n+1) Fs ≤ lcMass Fs + n * lcMass (lcRound Fs) :=
        Nat.add_le_add_left (ih _) _
      _ ≤ lcMass Fs + n * lcMass Fs :=
        Nat.add_le_add_left (Nat.mul_le_mul_left n (lc_round_mass Fs)) _
      _ = (n+1) * lcMass Fs := by rw [Nat.succ_mul]; omega

/-- A direct certificate for the remaining component size. -/
def lcSmall (b : Nat) (F : LCFormula) : Bool :=
  (lcOutput F).all (fun G => decide ((dpVariables G).length ≤ b))

theorem lc_small_sound (b : Nat) (F : LCFormula) (h : lcSmall b F = true) :
    ∀ G ∈ lcOutput F, (dpVariables G).length ≤ b := by
  simpa [lcSmall] using h

/-- For every 3-CNF with a successful logarithmic size certificate,
the total number of bounded witness slots is polynomial in input mass.
We count slots here, not the full machine time. -/
def lcSlots (Fs : List LCFormula) : Nat :=
  (Fs.map (fun F => 2 ^ (dpVariables F).length)).sum

theorem lc_slots_bound (Fs : List LCFormula) (b : Nat)
    (h : ∀ F ∈ Fs, (dpVariables F).length ≤ b) :
    lcSlots Fs ≤ lcMass Fs * 2^b := by
  induction Fs with
  | nil => simp [lcSlots,lcMass]
  | cons F Fs ih =>
    have hF := h F (by simp)
    have ht := ih (fun G hG => h G (by simp [hG]))
    have hp : 2 ^ (dpVariables F).length ≤ (2:Nat)^b :=
      Nat.pow_le_pow_right (by omega) hF
    have hw : (2:Nat)^b ≤ lcWeight F * 2^b := by
      have hz : 1 ≤ lcWeight F := by simp [lcWeight]
      simpa using Nat.mul_le_mul_right (2^b) hz
    simp only [lcSlots,lcMass,List.map_cons,List.sum_cons,Nat.add_mul] at *
    exact Nat.add_le_add (hp.trans hw) ht

theorem lc_output_slots (F : LCFormula) (b : Nat) (h : lcSmall b F = true) :
    lcSlots (lcOutput F) ≤ lcWeight F * 2^b :=
  (lc_slots_bound _ _ (lc_small_sound b F h)).trans
    (Nat.mul_le_mul_right _ (lc_output_mass F))

/-- Obstruction to pointwise independent factorization: a formula whose
assignments require x and y to agree cannot separate them into two
independent supports. This does not rule out SAT-only reductions. -/
theorem lc_mixing_obstruction (A B : LCFormula) (x y : Nat)
    (hd : fastDisjoint A B = true)
    (hx : x ∈ dpVariables A) (hy : y ∈ dpVariables B)
    (h0 : cnfHolds (fun _ => false) A ∧ cnfHolds (fun _ => false) B)
    (h1 : cnfHolds (fun _ => true) A ∧ cnfHolds (fun _ => true) B) :
    ∃ a : Nat → Bool, cnfHolds a A ∧ cnfHolds a B ∧ a x ≠ a y := by
  have hdis : ∀ v ∈ dpVariables A, v ∉ dpVariables B := by
    simpa [fastDisjoint] using hd
  let a : Nat → Bool := fun v => if v ∈ dpVariables A then false else true
  have hyn : y ∉ dpVariables A := fun hm => hdis y hm hy
  refine ⟨a,?_,?_,?_⟩
  · intro c hc
    obtain ⟨l,hl,he⟩ := h0.1 c hc
    refine ⟨l,hl,?_⟩
    change (if l.1 ∈ dpVariables A then false else true) = l.2
    rw [if_pos (fast_mem_vars A c hc l hl)]
    exact he
  · intro c hc
    obtain ⟨l,hl,he⟩ := h1.2 c hc
    have hn : l.1 ∉ dpVariables A := fun hm =>
      hdis l.1 hm (fast_mem_vars B c hc l hl)
    refine ⟨l,hl,?_⟩
    change (if l.1 ∈ dpVariables A then false else true) = l.2
    rw [if_neg hn]
    exact he
  · change (if x ∈ dpVariables A then false else true) ≠
        (if y ∈ dpVariables A then false else true)
    rw [if_pos hx,if_neg hyn]
    decide

#print axioms lc_plan_exact
#print axioms lc_plan_mass
#print axioms lc_round_exact
#print axioms lc_round_mass
#print axioms lc_reduce_exact
#print axioms lc_reduce_mass
#print axioms lc_output_exact
#print axioms lc_output_mass
#print axioms lc_scan_bound
#print axioms lc_small_sound
#print axioms lc_slots_bound
#print axioms lc_output_slots
#print axioms lc_mixing_obstruction

/-- All positive and all negative triples on n distinct variables. -/
def lcDense (n : Nat) : LCFormula :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      (List.range n).flatMap fun k =>
        if i < j ∧ j < k then
          [[(i,true),(j,true),(k,true)],[(i,false),(j,false),(k,false)]]
        else []

/-- Regression cases: a split is allowed and a dense formula can stop. -/
example : lcPlan [[(0,true)],[(1,false)]] =
    [[[(0,true)]],[[(1,false)]]] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example : lcPlan (lcDense 5) = [lcDense 5] := by decide

end StructuralPNP
