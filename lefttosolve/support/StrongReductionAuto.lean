/-
  Strong reduction of CNF formulas, in pure Lean 4 (no Mathlib).

  Contents
  --------
  * `CNF`, `evalClause`, `evalFormula`
  * `strongReduce`  : fixed-point loop of tautology removal, literal
                      deduplication and unit propagation
  * `strongReduce_sat` : satisfiability is preserved
  * `strongResidual` : number of free variables after the reduction
  * `formulaBitLength` : encoded size of a formula, never increased
  * `runtimeBound` and `conditional_polynomial` : under the hypothesis
    `strongResidual F ≤ log2 (n + 2)` and a polynomial bound on the size of
    the reduced formula, the runtime bound is itself polynomial.

  No `axiom` declarations and no `sorry`.
-/

namespace StrongReduction

/-! ## 1. Literals -/

inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
  deriving DecidableEq, Repr

namespace Lit

/-- The variable a literal talks about. -/
def var (l : Lit) : Nat :=
  match l with
  | pos v => v
  | neg v => v

/-- The complementary literal. -/
def flip (l : Lit) : Lit :=
  match l with
  | pos v => neg v
  | neg v => pos v

/-- The Boolean value that makes the literal true. -/
def pol (l : Lit) : Bool :=
  match l with
  | pos _ => true
  | neg _ => false

/-- Truth value of a literal under an assignment. -/
def eval (l : Lit) (a : Nat → Bool) : Bool :=
  match l with
  | pos v => a v
  | neg v => !(a v)

theorem eval_flip (a : Nat → Bool) (l : Lit) : (flip l).eval a = !(l.eval a) := by
  cases l <;> simp [flip, eval]

theorem flip_flip (l : Lit) : flip (flip l) = l := by
  cases l <;> rfl

end Lit

/-! ## 2. Boolean helpers -/

theorem or_eq_true {p q : Bool} : (p || q) = true ↔ p = true ∨ q = true := by
  cases p <;> cases q <;> simp

theorem and_eq_true {p q : Bool} : (p && q) = true ↔ p = true ∧ q = true := by
  cases p <;> cases q <;> simp

theorem and_assoc_bool (p q r : Bool) : ((p && q) && r) = (p && (q && r)) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem true_and_bool (p : Bool) : (true && p) = p := by cases p <;> rfl

/-! ## 3. Formulas and their evaluation -/

abbrev Clause := List Lit
abbrev CNF := List Clause

/-- A clause is true when one of its literals is true. -/
def evalClause (a : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => l.eval a || evalClause a ls

/-- A formula is true when all of its clauses are true. -/
def evalFormula (a : Nat → Bool) : CNF → Bool
  | [] => true
  | c :: cs => evalClause a c && evalFormula a cs

/-- A formula is satisfiable when some assignment makes it true. -/
def Satisfiable (F : CNF) : Prop := ∃ a : Nat → Bool, evalFormula a F = true

theorem evalClause_single (a : Nat → Bool) (l : Lit) : evalClause a [l] = l.eval a := by
  simp [evalClause]

/-! ### Membership -/

/-- Membership of a literal in a clause. -/
def MemLit (x : Lit) : Clause → Prop
  | [] => False
  | y :: ys => x = y ∨ MemLit x ys

/-- Membership of a clause in a formula. -/
def MemC (c : Clause) : CNF → Prop
  | [] => False
  | d :: ds => c = d ∨ MemC c ds

/-- Membership of a literal in a list of literals. -/
def MemL (x : Lit) : List Lit → Prop
  | [] => False
  | y :: ys => x = y ∨ MemL x ys

/-! ## 4. Pointwise characterisations -/

theorem evalClause_iff (a : Nat → Bool) (c : Clause) :
    evalClause a c = true ↔ ∃ m, MemLit m c ∧ m.eval a = true := by
  induction c with
  | nil => simp [evalClause, MemLit]
  | cons l ls ih =>
      rw [evalClause, or_eq_true]
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨l, Or.inl rfl, h⟩
        · rcases ih.mp h with ⟨m, hm, hv⟩
          exact ⟨m, Or.inr hm, hv⟩
      · rintro ⟨m, hm, hv⟩
        rcases hm with hm | hm
        · exact Or.inl (by rw [← hm]; exact hv)
        · exact Or.inr (ih.mpr ⟨m, hm, hv⟩)

theorem evalFormula_iff (a : Nat → Bool) (F : CNF) :
    evalFormula a F = true ↔ ∀ c, MemC c F → evalClause a c = true := by
  induction F with
  | nil => simp [evalFormula, MemC]
  | cons c cs ih =>
      rw [evalFormula, and_eq_true]
      constructor
      · rintro ⟨h1, h2⟩ d (hd | hd)
        · rw [hd]; exact h1
        · exact (ih.mp h2) d hd
      · intro h
        exact ⟨h c (Or.inl rfl), ih.mpr (fun d hd => h d (Or.inr hd))⟩

/-- A clause in a true formula is true. -/
theorem evalClause_of_mem {a : Nat → Bool} {F : CNF} (hF : evalFormula a F = true)
    {c : Clause} (hc : MemC c F) : evalClause a c = true :=
  (evalFormula_iff a F).mp hF c hc

/-! ## 5. Literal membership test and deduplication -/

def memLit (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs => decide (x = l) || memLit l xs

theorem memLit_iff (l : Lit) (c : Clause) : memLit l c = true ↔ MemLit l c := by
  induction c with
  | nil => simp [memLit, MemLit]
  | cons x xs ih =>
      rw [memLit, or_eq_true, decide_eq_true_iff]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (ih.mp h)
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (ih.mpr h)

/-- Remove repeated occurrences of a literal from a clause. -/
def dedup : Clause → Clause
  | [] => []
  | l :: ls =>
      match memLit l ls with
      | true => dedup ls
      | false => l :: dedup ls

theorem evalClause_dedup (a : Nat → Bool) (c : Clause) :
    evalClause a (dedup c) = evalClause a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      cases hm : memLit l ls with
      | true =>
          have hmem : MemLit l ls := (memLit_iff l ls).mp hm
          simp only [dedup, hm, evalClause, ih]
          by_cases hla : l.eval a = true
          · have h2 : evalClause a ls = true :=
              (evalClause_iff a ls).mpr ⟨l, hmem, hla⟩
            simp [hla, h2]
          · simp [hla]
      | false =>
          simp only [dedup, hm, evalClause, ih]

/-! ## 6. Tautologies -/

def hasFlip (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs =>
      match decide (x = Lit.flip l) with
      | true => true
      | false => hasFlip l xs

theorem hasFlip_iff (l : Lit) (c : Clause) :
    hasFlip l c = true ↔ MemLit (Lit.flip l) c := by
  induction c with
  | nil => simp [hasFlip, MemLit]
  | cons x xs ih =>
      cases hd : decide (x = Lit.flip l) with
      | true =>
          have hxe : x = Lit.flip l := of_decide_eq_true hd
          simp only [hasFlip, hd]
          exact ⟨fun _ => Or.inl hxe.symm, fun _ => trivial⟩
      | false =>
          have hxn : ¬ (x = Lit.flip l) := of_decide_eq_false hd
          simp only [hasFlip, hd, ih]
          exact ⟨fun h => Or.inr h,
                 fun h => h.resolve_left (fun h1 => hxn h1.symm)⟩

/-- A clause is a tautology when it contains a literal and its complement. -/
def isTaut : Clause → Bool
  | [] => false
  | l :: ls =>
      match hasFlip l ls with
      | true => true
      | false => isTaut ls

theorem evalClause_of_hasFlip (a : Nat → Bool) (l : Lit) (c : Clause)
    (h : hasFlip l c = true) : (l.eval a || evalClause a c) = true := by
  have hmem : MemLit (Lit.flip l) c := (hasFlip_iff l c).mp h
  cases hla : l.eval a with
  | true => simp
  | false =>
      have h2 : evalClause a c = true :=
        (evalClause_iff a c).mpr
          ⟨Lit.flip l, hmem, by rw [Lit.eval_flip, hla]; rfl⟩
      simp [h2]

theorem evalClause_of_isTaut (a : Nat → Bool) (c : Clause) (h : isTaut c = true) :
    evalClause a c = true := by
  induction c with
  | nil => simp [isTaut] at h
  | cons l ls ih =>
      cases hf : hasFlip l ls with
      | true =>
          simp only [evalClause]
          exact evalClause_of_hasFlip a l ls hf
      | false =>
          simp only [isTaut, hf] at h
          simp only [evalClause, ih h]
          cases l.eval a <;> rfl

/-- Tautology removal plus literal deduplication. -/
def normalize : CNF → CNF
  | [] => []
  | c :: cs =>
      match isTaut c with
      | true => normalize cs
      | false => dedup c :: normalize cs

theorem evalFormula_append (a : Nat → Bool) (x y : CNF) :
    evalFormula a (x ++ y) = (evalFormula a x && evalFormula a y) := by
  induction x with
  | nil => simp [evalFormula]
  | cons c cs ih =>
      rw [List.cons_append, evalFormula, evalFormula, ih, and_assoc_bool]

theorem evalFormula_normalize (a : Nat → Bool) (F : CNF) :
    evalFormula a (normalize F) = evalFormula a F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      cases ht : isTaut c with
      | true =>
          have h1 : evalClause a c = true := evalClause_of_isTaut a c ht
          simp only [normalize, ht]
          rw [ih]
          simp only [evalFormula, h1, true_and_bool]
      | false =>
          simp only [normalize, ht, evalFormula, ih, evalClause_dedup]

theorem normalize_sat (F : CNF) : Satisfiable F ↔ Satisfiable (normalize F) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [evalFormula_normalize]; exact ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [evalFormula_normalize] at ha; exact ha⟩

/-! ## 7. Substitution of a unit literal -/

def removeLit (l : Lit) : Clause → Clause
  | [] => []
  | x :: xs =>
      match decide (x = l) with
      | true => removeLit l xs
      | false => x :: removeLit l xs

theorem MemLit.of_removeLit (l x : Lit) (c : Clause) :
    MemLit x (removeLit l c) → MemLit x c := by
  induction c with
  | nil => simp [removeLit, MemLit]
  | cons y ys ih =>
      intro h
      cases hd : decide (y = l) with
      | true =>
          simp only [removeLit, hd] at h
          exact Or.inr (ih h)
      | false =>
          simp only [removeLit, hd] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (ih h)

theorem MemLit.ne_of_removeLit (l x : Lit) (c : Clause) :
    MemLit x (removeLit l c) → x ≠ l := by
  induction c with
  | nil => simp [removeLit, MemLit]
  | cons y ys ih =>
      intro h
      cases hd : decide (y = l) with
      | true =>
          simp only [removeLit, hd] at h
          exact ih h
      | false =>
          have hyn : ¬ (y = l) := of_decide_eq_false hd
          simp only [removeLit, hd] at h
          rcases h with h | h
          · rw [h]; exact hyn
          · exact ih h

/-- Removing the literals falsified by `l.eval a = true` keeps a true clause true. -/
theorem evalClause_remove (a : Nat → Bool) (l : Lit) (hl : l.eval a = true) (c : Clause) :
    evalClause a c = true → evalClause a (removeLit (Lit.flip l) c) = true := by
  induction c with
  | nil =>
      intro h
      rw [evalClause] at h
      exact absurd h (by simp)
  | cons x xs ih =>
      intro h
      rw [evalClause] at h
      cases hx : decide (x = Lit.flip l) with
      | true =>
          have hxe : x = Lit.flip l := of_decide_eq_true hx
          simp only [removeLit, hx]
          rcases or_eq_true.mp h with h1 | h1
          · rw [hxe, Lit.eval_flip, hl] at h1
            simp at h1
          · exact ih h1
      | false =>
          simp only [removeLit, hx, evalClause]
          rcases or_eq_true.mp h with h1 | h1
          · rw [h1]; rfl
          · rw [ih h1]
            cases x.eval a <;> rfl

/-- Substitute a unit literal: drop the complementary literal everywhere. -/
def substFormula (l : Lit) : CNF → CNF
  | [] => []
  | c :: cs => removeLit (Lit.flip l) c :: substFormula l cs

theorem evalFormula_subst (a : Nat → Bool) (l : Lit) (hl : l.eval a = true) (F : CNF) :
    evalFormula a F = true → evalFormula a (substFormula l F) = true := by
  induction F with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro h
      rw [evalFormula, and_eq_true] at h
      simp only [substFormula, evalFormula, and_eq_true]
      exact ⟨evalClause_remove a l hl c h.1, ih h.2⟩

/-- Assign a value to one variable, keeping the rest. -/
def assignWith (v : Nat) (b : Bool) (a : Nat → Bool) : Nat → Bool :=
  fun w => if w = v then b else a w

theorem Lit.eval_self_assign (l : Lit) (a : Nat → Bool) :
    l.eval (assignWith l.var l.pol a) = true := by
  cases l <;> simp [eval, var, pol, assignWith]

theorem Lit.eval_assign_ne {m l : Lit} (a : Nat → Bool) (h : m.var ≠ l.var) :
    m.eval (assignWith l.var l.pol a) = m.eval a := by
  cases m <;> cases l <;> simp_all [eval, var, assignWith]

theorem evalClause_subst_rev (a : Nat → Bool) (l : Lit) (c : Clause) :
    evalClause a (removeLit (Lit.flip l) c) = true →
    evalClause (assignWith l.var l.pol a) c = true := by
  intro h
  rw [evalClause_iff] at h ⊢
  obtain ⟨m, hm, hv⟩ := h
  have hmc : MemLit m c := MemLit.of_removeLit (Lit.flip l) m c hm
  have hne : m ≠ Lit.flip l := MemLit.ne_of_removeLit (Lit.flip l) m c hm
  refine ⟨m, hmc, ?_⟩
  by_cases hvar : m.var = l.var
  · have hml : m = l := by
      cases m <;> cases l <;> simp_all [Lit.var, Lit.flip]
    rw [hml]
    exact Lit.eval_self_assign l a
  · rw [Lit.eval_assign_ne a hvar]
    exact hv

theorem evalFormula_subst_rev (a : Nat → Bool) (l : Lit) (F : CNF) :
    evalFormula a (substFormula l F) = true →
    evalFormula (assignWith l.var l.pol a) F = true := by
  induction F with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro h
      simp only [substFormula] at h
      rw [evalFormula, and_eq_true] at h
      rw [evalFormula, and_eq_true]
      exact ⟨evalClause_subst_rev a l c h.1, ih h.2⟩

/-! ## 8. Propagating every unit literal at once -/

def unitOf : Clause → List Lit
  | [l] => [l]
  | _ => []

def units : CNF → List Lit
  | [] => []
  | c :: cs => unitOf c ++ units cs

theorem MemL.append {x : Lit} {u v : List Lit} :
    MemL x (u ++ v) ↔ MemL x u ∨ MemL x v := by
  induction u with
  | nil => simp [MemL]
  | cons y ys ih =>
      simp only [List.cons_append, MemL, ih]
      exact or_assoc.symm

theorem unitOf_spec {l : Lit} {c : Clause} (h : MemL l (unitOf c)) : c = [l] := by
  cases c with
  | nil => simp [unitOf, MemL] at h
  | cons x xs =>
      cases xs with
      | nil =>
          simp only [unitOf, MemL] at h
          rcases h with h | h
          · rw [h]
          · exact absurd h (by simp)
      | cons y ys => simp [unitOf, MemL] at h

theorem units_mem {l : Lit} {F : CNF} (h : MemL l (units F)) : MemC [l] F := by
  induction F with
  | nil => simp [units, MemL] at h
  | cons c cs ih =>
      rw [units, MemL.append] at h
      rcases h with h | h
      · exact Or.inl (unitOf_spec h).symm
      · exact Or.inr (ih h)

/-- A unit clause of a true formula has a true literal. -/
theorem unit_eval {a : Nat → Bool} {F : CNF} (hF : evalFormula a F = true)
    {l : Lit} (hl : MemL l (units F)) : l.eval a = true := by
  have hc : MemC [l] F := units_mem hl
  have h1 : evalClause a [l] = true := evalClause_of_mem hF hc
  rw [evalClause_single] at h1
  exact h1

def substAllAux : List Lit → CNF → CNF
  | [], F => F
  | l :: ls, F => substAllAux ls (substFormula l F)

def substAll (F : CNF) : CNF := substAllAux (units F) F

theorem substAllAux_fwd (us : List Lit) (F : CNF) (a : Nat → Bool)
    (hF : evalFormula a F = true) (hu : ∀ l, MemL l us → l.eval a = true) :
    evalFormula a (substAllAux us F) = true := by
  induction us generalizing F with
  | nil => exact hF
  | cons l ls ih =>
      exact ih (substFormula l F)
        (evalFormula_subst a l (hu l (Or.inl rfl)) F hF)
        (fun l' h' => hu l' (Or.inr h'))

theorem substAllAux_bwd (us : List Lit) (F : CNF) :
    Satisfiable (substAllAux us F) → Satisfiable F := by
  induction us generalizing F with
  | nil => exact id
  | cons l ls ih =>
      rintro ⟨a, ha⟩
      obtain ⟨a', ha'⟩ := ih (substFormula l F) ⟨a, ha⟩
      exact ⟨assignWith l.var l.pol a', evalFormula_subst_rev a' l F ha'⟩

theorem substAll_sat (F : CNF) : Satisfiable F ↔ Satisfiable (substAll F) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, substAllAux_fwd (units F) F a ha (fun l hl => unit_eval ha hl)⟩
  · rintro ⟨a, ha⟩
    exact substAllAux_bwd (units F) F ⟨a, ha⟩

/-! ## 9. The reduction step and its fixed point loop -/

/-- One reduction round: normalize, then propagate all unit literals. -/
def step (F : CNF) : CNF := substAll (normalize F)

theorem step_sat (F : CNF) : Satisfiable F ↔ Satisfiable (step F) := by
  constructor
  · intro h
    exact (substAll_sat (normalize F)).mp ((normalize_sat F).mp h)
  · intro h
    exact (normalize_sat F).mpr ((substAll_sat (normalize F)).mpr h)

/-- Total number of literal occurrences; the loop measure. -/
def totalLits : CNF → Nat
  | [] => 0
  | c :: cs => c.length + totalLits cs

/-- Does one more round make the formula smaller? -/
def improves (F : CNF) : Bool := decide (totalLits (step F) < totalLits F)

/-- Iterate `step` while the formula keeps getting smaller. -/
def loop : Nat → CNF → CNF
  | 0, F => F
  | n + 1, F =>
      match improves F with
      | true => loop n (step F)
      | false => step F

/-- Strong reduction: run to the fixed point of `step`. -/
def strongReduce (F : CNF) : CNF := loop (totalLits F + 1) F

theorem loop_sat (n : Nat) (F : CNF) : Satisfiable F ↔ Satisfiable (loop n F) := by
  induction n generalizing F with
  | zero => exact Iff.rfl
  | succ k ih =>
      cases h : improves F with
      | true =>
          simp only [loop, h]
          exact (step_sat F).trans (ih (step F))
      | false =>
          simp only [loop, h]
          exact step_sat F

/-- Satisfiability is preserved by the strong reduction. -/
theorem strongReduce_sat (F : CNF) : Satisfiable F ↔ Satisfiable (strongReduce F) :=
  loop_sat _ F

theorem strongReduce_sound (F : CNF) : Satisfiable F → Satisfiable (strongReduce F) :=
  fun h => (strongReduce_sat F).mp h

theorem strongReduce_complete (F : CNF) : Satisfiable (strongReduce F) → Satisfiable F :=
  fun h => (strongReduce_sat F).mpr h

/-! ## 10. Free variables of the reduced formula -/

def clauseVars : Clause → List Nat
  | [] => []
  | l :: ls => l.var :: clauseVars ls

def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs =>
      match decide (x = v) with
      | true => x :: xs
      | false => x :: insertVar v xs

def varsOf : CNF → List Nat
  | [] => []
  | c :: cs => (clauseVars c).foldl (fun acc v => insertVar v acc) (varsOf cs)

/-- Number of free variables remaining after the strong reduction. -/
def strongResidual (F : CNF) : Nat := (varsOf (strongReduce F)).length

/-! ## 11. Encoded size -/

def clauseBitLength (c : Clause) : Nat := c.length + 1

def formulaBitLength : CNF → Nat
  | [] => 0
  | c :: cs => clauseBitLength c + formulaBitLength cs

theorem formulaBitLength_append (x y : CNF) :
    formulaBitLength (x ++ y) = formulaBitLength x + formulaBitLength y := by
  induction x with
  | nil => simp [formulaBitLength]
  | cons c cs ih =>
      rw [List.cons_append, formulaBitLength, formulaBitLength, ih, Nat.add_assoc]

theorem dedup_length_le (c : Clause) : (dedup c).length ≤ c.length := by
  induction c with
  | nil => simp [dedup]
  | cons l ls ih =>
      cases hm : memLit l ls with
      | true =>
          simp only [dedup, hm, List.length_cons]
          omega
      | false =>
          simp only [dedup, hm, List.length_cons]
          omega

theorem removeLit_length_le (l : Lit) (c : Clause) :
    (removeLit l c).length ≤ c.length := by
  induction c with
  | nil => simp [removeLit]
  | cons x xs ih =>
      cases hd : decide (x = l) with
      | true =>
          simp only [removeLit, hd, List.length_cons]
          omega
      | false =>
          simp only [removeLit, hd, List.length_cons]
          omega

theorem formulaBitLength_normalize_le (F : CNF) :
    formulaBitLength (normalize F) ≤ formulaBitLength F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
      cases ht : isTaut c with
      | true =>
          simp only [normalize, ht, formulaBitLength]
          simp only [clauseBitLength]
          omega
      | false =>
          simp only [normalize, ht, formulaBitLength]
          simp only [clauseBitLength]
          have hd := dedup_length_le c
          omega

theorem formulaBitLength_subst_le (l : Lit) (F : CNF) :
    formulaBitLength (substFormula l F) ≤ formulaBitLength F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
      simp only [substFormula, formulaBitLength, clauseBitLength]
      have hr := removeLit_length_le (Lit.flip l) c
      omega

theorem formulaBitLength_substAllAux_le (us : List Lit) (F : CNF) :
    formulaBitLength (substAllAux us F) ≤ formulaBitLength F := by
  induction us generalizing F with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
      exact Nat.le_trans (ih (substFormula l F)) (formulaBitLength_subst_le l F)

theorem formulaBitLength_step_le (F : CNF) :
    formulaBitLength (step F) ≤ formulaBitLength F :=
  Nat.le_trans (formulaBitLength_substAllAux_le (units (normalize F)) (normalize F))
    (formulaBitLength_normalize_le F)

theorem formulaBitLength_loop_le (n : Nat) (F : CNF) :
    formulaBitLength (loop n F) ≤ formulaBitLength F := by
  induction n generalizing F with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      cases h : improves F with
      | true =>
          simp only [loop, h]
          exact Nat.le_trans (ih (step F)) (formulaBitLength_step_le F)
      | false =>
          simp only [loop, h]
          exact formulaBitLength_step_le F

/-- The reduced formula is never longer than the original one. -/
theorem formulaBitLength_strongReduce_le (F : CNF) :
    formulaBitLength (strongReduce F) ≤ formulaBitLength F :=
  formulaBitLength_loop_le _ F

/-! ## 12. The runtime bound -/

/-- `C * (len + 1)^d + A * 2^k`, the cost of a polynomial pre-processing pass
    followed by a search over `k` residual free variables. -/
def runtimeBound (C A d len k : Nat) : Nat := C * (len + 1) ^ d + A * 2 ^ k

theorem pow_le_pow_base {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl _
  | k + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_base h k) h

theorem one_le_pow {a : Nat} (h : 1 ≤ a) (k : Nat) : 1 ≤ a ^ k := by
  have h1 : 1 ^ k ≤ a ^ k := pow_le_pow_base h k
  rwa [Nat.one_pow] at h1

theorem le_pow_succ_self {a : Nat} (h : 1 ≤ a) : ∀ k : Nat, a ≤ a ^ (k + 1)
  | 0 => by rw [Nat.pow_one] <;> exact Nat.le_refl a
  | k + 1 => by
      have ih := le_pow_succ_self h k
      have hstep : a ^ (k + 1) ≤ a ^ (k + 1) * a := by
        calc a ^ (k + 1) = a ^ (k + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ a ^ (k + 1) * a := Nat.mul_le_mul_left _ h
      have hstep2 : a ^ (k + 1) * a = a ^ (k + 1 + 1) := (Nat.pow_succ _ _).symm
      have hstep3 : a ^ (k + 1) ≤ a ^ (k + 1 + 1) := by rw [← hstep2]; exact hstep
      exact Nat.le_trans ih hstep3

/-- If `k` is at most the binary logarithm, then `2^k` is at most the input. -/
theorem pow_two_le_of_le_log2 {m k : Nat} (hm : m ≠ 0) (h : k ≤ Nat.log2 m) :
    2 ^ k ≤ m :=
  (Nat.le_log2 hm).mp h

/--
  **Conditional polynomial theorem.**
  Assume the strong reduction leaves at most `log2 (n + 2)` free variables
  (`h_bound`) and that the encoded size of the reduced formula is bounded by
  `(n + 1)^d` (`h_size`).  Then the full runtime bound is bounded by a single
  monomial in the input size `n`.
-/
theorem conditional_polynomial (n : Nat) (F : CNF) (C A d : Nat)
    (h_bound : strongResidual F ≤ Nat.log2 (n + 2))
    (h_size : formulaBitLength (strongReduce F) ≤ (n + 1) ^ d) :
    ∃ (c : Nat) (deg : Nat),
      runtimeBound C A d (formulaBitLength (strongReduce F)) (strongResidual F)
        ≤ c * (n + 1) ^ deg := by
  have hm : n + 2 ≠ 0 := by omega
  have h2k : 2 ^ strongResidual F ≤ n + 2 := pow_two_le_of_le_log2 hm h_bound
  have hB : 1 ≤ n + 1 := by omega
  have hBd : 1 ≤ (n + 1) ^ d := one_le_pow hB d
  have hlen : formulaBitLength (strongReduce F) + 1 ≤ 2 * (n + 1) ^ d := by omega
  have h1a : (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ 2 ^ d * ((n + 1) ^ d) ^ d := by
    have h := pow_le_pow_base hlen d
    rwa [Nat.mul_pow] at h
  have h1 : (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ 2 ^ d * (n + 1) ^ (d * d) := by
    have e : ((n + 1) ^ d) ^ d = (n + 1) ^ (d * d) := (Nat.pow_mul (n + 1) d d).symm
    rw [← e]
    exact h1a
  have h2 : C * (formulaBitLength (strongReduce F) + 1) ^ d
      ≤ C * (2 ^ d * (n + 1) ^ (d * d)) :=
    Nat.mul_le_mul_left C h1
  have h3 : A * 2 ^ strongResidual F ≤ 2 * A * (n + 1) := by
    have hA1 : A * 2 ^ strongResidual F ≤ A * (n + 2) := Nat.mul_le_mul_left A h2k
    have hA2 : A * (n + 2) ≤ A * (2 * (n + 1)) :=
      Nat.mul_le_mul_left A (by omega)
    have hA3 : A * (2 * (n + 1)) = 2 * A * (n + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm A 2]
    calc A * 2 ^ strongResidual F ≤ A * (n + 2) := hA1
      _ ≤ A * (2 * (n + 1)) := hA2
      _ = 2 * A * (n + 1) := hA3
  have h4 : C * (2 ^ d * (n + 1) ^ (d * d))
      ≤ (C * 2 ^ d) * (n + 1) ^ (d * d + 1) := by
    have hXB : (n + 1) ^ (d * d) ≤ (n + 1) ^ (d * d) * (n + 1) := by
      calc (n + 1) ^ (d * d) = (n + 1) ^ (d * d) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + 1) ^ (d * d) * (n + 1) := Nat.mul_le_mul_left _ hB
    calc C * (2 ^ d * (n + 1) ^ (d * d))
        = (C * 2 ^ d) * (n + 1) ^ (d * d) := by rw [Nat.mul_assoc]
      _ ≤ (C * 2 ^ d) * ((n + 1) ^ (d * d) * (n + 1)) :=
          Nat.mul_le_mul_left _ hXB
      _ = (C * 2 ^ d) * (n + 1) ^ (d * d + 1) := by rw [Nat.pow_succ]
  have h5 : 2 * A * (n + 1) ≤ (2 * A) * (n + 1) ^ (d * d + 1) := by
    have hBle : n + 1 ≤ (n + 1) ^ (d * d + 1) := le_pow_succ_self hB (d * d)
    exact Nat.mul_le_mul_left (2 * A) hBle
  refine ⟨C * 2 ^ d + 2 * A, d * d + 1, ?_⟩
  calc runtimeBound C A d (formulaBitLength (strongReduce F)) (strongResidual F)
      = C * (formulaBitLength (strongReduce F) + 1) ^ d + A * 2 ^ strongResidual F :=
        rfl
    _ ≤ C * (2 ^ d * (n + 1) ^ (d * d)) + (2 * A) * (n + 1) :=
        Nat.add_le_add h2 h3
    _ ≤ (C * 2 ^ d) * (n + 1) ^ (d * d + 1)
          + (2 * A) * (n + 1) ^ (d * d + 1) := Nat.add_le_add h4 h5
    _ = (C * 2 ^ d + 2 * A) * (n + 1) ^ (d * d + 1) := by rw [Nat.add_mul]

/-! ## 13. Concrete examples -/

/-- A tautology `(x ∨ ¬x)` and a duplicated literal. -/
def example1 : CNF := [[Lit.pos 0, Lit.neg 0], [Lit.pos 1, Lit.pos 1]]

/-- Unit propagation: `x`, `¬x ∨ y`, `¬y ∨ ¬y`. -/
def example2 : CNF := [[Lit.pos 0], [Lit.neg 0, Lit.pos 1], [Lit.neg 1, Lit.neg 1]]

/-- A satisfiable formula with a unit clause. -/
def example3 : CNF := [[Lit.pos 0, Lit.pos 1], [Lit.neg 1]]

#eval normalize example1
#eval strongReduce example1
#eval strongReduce example2
#eval strongReduce example3
#eval evalFormula (fun _ => true) example1
#eval formulaBitLength example2
#eval formulaBitLength (strongReduce example2)
#eval strongResidual example2
#eval runtimeBound 2 3 2 10 4

/-! ## 14. Axiom check -/

#print axioms strongReduce_sat
#print axioms conditional_polynomial
#print axioms formulaBitLength_strongReduce_le

/-! ## 15. Empty clauses -/

/-- A formula made of `n` empty clauses. -/
def empties : Nat → CNF
  | 0 => []
  | n + 1 => [] :: empties n

theorem totalLits_empties (n : Nat) : totalLits (empties n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, totalLits, ih]

theorem formulaBitLength_empties (n : Nat) : formulaBitLength (empties n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show 1 + formulaBitLength (empties k) = k + 1
      rw [ih]
      omega

theorem varsOf_empties (n : Nat) : varsOf (empties n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, varsOf, clauseVars, ih]

theorem normalize_empties (n : Nat) : normalize (empties n) = empties n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, normalize, isTaut, dedup, ih]

theorem units_empties (n : Nat) : units (empties n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, units, unitOf, ih]

theorem substFormula_empties (l : Lit) (n : Nat) : substFormula l (empties n) = empties n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [empties, substFormula, removeLit, ih]

theorem step_empties (n : Nat) : step (empties n) = empties n := by
  simp [step, substAll, normalize_empties, units_empties, substAllAux]

theorem improves_empties (n : Nat) : improves (empties n) = false := by
  simp [improves, step_empties, totalLits_empties]

theorem loop_empties (j n : Nat) : loop j (empties n) = empties n := by
  induction j with
  | zero => rfl
  | succ k ih => simp [loop, improves_empties, step_empties]

theorem empties_append_empties (a b : Nat) : empties a ++ empties b = empties (a + b) := by
  induction a with
  | zero => simp [empties]
  | succ k ih => simp [empties, ih, Nat.succ_add]

/-! ## 16. Append lemmas and inert empty prefixes -/

theorem totalLits_append (x y : CNF) : totalLits (x ++ y) = totalLits x + totalLits y := by
  induction x with
  | nil => simp [totalLits]
  | cons c cs ih => simp [totalLits, ih, Nat.add_assoc]

theorem units_append (x y : CNF) : units (x ++ y) = units x ++ units y := by
  induction x with
  | nil => simp [units]
  | cons c cs ih => simp [units, ih, List.append_assoc]

theorem normalize_append (x y : CNF) : normalize (x ++ y) = normalize x ++ normalize y := by
  induction x with
  | nil => simp [normalize]
  | cons c cs ih =>
      cases ht : isTaut c with
      | true => simp [normalize, ht, ih]
      | false => simp [normalize, ht, ih]

theorem substFormula_append (l : Lit) (x y : CNF) :
    substFormula l (x ++ y) = substFormula l x ++ substFormula l y := by
  induction x with
  | nil => simp [substFormula]
  | cons c cs ih => simp [substFormula, ih]

theorem substAllAux_append (us : List Lit) (x y : CNF) :
    substAllAux us (x ++ y) = substAllAux us x ++ substAllAux us y := by
  induction us generalizing x y with
  | nil => simp [substAllAux]
  | cons l ls ih =>
      simp only [substAllAux, substFormula_append]
      exact ih (substFormula l x) (substFormula l y)

theorem substAllAux_empties (us : List Lit) (k : Nat) : substAllAux us (empties k) = empties k := by
  induction us with
  | nil => rfl
  | cons l ls ih => simp [substAllAux, substFormula_empties, ih]

theorem normalize_empties_append (k : Nat) (x : CNF) :
    normalize (empties k ++ x) = empties k ++ normalize x := by
  rw [normalize_append, normalize_empties]

theorem units_empties_append (k : Nat) (x : CNF) : units (empties k ++ x) = units x := by
  rw [units_append, units_empties, List.nil_append]

theorem totalLits_empties_append (k : Nat) (x : CNF) :
    totalLits (empties k ++ x) = totalLits x := by
  rw [totalLits_append, totalLits_empties, Nat.zero_add]

theorem substFormula_empties_append (l : Lit) (k : Nat) (x : CNF) :
    substFormula l (empties k ++ x) = empties k ++ substFormula l x := by
  rw [substFormula_append, substFormula_empties]

theorem substAllAux_empties_append (us : List Lit) (k : Nat) (x : CNF) :
    substAllAux us (empties k ++ x) = empties k ++ substAllAux us x := by
  rw [substAllAux_append, substAllAux_empties]

theorem step_empties_append (k : Nat) (x : CNF) : step (empties k ++ x) = empties k ++ step x := by
  simp only [step, normalize_empties_append, units_empties_append, substAll,
    substAllAux_empties_append]

theorem improves_empties_append (k : Nat) (x : CNF) : improves (empties k ++ x) = improves x := by
  simp [improves, step_empties_append, totalLits_empties_append]

theorem loop_empties_prefix (t : Nat) : ∀ (k : Nat) (x : CNF),
    loop t (empties k ++ x) = empties k ++ loop t x := by
  induction t with
  | zero => intro k x; rfl
  | succ j ih =>
      intro k x
      cases hv : improves x with
      | true => simp [loop, improves_empties_append, hv, step_empties_append, ih]
      | false => simp [loop, improves_empties_append, hv, step_empties_append]

/-! ## 17. Small arithmetic and literal facts -/

theorem decide_true_of {p : Prop} [Decidable p] (h : p) : decide p = true := by
  cases hd : decide p with
  | false => exact absurd h (of_decide_eq_false hd)
  | true => rfl

theorem decide_false_of_not {p : Prop} [Decidable p] (h : ¬p) : decide p = false := by
  cases hd : decide p with
  | false => rfl
  | true => exact absurd (of_decide_eq_true hd) h

theorem pos_succ_ne_self (r : Nat) : Lit.pos (r + 1) ≠ Lit.pos r := by
  intro h
  have h2 : (Lit.pos (r + 1)).var = (Lit.pos r).var := congrArg Lit.var h
  simp [Lit.var] at h2

theorem neg_succ_ne_self (r : Nat) : Lit.neg (r + 1) ≠ Lit.neg r := by
  intro h
  have h2 : (Lit.neg (r + 1)).var = (Lit.neg r).var := congrArg Lit.var h
  simp [Lit.var] at h2

theorem decide_pos_succ_ne_self (r : Nat) :
    decide (Lit.pos (r + 1) = Lit.pos r) = false :=
  decide_false_of_not (pos_succ_ne_self r)

theorem decide_neg_succ_ne_self (r : Nat) :
    decide (Lit.neg (r + 1) = Lit.neg r) = false :=
  decide_false_of_not (neg_succ_ne_self r)

theorem pow_le_pow_of_le_exp {a : Nat} (ha : 1 ≤ a) {k n : Nat} (h : k ≤ n) : a ^ k ≤ a ^ n := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      exact Nat.le_refl _
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · have hkm : k ≤ m := by omega
        have h1 : a ^ k ≤ a ^ m := ih hkm
        have h2 : a ^ m ≤ a ^ (m + 1) := by
          rw [Nat.pow_succ]
          calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
            _ ≤ a ^ m * a := Nat.mul_le_mul_left _ ha
        exact Nat.le_trans h1 h2
      · have hk : k = m + 1 := by omega
        subst hk
        exact Nat.le_refl _

/-! ## 18. The unit-propagation ladder -/

/-- The links of the ladder: link `r` is the pair of clauses
    `(¬x_r ∨ x_{r+1})`, `(¬x_r ∨ ¬x_{r+1})`. -/
def chainTail : Nat → Nat → CNF
  | _, 0 => []
  | r, m + 1 =>
      [Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: chainTail (r + 1) m

/-- A state of the ladder reduction: the two live units of variable `r`
    followed by `m` links still to be consumed. -/
def ladder (r m : Nat) : CNF := [Lit.pos r] :: [Lit.neg r] :: chainTail r m

theorem totalLits_chainTail (r m : Nat) : totalLits (chainTail r m) = 4 * m := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih =>
      have h : totalLits (chainTail (r + 1) k) = 4 * k := ih (r + 1)
      show 2 + (2 + totalLits (chainTail (r + 1) k)) = 4 * (k + 1)
      rw [h]
      omega

theorem totalLits_ladder (r m : Nat) : totalLits (ladder r m) = 4 * m + 2 := by
  have h : totalLits (chainTail r m) = 4 * m := totalLits_chainTail r m
  show 1 + (1 + totalLits (chainTail r m)) = 4 * m + 2
  rw [h]
  omega

theorem isTaut_link_pos (r : Nat) : isTaut [Lit.neg r, Lit.pos (r + 1)] = false := by
  simp [isTaut, hasFlip, Lit.flip]

theorem isTaut_link_neg (r : Nat) : isTaut [Lit.neg r, Lit.neg (r + 1)] = false := by
  simp [isTaut, hasFlip, Lit.flip]

theorem dedup_link_pos (r : Nat) :
    dedup [Lit.neg r, Lit.pos (r + 1)] = [Lit.neg r, Lit.pos (r + 1)] := by
  simp [dedup, memLit]

theorem dedup_link_neg (r : Nat) :
    dedup [Lit.neg r, Lit.neg (r + 1)] = [Lit.neg r, Lit.neg (r + 1)] := by
  simp [dedup, memLit]

theorem normalize_link (r : Nat) (rest : CNF) :
    normalize ([Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: rest)
      = [Lit.neg r, Lit.pos (r + 1)] :: [Lit.neg r, Lit.neg (r + 1)] :: normalize rest := by
  simp [normalize, isTaut_link_pos, isTaut_link_neg, dedup_link_pos, dedup_link_neg]

theorem normalize_chainTail (r m : Nat) : normalize (chainTail r m) = chainTail r m := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih => simp [chainTail, normalize_link, ih]

theorem normalize_unit_head (l : Lit) (rest : CNF) :
    normalize ([l] :: rest) = [l] :: normalize rest := by
  simp [normalize, isTaut, hasFlip, dedup, memLit]

theorem normalize_ladder (r m : Nat) : normalize (ladder r m) = ladder r m := by
  rw [ladder, normalize_unit_head, normalize_unit_head, normalize_chainTail]

theorem units_chainTail (r m : Nat) : units (chainTail r m) = [] := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih => simp [chainTail, units, unitOf, ih]

theorem units_ladder (r m : Nat) : units (ladder r m) = [Lit.pos r, Lit.neg r] := by
  rw [ladder]
  have h1 : units ([Lit.pos r] :: [Lit.neg r] :: chainTail r m)
      = unitOf [Lit.pos r] ++ (unitOf [Lit.neg r] ++ units (chainTail r m)) := rfl
  rw [h1, units_chainTail]
  rfl

theorem flip_var (l : Lit) : (Lit.flip l).var = l.var := by
  cases l <;> rfl

theorem removeLit_of_var_ne {l : Lit} {c : Clause}
    (h : ∀ x, MemLit x c → x.var ≠ l.var) : removeLit l c = c := by
  induction c with
  | nil => rfl
  | cons y ys ih =>
      have hy : y ≠ l := by
        intro hh
        exact h y (Or.inl rfl) (by rw [hh])
      have hd : decide (y = l) = false := decide_false_of_not hy
      simp only [removeLit, hd]
      rw [ih (fun x hx => h x (Or.inr hx))]

theorem substFormula_of_var_ne {l : Lit} {G : CNF}
    (h : ∀ c, MemC c G → ∀ x, MemLit x c → x.var ≠ l.var) : substFormula l G = G := by
  induction G with
  | nil => rfl
  | cons c cs ih =>
      have hc : removeLit (Lit.flip l) c = c := by
        apply removeLit_of_var_ne
        intro x hx
        rw [flip_var]
        exact h c (Or.inl rfl) x hx
      have hcs : substFormula l cs = cs := ih (fun d hd => h d (Or.inr hd))
      simp only [substFormula, hc, hcs]

theorem chainTail_var (s m : Nat) :
    ∀ (c : Clause), MemC c (chainTail s m) → ∀ x, MemLit x c → s ≤ x.var := by
  induction m generalizing s with
  | zero =>
      intro c hc
      simp [chainTail, MemC] at hc
  | succ k ih =>
      intro c hc x hx
      simp only [chainTail, MemC] at hc
      rcases hc with rfl | rfl | hc
      · simp only [MemLit, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.le_refl s
        · have hv : (Lit.pos (s + 1)).var = s + 1 := rfl
          rw [hv]
          omega
      · simp only [MemLit, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.le_refl s
        · have hv : (Lit.neg (s + 1)).var = s + 1 := rfl
          rw [hv]
          omega
      · have h2 : s + 1 ≤ x.var := ih (s + 1) c hc x hx
        omega

theorem substFormula_chainTail (l : Lit) (m : Nat) :
    substFormula l (chainTail (l.var + 1) m) = chainTail (l.var + 1) m := by
  apply substFormula_of_var_ne
  intro c hc x hx
  have h1 : l.var + 1 ≤ x.var := chainTail_var (l.var + 1) m c hc x hx
  omega

theorem substFormula_chainTail_pos (r m : Nat) :
    substFormula (Lit.pos r) (chainTail (r + 1) m) = chainTail (r + 1) m := by
  have h := substFormula_chainTail (Lit.pos r) m
  simpa [Lit.var] using h

theorem substFormula_chainTail_neg (r m : Nat) :
    substFormula (Lit.neg r) (chainTail (r + 1) m) = chainTail (r + 1) m := by
  have h := substFormula_chainTail (Lit.neg r) m
  simpa [Lit.var] using h

theorem removeLit_neg_pos (r : Nat) : removeLit (Lit.neg r) [Lit.pos r] = [Lit.pos r] := by
  simp [removeLit]

theorem removeLit_neg_neg (r : Nat) : removeLit (Lit.neg r) [Lit.neg r] = [] := by
  simp [removeLit]

theorem removeLit_neg_link_pos (r : Nat) :
    removeLit (Lit.neg r) [Lit.neg r, Lit.pos (r + 1)] = [Lit.pos (r + 1)] := by
  simp [removeLit]

theorem removeLit_neg_link_neg (r : Nat) :
    removeLit (Lit.neg r) [Lit.neg r, Lit.neg (r + 1)] = [Lit.neg (r + 1)] := by
  simp [removeLit]

theorem removeLit_pos_pos (r : Nat) : removeLit (Lit.pos r) [Lit.pos r] = [] := by
  simp [removeLit]

theorem removeLit_pos_pos_succ (r : Nat) :
    removeLit (Lit.pos r) [Lit.pos (r + 1)] = [Lit.pos (r + 1)] := by
  simp [removeLit]

theorem removeLit_pos_neg_succ (r : Nat) :
    removeLit (Lit.pos r) [Lit.neg (r + 1)] = [Lit.neg (r + 1)] := by
  simp [removeLit]

theorem subst_ladder_pos (r m : Nat) :
    substFormula (Lit.pos r) (ladder r (m + 1))
      = [Lit.pos r] :: [] :: [Lit.pos (r + 1)] :: [Lit.neg (r + 1)] :: chainTail (r + 1) m := by
  simp only [ladder, chainTail, substFormula, Lit.flip,
    removeLit_neg_pos, removeLit_neg_neg, removeLit_neg_link_pos, removeLit_neg_link_neg,
    substFormula_chainTail_pos]

theorem subst_ladder_neg (r m : Nat) :
    substFormula (Lit.neg r)
        ([Lit.pos r] :: [] :: [Lit.pos (r + 1)] :: [Lit.neg (r + 1)] :: chainTail (r + 1) m)
      = empties 2 ++ ladder (r + 1) m := by
  simp only [ladder, empties, substFormula, Lit.flip,
    removeLit_pos_pos, removeLit_pos_pos_succ, removeLit_pos_neg_succ,
    substFormula_chainTail_neg]
  rfl

theorem step_ladder_succ (r m : Nat) :
    step (ladder r (m + 1)) = empties 2 ++ ladder (r + 1) m := by
  have h1 : step (ladder r (m + 1))
      = substFormula (Lit.neg r) (substFormula (Lit.pos r) (ladder r (m + 1))) := by
    simp [step, substAll, normalize_ladder, units_ladder, substAllAux]
  rw [h1, subst_ladder_pos, subst_ladder_neg]

theorem subst_ladder_zero (r : Nat) :
    substFormula (Lit.pos r) (ladder r 0) = [[Lit.pos r], []] := by
  simp only [ladder, chainTail, substFormula, Lit.flip, removeLit_neg_pos, removeLit_neg_neg]

theorem subst_ladder_zero_neg (r : Nat) :
    substFormula (Lit.neg r) ([[Lit.pos r], []]) = empties 2 := by
  simp [substFormula, Lit.flip, removeLit, empties]

theorem step_ladder_zero (r : Nat) : step (ladder r 0) = empties 2 := by
  have h1 : step (ladder r 0)
      = substFormula (Lit.neg r) (substFormula (Lit.pos r) (ladder r 0)) := by
    simp [step, substAll, normalize_ladder, units_ladder, substAllAux]
  rw [h1, subst_ladder_zero, subst_ladder_zero_neg]

theorem improves_ladder_succ (r m : Nat) : improves (ladder r (m + 1)) = true := by
  have h1 : totalLits (step (ladder r (m + 1))) = 4 * m + 2 := by
    rw [step_ladder_succ, totalLits_empties_append, totalLits_ladder]
  rw [improves, h1, totalLits_ladder]
  rw [decide_true_of (by omega : 4 * m + 2 < 4 * (m + 1) + 2)]

theorem improves_ladder_zero (r : Nat) : improves (ladder r 0) = true := by
  have h1 : totalLits (step (ladder r 0)) = 0 := by
    rw [step_ladder_zero, totalLits_empties]
  rw [improves, h1, totalLits_ladder]
  rw [decide_true_of (by omega : 0 < 4 * 0 + 2)]

theorem loop_of_improves (t : Nat) (X : CNF) (h : improves X = true) :
    loop (Nat.succ t) X = loop t (step X) := by
  simp [loop, h]

theorem loop_ladder (m r j : Nat) :
    loop (Nat.succ (m + j)) (ladder r m) = empties (2 * m + 2) := by
  induction m generalizing r j with
  | zero =>
      rw [Nat.zero_add]
      rw [loop_of_improves j (ladder r 0) (improves_ladder_zero r)]
      rw [step_ladder_zero]
      exact loop_empties j 2
  | succ m ih =>
      rw [show Nat.succ ((m + 1) + j) = Nat.succ (Nat.succ (m + j)) from by omega]
      rw [loop_of_improves (Nat.succ (m + j)) (ladder r (m + 1)) (improves_ladder_succ r m)]
      rw [step_ladder_succ]
      rw [loop_empties_prefix]
      rw [ih (r + 1) j]
      rw [empties_append_empties]
      congr 1
      omega

theorem strongReduce_ladder (K : Nat) : strongReduce (ladder 0 K) = empties (2 * K + 2) := by
  show loop (totalLits (ladder 0 K) + 1) (ladder 0 K) = empties (2 * K + 2)
  rw [totalLits_ladder]
  rw [show 4 * K + 2 + 1 = Nat.succ (K + (3 * K + 2)) from by omega]
  exact loop_ladder K 0 (3 * K + 2)

theorem strongReduce_nil : strongReduce ([] : CNF) = [] := by decide

/-- The ladder family: `unitChainCNF n` is a refutation ladder on the variables
    `0, …, n` that unit propagation collapses completely. -/
def unitChainCNF : Nat → CNF
  | 0 => []
  | n + 1 => ladder 0 (n + 1)

theorem strongReduce_unitChain_succ (n : Nat) :
    strongReduce (unitChainCNF (n + 1)) = empties (2 * (n + 1) + 2) := by
  rw [unitChainCNF, strongReduce_ladder]

theorem strongReduce_unitChain_zero : strongReduce (unitChainCNF 0) = [] := by
  show strongReduce ([] : CNF) = []
  exact strongReduce_nil

theorem unitChain_residual_eq (n : Nat) : strongResidual (unitChainCNF n) = 0 := by
  cases n with
  | zero =>
      have h : strongReduce (unitChainCNF 0) = ([] : CNF) := strongReduce_unitChain_zero
      simp [strongResidual, h, varsOf]
  | succ k =>
      have h : strongReduce (unitChainCNF (k + 1)) = empties (2 * (k + 1) + 2) :=
        strongReduce_unitChain_succ k
      simp [strongResidual, h, varsOf_empties]

theorem unitChain_residual_le (n : Nat) :
    strongResidual (unitChainCNF n) ≤ Nat.log2 (n + 2) := by
  rw [unitChain_residual_eq n]
  exact Nat.zero_le _

theorem unitChain_size_le (n : Nat) :
    formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ 2 := by
  cases n with
  | zero =>
      have h : strongReduce (unitChainCNF 0) = ([] : CNF) := strongReduce_unitChain_zero
      rw [h]
      simp [formulaBitLength]
  | succ k =>
      have h : strongReduce (unitChainCNF (k + 1)) = empties (2 * (k + 1) + 2) :=
        strongReduce_unitChain_succ k
      rw [h, formulaBitLength_empties]
      show 2 * (k + 1) + 2 ≤ (k + 2) ^ 2
      have h1 : 2 * (k + 1) + 2 ≤ 2 * (k + 2) := by omega
      have h2 : 2 * (k + 2) ≤ (k + 2) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_le_mul_right (k + 2) (by omega : 2 ≤ k + 2)
      exact Nat.le_trans h1 h2

/--
  **Unconditional polynomial theorem for the ladder family.**
  No hypothesis at all: the residual-variable bound and the size bound are
  proved outright for `unitChainCNF n`, so `conditional_polynomial` closes.
-/
theorem unitChain_unconditional_poly (n C A d : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A d
          (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n))
        ≤ c * (n + 1) ^ deg := by
  have hB : 1 ≤ formulaBitLength (strongReduce (unitChainCNF n)) + 1 := by omega
  have hmono :
      runtimeBound C A d (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n))
        ≤ runtimeBound C A (max d 2) (formulaBitLength (strongReduce (unitChainCNF n)))
          (strongResidual (unitChainCNF n)) := by
    show C * (formulaBitLength (strongReduce (unitChainCNF n)) + 1) ^ d
          + A * 2 ^ strongResidual (unitChainCNF n)
        ≤ C * (formulaBitLength (strongReduce (unitChainCNF n)) + 1) ^ (max d 2)
          + A * 2 ^ strongResidual (unitChainCNF n)
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left C (pow_le_pow_of_le_exp hB (Nat.le_max_left d 2))) _
  have hsize : formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ (max d 2) := by
    have h1 : formulaBitLength (strongReduce (unitChainCNF n)) ≤ (n + 1) ^ 2 :=
      unitChain_size_le n
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (max d 2) :=
      pow_le_pow_of_le_exp (by omega : 1 ≤ n + 1) (Nat.le_max_right d 2)
    exact Nat.le_trans h1 h2
  obtain ⟨c, deg, hc⟩ := conditional_polynomial n (unitChainCNF n) C A (max d 2)
    (unitChain_residual_le n) hsize
  exact ⟨c, deg, Nat.le_trans hmono hc⟩

/-! ## 19. Concrete instances, with no hypotheses at all -/

theorem example1_residual_bound : strongResidual example1 ≤ Nat.log2 (1 + 2) := by decide

theorem example1_size_bound : formulaBitLength (strongReduce example1) ≤ (1 + 1) ^ 1 := by decide

theorem example1_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 1 (formulaBitLength (strongReduce example1)) (strongResidual example1)
        ≤ c * (1 + 1) ^ deg :=
  conditional_polynomial 1 example1 C A 1 example1_residual_bound example1_size_bound

theorem example2_residual_bound : strongResidual example2 ≤ Nat.log2 (2 + 2) := by decide

theorem example2_size_bound : formulaBitLength (strongReduce example2) ≤ (2 + 1) ^ 2 := by decide

theorem example2_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 2 (formulaBitLength (strongReduce example2)) (strongResidual example2)
        ≤ c * (2 + 1) ^ deg :=
  conditional_polynomial 2 example2 C A 2 example2_residual_bound example2_size_bound

theorem example3_residual_bound : strongResidual example3 ≤ Nat.log2 (2 + 2) := by decide

theorem example3_size_bound : formulaBitLength (strongReduce example3) ≤ (2 + 1) ^ 2 := by decide

theorem example3_poly (C A : Nat) :
    ∃ (c deg : Nat),
      runtimeBound C A 2 (formulaBitLength (strongReduce example3)) (strongResidual example3)
        ≤ c * (2 + 1) ^ deg :=
  conditional_polynomial 2 example3 C A 2 example3_residual_bound example3_size_bound

/-! ## 20. Axiom audit -/

#print axioms unitChain_unconditional_poly
#print axioms unitChain_residual_le
#print axioms unitChain_size_le
#print axioms strongReduce_ladder
#print axioms example1_poly
#print axioms example2_poly
#print axioms example3_poly

end StrongReduction
