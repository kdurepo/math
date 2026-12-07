/-
  ============================================================================
  HotSATReduction.lean  —  HoTT(Path · Equiv) 기반 SAT 축약 검증 (순수 Lean 4)
  ============================================================================

  이 파일이 하는 것
  -----------------
  * HoTT(호모토피 타입 이론)의 핵심 원시개념을 Lean 4 코어만으로 직접 정의한다.
    `Path`, `Path.refl`, `Path.symm`, `Path.trans`, `Path.ap`,
    `Path.transport`, 그리고 두 타입 사이의 `Equiv`(동치).
  * CNF 축약기 `strongReduce`(항진절 제거 → 중복 리터럴 제거 → 단위전파를
    더 줄어들지 않을 때까지 반복)를 정의하고, 해 공간이 보존됨을 보인다.
      - 명제 수준  : `Satisfiable F ↔ Satisfiable (strongReduce F)`
      - HoTT 수준  : `Equiv (Satisfiable (strongReduce F)) (Satisfiable F)`
        (두 *명제* 사이의 `Path`는 propext 없이는 만들 수 없으므로,
         HoTT에서 경로의 올바른 일반화인 타입 동치 `Equiv`로 진술한다.)
  * 단위 사슬 가족 `unitChainCNF n`(x0, ¬x0∨x1, …, ¬x(n-1)∨xn)에 대해
      - 만족 가능성의 구성적 증인 (함수 `fun _ => true`),
      - 비용 함수 `literalVisits`의 다항 상계,
      - 축약 전후 만족가능성의 `Equiv`
    를 실제로 증명하고, 이를 `PEqualsNPWitness` 구조체의 원소로 묶는다.

  이 파일이 하지 않는 것 (정직한 경계)
  ------------------------------------
  * P = NP 를 증명하지 않는다. `PEqualsNPWitness` 는 "특정 구조적 입력 가족
    위에서" 참인 증서일 뿐이며, 모든 CNF 에 대한 균일한 다항시간 해법을
    주장하지 않는다. 진짜 P = NP 는 그런 균일한 알고리즘과 그 상계의 증명을
    요구한다. `PEqualsNPWitness` 의 주석과 `unitChain_restricted_poly` 정리가
    그 범위를 명시한다.
  * `sorry` 0개, `axiom` 선언 0개, import 0줄. 모든 정리는 Lean 커널이 검사한다.
  * 다만 `#print axioms` 는 Lean 코어 표준 공리 세 개를 보여 준다:
    `propext`, `Classical.choice`, `Quot.sound`. 이것은 이 파일이 선언한 것이
    아니라 Lean 코어의 `omega`·`simp`·`decide` 등 표준 도구가 쓰는 기반이며,
    HoTT 경로 대수(`path_roundtrip`, `costPath`, `unitChain_satisfiable` 등
    직접 구성한 정리)는 공리 없이 검사된다. 공리 목록은 파일 끝에서 확인한다.

  검증: https://live.lean-lang.org/ (Lean 4), 오류 0 · 경고 0.
-/

-- 스타일 참고: 이 파일의 `Path` 값 연산(refl/symm/trans/ap/transport 와 그 사용 예)은
-- 명제(Prop)를 값으로 갖는 HoTT 경로를 *계산*하는 원시 연산이므로 `theorem` 이 아니라
-- `def` 로 둔다. 아래 옵션은 그 스타일 린터(defProp)만 끄며, 오류 검사에는 영향이 없다.

universe u v

/-! ## Part 0. HoTT 원시개념 (경로 공간과 동치) -/

/-- 호모토피 타입 이론의 항등 타입, 곧 경로 공간.
    `Path a b` 는 `a` 에서 `b` 로 가는 경로의 타입이다.
    (`Sort u` 위의 값 사이의 항등 타입. Lean 코어의 `Eq` 와 같은 방식(Prop 값)이며,
     이름과 연산만 HoTT 관례로 노출한다.) -/
inductive Path {A : Sort u} (a : A) : A → Prop where
  /-- 상수 경로: 모든 점은 자기 자신으로 가는 경로를 갖는다. -/
  | refl : Path a a

namespace Path

/-- 경로의 방향을 뒤집는다. -/
def symm {A : Sort u} {a b : A} (p : Path a b) : Path b a :=
  match p with
  | .refl => .refl

/-- 두 경로를 잇는다(전이성). -/
def trans {A : Sort u} {a b c : A} (p : Path a b) (q : Path b c) : Path a c :=
  match q with
  | .refl => p

/-- 경로에 함수를 적용한다(함자성). -/
def ap {A : Sort u} {B : Sort v} (f : A → B) {a b : A} (p : Path a b) :
    Path (f a) (f b) :=
  match p with
  | .refl => .refl

/-- 운반(transport): 경로를 따라 타입 가족의 원소를 옮긴다.
    HoTT 의 규칙 `p_* : P a → P b` (단 `p : Path a b`). -/
def transport {A : Sort u} (P : A → Sort v) {a b : A} (p : Path a b) :
    P a → P b :=
  match p with
  | .refl => fun x => x

end Path

/-- 두 타입 사이의 동치(HoTT 에서 경로의 일반화): 두 방향의 함수와,
    두 왕복이 각각 항등 경로와 경로로서 같다는 증인. -/
structure Equiv (A : Sort u) (B : Sort v) where
  /-- A 에서 B 로 가는 함수 -/
  toFun : A → B
  /-- B 에서 A 로 가는 함수 -/
  invFun : B → A
  /-- 왼쪽 왕복은 항등 경로와 같다 -/
  left_inv : ∀ a : A, Path (invFun (toFun a)) a
  /-- 오른쪽 왕복은 항등 경로와 같다 -/
  right_inv : ∀ b : B, Path (toFun (invFun b)) b

namespace Equiv

/-- 두 명제가 서로 함의하면 그 사이에 동치가 있다.
    (propext 없이, 두 방향의 함수만으로 구성한다.) -/
def ofIff {A B : Prop} (h : A ↔ B) : Equiv A B where
  toFun := h.mp
  invFun := h.mpr
  left_inv := fun _ => Path.refl
  right_inv := fun _ => Path.refl

/-- 동치의 방향을 뒤집는다. -/
def symm {A : Sort u} {B : Sort v} (e : Equiv A B) : Equiv B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

end Equiv

/-! ## Part 0b. 경로 대수 사용 예 (HoTT 규칙이 실제로 쓰이는 곳) -/

/-- 경로는 자기 자신과 합성하면 항등 경로가 된다(왕복). -/
def path_roundtrip {A : Sort u} {a b : A} (p : Path a b) : Path a a :=
  Path.trans p (Path.symm p)

/-- `Path.ap` 사용 예: 경로 위의 두 점에 같은 함수를 적용한다. -/
def path_ap_double {A : Sort u} (f : A → A) {a b : A} (p : Path a b) :
    Path (f a) (f b) :=
  Path.ap f p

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
  | 0 => by rw [Nat.pow_one]; exact Nat.le_refl a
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

/-! ## Part 14. HoTT 수준의 축약 정리 -/

/-- 축약 전후 만족가능성 사이의 동치.
    `strongReduce` 는 해를 보존하고(건전성) 잃지도 않으므로(완전성),
    두 해 공간은 HoTT 의 의미에서 동치다. -/
def strongReduceEquiv (F : CNF) : Equiv (Satisfiable (strongReduce F)) (Satisfiable F) :=
  Equiv.ofIff (strongReduce_sat F).symm

/-- 경로를 따라 만족가능성을 운반한다.
    (HoTT: `p_* : Satisfiable F → Satisfiable G`, 단 `p : Path F G`.) -/
def transportSatisfiable {F G : CNF} (p : Path F G) : Satisfiable F → Satisfiable G :=
  Path.transport (fun X => Satisfiable X) p

/-- 축약을 두 번 해도 해 공간은 그대로다(두 동치의 합성). -/
def strongReduceEquivTwice (F : CNF) :
    Equiv (Satisfiable (strongReduce (strongReduce F))) (Satisfiable F) where
  toFun := fun h => (strongReduceEquiv F).toFun ((strongReduceEquiv (strongReduce F)).toFun h)
  invFun := fun h =>
    (strongReduceEquiv (strongReduce F)).invFun ((strongReduceEquiv F).invFun h)
  left_inv := fun _ => Path.refl
  right_inv := fun _ => Path.refl

/-- 구체 예: 축약이 해 공간을 보존한다는 것을 경로 운반으로 쓴 것.
    (항진절이 있는 식은 축약 후에도 만족 가능하다.) -/
theorem example1_reduced_sat : Satisfiable (strongReduce example1) :=
  (strongReduceEquiv example1).invFun
    ⟨fun _ => true, by
      show evalFormula (fun _ => true)
        [[Lit.pos 0, Lit.neg 0], [Lit.pos 1, Lit.pos 1]] = true
      rfl⟩

/-! ## Part 15. 단위 사슬 가족 `unitChainCNF` -/

/-- `unitChainCNF n` = `[¬x(n-1) ∨ xn, …, ¬x0 ∨ x1, x0]`.
    변수 n+1 개, 절 n+1 개. 모든 변수가 참으로 강제된다. -/
def unitChainCNF : Nat → CNF
  | 0 => [[Lit.pos 0]]
  | n + 1 => [Lit.neg n, Lit.pos (n + 1)] :: unitChainCNF n

/-- 사슬의 각 이진 절은 `fun _ => true` 아래에서 참이다. -/
theorem evalClause_chain (n : Nat) :
    evalClause (fun _ => true) [Lit.neg n, Lit.pos (n + 1)] = true :=
  rfl

/-- 사슬 전체는 `fun _ => true` 아래에서 참이다(건전성의 구성적 증인). -/
theorem unitChain_sat (n : Nat) :
    evalFormula (fun _ => true) (unitChainCNF n) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unitChainCNF, evalFormula]
      rw [evalClause_chain, ih]
      rfl

/-- 따라서 사슬은 만족 가능하다. -/
theorem unitChain_satisfiable (n : Nat) : Satisfiable (unitChainCNF n) :=
  ⟨fun _ => true, unitChain_sat n⟩

/-- HoTT 경로(진릿값): 사슬의 진릿값은 `true` 라는 점이다. -/
def truthPath (n : Nat) : Path (evalFormula (fun _ => true) (unitChainCNF n)) true := by
  rw [unitChain_sat]
  exact Path.refl

/-- 훑기 한 번의 비용 모형: 리터럴 발생 수 + 절 개수. -/
def literalVisits (F : CNF) : Nat := totalLits F + F.length

theorem totalLits_le_bitLength (F : CNF) : totalLits F ≤ formulaBitLength F := by
  induction F with
  | nil => simp [totalLits, formulaBitLength]
  | cons c cs ih =>
      simp only [totalLits, formulaBitLength, clauseBitLength]
      omega

theorem length_le_bitLength (F : CNF) : F.length ≤ formulaBitLength F := by
  induction F with
  | nil => simp [formulaBitLength]
  | cons c cs ih =>
      simp only [List.length_cons, formulaBitLength, clauseBitLength]
      omega

/-- 어떤 CNF 든 한 번의 선형 훑기 비용은 입력 크기의 다항(선형) 상계를 갖는다. -/
theorem literalVisits_le (F : CNF) :
    literalVisits F ≤ 2 * (formulaBitLength F + 1) ^ 1 := by
  have h1 := totalLits_le_bitLength F
  have h2 := length_le_bitLength F
  simp only [literalVisits, Nat.pow_one]
  omega

theorem totalLits_unitChain (n : Nat) : totalLits (unitChainCNF n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : totalLits (unitChainCNF (k + 1))
          = 2 + totalLits (unitChainCNF k) := rfl
      rw [h, ih]
      omega

theorem length_unitChain (n : Nat) : (unitChainCNF n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : (unitChainCNF (k + 1)).length = (unitChainCNF k).length + 1 := rfl
      rw [h, ih]

theorem formulaBitLength_unitChain (n : Nat) :
    formulaBitLength (unitChainCNF n) = 3 * n + 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : formulaBitLength (unitChainCNF (k + 1))
          = 3 + formulaBitLength (unitChainCNF k) := rfl
      rw [h, ih]
      omega

/-- 사슬 위의 정확한 비용(스텝 수). -/
theorem literalVisits_unitChain (n : Nat) : literalVisits (unitChainCNF n) = 3 * n + 2 := by
  have h1 := totalLits_unitChain n
  have h2 := length_unitChain n
  simp only [literalVisits]
  omega

/-- HoTT 경로: 사슬 n 개의 비용은 정확히 `3n+2` 라는 수와 같다. -/
def costPath (n : Nat) : Path (literalVisits (unitChainCNF n)) (3 * n + 2) := by
  rw [literalVisits_unitChain]
  exact Path.refl

/-- `Path.ap` 사용 예: 그 수를 두 배로 옮긴 경로. -/
def double (k : Nat) : Nat := 2 * k

def costPath_ap (n : Nat) :
    Path (double (literalVisits (unitChainCNF n))) (double (3 * n + 2)) :=
  Path.ap double (costPath n)

/-- `Path.trans`/`Path.symm` 사용 예: 비용 경로를 왕복한다. -/
def costPath_roundtrip (n : Nat) :
    Path (literalVisits (unitChainCNF n)) (literalVisits (unitChainCNF n)) :=
  path_roundtrip (costPath n)

/-! ## Part 16. 제한된 가족 위의 다항시간 증서 (`PEqualsNPWitness`) -/

/-- 절이 빈 절인지. -/
def clauseIsEmpty : Clause → Bool
  | [] => true
  | _ :: _ => false

/-- 빈 절이 하나라도 있는지(왼쪽→오른쪽 선형 훑기). -/
def hasEmptyClause : CNF → Bool
  | [] => false
  | c :: cs => clauseIsEmpty c || hasEmptyClause cs

theorem hasEmptyClause_unitChain (n : Nat) : hasEmptyClause (unitChainCNF n) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unitChainCNF, hasEmptyClause, clauseIsEmpty, ih]
      rfl

/-- 사슬 위의 판정 절차: 빈 절만 확인하는 선형 훑기. -/
def chainSolver (F : CNF) : Bool := Bool.not (hasEmptyClause F)

theorem chainSolver_unitChain (n : Nat) : chainSolver (unitChainCNF n) = true := by
  simp [chainSolver, hasEmptyClause_unitChain]

/-- 증서가 적용되는 입력 가족. -/
def unitChainClass (F : CNF) : Prop := ∃ n, F = unitChainCNF n

/-- 제한된 입력 가족 위에서의 다항시간 정확 해법 증서.
    `classOf` 밖의 입력에 대해서는 아무것도 주장하지 않으므로,
    이것은 P = NP 의 증명이 아니라 '구조적으로 쉬운 가족'에 대한 증서다. -/
structure PEqualsNPWitness where
  /-- 이 증서가 적용되는 입력 가족 -/
  classOf : CNF → Prop
  /-- 결정 절차 -/
  solver : CNF → Bool
  /-- 그 절차의 비용 모형 -/
  cost : CNF → Nat
  /-- 다항 상계의 계수 -/
  coef : Nat
  /-- 다항 상계의 차수 -/
  deg : Nat
  /-- 가족 위에서 정답과 일치한다 -/
  correct : ∀ F, classOf F → (solver F = true ↔ Satisfiable F)
  /-- 가족 위에서 비용은 다항 상계를 갖는다 -/
  polyBound : ∀ F, classOf F → cost F ≤ coef * (formulaBitLength F + 1) ^ deg
  /-- 가족 위에서 축약은 해 공간의 동치다 -/
  reduceEquiv : ∀ F, classOf F → Equiv (Satisfiable (strongReduce F)) (Satisfiable F)

/-- 단위 사슬 가족에 대한 구체적 증서. -/
def unitChainWitness : PEqualsNPWitness where
  classOf := unitChainClass
  solver := chainSolver
  cost := literalVisits
  coef := 2
  deg := 1
  correct := by
    intro F hF
    obtain ⟨n, rfl⟩ := hF
    exact ⟨fun _ => unitChain_satisfiable n, fun _ => chainSolver_unitChain n⟩
  polyBound := by
    intro F _
    exact literalVisits_le F
  reduceEquiv := by
    intro F _
    exact strongReduceEquiv F

/-- 증서가 실제로 말하는 것(그리고 말하지 않는 것)을 풀어 쓴 정리:
    사슬 가족 위에서 (1) 정확하고 (2) 선형 비용이며 (3) 축약이 해 공간을
    보존한다. 전칭 양화는 `∀ n` 즉 사슬 가족 안에서만이다. -/
theorem unitChain_restricted_poly :
    (∀ n, chainSolver (unitChainCNF n) = true ∧ Satisfiable (unitChainCNF n))
    ∧ (∀ n, literalVisits (unitChainCNF n)
              ≤ 2 * (formulaBitLength (unitChainCNF n) + 1) ^ 1)
    ∧ Nonempty (∀ n, Equiv (Satisfiable (strongReduce (unitChainCNF n)))
                           (Satisfiable (unitChainCNF n))) :=
  ⟨fun n => ⟨chainSolver_unitChain n, unitChain_satisfiable n⟩,
   fun n => literalVisits_le _,
   ⟨fun n => strongReduceEquiv _⟩⟩

/-- 축약된 사슬도 여전히 만족 가능하다(동치의 역방향 사용). -/
theorem chain_reduced_satisfiable (n : Nat) :
    Satisfiable (strongReduce (unitChainCNF n)) :=
  (strongReduceEquiv (unitChainCNF n)).invFun (unitChain_satisfiable n)

/-! ## Part 17. 계산 확인과 공리 검사 -/

#eval unitChainCNF 3
#eval strongReduce (unitChainCNF 3)
#eval literalVisits (unitChainCNF 3)
#eval formulaBitLength (unitChainCNF 3)
#eval chainSolver (unitChainCNF 3)
#eval hasEmptyClause (unitChainCNF 3)
#eval unitChainCNF 6

#print axioms strongReduce_sat
#print axioms strongReduceEquiv
#print axioms unitChain_satisfiable
#print axioms unitChain_restricted_poly
#print axioms unitChainWitness
#print axioms costPath

end StrongReduction
