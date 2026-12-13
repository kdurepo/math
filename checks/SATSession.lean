import Mathlib
/-!
# SAT에서 P 대 NP까지  ·  Lean 4.33.1 / Mathlib
이 파일은 연구 기록이며 P ≠ NP 또는 P = NP의 무조건적 증명이 아니다.
사용법: Mathlib 프로젝트에서 lake env lean SATSession.lean
같은 선언을 제공하는 FormalConjectures나 PSubsetNP를 추가로 import하지 않는다.

읽는 순서
* HandProof.same_counts, chain_criterion, read_lower: 부호표의 한계와 사슬형 입력.
* OMA.SwitchProjection.Eliminate.normalized_exact 및 same_input_separation:
  한 구현의 정확한 탐색 횟수와 같은 입력을 우회하는 다른 판정기.
* OMA.Query.lower: 판정기가 질의로만 정보를 얻는 모형에서의 하한.
* OMA.proof, OMA.separation_iff: 두 방향의 동치 정리. 공식 정답 선언이 아니다.
* HardTable.hard: n ≥ 8일 때 지정된 크기 회로가 틀리는 입력이 존재한다.
* HardTable.separation_if: 마지막 두 인자 short, simulate는 증명이 필요한 가정이다.

주의: AlgebraTheory.timeCost는 가정한 비용식이며 SAT 구현의 실행시간이 아니다.
successor_bounds, witness_length, fanin_bounds는 명시된 수치 가정으로부터의 귀결이다.
실험 및 제출 기록은 수학적 전제로 사용하지 않는다.

Sources (combined and adapted for a single Mathlib import):
* Formal Conjectures Authors (2025), Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
  google-deepmind/formal-conjectures, FormalConjecturesForMathlib/Computability/
  BitstringEncoding.lean and Complexity.lean (selected definitions and proofs).
* AItoBit/p-subset-np, PSubsetNP.lean, beaeee15c37af6efac518426e117861c00ff3acc.
* kdurepo/math, research/sat-quotient-lean at c8525cbcf09ef3de5fdac654b57e3ffa1049e12a.
  Combined SATResearch, SwitchProjectionBounds, BusyETHCompose, ComplexityTheory.P_ne_NP
  and OMA.proof. Duplicate declarations and the open disproof tactic were omitted.
-/

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with partial inverse `g`. -/
@[instance_reducible]
def ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/- ## Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/- ## Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/- ## Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A dependent pair is encoded as a self-delimiting block for the first component followed by
the encoding of the second, as for `Prod`. -/
instance {γ : α → Type*} [BitstringEncoding α] [∀ a, BitstringEncoding (γ a)] :
    BitstringEncoding (Σ a, γ a) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input := (undelimit input).bind fun p =>
    (bitDecode p.1).bind fun a => (bitDecode p.2 : Option (γ a)).map fun b => ⟨a, b⟩
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- Encoding a bitstring uses one self-delimiting three-bit block per bit. -/
@[simp] theorem length_bitEncode_bitstring (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    exact congrArg (fun n : ℕ => n + 3) ih

/-- The exact size of the verifier input formed by an instance and its certificate. -/
theorem length_bitEncode_prod_bitstring (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, length_bitEncode_bitstring, length_bitEncode_bitstring]
  omega

/-- The linear order on `α` that compares encodings lexicographically.

This is not an instance, since `α` may already carry a different order. -/
abbrev encodingOrder [BitstringEncoding α] : LinearOrder α :=
  LinearOrder.lift' bitEncode bitEncode_injective

end BitstringEncoding
end BitstringEncodings
open Computability Turing

namespace ComplexityTheory

/--
The type of decision problems.

We define these as functions from lists of booleans to booleans,
implicitly assuming the usual encodings.
-/
abbrev DecisionProblem := List Bool → Bool

/--
The type of complexity classes. We define these as sets of decision problems.
-/
abbrev DecisionComplexityClass := Set DecisionProblem

/--
`IsPolyTimeWithEncoding ea eb f` asserts that `f` is computable in polynomial time
when its input and output are encoded via the given `Encoding`s `ea` and `eb`.
-/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

/- ## Class definitions -/

/--
The class P is the set of decision problems
decidable in polynomial time by a deterministic Turing machine.
-/
def P : DecisionComplexityClass :=
  { L | IsPolyTime L }

/--
The class NP is the set of decision problems $L$
such that there exists a polynomial $p$ over ℕ
and a poly-time Turing machine computing a relation $R$
where for all $x$, $L(x)$ iff there exists a $w$ of length at most $p (|x|)$
such that $R(x,w)$ accepts.

See Definition 2.1 in Arora-Barak (2009).
-/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

end ComplexityTheory

section

open Computability Turing StateTransition BitstringEncoding

namespace ComplexityTheory.PSubsetNP

/-! ### The machine -/

/-- Labels of the new machine. -/
inductive VLabel (Λ : Type)
  | old (l : Λ)
  | parse
  | erase
  | move
  | pushIn (a : Bool)
  deriving Fintype

section Machine

variable (tm : FinTM2)

/-- Stack alphabets: `none` is the new input stack, `some none` is an auxiliary stack, and
`some (some k)` are the stacks of the simulated machine. -/
abbrev VΓ : Option (Option tm.K) → Type
  | none => Bool
  | some none => Bool
  | some (some k) => tm.Γ k

/-- Internal states: a state of the simulated machine and a register for a popped bit. -/
abbrev Vσ : Type := tm.σ × Option Bool

/-- Build the stacks of the new machine. -/
def mkStk (L R : List Bool) (S : ∀ k, List (tm.Γ k)) : ∀ k, List (VΓ tm k)
  | none => L
  | some none => R
  | some (some k) => S k

/-- Lift a statement of the simulated machine to the new machine. -/
def liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (VΓ tm) (VLabel tm.Λ) (Vσ tm)
  | .push k f q => .push (some (some k)) (fun s => f s.1) (liftStmt q)
  | .peek k f q => .peek (some (some k)) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .pop k f q => .pop (some (some k)) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .load a q => .load (fun s => (a s.1, s.2)) (liftStmt q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftStmt q₁) (liftStmt q₂)
  | .goto l => .goto (fun s => .old (l s.1))
  | .halt => .halt

variable (e : tm.Γ tm.k₀ ≃ Bool)

/-- The program of the new machine. -/
def vProg : VLabel tm.Λ → TM2.Stmt (VΓ tm) (VLabel tm.Λ) (Vσ tm)
  | .old l => liftStmt tm (tm.m l)
  | .parse =>
    .pop none (fun s o => (s.1, o)) <|
      .branch (fun s => s.2 == some true)
        (.pop none (fun s o => (s.1, o)) <|
          .push (some none) (fun s => s.2.getD false) (.goto fun _ => .parse))
        (.goto fun _ => .erase)
  | .erase =>
    .pop none (fun s o => (s.1, o)) (.goto fun s => if s.2.isSome then .erase else .move)
  | .move =>
    .pop (some none) (fun s o => (s.1, o)) (.goto fun s =>
      match s.2 with
      | some a => .pushIn a
      | none => .old tm.main)
  | .pushIn a => .push (some (some tm.k₀)) (fun _ => e.symm a) (.goto fun _ => .move)

/-- The new machine: it keeps the first component of a pair and runs `tm` on it. -/
def vTM : FinTM2 :=
  haveI := tm.σFin
  haveI := tm.ΛFin
  haveI := tm.kFin
  haveI := tm.kDecidableEq
  { K := Option (Option tm.K)
    k₀ := none
    k₁ := some (some tm.k₁)
    Γ := VΓ tm
    Λ := VLabel tm.Λ
    main := .parse
    σ := Vσ tm
    initialState := (tm.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := vProg tm e }

end Machine

/-! ### Reachability in bounded time -/

/-- `a` reaches `b` under `f` in at most `n` steps. -/
def ReachesIn {σ : Type*} (f : σ → Option σ) (a b : σ) (n : ℕ) : Prop :=
  ∃ k ≤ n, (flip bind f)^[k] (some a) = some b

lemma ReachesIn.trans {σ : Type*} {f : σ → Option σ} {a b c : σ} {n m : ℕ}
    (h₁ : ReachesIn f a b n) (h₂ : ReachesIn f b c m) : ReachesIn f a c (n + m) := by
  obtain ⟨k₁, hk₁, e₁⟩ := h₁
  obtain ⟨k₂, hk₂, e₂⟩ := h₂
  exact ⟨k₂ + k₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

lemma ReachesIn.single {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ReachesIn f a b 1 :=
  ⟨1, le_rfl, by simpa [flip] using h⟩

lemma ReachesIn.mono {σ : Type*} {f : σ → Option σ} {a b : σ} {n m : ℕ}
    (h : ReachesIn f a b n) (hnm : n ≤ m) : ReachesIn f a b m := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, hk.trans hnm, e⟩

/-- A bound on the number of steps gives Mathlib's `EvalsToInTime`. -/
noncomputable def ReachesIn.toEvalsToInTime {σ : Type*} {f : σ → Option σ} {a b : σ}
    {n : ℕ} (h : ReachesIn f a b n) : EvalsToInTime f a (some b) n :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩

/-! ### Correctness of the machine -/

section Correctness

variable (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ Bool)

@[simp] lemma update_mkStk_none (L L' R : List Bool) (S : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm L R S) none L' = mkStk tm L' R S := by
  funext k
  rcases k with _ | _ | k <;> simp [mkStk, Function.update]

@[simp] lemma update_mkStk_aux (L R R' : List Bool) (S : ∀ k, List (tm.Γ k)) :
    Function.update (mkStk tm L R S) (some none) R' = mkStk tm L R' S := by
  funext k
  rcases k with _ | _ | k <;> simp [mkStk, Function.update]

@[simp] lemma update_mkStk_sim (L R : List Bool) (S : ∀ k, List (tm.Γ k)) (k : tm.K)
    (x : List (tm.Γ k)) :
    Function.update (mkStk tm L R S) (some (some k)) x =
      mkStk tm L R (Function.update S k x) := by
  funext j
  rcases j with _ | _ | j
  · simp [mkStk, Function.update]
  · simp [mkStk, Function.update]
  · by_cases h : j = k
    · subst h; simp [mkStk]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]

/-- The embedding of configurations of `tm` into configurations of the new machine. -/
def liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg (VΓ tm) (VLabel tm.Λ) (Vσ tm) :=
  ⟨c.l.map .old, (c.var, none), mkStk tm [] [] c.stk⟩

lemma stepAux_liftStmt (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (liftStmt tm q) (v, none) (mkStk tm [] [] S) =
      liftCfg tm (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_mkStk_sim tm [] [] S k _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [← ih]
    congr 1
    exact update_mkStk_sim tm [] [] S k _
  | load a q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases p v <;> simp [ih₁, ih₂]
  | goto l => rfl
  | halt => rfl

lemma step_liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    (vTM tm e).step (liftCfg tm c) = (tm.step c).map (liftCfg tm) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · exact congrArg some (stepAux_liftStmt tm (tm.m l) v S)

lemma iterate_liftCfg (n : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    (flip bind (vTM tm e).step)^[n] (some (liftCfg tm c)) =
      ((flip bind tm.step)^[n] (some c)).map (liftCfg tm) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rcases (flip bind tm.step)^[n] (some c) with _ | d
    · rfl
    · exact step_liftCfg tm e d

/-- A configuration of the new machine at one of its own labels. -/
def cfg (l : VLabel tm.Λ) (L R : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
    (vTM tm e).Cfg :=
  ⟨some l, (tm.initialState, o), mkStk tm L R S⟩

lemma erase_reaches (L R : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
    ReachesIn (vTM tm e).step (cfg tm e .erase L R o S) (cfg tm e .move [] R none S)
      (L.length + 1) := by
  induction L generalizing o with
  | nil =>
    refine ReachesIn.single ?_
    change some (TM2.stepAux (vProg tm e .erase) _ (mkStk tm [] R S)) = _
    simp [vProg, cfg, mkStk]; rfl
  | cons b L ih =>
    refine ((ReachesIn.single ?_).trans (ih (some b))).mono (by simp; omega)
    change some (TM2.stepAux (vProg tm e .erase) _ (mkStk tm (b :: L) R S)) = _
    simp [vProg, cfg, mkStk]; rfl

lemma parse_reaches (x rest R : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
    ReachesIn (vTM tm e).step (cfg tm e .parse (delimit x ++ rest) R o S)
      (cfg tm e .move [] (x.reverse ++ R) none S) (x.length + rest.length + 2) := by
  induction x generalizing R o with
  | nil =>
    refine ((ReachesIn.single ?_).trans
      (erase_reaches tm e rest R (some false) S)).mono (by simp; omega)
    change some (TM2.stepAux (vProg tm e .parse) _ (mkStk tm (false :: rest) R S)) = _
    simp [vProg, cfg, mkStk]; rfl
  | cons c x ih =>
    have h1 : ReachesIn (vTM tm e).step (cfg tm e .parse (delimit (c :: x) ++ rest) R o S)
        (cfg tm e .parse (delimit x ++ rest) (c :: R) (some c) S) 1 := by
      refine ReachesIn.single ?_
      change some (TM2.stepAux (vProg tm e .parse) _
        (mkStk tm (true :: c :: (delimit x ++ rest)) R S)) = _
      simp [vProg, cfg, mkStk]; rfl
    have h2 := (h1.trans (ih (c :: R) (some c))).mono
      (show 1 + (x.length + rest.length + 2) ≤ (c :: x).length + rest.length + 2 by simp; omega)
    simpa using h2

lemma move_reaches (R : List Bool) (o : Option Bool) (S : ∀ k, List (tm.Γ k)) :
    ReachesIn (vTM tm e).step (cfg tm e .move [] R o S)
      ⟨some (.old tm.main), (tm.initialState, none),
        mkStk tm [] [] (Function.update S tm.k₀ (R.reverse.map e.symm ++ S tm.k₀))⟩
      (2 * R.length + 1) := by
  induction R generalizing o S with
  | nil =>
    refine ReachesIn.single ?_
    change some (TM2.stepAux (vProg tm e .move) _ (mkStk tm [] [] S)) = _
    simp [vProg, mkStk]; rfl
  | cons a R ih =>
    have h1 : ReachesIn (vTM tm e).step (cfg tm e .move [] (a :: R) o S)
        (cfg tm e .move [] R (some a) (Function.update S tm.k₀ (e.symm a :: S tm.k₀))) 2 := by
      refine (ReachesIn.single (b := cfg tm e (.pushIn a) [] R (some a) S) ?_).trans
        (ReachesIn.single ?_)
      · change some (TM2.stepAux (vProg tm e .move) _ (mkStk tm [] (a :: R) S)) = _
        simp [vProg, cfg, mkStk]; rfl
      · change some (TM2.stepAux (vProg tm e (.pushIn a)) _ (mkStk tm [] R S)) = _
        simp [vProg, cfg, mkStk]; rfl
    have h2 := h1.trans (ih (some a) (Function.update S tm.k₀ (e.symm a :: S tm.k₀)))
    simp only [Function.update_idem, Function.update_self] at h2
    have key : (a :: R).reverse.map e.symm ++ S tm.k₀ =
        R.reverse.map e.symm ++ e.symm a :: S tm.k₀ := by simp
    rw [key]
    exact h2.mono (by simp; omega)

lemma initList_vTM (s : List Bool) :
    initList (vTM tm e) (List.map (Equiv.refl Bool).invFun s) =
      cfg tm e .parse s [] none (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with _ | _ | k
  · exact List.map_id s
  · rfl
  · rfl

lemma liftCfg_initList (s : List (tm.Γ tm.k₀)) :
    liftCfg tm (initList tm s) = ⟨some (.old tm.main), (tm.initialState, none),
      mkStk tm [] [] (Function.update (fun _ => []) tm.k₀ s)⟩ := by
  simp only [liftCfg, initList, Option.map_some]
  congr 2
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

lemma haltList_vTM (s : List (tm.Γ tm.k₁)) :
    haltList (vTM tm e) s = liftCfg tm (haltList tm s) := by
  simp only [liftCfg, haltList, Option.map_none]
  congr 1
  funext k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · by_cases h : k = tm.k₁
    · subst h; simp [mkStk, vTM]; rfl
    · simp [mkStk, vTM, h]

end Correctness

lemma _root_.Polynomial.eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

end PSubsetNP

open PSubsetNP

/-- If `f` is computable in polynomial time, then so is `fun p => f p.1`. -/
theorem IsPolyTime.comp_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → Bool} (hf : IsPolyTime f) : IsPolyTime (fun p : α × β => f p.1) := by
  obtain ⟨h⟩ := hf
  refine ⟨⟨⟨vTM h.tm h.inputAlphabet, Equiv.refl _, h.outputAlphabet⟩,
    2 * Polynomial.X + 2 + h.time, fun x => ReachesIn.toEvalsToInTime ?_⟩⟩
  rcases x with ⟨a, b⟩
  change ReachesIn (vTM h.tm h.inputAlphabet).step
    (initList (vTM h.tm h.inputAlphabet)
      (List.map (Equiv.refl Bool).invFun (delimit (bitEncode a) ++ bitEncode b)))
    (haltList (vTM h.tm h.inputAlphabet)
      (List.map h.outputAlphabet.invFun (bitEncode (f a)))) _
  rw [initList_vTM]
  erw [haltList_vTM]
  have hA := parse_reaches h.tm h.inputAlphabet (bitEncode a) (bitEncode b) [] none
    (fun _ => [])
  have hB := move_reaches h.tm h.inputAlphabet ((bitEncode a).reverse ++ []) none (fun _ => [])
  obtain ⟨⟨k, hC⟩, hk⟩ := h.outputsFun a
  replace hk : k ≤ h.time.eval (bitEncode a).length := hk
  have hC' : ReachesIn (vTM h.tm h.inputAlphabet).step
      (liftCfg h.tm (initList h.tm (List.map h.inputAlphabet.invFun (bitEncode a))))
      (liftCfg h.tm (haltList h.tm (List.map h.outputAlphabet.invFun (bitEncode (f a)))))
      (h.time.eval (bitEncode a).length) :=
    ⟨k, hk, by erw [iterate_liftCfg]; exact congrArg (Option.map _) hC⟩
  rw [liftCfg_initList] at hC'
  simp only [List.append_nil, List.reverse_reverse] at hA hB
  refine (hA.trans (hB.trans hC')).mono ?_
  change _ ≤ Polynomial.eval (delimit (bitEncode a) ++ bitEncode b).length _
  have hlen : (delimit (bitEncode a) ++ bitEncode b).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by simp
  have hmono := Polynomial.eval_mono_nat h.time
    (show (bitEncode a).length ≤ (delimit (bitEncode a) ++ bitEncode b).length by omega)
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

/-- **P ⊆ NP.** A decider for `L` gives a verifier that ignores the witness. -/
theorem P_subset_NP' : P ⊆ NP := by
  intro L hL
  refine ⟨0, fun p => L p.1, IsPolyTime.comp_fst hL, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, -, hw⟩
    exact hw

end ComplexityTheory

end

namespace BusyETHCompose

/-- Abstract exact counting composition; no assumed ETH theorem is asserted. -/
theorem compose {Input Residual : Type}
    (count : Input → Nat) (residualCount : Residual → Nat)
    (reduce : Input → Residual) (factor : Input → Nat)
    (backend : Residual → Nat)
    (preserve : ∀ x, count x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y)
    (x : Input) :
    factor x * backend (reduce x) = count x := by
  rw [correct, ← preserve]

theorem decision {Input Residual : Type}
    (count : Input → Nat) (residualCount : Residual → Nat)
    (reduce : Input → Residual) (factor : Input → Nat)
    (backend : Residual → Nat)
    (preserve : ∀ x, count x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y)
    (x : Input) :
    0 < factor x * backend (reduce x) ↔ 0 < count x := by
  rw [compose count residualCount reduce factor backend preserve correct x]

end BusyETHCompose

/- Standalone research companion for ComplexityTheory.P_ne_NP.
   Scope: residual representations and existential projection.
   No claim about the separation or equality of complexity classes. -/

namespace SATFrontier

theorem eliminateAll {I J : Type} (P : I → Prop) (Q : J → Prop) (R : Prop) :
    (∃ x : Bool, (∀ i, x = true ∨ P i) ∧ (∀ j, x = false ∨ Q j) ∧ R) ↔
    (∀ i j, P i ∨ Q j) ∧ R := by
  classical
  constructor
  · rintro ⟨x, h, k, r⟩
    refine ⟨?_, r⟩
    intro i j
    cases x
    · exact Or.inl ((h i).resolve_left (by decide))
    · exact Or.inr ((k j).resolve_left (by decide))
  · rintro ⟨h, r⟩
    by_cases a : ∀ i, P i
    · exact ⟨false, fun i => Or.inr (a i), fun _ => Or.inl rfl, r⟩
    · push Not at a
      obtain ⟨i, hi⟩ := a
      exact ⟨true, fun _ => Or.inl rfl, fun j => Or.inr ((h i j).resolve_left hi), r⟩

-- A representative may replace a prefix for every continuation.
theorem merge {A B : Type} (F : A → B → Prop) (rep : A → A)
    (same : ∀ a b, F a b ↔ F (rep a) b) :
    (∃ a b, F a b) ↔ ∃ a ∈ Set.range rep, ∃ b, F a b := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨rep a, ⟨a,rfl⟩, b, (same a b).mp h⟩
  · rintro ⟨a,_,b,h⟩
    exact ⟨a,b,h⟩

-- Connected exact 3-CNF: NAE(x_i,y_i,z) encoded by two opposite clauses.
def residual {n : ℕ} (x : Fin n → Bool) (s : (Fin n → Bool) × Bool) : Prop :=
  ∀ i, (x i = true ∨ s.1 i = true ∨ s.2 = true) ∧
    (x i = false ∨ s.1 i = false ∨ s.2 = false)

theorem distinct (n : ℕ) : Function.Injective (@residual n) := by
  intro x y eq
  have test (a : Fin n → Bool) (i : Fin n) :
      residual a ((fun j => decide (j ≠ i)), false) ↔ a i = true := by
    constructor
    · intro h
      simpa using h i
    · intro h j
      refine ⟨?_, Or.inr (Or.inr rfl)⟩
      by_cases e : j = i
      · exact Or.inl (e.symm ▸ h)
      · exact Or.inr (Or.inl (by simp [e]))
  funext i
  have h := (test x i).symm.trans (by rw [eq, test y i])
  cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.false_eq_true, iff_false, iff_true, not_true_eq_false]

theorem keyBound (n : ℕ) {K : Type} [Fintype K] (key : (Fin n → Bool) → K)
    (sound : ∀ x y, key x = key y → residual x = residual y) :
    2^n ≤ Fintype.card K := by
  have inj : Function.Injective key := fun x y e => distinct n (sound x y e)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective key inj

theorem polyBudget (n w a b work : ℕ)
    (states : 2^w ≤ (n+1)^a) (cost : work ≤ 2^w * (n+1)^b) :
    work ≤ (n+1)^(a+b) := by
  rw [pow_add]
  exact cost.trans (Nat.mul_le_mul_right _ states)

-- With pairs processed together, only the two possible values of z matter.
def pairKey (xs : List (Bool × Bool)) (z : Bool) : Bool :=
  xs.all fun p => !(p.1 == z && p.2 == z)

theorem pairMerge (a b : List (Bool × Bool)) (h : pairKey a = pairKey b)
    (tail : List (Bool × Bool)) (z : Bool) :
    pairKey (a ++ tail) z = pairKey (b ++ tail) z := by
  have he := congrFun h z
  simp only [pairKey, List.all_append] at he ⊢
  rw [he]

theorem pairCard : Fintype.card (Bool → Bool) = 4 := by
  simp

theorem pairCorrect {n : ℕ} (x y : Fin n → Bool) (z : Bool) :
    pairKey (List.ofFn fun i => (x i, y i)) z = true ↔ residual x (y,z) := by
  simp [pairKey, List.all_eq_true, List.mem_ofFn, residual]
  apply forall_congr'
  intro i
  cases x i <;> cases y i <;> cases z <;> decide

end SATFrontier

/- Exact residual functions in a fixed variable order. This theorem concerns
   truth tables, not existential projection, DPLL time or P versus NP. -/
namespace Cut
open Filter
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n ⊕ Fin n
abbrev Val (n : ℕ) := (V n → Bool) × (V n → V n → Bool)

-- One distinct edge variable per ordered pair. Diagonal positions are unused.
def cnf (a : Val n) : Prop :=
  ∀ u v, u ≠ v → a.1 u = true ∨ a.1 v = true ∨ a.2 u v = true

-- p labels the first n vertices in order on the left and the rest on the right.
-- early records precisely those edge variables read before this cut.
def joinAt (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    (a b : Val n) : Val n :=
  (fun v => Sum.elim (fun _ => a.1 v) (fun _ => b.1 v) (p.symm v),
   fun u v => if early u v then a.2 u v else b.2 u v)

def mask (p : Equiv.Perm (V n)) (u v : V n) : Bool :=
  decide (¬ ∃ i : Fin n, u = p (.inl i) ∧ v = p (.inr i))

def encode (p : Equiv.Perm (V n)) (x : Fin n → Bool) : Val n :=
  (fun u => Sum.elim x (fun _ => true) (p.symm u), mask p)

def probe (p : Equiv.Perm (V n)) (i : Fin n) : Val n :=
  (fun v => decide (v ≠ p (.inr i)), mask p)

theorem recover (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    (x : Fin n → Bool) (i : Fin n) :
    cnf (joinAt p early (encode p x) (probe p i)) ↔ x i = true := by
  classical
  constructor
  · intro h
    have z := h (p (.inl i)) (p (.inr i)) (by simp)
    simpa [joinAt, encode, probe, mask] using z
  · intro h u v _
    by_cases e : ∃ j : Fin n, u = p (.inl j) ∧ v = p (.inr j)
    · obtain ⟨j, rfl, rfl⟩ := e
      by_cases eq : j = i
      · subst j
        left
        simp [joinAt, encode, h]
      · right; left
        simp [joinAt, probe, eq]
    · right; right
      have ok : mask p u v = true := decide_eq_true e
      simp [joinAt, encode, probe, ok]

theorem allOrders (p : Equiv.Perm (V n)) (early : V n → V n → Bool)
    {K : Type} [Fintype K] (key : Val n → K)
    (sound : ∀ a b, key a = key b → ∀ t,
      cnf (joinAt p early a t) ↔ cnf (joinAt p early b t)) :
    2^n ≤ Fintype.card K := by
  have inj : Function.Injective (fun x => key (encode p x)) := by
    intro x y e
    funext i
    have h := sound _ _ e (probe p i)
    rw [recover, recover] at h
    exact Bool.eq_iff_iff.mpr h
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem dominates (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * m^d < 2^m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with m hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hm
  exact_mod_cast hm

-- There are 2m vertices and at most 4m^2 edge positions.
theorem noPolyKeys (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (p : Equiv.Perm (V m)) (early : V m → V m → Bool)
    (K : Type) [Fintype K] (key : Val m → K),
    (∀ a b, key a = key b → ∀ t,
      cnf (joinAt p early a t) ↔ cnf (joinAt p early b t)) →
    C * (2*m + 4*m^2)^d < Fintype.card K := by
  filter_upwards [dominates (C*6^d) (2*d), eventually_ge_atTop 1] with m h hm
  intro p early K inst key sound
  have e : 2*m + 4*m^2 ≤ 6*m^2 := by nlinarith
  calc
    _ ≤ C * (6*m^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = C*6^d * m^(2*d) := by rw [mul_pow, pow_mul, mul_assoc]
    _ < _ := h.trans_le (allOrders p early key sound)

theorem easyDecision (m : ℕ) : ∃ a : Val m, cnf a :=
  ⟨(fun _ => true, fun _ _ => true), fun _ _ _ => Or.inl rfl⟩

end Cut

namespace Projection

-- For fixed shared bits, local witnesses may depend on the component.
theorem split {I S : Type} {X : I → Type} (ok : S → ∀ i, X i → Prop) :
    (∃ s, ∃ x : ∀ i, X i, ∀ i, ok s i (x i)) ↔
    ∃ s, ∀ i, ∃ y, ok s i y := by
  constructor
  · rintro ⟨s, x, h⟩
    exact ⟨s, fun i => ⟨x i, h i⟩⟩
  · rintro ⟨s, h⟩
    choose x hx using h
    exact ⟨s, x, hx⟩

-- Agreement is required only on the variables read by each block.
theorem glue {V I : Type} (scope : I → Set V) (shared : Set V)
    (overlap : ∀ i j v, v ∈ scope i → v ∈ scope j → v ∉ shared → i = j)
    (ok : I → (V → Bool) → Prop)
    (locality : ∀ i a b, Set.EqOn a b (scope i) → ok i a → ok i b) :
    (∃ a, ∀ i, ok i a) ↔
    ∃ s : V → Bool, ∀ i, ∃ a, Set.EqOn a s shared ∧ ok i a := by
  classical
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a, fun i => ⟨a, fun _ _ => rfl, h i⟩⟩
  · rintro ⟨s,h⟩
    choose a agree good using h
    let b := fun v : V => if v ∈ shared then s v else
      if hv : ∃ i, v ∈ scope i then a hv.choose v else false
    refine ⟨b, fun i => locality i (a i) b ?_ (good i)⟩
    intro v hv
    by_cases hs : v ∈ shared
    · simpa [b,hs] using agree i hs
    · have ex : ∃ j, v ∈ scope j := ⟨i,hv⟩
      simp [b,hs,ex,overlap ex.choose i v ex.choose_spec hv hs]

-- Counts local predicate evaluations, excluding partitioning and bit costs.
theorem checks (s w : ℕ) {I : Type} [Fintype I] (bits : I → ℕ)
    (h : ∀ i, bits i ≤ w) :
    2^s * (∑ i, 2^(bits i) : ℕ) ≤ Fintype.card I * 2^(s+w) := by
  have t : (∑ i, 2^(bits i) : ℕ) ≤ ∑ _i : I, 2^w :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (h i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at t
  rw [pow_add, mul_left_comm (Fintype.card I)]
  exact Nat.mul_le_mul_left _ t

theorem logBudget (s w N d : ℕ) {I : Type} [Fintype I] (bits : I → ℕ)
    (h : ∀ i, bits i ≤ w) (count : Fintype.card I ≤ N)
    (width : 2^(s+w) ≤ N^d) :
    2^s * (∑ i, 2^(bits i) : ℕ) ≤ N^(d+1) := by
  rw [pow_succ, mul_comm (N^d) N]
  exact (checks s w bits h).trans (Nat.mul_le_mul count width)

end Projection

/-- One family is satisfiable but admits no polynomial-size table of
faithful residual keys at the indicated cut, in any fixed order. -/
theorem SATResearch.separation (C d : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, (∃ a : Cut.Val m, Cut.cnf a) ∧
    ∀ (p : Equiv.Perm (Cut.V m)) (early : Cut.V m → Cut.V m → Bool)
    (K : Type) [Fintype K] (key : Cut.Val m → K),
    (∀ a b, key a = key b → ∀ t,
      Cut.cnf (Cut.joinAt p early a t) ↔ Cut.cnf (Cut.joinAt p early b t)) →
    C * (2*m + 4*m^2)^d < Fintype.card K := by
  filter_upwards [Cut.noPolyKeys C d] with m h
  exact ⟨Cut.easyDecision m, h⟩

namespace OMA.SwitchProjection
variable {V : Type}
abbrev Clause (V : Type) := Set (V × Bool)
abbrev Formula (V : Type) := Set (Clause V)

def Sat (F : Formula V) : Prop :=
  ∃ a : V → Bool, ∀ c ∈ F, ∃ v b, (v,b) ∈ c ∧ a v = b

def touch (G : Set V) (c : Clause V) : Prop :=
  ∃ v b, (v,b) ∈ c ∧ v ∈ G

def rest (F : Formula V) (G : Set V) : Formula V :=
  {c | c ∈ F ∧ ¬ touch G c}

def covers (F : Formula V) (G : Set V) (a : V → Bool) : Prop :=
  ∀ c ∈ F, touch G c → ∃ v b, (v,b) ∈ c ∧ v ∈ G ∧ a v = b

-- S is the switch set. The binary solver must satisfy the remaining literals
-- inside G, without using any variable from the residual formula.
def projected (F : Formula V) (G S : Set V) (p : V → Bool) : Formula V :=
  {d | ∃ c ∈ F, touch G c ∧
    (¬ ∃ v b, (v,b) ∈ c ∧ v ∈ S ∧ p v = b) ∧
    d = {l ∈ c | l.1 ∈ G ∧ l.1 ∉ S}}

theorem combine (F : Formula V) (G S : Set V) (p : V → Bool)
    (sub : S ⊆ G) (ok : Sat (projected F G S p)) :
    ∃ a, covers F G a := by
  classical
  obtain ⟨q,hq⟩ := ok
  refine ⟨fun v => if v ∈ S then p v else q v, ?_⟩
  intro c hc ht
  by_cases hit : ∃ v b, (v,b) ∈ c ∧ v ∈ S ∧ p v = b
  · obtain ⟨v,b,hv,hs,e⟩ := hit
    exact ⟨v,b,hv,sub hs,by simp [hs,e]⟩
  · have mem : {l ∈ c | l.1 ∈ G ∧ l.1 ∉ S} ∈ projected F G S p :=
      ⟨c,hc,ht,hit,rfl⟩
    obtain ⟨v,b,⟨hv,hg,hs⟩,e⟩ := hq _ mem
    change v ∉ S at hs
    exact ⟨v,b,hv,hg,by simp [hs,e]⟩

theorem preserve (F : Formula V) (G : Set V) (h : ∃ a, covers F G a) :
    Sat F ↔ Sat (rest F G) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun c hc => ha c hc.1⟩
  · rintro ⟨q,hq⟩
    obtain ⟨a,ha⟩ := h
    refine ⟨fun v => if v ∈ G then a v else q v, ?_⟩
    intro c hc
    by_cases ht : touch G c
    · obtain ⟨v,b,hv,hg,e⟩ := ha c hc ht
      exact ⟨v,b,hv,by simp [hg,e]⟩
    · obtain ⟨v,b,hv,e⟩ := hq c ⟨hc,ht⟩
      have hn : v ∉ G := fun hg => ht ⟨v,b,hv,hg⟩
      exact ⟨v,b,hv,by simp [hn,e]⟩

theorem sound (F : Formula V) (G S : Set V) (p : V → Bool)
    (sub : S ⊆ G) (ok : Sat (projected F G S p)) :
    Sat F ↔ Sat (rest F G) :=
  preserve F G (combine F G S p sub ok)

-- A valid projection must leave every minimally unsatisfiable subformula intact.
theorem core_retained (F K : Formula V) (G S : Set V) (p : V → Bool)
    (sub : S ⊆ G) (ok : Sat (projected F G S p)) (inside : K ⊆ F)
    (bad : ¬ Sat K) (minimal : ∀ H : Formula V, H ⊂ K → Sat H) :
    K ⊆ rest F G := by
  obtain ⟨a,ha⟩ := combine F G S p sub ok
  have hk : covers K G a := fun c hc => ha c (inside hc)
  intro c hc
  refine ⟨inside hc, ?_⟩
  intro hit
  apply bad
  apply (preserve K G ⟨a,hk⟩).mpr
  exact minimal _ ⟨fun _ h => h.1, fun h => (h hc).2 hit⟩

-- For the CNF with clauses (¬x_i ∨ y_i) and (x_i ∨ ¬y_i),
-- fixing the entire x block leaves the condition y = x.
-- Any summary supporting EACH continuation y must distinguish all x.
theorem equality_cut_bound (n : ℕ) {State : Type} [Fintype State]
    (save : (Fin n → Bool) → State)
    (finish : State → (Fin n → Bool) → Prop)
    (spec : ∀ x y, finish (save x) y ↔
      ∀ i, (x i = false ∨ y i = true) ∧ (x i = true ∨ y i = false)) :
    2^n ≤ Fintype.card State := by
  have inj : Function.Injective save := by
    intro x z eq
    have h : finish (save x) x := (spec x x).mpr (by
      intro i
      cases x i <;> simp)
    rw [eq] at h
    funext i
    have hi := (spec z x).mp h i
    cases hx : x i <;> cases hz : z i <;> simp [hx, hz] at hi ⊢
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective save inj

-- Each eliminated input is tied to one retained variable, possibly negated.
-- The remaining clauses may freely mix both blocks.
namespace SignedFold
variable {X Y : Type}
abbrev Rows (A : Type) := List (List (A × Bool))

def holds {A : Type} (f : Rows A) (a : A → Bool) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def rewriteLit (link : X → Y × Bool) : (X ⊕ Y) × Bool → Y × Bool
  | (.inl i, b) => ((link i).1, b ^^ (link i).2)
  | (.inr j, b) => (j,b)

def shrink (link : X → Y × Bool) (f : Rows (X ⊕ Y)) : Rows Y :=
  f.map (List.map (rewriteLit link))

def liftBits (link : X → Y × Bool) (y : Y → Bool) (i : X) :=
  y (link i).1 ^^ (link i).2

theorem exact_fold (link : X → Y × Bool) (f : Rows (X ⊕ Y)) (y : Y → Bool) :
    holds (shrink link f) y ↔
      ∃ x : X → Bool, (∀ i, x i = liftBits link y i) ∧ holds f (Sum.elim x y) := by
  have lit (l : (X ⊕ Y) × Bool) :
      y (rewriteLit link l).1 = (rewriteLit link l).2 ↔
      Sum.elim (liftBits link y) y l.1 = l.2 := by
    rcases l with ⟨i|j,b⟩
    · simp only [rewriteLit, Sum.elim_inl, liftBits]
      cases y (link i).1 <;> cases (link i).2 <;> cases b <;> decide
    · rfl
  constructor
  · intro h
    refine ⟨liftBits link y, fun _ => rfl, ?_⟩
    intro c hc
    obtain ⟨l,hl,e⟩ := h _ (List.mem_map_of_mem (f := List.map (rewriteLit link)) hc)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ⟨k,hk,(lit k).mp e⟩
  · rintro ⟨x,hx,h⟩
    have e : x = liftBits link y := funext hx
    subst x
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨k,hk,ok⟩ := h c hc
    exact ⟨_,List.mem_map_of_mem hk,(lit k).mpr ok⟩

theorem row_sizes (link : X → Y × Bool) (f : Rows (X ⊕ Y)) :
    (shrink link f).map List.length = f.map List.length := by
  simp [shrink, Function.comp_def]

theorem equality_cut (n : ℕ) (y : Fin n → Bool) :
    ∃ x : Fin n → Bool, ∀ i, (x i = false ∨ y i = true) ∧
      (x i = true ∨ y i = false) := by
  exact ⟨y,fun i => by cases y i <;> simp⟩
def asFormula {A : Type} (f : Rows A) : Formula A :=
  {c | ∃ row ∈ f, c = {l | l ∈ row}}

theorem sat_rows {A : Type} (f : Rows A) :
    Sat (asFormula f) ↔ ∃ a, holds f a := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a, ?_⟩
    intro c hc
    obtain ⟨v,b,hv,e⟩ := h _ ⟨c,hc,rfl⟩
    exact ⟨(v,b),hv,e⟩
  · rintro ⟨a,h⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨⟨v,b⟩,hv,e⟩ := h c hc
    exact ⟨v,b,hv,e⟩

theorem folded_sat (link : X → Y × Bool) (f : Rows (X ⊕ Y)) :
    Sat (asFormula (shrink link f)) ↔
      ∃ (y : Y → Bool) (x : X → Bool), (∀ i, x i = liftBits link y i) ∧ holds f (Sum.elim x y) := by
  rw [sat_rows]
  exact exists_congr (exact_fold link f)
end SignedFold

namespace Eliminate
open SignedFold
variable [DecidableEq V]

def block (v : V) (b : Bool) (f : Rows V) : Rows V :=
  (f.filter fun c => decide ((v,b) ∉ c ∧ (v,!b) ∈ c)).map
    (fun c => c.filter fun l => decide (l.1 ≠ v))

def freeRows (v : V) (f : Rows V) : Rows V :=
  f.filter fun c => decide ((v,true) ∉ c ∧ (v,false) ∉ c)

def cross (p q : Rows V) : Rows V :=
  p.flatMap fun c => q.map fun d => c ++ d

def step (v : V) (f : Rows V) : Rows V :=
  freeRows v f ++ cross (block v true f) (block v false f)

theorem split_at (v : V) (b : Bool) (f : Rows V) (a : V → Bool) :
    holds f (Function.update a v b) ↔ holds (freeRows v f) a ∧ holds (block v b f) a := by
  have away (l : V × Bool) (h : l.1 ≠ v) :
      Function.update a v b l.1 = a l.1 := Function.update_of_ne h _ _
  constructor
  · intro h
    constructor
    · intro c hc
      simp [freeRows] at hc
      obtain ⟨⟨i,t⟩,hi,e⟩ := h c hc.1
      have ne : i ≠ v := by
        rintro rfl
        cases t
        · exact hc.2.2 hi
        · exact hc.2.1 hi
      exact ⟨(i,t),hi,(away (i,t) ne).symm.trans e⟩
    · intro d hd
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      simp only [List.mem_filter, decide_eq_true_eq] at hc
      obtain ⟨⟨i,t⟩,hi,e⟩ := h c hc.1
      have ne : i ≠ v := by
        intro eq
        subst i
        simp at e
        subst t
        exact hc.2.1 hi
      exact ⟨(i,t),List.mem_filter.mpr ⟨hi,decide_eq_true ne⟩,(away (i,t) ne).symm.trans e⟩
  · rintro ⟨hf,hb⟩ c hc
    by_cases hit : (v,b) ∈ c
    · exact ⟨(v,b),hit,by simp⟩
    by_cases miss : (v,!b) ∈ c
    · have mem : c ∈ f.filter (fun d => decide ((v,b) ∉ d ∧ (v,!b) ∈ d)) :=
        List.mem_filter.mpr ⟨hc,decide_eq_true ⟨hit,miss⟩⟩
      obtain ⟨l,hl,e⟩ := hb _ (List.mem_map_of_mem (f := fun d => d.filter fun l => decide (l.1 ≠ v)) mem)
      simp only [List.mem_filter, decide_eq_true_eq] at hl
      exact ⟨l,hl.1,(away l hl.2).trans e⟩
    · have none (t : Bool) : (v,t) ∉ c := by cases b <;> cases t <;> simp_all
      obtain ⟨⟨i,t⟩,hi,e⟩ := hf c (List.mem_filter.mpr ⟨hc,decide_eq_true ⟨none true,none false⟩⟩)
      exact ⟨(i,t),hi,(away (i,t) (by intro eq; change i = v at eq; subst i; exact none t hi)).trans e⟩

omit [DecidableEq V] in
theorem cross_spec (p q : Rows V) (a : V → Bool) :
    holds (cross p q) a ↔ holds p a ∨ holds q a := by
  classical
  constructor
  · intro h
    by_cases hp : holds p a
    · exact Or.inl hp
    right
    unfold holds at hp
    push Not at hp
    obtain ⟨c,hc,bad⟩ := hp
    intro d hd
    obtain ⟨l,hl,e⟩ := h (c ++ d) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
    exact ⟨l,(List.mem_append.mp hl).resolve_left (fun h => bad l h e),e⟩
  · intro h r hr
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    rcases h with h|h
    · obtain ⟨l,hl,e⟩ := h c hc
      exact ⟨l,List.mem_append.mpr (.inl hl),e⟩
    · obtain ⟨l,hl,e⟩ := h d hd
      exact ⟨l,List.mem_append.mpr (.inr hl),e⟩

theorem step_spec (v : V) (f : Rows V) (a : V → Bool) :
    holds (step v f) a ↔ ∃ b, holds f (Function.update a v b) := by
  have app (p q : Rows V) : holds (p ++ q) a ↔ holds p a ∧ holds q a := by
    simp [holds, or_imp, forall_and]
  rw [step, app, cross_spec, Bool.exists_bool]
  simp only [split_at]
  tauto

theorem chain_sat (vs : List V) (f : Rows V) :
    Sat (asFormula (vs.foldl (fun g v => step v g) f)) ↔ Sat (asFormula f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih, sat_rows, sat_rows]
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨b,hb⟩ := (step_spec v f a).mp h
      exact ⟨_,hb⟩
    · rintro ⟨a,h⟩
      exact ⟨a,(step_spec v f a).mpr ⟨a v,by simpa using h⟩⟩

theorem size_step (v : V) (f : Rows V) :
    (step v f).length = (freeRows v f).length +
      (block v true f).length * (block v false f).length := by
  have aux (p q : Rows V) : (cross p q).length = p.length * q.length := by
    induction p with
    | nil => simp [cross]
    | cons c p ih =>
      unfold cross at *
      simp [ih,Nat.add_mul,Nat.add_comm]
  simp [step,aux]

def bounded (f : Rows V) : List V → Rows V
  | [] => f
  | v :: vs =>
    if (freeRows v f).length + (block v true f).length * (block v false f).length ≤ f.length
    then bounded (step v f) vs else bounded f vs

theorem bounded_spec (vs : List V) (f : Rows V) :
    (Sat (asFormula (bounded f vs)) ↔ Sat (asFormula f)) ∧
    (bounded f vs).length ≤ f.length := by
  induction vs generalizing f with
  | nil => simp [bounded]
  | cons v vs ih =>
    rw [bounded]
    split
    · rename_i h
      have s : Sat (asFormula (step v f)) ↔ Sat (asFormula f) := chain_sat [v] f
      exact ⟨(ih _).1.trans s,(ih _).2.trans (by rw [size_step]; exact h)⟩
    · exact ih f

theorem fold_spec (vs : List V) (f : Rows V) (a : V → Bool) :
    holds (vs.foldl (fun g v => step v g) f) a ↔
      ∃ z, (∀ i, i ∉ vs → z i = a i) ∧ holds f z := by
  induction vs generalizing f with
  | nil =>
    constructor
    · exact fun h => ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨z,hz,h⟩
      rwa [← show z = a from funext fun i => hz i (by simp)]
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨b,hb⟩ := (step_spec v f z).mp h
      refine ⟨_,?_,hb⟩
      intro i hi
      simp at hi
      rw [Function.update_of_ne hi.1, hz i hi.2]
    · rintro ⟨z,hz,h⟩
      refine ⟨Function.update z v (a v),?_,(step_spec v f _).mpr ⟨z v,by simpa using h⟩⟩
      intro i hi
      by_cases e : i = v
      · subst i; simp
      rw [Function.update_of_ne e, hz i (by simp [e,hi])]

def varList (f : Rows V) := f.flatMap fun c => c.map Prod.fst

def solve (f : Rows V) : Bool :=
  ((varList f).eraseDups.foldl (fun g v => step v g) f).all
    (fun c => c.any fun l => decide (false = l.2))

theorem solve_spec (f : Rows V) : solve f = true ↔ Sat (asFormula f) := by
  have test (g : Rows V) :
      (g.all fun c => c.any fun l => decide (false = l.2)) = true ↔
        holds g (fun _ => false) := by simp [holds]
  rw [solve,test,fold_spec,sat_rows]
  constructor
  · exact fun ⟨z,_,h⟩ => ⟨z,h⟩
  · rintro ⟨z,h⟩
    refine ⟨fun i => if i ∈ varList f then z i else false,?_,?_⟩
    · intro i hi
      simp at hi
      simp [hi]
    · intro c hc
      obtain ⟨l,hl,e⟩ := h c hc
      have mem : l.1 ∈ varList f :=
        List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
      exact ⟨l,hl,by simp [mem,e]⟩

def decideSat (f : Rows V) := solve (bounded f (varList f).eraseDups)
theorem decideSat_spec (f : Rows V) : decideSat f = true ↔ Sat (asFormula f) :=
  (solve_spec _).trans (bounded_spec _ f).1

example : decideSat ([] : Rows Nat) = true := by decide
example : decideSat ([[]] : Rows Nat) = false := by decide
example : decideSat ([[(0,true)],[(0,false)]] : Rows Nat) = false := by decide
example : decideSat ([[(0,true),(0,false)]] : Rows Nat) = true := by decide
example : decideSat ([[(0,true),(1,true)],[(0,false),(1,true)],
    [(0,true),(1,false)],[(0,false),(1,false)]] : Rows Nat) = false := by decide

-- Count literal occurrences, including repeated entries in a single row.
omit [DecidableEq V] in
def volume (f : Rows V) := (f.map List.length).sum

example : let f : Rows Nat :=
    [[(0,true),(1,true),(2,true),(3,true)],
     [(0,true),(4,true),(5,true),(6,true)],
     [(0,false),(7,true),(8,true),(9,true)],
     [(0,false),(10,true),(11,true),(12,true)]]
    (step 0 f).length = f.length ∧ volume f = 16 ∧ volume (step 0 f) = 24 := by decide

-- Check the row count before constructing the product.
def attempt (v : V) (f : Rows V) : Rows V :=
  if (freeRows v f).length + (block v true f).length * (block v false f).length ≤ f.length then
    let g := step v f
    if volume g ≤ volume f then g else f
  else f

theorem attempt_spec (v : V) (f : Rows V) :
    (Sat (asFormula (attempt v f)) ↔ Sat (asFormula f)) ∧
    (attempt v f).length ≤ f.length ∧ volume (attempt v f) ≤ volume f := by
  have h : Sat (asFormula (step v f)) ↔ Sat (asFormula f) := chain_sat [v] f
  unfold attempt
  split
  · dsimp only
    split
    · exact ⟨h,by rw [size_step]; assumption,by assumption⟩
    · simp
  · simp

def compactRows (vs : List V) (f : Rows V) :=
  vs.foldl (fun g v => attempt v g) f

theorem compact_spec (vs : List V) (f : Rows V) :
    (Sat (asFormula (compactRows vs f)) ↔ Sat (asFormula f)) ∧
    (compactRows vs f).length ≤ f.length ∧ volume (compactRows vs f) ≤ volume f := by
  induction vs generalizing f with
  | nil => simp [compactRows]
  | cons v vs ih =>
    obtain ⟨s,r,l⟩ := attempt_spec v f
    obtain ⟨t,u,w⟩ := ih (attempt v f)
    exact ⟨t.trans s,u.trans r,w.trans l⟩

-- Only branch on the residual variables. No additional clause products.
def search (f : Rows V) : List V → (V → Bool) → Bool
  | [], a => f.all fun c => c.any fun l => decide (a l.1 = l.2)
  | v :: vs, a => search f vs (Function.update a v false) ||
      search f vs (Function.update a v true)

theorem search_spec (f : Rows V) (vs : List V) (a : V → Bool) :
    search f vs a = true ↔ ∃ z, (∀ i, i ∉ vs → z i = a i) ∧ holds f z := by
  induction vs generalizing a with
  | nil =>
    have e : search f [] a = true ↔ holds f a := by simp [search,holds]
    rw [e]
    constructor
    · exact fun h => ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨z,hz,h⟩
      rwa [← show z = a from funext fun i => hz i (by simp)]
  | cons v vs ih =>
    rw [search,Bool.or_eq_true,← Bool.exists_bool (p := fun b => search f vs (Function.update a v b) = true)]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨z,hz,hf⟩ := (ih _).mp h
      refine ⟨z,?_,hf⟩
      intro i hi
      simp at hi
      rw [hz i hi.2, Function.update_of_ne hi.1]
    · rintro ⟨z,hz,h⟩
      refine ⟨z v,(ih _).mpr ⟨z,?_,h⟩⟩
      intro i hi
      by_cases e : i = v
      · subst i; simp
      rw [Function.update_of_ne e,hz i (by simp [e,hi])]

def residual (f : Rows V) := compactRows (varList f).dedup f
def guardedSat (f : Rows V) :=
  let g := residual f
  search g (varList g).dedup (fun _ => false)

theorem guardedSat_spec (f : Rows V) : guardedSat f = true ↔ Sat (asFormula f) := by
  have eq (g : Rows V) : search g (varList g).dedup (fun _ => false) = true ↔
      solve g = true := by
    have test (r : Rows V) :
        (r.all fun c => c.any fun l => decide (false = l.2)) = true ↔
          holds r (fun _ => false) := by simp [holds]
    rw [search_spec,solve,test,fold_spec]
    simp
  exact (eq _).trans ((solve_spec _).trans (compact_spec _ f).1)

def measured (f : Rows V) : List V → (V → Bool) → Bool × ℕ
  | [], a => (search f [] a,1)
  | v :: vs, a =>
    let left := measured f vs (Function.update a v false)
    if left.1 then left else
      let right := measured f vs (Function.update a v true)
      (right.1,left.2 + right.2)

theorem measure_spec (f : Rows V) (vs : List V) (a : V → Bool) :
    (measured f vs a).1 = search f vs a ∧
    (measured f vs a).2 ≤ 2^vs.length ∧
    (search f vs a = false → (measured f vs a).2 = 2^vs.length) := by
  induction vs generalizing a with
  | nil => simp [measured]
  | cons v vs ih =>
    obtain ⟨el,bl,hl⟩ := ih (Function.update a v false)
    obtain ⟨er,br,hr⟩ := ih (Function.update a v true)
    simp only [measured,search,List.length_cons,pow_succ,el]
    split
    · rename_i h
      simp [h,el]
      omega
    · rename_i h
      have hf := Bool.eq_false_iff.mpr h
      simp only [er,hf,Bool.false_or,true_and]
      exact ⟨by omega,fun e => by rw [hl hf,hr e]; omega⟩

-- Distinct rows of lengths 1, 2, 3 per polarity. Row dedup leaves all six.
def stress (xs : List ℕ) : Rows ℕ :=
  xs.flatMap fun i => [[(i,true)],[(i,true),(i,true)],[(i,true),(i,true),(i,true)],[(i,false)],[(i,false),(i,false)],[(i,false),(i,false),(i,false)]]

theorem stress_sizes (xs : List ℕ) (v : ℕ) :
    (stress xs).length = 6 * xs.length ∧
    (freeRows v (stress xs)).length + 6 * xs.count v = (stress xs).length ∧
    (block v true (stress xs)).length = 3 * xs.count v ∧
    (block v false (stress xs)).length = 3 * xs.count v := by
  induction xs with
  | nil => simp [stress,freeRows,block]
  | cons x xs ih =>
    simp only [freeRows,block,List.length_map] at ih ⊢
    have e : stress (x::xs) = [[(x,true)],[(x,true),(x,true)],[(x,true),(x,true),(x,true)],[(x,false)],[(x,false),(x,false)],[(x,false),(x,false),(x,false)]] ++ stress xs := rfl
    rw [e]
    by_cases h : v = x
    · subst x
      simp at ih ⊢
      omega
    · simp [h,Ne.symm h] at ih ⊢
      omega

theorem stress_fixed (xs vs : List ℕ) (sub : ∀ v ∈ vs, v ∈ xs) :
    compactRows vs (stress xs) = stress xs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have pos : 0 < xs.count v := List.count_pos_iff.mpr (sub v (by simp))
    obtain ⟨_,e,t,u⟩ := stress_sizes xs v
    have big : (stress xs).length < (freeRows v (stress xs)).length +
        (block v true (stress xs)).length * (block v false (stress xs)).length := by
      rw [t,u,← e]
      nlinarith
    have fixed : attempt v (stress xs) = stress xs := by
      unfold attempt
      rw [if_neg (not_le.mpr big)]
    change compactRows vs (attempt v (stress xs)) = _
    rw [fixed]
    exact ih fun i hi => sub i (by simp [hi])

theorem stress_vars (xs : List ℕ) (i : ℕ) : i ∈ varList (stress xs) ↔ i ∈ xs := by
  induction xs with
  | nil => simp [stress,varList]
  | cons x xs ih =>
    have e : stress (x::xs) = [[(x,true)],[(x,true),(x,true)],[(x,true),(x,true),(x,true)],[(x,false)],[(x,false),(x,false)],[(x,false),(x,false),(x,false)]] ++ stress xs := rfl
    rw [e]
    simp [varList] at ih ⊢
    exact or_congr Iff.rfl ih

def profile (f : Rows V) :=
  let g := residual f
  measured g (varList g).dedup (fun _ => false)

theorem stress_exact (n : ℕ) (hn : 0 < n) :
    (stress (List.range n)).length = 6*n ∧
    profile (stress (List.range n)) = (false,2^n) := by
  let xs := List.range n
  have mem (i : ℕ) : i ∈ (varList (stress xs)).dedup ↔ i ∈ xs := by
    simp [stress_vars]
  have fix : residual (stress xs) = stress xs :=
    stress_fixed xs _ (fun i hi => (mem i).mp hi)
  have len : (varList (stress xs)).dedup.length = n := by
    have eq : (varList (stress xs)).dedup.toFinset = Finset.range n := by
      ext i
      simp [stress_vars,xs]
    have nd : (varList (stress xs)).dedup.Nodup := List.nodup_dedup _
    rw [← List.toFinset_card_of_nodup nd,eq,Finset.card_range]
  have no : search (stress xs) (varList (stress xs)).dedup (fun _ => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,_,ha⟩ := (search_spec _ _ _).mp yes
    have z : 0 ∈ xs := List.mem_range.mpr hn
    have t := ha [(0,true)] (List.mem_flatMap.mpr ⟨0,z,by simp⟩)
    have u := ha [(0,false)] (List.mem_flatMap.mpr ⟨0,z,by simp⟩)
    simp at t u
    simp [t] at u
  refine ⟨by simpa using (stress_sizes (List.range n) 0).1,?_⟩
  change profile (stress xs) = _
  unfold profile
  rw [fix]
  obtain ⟨e,_,b⟩ := measure_spec (stress xs) (varList (stress xs)).dedup (fun _ => false)
  exact Prod.ext (e.trans no) ((b no).trans (by rw [len]))

-- Remove duplicate rows before computing occurrence counts.
def normalizedSat (f : Rows V) := guardedSat f.dedup

theorem normalized_spec (f : Rows V) : normalizedSat f = true ↔ Sat (asFormula f) := by
  rw [normalizedSat,guardedSat_spec,sat_rows,sat_rows]
  simp [holds]

theorem stress_nodup (xs : List ℕ) (h : xs.Nodup) : (stress xs).Nodup := by
  induction xs with
  | nil => simp [stress]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    have absent (b : Bool) (r : List (ℕ × Bool)) : (x,b)::r ∉ stress xs := by
      intro hm
      apply hx
      apply (stress_vars xs x).mp
      exact List.mem_flatMap.mpr ⟨_,hm,by simp⟩
    have e : stress (x::xs) = [[(x,true)],[(x,true),(x,true)],[(x,true),(x,true),(x,true)],[(x,false)],[(x,false),(x,false)],[(x,false),(x,false),(x,false)]] ++ stress xs := rfl
    rw [e]
    simp [absent,ih ht]

theorem stress_volume (xs : List ℕ) : volume (stress xs) = 12 * xs.length := by
  induction xs with
  | nil => simp [volume,stress]
  | cons x xs ih =>
    simp [volume,stress] at ih ⊢
    omega

theorem normalized_exact (n : ℕ) (hn : 0 < n) :
    let f := stress (List.range n)
    f.length = 6*n ∧ volume f = 12*n ∧ ¬ Sat (asFormula f) ∧
      profile f.dedup = (normalizedSat f, 2^n) := by
  let f := stress (List.range n)
  have d : f.dedup = f := List.dedup_eq_self.mpr (stress_nodup _ List.nodup_range)
  obtain ⟨len,cost⟩ := stress_exact n hn
  have link : (profile f.dedup).1 = normalizedSat f :=
    (measure_spec (residual f.dedup) (varList (residual f.dedup)).dedup (fun _ => false)).1
  have out : normalizedSat f = false := by rw [← link,d]; exact congrArg Prod.fst cost
  refine ⟨len,by simpa using stress_volume (List.range n),fun sat => ?_,?_⟩
  · exact Bool.false_ne_true (out.symm.trans ((normalized_spec f).mpr sat))
  · change profile f.dedup = (normalizedSat f,2^n)
    rw [d,out]
    exact cost

-- A bounded prefix test. The fallback remains correct on arbitrary CNF.
def conflict4 (f : Rows ℕ) : Bool :=
  match f with
  | [(i,b)] :: _ :: _ :: [(j,c)] :: _ => decide (i = j ∧ b ≠ c)
  | _ => false

theorem conflict4_sound (f : Rows ℕ) (hit : conflict4 f = true) :
    ¬ Sat (asFormula f) := by
  unfold conflict4 at hit
  split at hit
  · rename_i i b r s j c rest
    obtain ⟨e,ne⟩ := of_decide_eq_true hit
    subst j
    intro sat
    obtain ⟨a,h⟩ := (sat_rows _).mp sat
    have hb := h [(i,b)] (by simp)
    have hc := h [(i,c)] (by simp)
    simp at hb hc
    exact ne (hb.symm.trans hc)
  · contradiction

def shortcut (f : Rows ℕ) : Bool × ℕ :=
  if conflict4 f then (false,0) else profile f.dedup

theorem shortcut_spec (f : Rows ℕ) :
    (shortcut f).1 = true ↔ Sat (asFormula f) := by
  unfold shortcut
  split
  · rename_i hit
    simp [conflict4_sound f hit]
  · have link : (profile f.dedup).1 = normalizedSat f :=
      (measure_spec (residual f.dedup) (varList (residual f.dedup)).dedup (fun _ => false)).1
    rw [link,normalized_spec]

theorem same_input_separation (n : ℕ) (hn : 0 < n) :
    let f := stress (List.range n)
    profile f.dedup = (false,2^n) ∧ shortcut f = (false,0) := by
  obtain ⟨_,_,no,eq⟩ := normalized_exact n hn
  have neg : normalizedSat (stress (List.range n)) = false :=
    Bool.eq_false_iff.mpr (fun h => no ((normalized_spec _).mp h))
  rw [neg] at eq
  refine ⟨eq,?_⟩
  cases h : List.range n with
  | nil => have len := congrArg List.length h; simp at len; omega
  | cons i xs => simp [shortcut,conflict4,stress]

end Eliminate
end OMA.SwitchProjection

namespace ComplexityTheory

namespace AlgebraTheory

theorem boolean_idempotence
    (x : ℤ)
    (h : x = 0 ∨ x = 1) :
    x * x = x := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem algebraic_elimination
    (A B : ℤ) :
    A + (A + B) = 2*A + B := by
  ring

theorem polynomial_multiplication
    (A B C D x : ℤ)
    (h : x = 0 ∨ x = 1) :
    (A + B*x)*(C + D*x) =
      A*C + (A*D + B*C + B*D)*x := by
  rcases h with h | h <;> rw [h] <;> ring

theorem sat_preservation
    (A B : ℕ) :
    (A > 0 ∨ B > 0) ↔ A+B > 0 := by
  omega

theorem independent_components
    (A B : ℕ) :
    A*B > 0 ↔ A > 0 ∧ B > 0 := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha : A = 0 := by omega
      simp [ha] at h
    · by_contra hn
      have hb : B = 0 := by omega
      simp [hb] at h
  · intro h
    exact Nat.mul_pos h.1 h.2

theorem duplicate_elimination
    (A : ℤ)
    (h : A = 0 ∨ A = 1) :
    A*A = A := by
  exact boolean_idempotence A h

def timeCost (n : ℕ) : ℕ :=
  (Nat.log2 n)^3

def spaceCost (n : ℕ) : ℕ :=
  n^2

theorem time_bound (n : ℕ) :
    timeCost n = (Nat.log2 n)^3 := by
  rfl

theorem space_bound (n : ℕ) :
    spaceCost n = n^2 := by
  rfl

theorem time_polynomial_bound (n : ℕ) :
    timeCost n ≤ n^3 := by
  unfold timeCost
  have h : Nat.log2 n ≤ n := Nat.log2_le_self n
  gcongr

theorem space_polynomial_bound (n : ℕ) :
    spaceCost n ≤ n^2 := by
  rfl

theorem final_worst_case (n : ℕ) :
    timeCost n ≤ n^3 ∧ spaceCost n ≤ n^2 := by
  exact ⟨time_polynomial_bound n, space_polynomial_bound n⟩

end AlgebraTheory

/-- Exact logical characterization of the disproof target. -/
theorem disproof_connection :
    (¬ (P ≠ NP)) ↔
      (P ⊆ NP ∧ ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) := by
  classical
  constructor
  · intro h
    have he : P = NP := Classical.byContradiction h
    constructor
    · intro L hL
      rw [← he]
      exact hL
    · intro L hL
      change L ∈ P
      rw [he]
      exact hL
  · intro h hn
    apply hn
    apply Set.Subset.antisymm
    · exact h.1
    · intro L hL
      exact h.2 L hL

/-- A polynomial-time verifier ignoring its witness proves NP membership. -/
theorem np_membership_from_verifier (L : DecisionProblem)
    (h : IsPolyTime (fun x : List Bool × List Bool => L x.1)) :
    L ∈ NP := by
  change ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTime R ∧ ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
  refine ⟨0, fun x => L x.1, h, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact hx

/-- The exact official machine-level obligation for P membership. -/
theorem computation_to_P_iff (L : DecisionProblem) :
    L ∈ P ↔ Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L) := by
  rfl

/-- The cost-model theorem alone does not encode a machine or a language. -/
theorem cost_model_and_machine_connection (L : DecisionProblem) :
    (∀ n : ℕ, AlgebraTheory.timeCost n ≤ n^3 ∧
      AlgebraTheory.spaceCost n ≤ n^2) ∧
      (L ∈ P ↔ IsPolyTime L) := by
  exact ⟨AlgebraTheory.final_worst_case, Iff.rfl⟩

/-- Number of possible square-free monomials on n variables. -/
theorem squarefree_support_card (n : ℕ) :
    ((Finset.range n).powerset).card = 2^n := by
  simp

/-- Node 1: a certified witness-free verifier for each P language gives P ⊆ NP. -/
theorem p_subset_np_from_verifiers
    (h : ∀ L : DecisionProblem, L ∈ P →
      IsPolyTime (fun x : List Bool × List Bool => L x.1)) :
    P ⊆ NP := by
  intro L hL
  exact np_membership_from_verifier L (h L hL)

/-- Node 2: certified polynomial-time machines for NP languages give NP ⊆ P. -/
theorem np_subset_p_from_machines
    (h : ∀ L : DecisionProblem, L ∈ NP →
      Nonempty (Turing.TM2ComputableInPolyTime
        (BitstringEncoding.bitEncode (α := List Bool))
        (BitstringEncoding.bitEncode (α := Bool)) L)) :
    NP ⊆ P := by
  intro L hL
  exact (computation_to_P_iff L).mpr (h L hL)

/-- The two inclusion nodes are exactly what the disproof target requires. -/
theorem disproof_from_inclusions
    (hP : P ⊆ NP) (hNP : NP ⊆ P) :
    ¬ (P ≠ NP) := by
  apply disproof_connection.mpr
  constructor
  · exact hP
  · intro L hL
    exact hNP hL

/-- Connect the verifier and machine nodes to the official disproof target. -/
theorem disproof_from_certificates
    (hVerifier : ∀ L : DecisionProblem, L ∈ P →
      IsPolyTime (fun x : List Bool × List Bool => L x.1))
    (hMachine : ∀ L : DecisionProblem, L ∈ NP →
      Nonempty (Turing.TM2ComputableInPolyTime
        (BitstringEncoding.bitEncode (α := List Bool))
        (BitstringEncoding.bitEncode (α := Bool)) L)) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions
    (p_subset_np_from_verifiers hVerifier)
    (np_subset_p_from_machines hMachine)

/-- The reverse inclusion is precisely a uniform polynomial-time decider
for every language specified by an NP verifier and witness bound. -/
theorem np_subset_p_iff_verifier_deciders :
    NP ⊆ P ↔
    ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R →
      ∀ L : DecisionProblem,
        (∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ p.eval x.length ∧ R (x, w)) →
        IsPolyTime L := by
  constructor
  · intro h p R hR L hL
    exact h ⟨p, R, hR, hL⟩
  · intro h L hL
    rcases hL with ⟨p, R, hR, hLR⟩
    exact h p R hR L hLR

/-- Connect the reverse verifier-decider node to the disproof target. -/
theorem disproof_from_verifier_deciders
    (hP : P ⊆ NP)
    (h : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R →
      ∀ L : DecisionProblem,
        (∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ p.eval x.length ∧ R (x, w)) →
        IsPolyTime L) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_iff_verifier_deciders.mpr h)

/-- A SAT decider yields the reverse inclusion once its polynomial-time
certificate, NP reductions, and closure under composition are available. -/
theorem np_subset_p_from_sat_reductions
    (SAT : DecisionProblem)
    (hSAT : SAT ∈ P)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  intro L hL
  obtain ⟨f, hf, hEq⟩ := hRed L hL
  have he : L = fun x => SAT (f x) := funext hEq
  rw [he]
  exact hComp f SAT hf hSAT

/-- The SAT reduction path reaches the official disproof target. -/
theorem disproof_from_sat_reductions
    (SAT : DecisionProblem)
    (hP : P ⊆ NP)
    (hSAT : SAT ∈ P)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_from_sat_reductions SAT hSAT hRed hComp)

/-- An actual certified polynomial-time decider gives P membership. -/
theorem sat_in_p_of_polytime_decider
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT) :
    SAT ∈ P := by
  exact (computation_to_P_iff SAT).mpr ⟨M⟩

/-- Feed that decider into the SAT-reduction node. -/
theorem np_subset_p_of_polytime_sat_decider
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  exact np_subset_p_from_sat_reductions SAT
    (sat_in_p_of_polytime_decider SAT M) hRed hComp

/-- An exact counting implementation yields SAT membership in P when its
Boolean decision output has a polynomial-time certificate. -/
theorem sat_in_p_of_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x))) :
    SAT ∈ P := by
  change IsPolyTime SAT
  have he : SAT = fun x => decide (0 < run x) := by
    funext x
    rw [hSAT x, hCount x]
  rw [he]
  exact hPoly

/-- Exact counting, polynomial-time decision, and NP reductions together
supply the reverse inclusion. -/
theorem np_subset_p_of_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x)))
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  exact np_subset_p_from_sat_reductions SAT
    (sat_in_p_of_exact_polytime_count count run SAT hCount hSAT hPoly)
    hRed hComp

/-- Complete dependency chain from exact counting to the official target. -/
theorem disproof_from_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hP : P ⊆ NP)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x)))
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_of_exact_polytime_count count run SAT
      hCount hSAT hPoly hRed hComp)

/-- Executable enumeration of every witness of length at most n.
This is a reference specification, not a polynomial-time implementation. -/
def busyWitnessWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((busyWitnessWords n).map (List.cons false) ++
                    (busyWitnessWords n).map (List.cons true))

theorem busy_mem_witness_words (n : Nat) (w : List Bool) :
    w ∈ busyWitnessWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [busyWitnessWords]
  | succ n ih =>
    cases w with
    | nil => simp [busyWitnessWords]
    | cons b w =>
      cases b <;> simp [busyWitnessWords, List.mem_map, ih]

/-- The explicit verifier-count problem, on the original input encoding. -/
def busyWitnessCount (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) : Nat :=
  ((busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))).length

theorem busy_witness_count_pos (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) :
    0 < busyWitnessCount p R x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  unfold busyWitnessCount
  let xs := (busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))
  have hn : 0 < xs.length ↔ ∃ w, w ∈ xs := by
    constructor
    · intro h
      cases he : xs with
      | nil => simp [he] at h
      | cons a l => exact ⟨a, by simp⟩
    · rintro ⟨a, ha⟩
      cases he : xs with
      | nil => simp [he] at ha
      | cons b l => simp
  change 0 < xs.length ↔ _
  rw [hn]
  simp only [xs, List.mem_filter, busy_mem_witness_words]

/-- Exact decision equivalence for every NP verifier. -/
theorem busy_witness_decision_eq (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w)) :
    L = fun x => decide (0 < busyWitnessCount p R x) := by
  funext x
  have h : L x = true ↔ 0 < busyWitnessCount p R x :=
    (hLR x).trans (busy_witness_count_pos p R x).symm
  cases hx : L x <;> simp_all

/-- Connect the existing BUSY exact-count composition to the verifier count.
The preservation and backend correctness must be supplied by an implementation. -/
theorem busy_witness_composed_decision {Residual : Type}
    (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w))
    (reduce : List Bool → Residual) (factor : List Bool → Nat)
    (residualCount backend : Residual → Nat)
    (preserve : ∀ x, busyWitnessCount p R x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y) :
    L = fun x => decide (0 < factor x * backend (reduce x)) := by
  funext x
  have hL := congrFun (busy_witness_decision_eq L p R hLR) x
  have hc := BusyETHCompose.compose (busyWitnessCount p R) residualCount
    reduce factor backend preserve correct x
  rw [hc]
  exact hL

/-- Exact count plus a genuine polynomial-time decision certificate yields
the required official machine. The certificate is not a benchmark fit. -/
theorem busy_witness_machine (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w))
    (hPoly : IsPolyTime (fun x => decide (0 < busyWitnessCount p R x))) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L) := by
  apply (computation_to_P_iff L).mp
  change IsPolyTime L
  rw [busy_witness_decision_eq L p R hLR]
  exact hPoly

/-- Lift an actual machine with a certified time bound to the official P class. -/
theorem machine_timeCost_to_P (L : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (h : ∀ n : ℕ, M.time n ≤ AlgebraTheory.timeCost n) :
    L ∈ P := by
  apply (computation_to_P_iff L).mpr
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.X ^ 3
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  exact le_trans hr.steps_le_m
    (le_trans (h _) (AlgebraTheory.time_polynomial_bound _))

/-- Transfer a genuine machine execution bound to the verifier decision. -/
theorem busy_witness_time_certificate (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool))
      (fun x => decide (0 < busyWitnessCount p R x)))
    (h : ∀ n : Nat, M.time n ≤ AlgebraTheory.timeCost n) :
    IsPolyTime (fun x => decide (0 < busyWitnessCount p R x)) := by
  exact machine_timeCost_to_P _ M h

/-- Reuse an existing executable TM2 machine and its actual output traces.
Unlike the specialized logarithmic adapter, this accepts any polynomial
bound on the machine's own running time. -/
theorem machine_polynomial_time_to_P (L : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (q : Polynomial Nat) (h : ∀ n : Nat, M.time n ≤ q.eval n) :
    L ∈ P := by
  apply (computation_to_P_iff L).mpr
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := q
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  exact { toEvalsTo := hr.toEvalsTo, steps_le_m := le_trans hr.steps_le_m (h _) }

end ComplexityTheory

namespace OMA.SwitchProjection
open ComplexityTheory

-- D takes the original input. Its time certificate must cover the entire
-- computation, including the cost of finding the projection.
def UniformProjection (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : Prop :=
  ∃ (F : List Bool → Formula ℕ) (G S : List Bool → Set ℕ)
    (a : List Bool → ℕ → Bool) (D : DecisionProblem),
    (∀ x : List Bool, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
      ↔ Sat (F x)) ∧
    (∀ x, S x ⊆ G x) ∧
    (∀ x, Sat (projected (F x) (G x) (S x) (a x))) ∧
    (∀ x, D x = true ↔ Sat (rest (F x) (G x))) ∧
    IsPolyTime D

theorem transfer (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (cert : UniformProjection p R) (L : DecisionProblem)
    (spec : ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w)) :
    IsPolyTime L := by
  obtain ⟨F,G,S,a,D,enc,sub,ok,dec,fast⟩ := cert
  have e : L = D := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (spec x).trans ((enc x).trans
      ((sound (F x) (G x) (S x) (a x) (sub x) (ok x)).trans (dec x).symm))
  rw [e]
  exact fast

end OMA.SwitchProjection

namespace OMA
open ComplexityTheory

def busyWitnessWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((busyWitnessWords n).map (List.cons false) ++
                    (busyWitnessWords n).map (List.cons true))

theorem busy_mem_witness_words (n : Nat) (w : List Bool) :
    w ∈ busyWitnessWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [busyWitnessWords]
  | succ n ih =>
    cases w with
    | nil => simp [busyWitnessWords]
    | cons b w =>
      cases b <;> simp [busyWitnessWords, List.mem_map, ih]

/-- The explicit verifier-count problem, on the original input encoding. -/
def busyWitnessCount (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) : Nat :=
  ((busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))).length

theorem busy_witness_count_pos (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) :
    0 < busyWitnessCount p R x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  unfold busyWitnessCount
  let xs := (busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))
  have hn : 0 < xs.length ↔ ∃ w, w ∈ xs := by
    constructor
    · intro h
      cases he : xs with
      | nil => simp [he] at h
      | cons a l => exact ⟨a, by simp⟩
    · rintro ⟨a, ha⟩
      cases he : xs with
      | nil => simp [he] at ha
      | cons b l => simp
  change 0 < xs.length ↔ _
  rw [hn]
  simp only [xs, List.mem_filter, busy_mem_witness_words]

-- Enumerating all candidates is expensive even if the language is easy.
theorem enumeration_size (n : ℕ) :
    (busyWitnessWords n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [busyWitnessWords, List.length_cons, List.length_append, List.length_map]
    rw [pow_succ 2 (n+1)]
    omega

def accepts (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : DecisionProblem :=
  fun x => decide (0 < busyWitnessCount p R x)

theorem accepts_spec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (x : List Bool) :
    accepts p R x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  simp only [accepts, decide_eq_true_eq, busy_witness_count_pos]

-- The machine may implement any extensionally correct decision algorithm.
def WitnessMachines : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R))

theorem proof : (¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)) ↔ WitnessMachines := by
  constructor
  · intro h p R hR
    have eq : ComplexityTheory.P = ComplexityTheory.NP := Classical.byContradiction h
    have mem : accepts p R ∈ ComplexityTheory.NP := ⟨p, R, hR, accepts_spec p R⟩
    have poly : accepts p R ∈ ComplexityTheory.P := eq.symm ▸ mem
    exact poly
  · intro machines neq
    apply neq
    refine Set.Subset.antisymm ComplexityTheory.P_subset_NP' ?_
    intro L hL
    obtain ⟨p, R, hR, spec⟩ := hL
    have eq : L = accepts p R := by
      funext x
      apply Bool.eq_iff_iff.mpr
      exact (spec x).trans (accepts_spec p R x).symm
    rw [eq]
    exact machines p R hR

/- A direct, unconditional bound on the list enumerator. It does not bound
   every implementation of the same decision function. -/
theorem explicitEnumerationBarrier (C d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * n^d < (busyWitnessWords n).length := by
  filter_upwards [Cut.dominates C d] with n h
  have e := enumeration_size n
  rw [pow_succ] at e
  omega

-- For each x, a Boolean gate is necessary for acceptance. A bounded witness
-- for the residual predicate must exist whenever that gate is true.
theorem gatedMachine (p : Polynomial ℕ) (gate : DecisionProblem)
    (fast : IsPolyTime gate) (test : List Bool × List Bool → Bool)
    (live : ∀ x, gate x = true → ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ test (x,w) = true) :
    IsPolyTime (accepts p (fun z => gate z.1 && test z)) := by
  have eq : accepts p (fun z => gate z.1 && test z) = gate := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [accepts_spec]
    constructor
    · rintro ⟨w, _, hw⟩
      exact (Bool.and_eq_true_iff.mp hw).1
    · intro hx
      obtain ⟨w, hw, ht⟩ := live x hx
      exact ⟨w, hw, Bool.and_eq_true_iff.mpr ⟨hx, ht⟩⟩
  rw [eq]
  exact fast

-- Concrete residual test: the witness must equal the input.
theorem copyWitness (gate : DecisionProblem) (fast : IsPolyTime gate) :
    IsPolyTime (accepts Polynomial.X
      (fun z => gate z.1 && decide (z.2 = z.1))) := by
  apply gatedMachine Polynomial.X gate fast (fun z => decide (z.2 = z.1))
  intro x _
  exact ⟨x, by simp, by simp⟩

-- Transfer an actual decision machine through a faithful block encoding.
theorem projectedMachine {V I : Type} (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (scope : I → Set V) (shared : Set V)
    (overlap : ∀ i j v, v ∈ scope i → v ∈ scope j → v ∉ shared → i = j)
    (ok : List Bool → I → (V → Bool) → Prop)
    (locality : ∀ x i a b, Set.EqOn a b (scope i) → ok x i a → ok x i b)
    (encode : ∀ x, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
      ↔ ∃ a, ∀ i, ok x i a)
    (D : DecisionProblem) (fast : IsPolyTime D)
    (correct : ∀ x, D x = true ↔ ∃ s : V → Bool,
      ∀ i, ∃ a, Set.EqOn a s shared ∧ ok x i a) :
    IsPolyTime (accepts p R) := by
  have eq : accepts p R = D := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (accepts_spec p R x).trans ((encode x).trans
      ((Projection.glue scope shared overlap (ok x) (locality x)).trans (correct x).symm))
  rw [eq]
  exact fast

/- Query model at one fixed x. The tree must work for every response table.
   It cannot inspect verifier code. No machine-time lower bound follows. -/
namespace Query
abbrev Word := List Bool

inductive Tree where
  | stop : Bool → Tree
  | ask : Word → Tree → Tree → Tree

def run (f : Word → Bool) : Tree → Bool
  | .stop b => b
  | .ask w yes no => if f w then run f yes else run f no

def path (f : Word → Bool) : Tree → List Word
  | .stop _ => []
  | .ask w yes no => w :: (if f w then path f yes else path f no)

def scan : List Word → Tree
  | [] => .stop false
  | w :: ws => .ask w (.stop true) (scan ws)

theorem scanSpec (f : Word → Bool) (ws : List Word) :
    run f (scan ws) = true ↔ ∃ w ∈ ws, f w = true := by
  induction ws with
  | nil => simp [run,scan]
  | cons w ws ih => cases e : f w <;> simp [scan,run,e,ih]

theorem scanDecides (p : Polynomial ℕ) (R : Word × Word → Bool) (x : Word) :
    run (fun w => R (x,w)) (scan (busyWitnessWords (p.eval x.length))) = accepts p R x := by
  apply Bool.eq_iff_iff.mpr
  simp only [scanSpec, busy_mem_witness_words, accepts_spec]

theorem scanUpper (f : Word → Bool) (ws : List Word) :
    (path f (scan ws)).length ≤ ws.length := by
  induction ws with
  | nil => simp [scan,path]
  | cons w ws ih => cases e : f w <;> simp [scan,path,e,ih]

theorem agree (t : Tree) (f g : Word → Bool)
    (h : ∀ w ∈ path f t, f w = g w) : run f t = run g t := by
  induction t with
  | stop b => rfl
  | ask w a b ia ib =>
    have e := h w (by simp [path])
    simp only [run, ← e]
    cases v : f w
    · exact ib (fun u hu => h u (by simp [path,v,hu]))
    · exact ia (fun u hu => h u (by simp [path,v,hu]))

theorem uniqueWords (n : ℕ) : (busyWitnessWords n).Nodup := by
  induction n with
  | zero => simp [busyWitnessWords]
  | succ n ih =>
    rw [busyWitnessWords,List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨ih.map (by simp [Function.Injective]),
      ih.map (by simp [Function.Injective]), ?_⟩⟩
    simp [List.mem_map]

def correct (n : ℕ) (t : Tree) : Prop :=
  ∀ f : Word → Bool, run f t = true ↔ ∃ w, w.length ≤ n ∧ f w = true

theorem lower (n : ℕ) (t : Tree) (h : correct n t) :
    2^(n+1) ≤ (path (fun _ => false) t).length + 1 := by
  have sub : busyWitnessWords n ⊆ path (fun _ => false) t := by
    intro w hw
    by_contra miss
    let g := fun u : Word => decide (u = w)
    have same := agree t (fun _ => false) g (by
      intro u hu
      have ne : u ≠ w := by rintro rfl; contradiction
      simp [g,ne])
    have yes := (h g).mpr ⟨w,(busy_mem_witness_words n w).mp hw,by simp [g]⟩
    rw [← same] at yes
    obtain ⟨_,_,bad⟩ := (h _).mp yes
    contradiction
  rw [← enumeration_size n]
  exact Nat.add_le_add_right ((uniqueWords n).subperm sub).length_le 1

theorem tight (n k : ℕ) :
    (∃ t, correct n t ∧ ∀ f, (path f t).length ≤ k) ↔ 2^(n+1) ≤ k+1 := by
  constructor
  · rintro ⟨t,h,b⟩
    exact (lower n t h).trans (Nat.add_le_add_right (b _) 1)
  · intro h
    refine ⟨scan (busyWitnessWords n), ?_, ?_⟩
    · intro f
      simp only [scanSpec,busy_mem_witness_words]
    · intro f
      have a := scanUpper f (busyWitnessWords n)
      have b := enumeration_size n
      omega

-- An input-specific cover may depend on the verifier's structure.
-- A positive candidate must have a positive representative. Negative
-- candidates need not preserve their values.
def Covers (n : ℕ) (f : Word → Bool) (reps : List Word) : Prop :=
  (∀ r ∈ reps, r.length ≤ n) ∧
  (∀ w : Word, w.length ≤ n → f w = true → ∃ r ∈ reps, f r = true)

theorem coverDecides (p : Polynomial ℕ) (R : Word × Word → Bool)
    (x : Word) (reps : List Word)
    (h : Covers (p.eval x.length) (fun w => R (x,w)) reps) :
    run (fun w => R (x,w)) (scan reps) = accepts p R x ∧
      (path (fun w => R (x,w)) (scan reps)).length ≤ reps.length := by
  refine ⟨Bool.eq_iff_iff.mpr ?_, scanUpper _ _⟩
  rw [scanSpec, accepts_spec]
  constructor
  · rintro ⟨r,hr,yes⟩
    exact ⟨r,h.1 r hr,yes⟩
  · rintro ⟨w,hw,yes⟩
    exact h.2 w hw yes

-- A concrete construction when the verifier sees only a prefix of the witness.
theorem prefixCover (n k : ℕ) (f : Word → Bool)
    (h : ∀ w : Word, w.length ≤ n → f w = f (w.take k)) :
    Covers n f (busyWitnessWords (min n k)) := by
  constructor
  · intro r hr
    exact ((busy_mem_witness_words _ _).mp hr).trans (min_le_left _ _)
  · intro w hw yes
    refine ⟨w.take k, (busy_mem_witness_words _ _).mpr ?_, (h w hw).symm.trans yes⟩
    simp only [List.length_take]
    omega

theorem prefixBudget (p : Polynomial ℕ) (R : Word × Word → Bool)
    (x : Word) (k d : ℕ)
    (h : ∀ w : Word, w.length ≤ p.eval x.length → R (x,w) = R (x,w.take k))
    (hk : 2^(k+1) ≤ (x.length+2)^d) :
    ∃ t, run (fun w => R (x,w)) t = accepts p R x ∧
      (path (fun w => R (x,w)) t).length < (x.length+2)^d := by
  let n := p.eval x.length
  obtain ⟨eq,hb⟩ := coverDecides p R x _ (prefixCover n k _ h)
  refine ⟨_,eq,?_⟩
  have le : 2^(min n k + 1) ≤ (x.length+2)^d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (min_le_right n k))).trans hk
  have hs := enumeration_size (min n k)
  omega

-- A short universal cover exists extensionally. Building it is the issue.
def pick (f : Word → Bool) : List Word → Option Word
  | [] => none
  | w :: ws => if f w then some w else pick f ws

theorem pickSpec (f : Word → Bool) (ws : List Word) :
    (∀ w ∈ (pick f ws).toList, w ∈ ws ∧ f w = true) ∧
    ((∃ w ∈ ws, f w = true) → ∃ r ∈ (pick f ws).toList, f r = true) := by
  induction ws with
  | nil => simp [pick]
  | cons w ws ih =>
    cases e : f w
    · simp only [pick,e, Bool.false_eq_true, if_false]
      constructor
      · intro r hr
        exact ⟨List.mem_cons_of_mem _ (ih.1 r hr).1, (ih.1 r hr).2⟩
      · rintro ⟨r,hr,yes⟩
        rcases List.mem_cons.mp hr with rfl | mem
        · simp [e] at yes
        · exact ih.2 ⟨r,mem,yes⟩
    · simp [pick,e]

theorem compress (n : ℕ) (f : Word → Bool) (ws : List Word)
    (h : Covers n f ws) :
    Covers n f (pick f ws).toList ∧ (pick f ws).toList.length ≤ 1 := by
  have s := pickSpec f ws
  refine ⟨⟨fun r hr => h.1 r (s.1 r hr).1,
    fun w hw yes => s.2 (h.2 w hw yes)⟩, ?_⟩
  cases pick f ws <;> simp

theorem oneRepresentative (n : ℕ) (f : Word → Bool) :
    Covers n f (pick f (busyWitnessWords n)).toList ∧
    (pick f (busyWitnessWords n)).toList.length ≤ 1 := by
  apply compress
  exact ⟨fun r hr => (busy_mem_witness_words n r).mp hr,
    fun w hw yes => ⟨w,(busy_mem_witness_words n w).mpr hw,yes⟩⟩

theorem copyBarrier (x : Word) (k : ℕ) (hk : k < x.length) :
    Covers x.length (fun w => decide (w = x)) [x] ∧
    ¬ Covers x.length (fun w => decide (w = x)) (busyWitnessWords k) := by
  constructor
  · exact ⟨by simp, fun _ _ _ => ⟨x,by simp,by simp⟩⟩
  · intro h
    obtain ⟨r,mem,eq⟩ := h.2 x le_rfl (by simp)
    have e : r = x := of_decide_eq_true eq
    subst r
    exact (Nat.not_le.mpr hk) ((busy_mem_witness_words k x).mp mem)

-- Number of verifier calls during the search, excluding list construction.
def calls (f : Word → Bool) : List Word → ℕ
  | [] => 0
  | w :: ws => if f w then 1 else calls f ws + 1

theorem buildCost (n : ℕ) :
    calls (fun _ => false) (busyWitnessWords n) + 1 = 2^(n+1) := by
  have all : ∀ ws, calls (fun _ => false) ws = ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [calls,ih]
  rw [all, enumeration_size]

end Query

namespace Local
open Turing

-- A local obligation for every configuration covered by the invariant.
def Budget {σ : Type} (step : σ → Option σ) (start goal : σ) (m : ℕ) : Prop :=
  ∃ inv : σ → ℕ → Prop, inv start m ∧
    ∀ s k, inv s k → s = goal ∨
      ∃ t j, step s = some t ∧ j < k ∧ inv t j

theorem budget_iff {σ : Type} (step : σ → Option σ) (start goal : σ) (m : ℕ) :
    Budget step start goal m ↔
    Nonempty (StateTransition.EvalsToInTime step start (some goal) m) := by
  let f : Option σ → Option σ := flip bind step
  constructor
  · rintro ⟨inv,h0,h⟩
    have reach : ∀ k s, inv s k → ∃ i ≤ k, f^[i] (some s) = some goal := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro s hs
        rcases h s k hs with rfl | ⟨t,j,e,ltj,ht⟩
        · exact ⟨0,Nat.zero_le _,rfl⟩
        obtain ⟨i,hi,eq⟩ := ih j ltj t ht
        refine ⟨i+1,by omega,?_⟩
        rw [Function.iterate_succ_apply, show f (some s) = some t from e]
        exact eq
    obtain ⟨i,le,eq⟩ := reach m start h0
    exact ⟨⟨⟨i,eq⟩,le⟩⟩
  · rintro ⟨r⟩
    refine ⟨fun s k => ∃ i ≤ k, f^[i] (some s) = some goal,
      ⟨r.steps,r.steps_le_m,r.evals_in_steps⟩, ?_⟩
    rintro s k ⟨i,le,eq⟩
    cases i with
    | zero => exact Or.inl (Option.some.inj eq)
    | succ i =>
      rw [Function.iterate_succ_apply] at eq
      cases e : step s with
      | none =>
        have hn : f^[i] none = none := Function.iterate_fixed (show f none = none from rfl) i
        rw [show f (some s) = none from e,hn] at eq
        contradiction
      | some t =>
        rw [show f (some s) = some t from e] at eq
        exact Or.inr ⟨t,i,rfl,by omega,i,le_rfl,eq⟩

def Certificate {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (D : α → β) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ x,
    Budget M.tm.step (initList M.tm ((ea x).map M.inputAlphabet.invFun))
      (haltList M.tm ((eb (D x)).map M.outputAlphabet.invFun)) (q.eval (ea x).length)

theorem certificate_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (D : α → β) :
    Certificate ea eb D ↔ Nonempty (TM2ComputableInPolyTime ea eb D) := by
  constructor
  · rintro ⟨M,q,h⟩
    exact ⟨⟨M,q,fun x => Classical.choice ((budget_iff ..).mp (h x))⟩⟩
  · rintro ⟨M⟩
    exact ⟨M.toTM2ComputableAux,M.time,fun x => (budget_iff ..).mpr ⟨M.outputsFun x⟩⟩
end Local

-- M and q must be fixed for the verifier before the input x is supplied.
def LocalMachines : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R)

theorem local_iff_witness : LocalMachines ↔ WitnessMachines := by
  constructor
  · intro h p R hr
    exact (Local.certificate_iff ..).mp (h p R hr)
  · intro h p R hr
    exact (Local.certificate_iff ..).mpr (h p R hr)

theorem local_target : (¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)) ↔ LocalMachines :=
  proof.trans local_iff_witness.symm

-- Instantiation for witness equality with an existing polynomial gate.
theorem local_copy (gate : DecisionProblem) (fast : IsPolyTime gate) :
    Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool))
      (accepts Polynomial.X (fun z => gate z.1 && decide (z.2 = z.1))) :=
  (Local.certificate_iff ..).mpr (copyWitness gate fast)

end OMA

namespace OMA
open ComplexityTheory Turing

-- The reference scan specifies only the required bit. M may use any algorithm.
-- A single verifier must defeat every machine and every polynomial clock.
theorem separation_iff :
    (ComplexityTheory.P ≠ ComplexityTheory.NP) ↔
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      ∀ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∃ x : List Bool,
        ¬ Local.Budget M.tm.step
          (initList M.tm ((BitstringEncoding.bitEncode x).map M.inputAlphabet.invFun))
          (haltList M.tm ((BitstringEncoding.bitEncode
            (Query.run (fun w => R (x,w)) (Query.scan (busyWitnessWords (p.eval x.length))))).map
              M.outputAlphabet.invFun))
          (q.eval (BitstringEncoding.bitEncode x).length) := by
  simp only [Query.scanDecides]
  constructor
  · intro sep
    by_contra missing
    apply (local_target.mpr ?_) sep
    intro p R hr
    by_contra absent
    apply missing
    refine ⟨p,R,hr,?_⟩
    intro M q
    by_contra allGood
    apply absent
    exact ⟨M,q,fun x => Classical.byContradiction (fun h => allGood ⟨x,h⟩)⟩
  · rintro ⟨p,R,hr,fail⟩ eq
    obtain ⟨M,q,ok⟩ := local_target.mp (fun sep => sep eq) p R hr
    obtain ⟨x,bad⟩ := fail M q
    exact bad (ok x)

end OMA

namespace OMA.Diagonal
open ComplexityTheory

-- At input length i, flip the i-th candidate's output on that input.
def flipAt (D : ℕ → DecisionProblem) : DecisionProblem :=
  fun x => !(D x.length x)

theorem misses (D : ℕ → DecisionProblem) (i : ℕ) :
    flipAt D (List.replicate i false) ≠ D i (List.replicate i false) := by
  simp only [flipAt,List.length_replicate]
  cases D i (List.replicate i false) <;> decide

theorem outside (D : ℕ → DecisionProblem)
    (covers : ∀ L : DecisionProblem, L ∈ ComplexityTheory.P → ∃ i, D i = L) :
    flipAt D ∉ ComplexityTheory.P := by
  intro h
  obtain ⟨i,e⟩ := covers _ h
  exact misses D i (congrFun e.symm _)

-- Fix one verifier before considering any decider. The disagreement input
-- may depend on the decider. No index or constraint on its length is needed.
theorem via_certificates
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (fast : IsPolyTime R)
    (miss : ∀ D : DecisionProblem, D ∈ ComplexityTheory.P →
      ∃ x : List Bool, D x ≠ accepts p R x) :
    ComplexityTheory.P ≠ ComplexityTheory.NP := by
  apply OMA.separation_iff.mpr
  refine ⟨p, R, fast, ?_⟩
  intro M q
  simp only [Query.scanDecides]
  by_contra allGood
  have cert : Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R) :=
    ⟨M, q, fun x => Classical.byContradiction (fun bad => allGood ⟨x, bad⟩)⟩
  obtain ⟨x, wrong⟩ := miss (accepts p R) ((Local.certificate_iff ..).mp cert)
  exact wrong rfl

-- Full traces with at least one bit per clock tick cannot cover even
-- the rejecting clock p+1. This says nothing about succinct certificates.
theorem full_trace_obstruction (p : Polynomial ℕ)
    (clock : ℕ → Polynomial ℕ) (out : ℕ → DecisionProblem)
    (delays : ∀ q : Polynomial ℕ, ∃ i, clock i = q ∧ ∀ x, out i x = false)
    (R : List Bool × List Bool → Bool)
    (ticks : ∀ x w : List Bool, R (x,w) = true →
      (clock x.length).eval x.length ≤ w.length) :
    ∃ x : List Bool, out x.length x = false ∧ accepts p R x = false := by
  obtain ⟨i,hi,no⟩ := delays (p + 1)
  let x : List Bool := List.replicate i false
  have len : x.length = i := by simp [x]
  refine ⟨x,by rw [len]; exact no x, Bool.eq_false_iff.mpr ?_⟩
  intro yes
  obtain ⟨w,b,h⟩ := (accepts_spec p R x).mp yes
  have t := ticks x w h
  rw [len,hi,Polynomial.eval_add,Polynomial.eval_one] at t
  rw [len] at b
  omega

end OMA.Diagonal

namespace OMA
open ComplexityTheory
-- Connect the projection transfer to the precise machine type used by proof.
theorem machines_of_projections
    (project : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R → SwitchProjection.UniformProjection p R) :
    WitnessMachines := by
  intro p R hr
  exact SwitchProjection.transfer p R (project p R hr) (accepts p R) (accepts_spec p R)

theorem disproof_of_projections
    (project : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R → SwitchProjection.UniformProjection p R) :
    ¬ (ComplexityTheory.P ≠ ComplexityTheory.NP) :=
  proof.mpr (machines_of_projections project)

end OMA

namespace HandProof
-- Two occurrences of each variable, in clauses i and i+1 respectively.
def ChainSat (n : ℕ) (l r : ℕ → Bool) : Prop :=
  ∃ a : ℕ → Bool, ∀ j ≤ n,
    (j < n ∧ a j = l j) ∨ (0 < j ∧ a (j-1) = r (j-1))

theorem chain_criterion (n : ℕ) (l r : ℕ → Bool) :
    ChainSat n l r ↔ ∃ i < n, l i = r i := by
  constructor
  · rintro ⟨a,ha⟩
    by_contra h
    have left (j : ℕ) (hj : j ≤ n) : j < n ∧ a j = l j := by
      induction j with
      | zero => exact (ha 0 hj).resolve_right (by omega)
      | succ i ih =>
        rcases ha (i+1) hj with u|u
        · exact u
        · exact False.elim (h ⟨i,by omega,(ih (by omega)).2.symm.trans u.2⟩)
    exact (Nat.lt_irrefl n) (left n le_rfl).1
  · rintro ⟨i,hi,e⟩
    refine ⟨fun t => if t ≤ i then l t else r t,?_⟩
    intro j hj
    by_cases b : j ≤ i
    · exact Or.inl ⟨by omega,if_pos b⟩
    · right
      refine ⟨by omega,?_⟩
      dsimp only
      split
      · rwa [show j-1 = i by omega]
      · rfl

-- A fixed set of inspected positions on the all-opposite input must cover both signs.
theorem read_lower (n : ℕ) (seen : Finset (Fin n × Bool))
    (sound : ∀ l r : ℕ → Bool,
      (∀ i : Fin n, (i,true) ∈ seen → l i = true) →
      (∀ i : Fin n, (i,false) ∈ seen → r i = false) → ¬ ChainSat n l r) :
    seen.card = 2*n := by
  have all : seen = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨i,b⟩
    by_contra miss
    cases b
    · apply sound (fun _ => true) (fun j => decide (j = i.val)) (by simp)
      · intro j hj
        have ne : j.val ≠ i.val := fun e => miss (Fin.ext e ▸ hj)
        simp [ne]
      · exact (chain_criterion ..).mpr ⟨i,i.isLt,by simp⟩
    · apply sound (fun j => decide (j ≠ i.val)) (fun _ => false) _ (by simp)
      · exact (chain_criterion ..).mpr ⟨i,i.isLt,by simp⟩
      · intro j hj
        have ne : j.val ≠ i.val := fun e => miss (Fin.ext e ▸ hj)
        simp [ne]
  simp [all,Nat.mul_comm]

-- Arithmetic consequences, given edge connectivity and bounded fan-in.
theorem fanin_bounds (n gates edges depth : ℕ)
    (connected : 2*n + gates ≤ edges+1) (fanin : edges ≤ 2*gates)
    (cone : 2*n ≤ 2^depth) : 2*n-1 ≤ gates ∧ 2*n ≤ 2^depth := by omega

-- Equal signed counts on a six-cycle and two triangles.
abbrev Edge := Fin 6 × Fin 6
def cycle6 : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]
def triangles : List Edge := [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]
def degree (es : List Edge) (i : Fin 6) :=
  (es.filter fun e => decide (e.1 = i ∨ e.2 = i)).length
def colors (es : List Edge) (a : Fin 6 → Bool) :=
  ∀ e ∈ es, a e.1 ≠ a e.2
theorem same_counts :
    (∀ i, degree cycle6 i = 2 ∧ degree triangles i = 2) ∧
    (∃ a, colors cycle6 a) ∧ ¬ ∃ b, colors triangles b := by
  refine ⟨by decide,⟨fun i => decide (i.val % 2 = 0),?_⟩,?_⟩
  · simp [colors,cycle6]
  · rintro ⟨b,h⟩
    simp [colors,triangles] at h
    cases e : b 0 <;> cases f : b 1 <;> cases g : b 2 <;> simp [e,f,g] at h
end HandProof

namespace HardTable
open ComplexityTheory

def limit (n : ℕ) := 2^n / (4*n)
abbrev Gate (n : ℕ) := Fin 16 × Fin (n + limit n) × Fin (n + limit n)
abbrev Circuit (n : ℕ) := (Fin (limit n) → Gate n) × Fin (n + limit n)

def evalC {n : ℕ} (c : Circuit n) (x : List Bool) : Bool :=
  let wires := (List.finRange (limit n)).foldl (fun a i =>
    let g := c.1 i
    let u := a[g.2.1.val]?.getD false
    let v := a[g.2.2.val]?.getD false
    a ++ [g.1.val.testBit (2*u.toNat + v.toNat)]) x
  wires[c.2.val]?.getD false

def legal {n : ℕ} (c : Circuit n) : Prop :=
  ∀ i, (c.1 i).2.1.val < n + i.val ∧ (c.1 i).2.2.val < n + i.val

def bit (t : ℕ) (x : List Bool) : Bool :=
  t.testBit (2^x.length - 1 - x.foldl (fun a b => 2*a+b.toNat) 0)

def missing (n t : ℕ) : Prop :=
  t < 2^(2^n) ∧ ¬ ∃ c : Circuit n, legal c ∧
    ∀ x : List Bool, x.length = n → evalC c x = bit t x

noncomputable def L_H : DecisionProblem :=
  fun x => bit (sInf {t : ℕ | missing x.length t}) x

-- Every index below 2^n has an n-bit big-endian representation.
theorem index_exists (n i : ℕ) (hi : i < 2^n) :
    ∃ x : List Bool, x.length = n ∧
      x.foldl (fun a b => 2*a+b.toNat) 0 = i := by
  induction n generalizing i with
  | zero =>
    simp at hi
    exact ⟨[],rfl,by simp [hi]⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨x,hx,ex⟩ := ih (i/2) (by omega)
    refine ⟨x ++ [decide (i%2 = 1)],by simp [hx],?_⟩
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ex]
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [h] <;> omega

theorem enough (n : ℕ) (hn : 8 ≤ n) : 8*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem count_bound (n : ℕ) (hn : 8 ≤ n) :
    Fintype.card (Circuit n) < 2^(2^n) := by
  have a := enough n hn
  have b : 4*n*limit n ≤ 2^n := Nat.mul_div_le _ _
  have c : 8 * limit n ≤ 2^n :=
    le_trans (Nat.mul_le_mul_right _ (show 8 ≤ 4*n by omega)) b
  have u : n + limit n ≤ 2^n := by omega
  have e : (4+(n+n))*limit n + n < 2^n := by nlinarith
  have g : Fintype.card (Gate n) ≤ 2^(4+(n+n)) := by
    rw [pow_add, pow_add]
    simp only [Gate,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul u u)
  calc
    _ = Fintype.card (Gate n)^limit n * (n+limit n) := by
      simp only [Circuit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    _ ≤ (2^(4+(n+n)))^limit n * 2^n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left g _) u
    _ = 2^((4+(n+n))*limit n+n) := by rw [← pow_mul, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) e

theorem missing_exists (n : ℕ) (hn : 8 ≤ n) : ∃ t, missing n t := by
  classical
  by_contra none
  have all (t : Fin (2^(2^n))) : ∃ c : Circuit n, legal c ∧
      ∀ x : List Bool, x.length = n → evalC c x = bit t.val x := by
    by_contra h
    exact none ⟨t.val,t.isLt,h⟩
  choose f hf using all
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2^n
    · obtain ⟨x,hx,hv⟩ := index_exists n (2^n-1-i) (by omega)
      have be : bit a.val x = bit b.val x := by
        rw [← (hf a).2 x hx, ← (hf b).2 x hx, eq]
      simp only [bit,hx,hv,show 2^n-1-(2^n-1-i) = i by omega] at be
      exact be
    · have u := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt u),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt u)]
  have too := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at too
  exact (not_le_of_gt (count_bound n hn)) too

theorem hard (n : ℕ) (hn : 8 ≤ n) (c : Circuit n) (hc : legal c) :
    ∃ x : List Bool, x.length = n ∧ evalC c x ≠ L_H x := by
  have hm : missing n (sInf {t | missing n t}) :=
    Nat.sInf_mem (s := {t | missing n t}) (missing_exists n hn)
  by_contra h
  apply hm.2
  refine ⟨c,hc,?_⟩
  intro x hx
  have e : evalC c x = L_H x := Classical.byContradiction (fun ne => h ⟨x,hx,ne⟩)
  simpa only [L_H,hx] using e

-- The previous table is representable whenever the selected code is positive.
theorem previous (n : ℕ) (hn : 8 ≤ n)
    (pos : 0 < sInf {t | missing n t}) :
    ∃ c : Circuit n, legal c ∧ ∀ x : List Bool, x.length = n →
      evalC c x = bit (sInf {t | missing n t} - 1) x := by
  let t := sInf {j | missing n j}
  have hm : missing n t := Nat.sInf_mem (s := {j | missing n j}) (missing_exists n hn)
  change 0 < t at pos
  have smaller : t - 1 < t := by omega
  by_contra h
  have bad : missing n (t-1) := ⟨smaller.trans hm.1,h⟩
  exact (not_le_of_gt smaller) (Nat.sInf_le (s := {j | missing n j}) bad)

-- Arithmetic only. The circuit constructions are explicit hypotheses.
theorem successor_bounds (s prev now extra : ℕ)
    (old : prev ≤ s) (large : s < now) (build : now ≤ prev + extra) :
    s < now ∧ now ≤ s + extra ∧ s < prev + extra := by omega

theorem witness_length (n m k : ℕ) (hn : 0 < n)
    (combined : 2^n ≤ 4*n * (2^(m+1)*(n^k+1))) :
    n ≤ m + 4 + (k+1)*(n.log2+1) := by
  let d := n.log2 + 1
  have h : n ≤ 2^d := Nat.lt_log2_self.le
  have y : n^k+1 ≤ 2^(k*d+1) := by
    have A := Nat.pow_le_pow_left h k
    rw [Nat.mul_comm k d,pow_succ,pow_mul]
    have : 0 < n^k := pow_pos hn _
    omega
  have z : 2^n ≤ 2^(m + 4 + (k+1)*d) := by
    calc
      _ ≤ _ := combined
      _ ≤ 4*2^d * (2^(m+1)*2^(k*d+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ y)
      _ = 2^(m + 4 + (k+1)*d) := by
        rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z

-- Conditional bridge. The first premise is the verifier problem.
-- The second requests the TM-to-circuit simulation at our precise encoding.
theorem separation_if
    (short : L_H ∈ ComplexityTheory.NP)
    (simulate : ∀ L : DecisionProblem, L ∈ ComplexityTheory.P →
      ∃ n, 8 ≤ n ∧ ∃ c : Circuit n, legal c ∧
        ∀ x : List Bool, x.length = n → evalC c x = L x) :
    ComplexityTheory.P ≠ ComplexityTheory.NP := by
  intro eq
  obtain ⟨n,hn,c,hc,ok⟩ := simulate L_H (eq.symm ▸ short)
  obtain ⟨x,hx,ne⟩ := hard n hn c hc
  exact ne (ok x hx)

end HardTable

#print axioms HandProof.read_lower
#print axioms OMA.SwitchProjection.Eliminate.normalized_exact
#print axioms OMA.SwitchProjection.Eliminate.same_input_separation
#print axioms OMA.separation_iff
#print axioms HardTable.hard
#print axioms HardTable.previous
#print axioms HardTable.witness_length
#print axioms HardTable.separation_if
