import FormalConjectures.Millennium.PvsNP
import Mathlib

/-! Integrated SAT research: original declarations, with imports consolidated. -/

/- Source: research/StructuralPNP.lean; blob 7b99722611ee487fe39b57e3930e3d14b5a06f5e -/

namespace StructuralPNP
open ComplexityTheory

/-- Exact disjoint decomposition by the empty word and the two first-bit cases. -/
def count : Nat → (List Bool → Bool) → Nat
  | 0, R => if R [] then 1 else 0
  | n + 1, R =>
    (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w))

theorem count_split (n : Nat) (R : List Bool → Bool) :
    count (n + 1) R =
      (if R [] then 1 else 0) +
      count n (fun w => R (false :: w)) +
      count n (fun w => R (true :: w)) := rfl

theorem count_pos (n : Nat) (R : List Bool → Bool) :
    0 < count n R ↔ ∃ w : List Bool, w.length ≤ n ∧ R w = true := by
  induction n generalizing R with
  | zero =>
    constructor
    · intro h
      refine ⟨[], by simp, ?_⟩
      cases hR : R [] <;> simp [count, hR] at h ⊢
    · rintro ⟨w, hw, hR⟩
      have hw' : w = [] := by
        cases w with
        | nil => rfl
        | cons b w => simp at hw
      subst w
      simp [count, hR]
  | succ n ih =>
    have hroot : 0 < (if R [] then 1 else 0 : Nat) ↔ R [] = true := by
      cases h : R [] <;> simp [h]
    have hfalse := ih (fun w => R (false :: w))
    have htrue := ih (fun w => R (true :: w))
    rw [count_split]
    constructor
    · intro h
      have hcases :
          0 < (if R [] then 1 else 0 : Nat) ∨
          0 < count n (fun w => R (false :: w)) ∨
          0 < count n (fun w => R (true :: w)) := by omega
      rcases hcases with h | h | h
      · exact ⟨[], by simp, hroot.mp h⟩
      · obtain ⟨w, hw, hr⟩ := hfalse.mp h
        exact ⟨false :: w, by simp only [List.length_cons]; omega, hr⟩
      · obtain ⟨w, hw, hr⟩ := htrue.mp h
        exact ⟨true :: w, by simp only [List.length_cons]; omega, hr⟩
    · rintro ⟨w, hw, hr⟩
      cases w with
      | nil =>
        have h := hroot.mpr hr
        omega
      | cons b w =>
        simp only [List.length_cons] at hw
        have hlen : w.length ≤ n := by omega
        cases b with
        | false =>
          have h := hfalse.mpr ⟨w, hlen, hr⟩
          omega
        | true =>
          have h := htrue.mpr ⟨w, hlen, hr⟩
          omega

/-- The unresolved computational requirement, stated in the original Turing-machine model. -/
def UniversalPolyDecision : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w))))

/-- Exact witness decision is enough; a bound on the cost is not inferred from exactness. -/
theorem np_subset_p (h : UniversalPolyDecision) : NP ⊆ P := by
  intro L hL
  rcases hL with ⟨p, R, hpoly, hR⟩
  have heq : L = (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))) := by
    funext x
    have hi : (L x = true) ↔ 0 < count (p.eval x.length) (fun w => R (x, w)) := by
      rw [count_pos]
      exact hR x
    by_cases hl : L x = true
    · have hp := hi.mp hl
      simp [hl, hp]
    · have hp : ¬ 0 < count (p.eval x.length) (fun w => R (x, w)) :=
        fun hp => hl (hi.mpr hp)
      have hf : L x = false := by
        cases hb : L x <;> simp_all
      simp [hf, hp]
  change IsPolyTime L
  rw [heq]
  exact h p R hpoly

/-- Conditional bridge only; neither hypothesis is introduced as an axiom. -/
theorem conditional_collapse (hPN : P ⊆ NP) (h : UniversalPolyDecision) :
    P = NP := le_antisymm hPN (np_subset_p h)

/-- Complete bounded witness enumeration, used only as a specification. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (fun w => false :: w) ++
                    (words n).map (fun w => true :: w))

theorem count_exact (n : Nat) (R : List Bool → Bool) :
    count n R = (words n).countP R := by
  induction n generalizing R with
  | zero => simp [count, words]
  | succ n ih =>
    simp only [count, words, List.countP_cons, List.countP_append,
      List.countP_map, Function.comp_def]
    rw [ih, ih]
    omega

/-- A finite residual-state machine: equal states share all suffix computations. -/
def accepts {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (s : Fin k) (w : List Bool) : Bool :=
  out (w.foldl step s)

/-- Materialized dynamic programming table; each layer is built once. -/
def table {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) : Nat → Vector Nat k
  | 0 => Vector.ofFn (fun s => if out s then 1 else 0)
  | n + 1 =>
    let prev := table step out n
    Vector.ofFn (fun s =>
      (if out s then 1 else 0) +
      prev[(step s false).val] + prev[(step s true).val])

theorem table_correct {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    (table step out n)[s.val] = count n (accepts step out s) := by
  induction n generalizing s with
  | zero =>
    cases hs : out s <;> simp [table, count, accepts, hs]
  | succ n ih =>
    simp only [table, Vector.getElem_ofFn, count]
    change (if out s then 1 else 0) +
      (table step out n)[(step s false).val] +
      (table step out n)[(step s true).val] =
      (if out s then 1 else 0) +
      count n (accepts step out (step s false)) +
      count n (accepts step out (step s true))
    rw [ih, ih]

theorem table_decision {k : Nat} (step : Fin k → Bool → Fin k)
    (out : Fin k → Bool) (n : Nat) (s : Fin k) :
    0 < (table step out n)[s.val] ↔
      ∃ w : List Bool, w.length ≤ n ∧ accepts step out s w = true := by
  rw [table_correct, count_pos]

/-- Number of table cells evaluated (not a Turing-machine time bound). -/
def cells (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => cells k n + k

theorem cells_exact (k n : Nat) : cells k n = k * (n + 1) := by
  induction n with
  | zero => simp [cells]
  | succ n ih => simp only [cells, ih, Nat.mul_succ]

/-- Uncompressed enumeration evaluates one node for each bounded word. -/
def treeNodes : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 2 * treeNodes n

theorem treeNodes_exact (n : Nat) : treeNodes n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [treeNodes, pow_succ]
    omega

/-- The universal computational requirement is precisely NP contained in P. -/
theorem universal_iff : UniversalPolyDecision ↔ NP ⊆ P := by
  constructor
  · exact np_subset_p
  · intro h p R hp
    let D : DecisionProblem := fun x =>
      decide (0 < count (p.eval x.length) (fun w => R (x, w)))
    have hD : D ∈ NP := by
      refine ⟨p, R, hp, fun x => ?_⟩
      change (decide (0 < count (p.eval x.length) (fun w => R (x, w))) = true) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
      rw [decide_eq_true_eq, count_pos]
    exact h hD

/-- Equality of the two halves is a CNF of two binary clauses per bit. -/
def equalityCNF {m : Nat} (a b : Fin m → Bool) : Prop :=
  ∀ i, ((!a i || b i) && (a i || !b i)) = true

theorem equality_cnf_iff {m : Nat} (a b : Fin m → Bool) :
    equalityCNF a b ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := h i
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h
    subst b
    intro i
    cases ha : a i <;> simp [ha]

/-- Exact count of the diagonal assignments, without enumerating pairs. -/
theorem equality_count (m : Nat) :
    Nat.card {p : (Fin m → Bool) × (Fin m → Bool) // p.1 = p.2} = 2 ^ m := by
  let e : {p : (Fin m → Bool) × (Fin m → Bool) // p.1 = p.2} ≃
      (Fin m → Bool) :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨(a, a), rfl⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        change a = b at h
        subst b
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- A deterministic residual state cannot merge two different prefixes of
    the equality language when every first-half bit precedes the second half. -/
theorem fixed_order_state_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = decide (a = b)) :
    2 ^ m ≤ k := by
  let e : (Fin m → Bool) → Fin k := fun a => (List.ofFn a).foldl step s
  have hinj : Function.Injective e := by
    intro a b hab
    change (List.ofFn a).foldl step s = (List.ofFn b).foldl step s at hab
    have hself : accepts step out s (List.ofFn a ++ List.ofFn a) = true := by
      rw [h]
      simp
    have hcross : accepts step out s (List.ofFn b ++ List.ofFn a) = true := by
      simp only [accepts, List.foldl_append] at hself ⊢
      rw [← hab]
      exact hself
    have hba : decide (b = a) = true := (h b a).symm.trans hcross
    exact (of_decide_eq_true hba).symm
  simpa using Fintype.card_le_of_injective e hinj

/-- The preceding lower bound applies directly to the verified two-literal CNF. -/
theorem fixed_order_cnf_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = true ↔ equalityCNF a b) :
    2 ^ m ≤ k := by
  apply fixed_order_state_lower m k step out s
  intro a b
  have hi := (h a b).trans (equality_cnf_iff a b)
  by_cases he : a = b
  · have ht := hi.mpr he
    calc
      accepts step out s (List.ofFn a ++ List.ofFn b) = true := ht
      _ = decide (a = b) := (decide_eq_true he).symm
  · have hf : accepts step out s (List.ofFn a ++ List.ofFn b) = false := by
      cases hv : accepts step out s (List.ofFn a ++ List.ofFn b)
      · rfl
      · exact False.elim (he (hi.mp hv))
    simp [hf, he]

theorem fixed_order_cells_lower (m k : Nat)
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k)
    (h : ∀ a b : Fin m → Bool,
      accepts step out s (List.ofFn a ++ List.ofFn b) = true ↔ equalityCNF a b) :
    2 ^ m * (2 * m + 1) ≤ cells k (2 * m) := by
  rw [cells_exact]
  exact Nat.mul_le_mul_right _ (fixed_order_cnf_lower m k step out s h)

#print axioms equality_cnf_iff
#print axioms equality_count
#print axioms fixed_order_state_lower
#print axioms fixed_order_cnf_lower
#print axioms fixed_order_cells_lower

#print axioms count_exact
#print axioms table_correct
#print axioms table_decision
#print axioms cells_exact
#print axioms treeNodes_exact
#print axioms universal_iff

#print axioms count_split
#print axioms count_pos
#print axioms np_subset_p
#print axioms conditional_collapse

/-- Exact independent-component decomposition for arbitrary finite model spaces. -/
theorem independent_count {A B : Type} [Finite A] [Finite B]
    (P : A → Prop) (Q : B → Prop) :
    Nat.card {z : A × B // P z.1 ∧ Q z.2} =
      Nat.card {a : A // P a} * Nat.card {b : B // Q b} := by
  let e : {z : A × B // P z.1 ∧ Q z.2} ≃
      ({a : A // P a} × {b : B // Q b}) :=
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
      left_inv := by rintro ⟨⟨a, b⟩, ha, hb⟩; rfl
      right_inv := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- An unconstrained block of m Boolean variables multiplies the count by 2^m. -/
theorem free_block_count {A : Type} [Finite A] (P : A → Prop) (m : Nat) :
    Nat.card {z : A × (Fin m → Bool) // P z.1} =
      Nat.card {a : A // P a} * 2 ^ m := by
  let e : {z : A × (Fin m → Bool) // P z.1} ≃
      ({a : A // P a} × (Fin m → Bool)) :=
    { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
      left_inv := by rintro ⟨⟨a, b⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨a, h⟩, b⟩; rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

open scoped BigOperators

/-- Independent weighted factors multiply; no complexity assumption. -/
theorem independent_weighted {A B : Type} [Fintype A] [Fintype B]
    (f : A → Nat) (g : B → Nat) :
    (∑ a : A, ∑ b : B, f a * g b) =
      (∑ a : A, f a) * (∑ b : B, g b) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Shared separator variables are summed only once, with exact local products. -/
theorem separator_weighted {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    (f : S → A → Nat) (g : S → B → Nat) :
    (∑ s : S, ∑ a : A, ∑ b : B, f s a * g s b) =
      ∑ s : S, (∑ a : A, f s a) * (∑ b : B, g s b) := by
  apply Finset.sum_congr rfl
  intro s _
  exact independent_weighted (f s) (g s)

/-- Exact weighted elimination of a local block. Factors outside the block remain. -/
theorem eliminate_weighted {A B : Type} [Fintype A] [Fintype B]
    (f : A → Nat) (g : A → B → Nat) :
    (∑ a : A, ∑ b : B, f a * g a b) =
      ∑ a : A, f a * (∑ b : B, g a b) := by
  simp only [Finset.mul_sum]

#print axioms independent_count
#print axioms free_block_count
#print axioms independent_weighted
#print axioms separator_weighted
#print axioms eliminate_weighted

/-- Replacing a verifier by an equivalent residual on the bounded domain
    preserves its exact count, without a runtime hypothesis. -/
theorem bounded_count_congr (n : Nat) (R S : List Bool → Bool)
    (h : ∀ w, w.length ≤ n → R w = S w) :
    count n R = count n S := by
  induction n generalizing R S with
  | zero =>
    have h0 := h [] (by simp)
    simp only [count, h0]
  | succ n ih =>
    have h0 := h [] (by simp)
    have hf : count n (fun w => R (false :: w)) =
        count n (fun w => S (false :: w)) := by
      apply ih
      intro w hw
      apply h
      simp only [List.length_cons]
      omega
    have ht : count n (fun w => R (true :: w)) =
        count n (fun w => S (true :: w)) := by
      apply ih
      intro w hw
      apply h
      simp only [List.length_cons]
      omega
    simp only [count, h0, hf, ht]

/-- The exact bounded witness count is at most the number of visited tree nodes. -/
theorem count_le_tree (n : Nat) (R : List Bool → Bool) :
    count n R ≤ treeNodes n := by
  induction n generalizing R with
  | zero => cases h : R [] <;> simp [count, treeNodes, h]
  | succ n ih =>
    have hf := ih (fun w => R (false :: w))
    have ht := ih (fun w => R (true :: w))
    have h0 : (if R [] then 1 else 0 : Nat) ≤ 1 := by
      cases h : R [] <;> simp [h]
    simp only [count, treeNodes]
    omega

/-- If an all-zero transcript is sufficient to certify that an arbitrary
    black-box predicate has no satisfying input, every input must be queried.
    This does not apply to algorithms that inspect the formula structure. -/
theorem zero_certificate_full {A : Type} [Fintype A] [DecidableEq A]
    (Q : Finset A)
    (h : ∀ f : A → Bool, (∀ a ∈ Q, f a = false) → ¬ ∃ a, f a = true) :
    Q = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  by_contra ha
  let f : A → Bool := fun b => decide (b = a)
  have hz : ∀ b ∈ Q, f b = false := by
    intro b hb
    have hba : b ≠ a := by
      intro he
      exact ha (he ▸ hb)
    simp [f, hba]
  exact h f hz ⟨a, by simp [f]⟩

theorem oracle_zero_query_lower (m : Nat) (Q : Finset (Fin m → Bool))
    (h : ∀ f : (Fin m → Bool) → Bool,
      (∀ a ∈ Q, f a = false) → ¬ ∃ a, f a = true) :
    Q.card = 2 ^ m := by
  rw [zero_certificate_full Q h]
  simp

#print axioms bounded_count_congr
#print axioms count_le_tree
#print axioms zero_certificate_full
#print axioms oracle_zero_query_lower

/-- A clause is a disjunction of signed variables. -/
abbrev RClause (V : Type) := List (V × Bool)

def clauseHolds {V : Type} (a : V → Bool) (c : RClause V) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def cnfHolds {V : Type} (a : V → Bool) (F : List (RClause V)) : Prop :=
  ∀ c ∈ F, clauseHolds a c

theorem clause_append_iff {V : Type} (a : V → Bool) (c d : RClause V) :
    clauseHolds a (c ++ d) ↔ clauseHolds a c ∨ clauseHolds a d := by
  constructor
  · rintro ⟨l, hl, hv⟩
    rcases List.mem_append.mp hl with hc | hd
    · exact Or.inl ⟨l, hc, hv⟩
    · exact Or.inr ⟨l, hd, hv⟩
  · rintro (⟨l, hl, hv⟩ | ⟨l, hl, hv⟩)
    · exact ⟨l, List.mem_append.mpr (Or.inl hl), hv⟩
    · exact ⟨l, List.mem_append.mpr (Or.inr hl), hv⟩

/-- Davis–Putnam elimination: keep neutral clauses and resolve opposite pivot signs.
    F, P, N contain the neutral clauses and the positive/negative pivot tails. -/
def resolveBlocks {V : Type} (F P N : List (RClause V)) : List (RClause V) :=
  F ++ P.flatMap (fun p => N.map (fun n => p ++ n))

theorem resolve_blocks_correct {V : Type} (a : V → Bool)
    (F P N : List (RClause V)) :
    cnfHolds a (resolveBlocks F P N) ↔
      ∃ b : Bool, cnfHolds a F ∧
        (∀ c ∈ P, b = true ∨ clauseHolds a c) ∧
        (∀ c ∈ N, b = false ∨ clauseHolds a c) := by
  classical
  constructor
  · intro h
    have hf : cnfHolds a F := by
      intro c hc
      exact h c (List.mem_append.mpr (Or.inl hc))
    by_cases hp : cnfHolds a P
    · exact ⟨false, hf, fun c hc => Or.inr (hp c hc), fun _ _ => Or.inl rfl⟩
    · have hn : cnfHolds a N := by
        intro n hn
        by_contra hnot
        apply hp
        intro p hp'
        have hm : p ++ n ∈ resolveBlocks F P N := by
          apply List.mem_append.mpr
          right
          apply List.mem_flatMap.mpr
          exact ⟨p, hp', List.mem_map.mpr ⟨n, hn, rfl⟩⟩
        rcases (clause_append_iff a p n).mp (h _ hm) with hs | hs
        · exact hs
        · exact False.elim (hnot hs)
      exact ⟨true, hf, fun _ _ => Or.inl rfl, fun c hc => Or.inr (hn c hc)⟩
  · rintro ⟨b, hf, hp, hn⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hf c hc
    · obtain ⟨p, hp', hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hc
      apply (clause_append_iff a p n).mpr
      cases b with
      | false =>
        rcases hp p hp' with hb | hb
        · contradiction
        · exact Or.inl hb
      | true =>
        rcases hn n hn' with hb | hb
        · contradiction
        · exact Or.inr hb

/-- A single elimination generates one resolvent for each opposite-sign pair.
    This is a clause-count bound, not a bound on the full repeated algorithm. -/
theorem cross_clause_length {V : Type} (P N : List (RClause V)) :
    (P.flatMap (fun p => N.map (fun n => p ++ n))).length =
      P.length * N.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, ih, Nat.succ_mul]
    omega

theorem resolve_blocks_size {V : Type} (F P N : List (RClause V)) :
    (resolveBlocks F P N).length = F.length + P.length * N.length := by
  simp only [resolveBlocks, List.length_append, cross_clause_length]

/-- Satisfiability after existentially eliminating the pivot. -/
theorem resolve_blocks_sat {V : Type} (F P N : List (RClause V)) :
    (∃ a : V → Bool, cnfHolds a (resolveBlocks F P N)) ↔
      ∃ (a : V → Bool) (b : Bool), cnfHolds a F ∧
        (∀ c ∈ P, b = true ∨ clauseHolds a c) ∧
        (∀ c ∈ N, b = false ∨ clauseHolds a c) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (resolve_blocks_correct a F P N).mp ha
    exact ⟨a, b, hb⟩
  · rintro ⟨a, b, hb⟩
    exact ⟨a, (resolve_blocks_correct a F P N).mpr ⟨b, hb⟩⟩

#print axioms clause_append_iff
#print axioms resolve_blocks_correct
#print axioms cross_clause_length
#print axioms resolve_blocks_size
#print axioms resolve_blocks_sat

/-- Repeated weighted projection, with arbitrary residual functions.
    Each step eliminates one bit, including all its multiplicities. -/
def projectBits : Nat → (List Bool → Nat) → List Bool → Nat
  | 0, f, t => f t
  | n + 1, f, t =>
    projectBits n (fun w => f (false :: w) + f (true :: w)) t

/-- Reference enumeration over exactly n bits. -/
def sumBits : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n + 1, f =>
    sumBits n (fun w => f (false :: w)) +
    sumBits n (fun w => f (true :: w))

theorem sumBits_add (n : Nat) (f g : List Bool → Nat) :
    sumBits n (fun w => f w + g w) = sumBits n f + sumBits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits, ih]
    omega

theorem projectBits_exact (n : Nat) (f : List Bool → Nat) (t : List Bool) :
    projectBits n f t = sumBits n (fun w => f (w ++ t)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [projectBits, ih, sumBits, List.cons_append]
    exact sumBits_add n (fun w => f (false :: (w ++ t)))
      (fun w => f (true :: (w ++ t)))

theorem sumBits_pos (n : Nat) (f : List Bool → Nat) :
    0 < sumBits n f ↔ ∃ w, w.length = n ∧ 0 < f w := by
  induction n generalizing f with
  | zero =>
    simp only [sumBits]
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨w, hw, h⟩
      cases w with
      | nil => exact h
      | cons b w => simp at hw
  | succ n ih =>
    simp only [sumBits]
    constructor
    · intro h
      have hs : 0 < sumBits n (fun w => f (false :: w)) ∨
          0 < sumBits n (fun w => f (true :: w)) := by omega
      rcases hs with h | h
      · obtain ⟨w, hw, hp⟩ := (ih _).mp h
        exact ⟨false :: w, by simp [hw], hp⟩
      · obtain ⟨w, hw, hp⟩ := (ih _).mp h
        exact ⟨true :: w, by simp [hw], hp⟩
    · rintro ⟨w, hw, hp⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        have hw' : w.length = n := by simp at hw; omega
        cases b with
        | false =>
          have h := (ih (fun w => f (false :: w))).mpr ⟨w, hw', hp⟩
          omega
        | true =>
          have h := (ih (fun w => f (true :: w))).mpr ⟨w, hw', hp⟩
          omega

/-- Complete exact-length witness decision via repeated weighted elimination. -/
theorem projectBits_decision (n : Nat) (R : List Bool → Bool) :
    0 < projectBits n (fun w => if R w then 1 else 0) [] ↔
      ∃ w, w.length = n ∧ R w = true := by
  rw [projectBits_exact, sumBits_pos]
  simp only [List.append_nil]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    cases hr : R w <;> simp_all
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, by simp [h]⟩

/-- Exact number of base-weight evaluations in the unfused expansion.
    A short symbolic term is not by itself an efficient evaluation. -/
def projectionLeaves : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * projectionLeaves n

theorem projectionLeaves_exact (n : Nat) : projectionLeaves n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projectionLeaves, ih, pow_succ]
    omega

/-- The polynomial-time obligation is a computational theorem, not an
    extensional correctness theorem. This transports any genuine bound. -/
theorem exact_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool) (D : List Bool → Bool)
    (hD : IsPolyTime D)
    (h : ∀ x, D x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  have he : D = (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
    funext x
    have hx := (h x).trans (count_pos (p.eval x.length) (fun w => R (x,w))).symm
    by_cases hd : D x = true
    · have hc := hx.mp hd
      simp [hd, hc]
    · have hc : ¬ 0 < count (p.eval x.length) (fun w => R (x,w)) :=
        fun hp => hd (hx.mpr hp)
      have hf : D x = false := by
        cases hb : D x <;> simp_all
      simp [hf, hc]
  rw [← he]
  exact hD

#print axioms sumBits_add
#print axioms projectBits_exact
#print axioms sumBits_pos
#print axioms projectBits_decision
#print axioms projectionLeaves_exact
#print axioms exact_decider_transport

/-! Bounded automated proof search for the actual open computational obligation.
This diagnostic is deliberately NOT a theorem of UniversalPolyDecision.
A successful candidate requires a separate declaration and axiom audit. -/
set_option maxHeartbeats 300000 in
example : True := by
  first
  | have candidate : UniversalPolyDecision := by
      unfold UniversalPolyDecision
      intro p R hR
      solve_by_elim
    trace "UNIVERSAL_PROBE_1: candidate requires independent audit"
    exact True.intro
  | trace "UNIVERSAL_PROBE_1: no proof found"
    exact True.intro

set_option maxHeartbeats 300000 in
example : True := by
  first
  | have candidate : UniversalPolyDecision := by
      unfold UniversalPolyDecision
      intro p R hR
      exact?
    trace "UNIVERSAL_PROBE_2: candidate requires independent audit"
    exact True.intro
  | trace "UNIVERSAL_PROBE_2: no proof found"
    exact True.intro

set_option maxHeartbeats 300000 in
example : True := by
  first
  | have candidate : UniversalPolyDecision := by
      unfold UniversalPolyDecision
      intro p R hR
      aesop (config := { maxRuleApplications := 32 })
    trace "UNIVERSAL_PROBE_3: candidate requires independent audit"
    exact True.intro
  | trace "UNIVERSAL_PROBE_3: no proof found"
    exact True.intro

set_option maxHeartbeats 300000 in
example : True := by
  first
  | have candidate : UniversalPolyDecision := by
      unfold UniversalPolyDecision
      intro p R hR
      grind
    trace "UNIVERSAL_PROBE_4: candidate requires independent audit"
    exact True.intro
  | trace "UNIVERSAL_PROBE_4: no proof found"
    exact True.intro

/-! Executable elimination on arbitrary finite CNFs over natural-number variables.
The algorithm has no structural promise on the input. Correctness is distinct
from the cost of materializing the residual clauses. -/

def dropPivot (v : Nat) (c : RClause Nat) : RClause Nat :=
  c.filter (fun l => decide (l.1 ≠ v))

def restrictCNF (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    List (RClause Nat) :=
  (F.filter (fun c => decide ((v,b) ∉ c))).map (dropPivot v)

theorem clause_update_iff (a : Nat → Bool) (v : Nat) (b : Bool)
    (c : RClause Nat) :
    clauseHolds (Function.update a v b) c ↔
      (v,b) ∈ c ∨ clauseHolds a (dropPivot v c) := by
  constructor
  · rintro ⟨⟨u,s⟩, hu, hs⟩
    by_cases h : u = v
    · subst u
      have hbs : b = s := by simpa using hs
      subst s
      exact Or.inl hu
    · right
      exact ⟨(u,s), by simp [dropPivot, hu, h],
        by simpa [Function.update_of_ne h] using hs⟩
  · rintro (h | ⟨⟨u,s⟩, hu, hs⟩)
    · exact ⟨(v,b), h, by simp⟩
    · have hu' : (u,s) ∈ c ∧ u ≠ v := by
        simpa [dropPivot] using hu
      exact ⟨(u,s), hu'.1, by simpa [Function.update_of_ne hu'.2] using hs⟩

theorem restrict_cnf_correct (a : Nat → Bool) (v : Nat) (b : Bool)
    (F : List (RClause Nat)) :
    cnfHolds a (restrictCNF v b F) ↔ cnfHolds (Function.update a v b) F := by
  constructor
  · intro h c hc
    apply (clause_update_iff a v b c).mpr
    by_cases hm : (v,b) ∈ c
    · exact Or.inl hm
    · right
      apply h
      apply List.mem_map.mpr
      exact ⟨c, by simp [hc, hm], rfl⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hd' : d ∈ F ∧ (v,b) ∉ d := by simpa using hd
    exact ((clause_update_iff a v b d).mp (h d hd'.1)).resolve_left hd'.2

def eliminateCNF (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  resolveBlocks [] (restrictCNF v false F) (restrictCNF v true F)

theorem eliminate_cnf_pointwise (a : Nat → Bool) (v : Nat)
    (F : List (RClause Nat)) :
    cnfHolds a (eliminateCNF v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F := by
  unfold eliminateCNF
  rw [resolve_blocks_correct]
  constructor
  · rintro ⟨b, _, hp, hn⟩
    cases b with
    | false =>
      refine ⟨false, (restrict_cnf_correct a v false F).mp ?_⟩
      intro c hc
      simpa using hp c hc
    | true =>
      refine ⟨true, (restrict_cnf_correct a v true F).mp ?_⟩
      intro c hc
      simpa using hn c hc
  · rintro ⟨b,h⟩
    cases b with
    | false =>
      exact ⟨false, by simp [cnfHolds],
        fun c hc => Or.inr ((restrict_cnf_correct a v false F).mpr h c hc),
        fun _ _ => Or.inl rfl⟩
    | true =>
      exact ⟨true, by simp [cnfHolds], fun _ _ => Or.inl rfl,
        fun c hc => Or.inr ((restrict_cnf_correct a v true F).mpr h c hc)⟩

theorem eliminate_cnf_sat (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (eliminateCNF v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := (eliminate_cnf_pointwise a v F).mp ha
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(eliminate_cnf_pointwise a v F).mpr ⟨a v,?_⟩⟩
    simpa using ha

def boundedCNF (n : Nat) (F : List (RClause Nat)) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, l.1 < n

theorem restrict_cnf_bound (n : Nat) (b : Bool) (F : List (RClause Nat))
    (h : boundedCNF (n+1) F) :
    boundedCNF n (restrictCNF n b F) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hd' : d ∈ F := (List.mem_filter.mp hd).1
  have hl' : l ∈ d ∧ l.1 ≠ n := by simpa [dropPivot] using hl
  have hb := h d hd' l hl'.1
  omega

theorem eliminate_cnf_bound (n : Nat) (F : List (RClause Nat))
    (h : boundedCNF (n+1) F) : boundedCNF n (eliminateCNF n F) := by
  intro c hc l hl
  have hc' : c ∈ (restrictCNF n false F).flatMap
      (fun p => (restrictCNF n true F).map (fun q => p ++ q)) := by
    simpa [eliminateCNF, resolveBlocks] using hc
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hl with hpl | hql
  · exact restrict_cnf_bound n false F h p hp l hpl
  · exact restrict_cnf_bound n true F h q hq l hql

def solveCNF : Nat → List (RClause Nat) → Bool
  | 0, F => F.isEmpty
  | n+1, F => solveCNF n (eliminateCNF n F)

theorem solve_cnf_correct (n : Nat) (F : List (RClause Nat))
    (h : boundedCNF n F) :
    solveCNF n F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction n generalizing F with
  | zero =>
    cases F with
    | nil => simp [solveCNF, cnfHolds]
    | cons c F =>
      constructor
      · simp [solveCNF]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        omega
  | succ n ih =>
    rw [solveCNF, ih _ (eliminate_cnf_bound n F h), eliminate_cnf_sat]

def clauseBound : RClause Nat → Nat
  | [] => 0
  | l::ls => max (l.1+1) (clauseBound ls)

def formulaBound : List (RClause Nat) → Nat
  | [] => 0
  | c::cs => max (clauseBound c) (formulaBound cs)

theorem clause_bound_correct (c : RClause Nat) (l : Nat × Bool)
    (h : l ∈ c) : l.1 < clauseBound c := by
  induction c with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst l
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih ht) (Nat.le_max_right _ _)

theorem formula_bound_correct (F : List (RClause Nat)) :
    boundedCNF (formulaBound F) F := by
  induction F with
  | nil => simp [boundedCNF]
  | cons c cs ih =>
    intro d hd l hl
    rcases List.mem_cons.mp hd with he | ht
    · subst d
      exact Nat.lt_of_lt_of_le (clause_bound_correct c l hl) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih d ht l hl) (Nat.le_max_right _ _)

def generalSAT (F : List (RClause Nat)) : Bool :=
  solveCNF (formulaBound F) F

/-- No size, width, satisfiability, symmetry, or polynomial-time assumption. -/
theorem general_sat_correct (F : List (RClause Nat)) :
    generalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  solve_cnf_correct _ _ (formula_bound_correct F)

theorem general_unsat_correct (F : List (RClause Nat)) :
    generalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F := by
  have h := general_sat_correct F
  cases he : generalSAT F <;> simp_all

theorem eliminate_cnf_size (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length =
      (restrictCNF v false F).length * (restrictCNF v true F).length := by
  simp [eliminateCNF, resolve_blocks_size]

#print axioms clause_update_iff
#print axioms restrict_cnf_correct
#print axioms eliminate_cnf_pointwise
#print axioms eliminate_cnf_sat
#print axioms restrict_cnf_bound
#print axioms eliminate_cnf_bound
#print axioms solve_cnf_correct
#print axioms clause_bound_correct
#print axioms formula_bound_correct
#print axioms general_sat_correct
#print axioms general_unsat_correct
#print axioms eliminate_cnf_size

/-! General SAT: eliminate only opposite-sign pivot clauses, retaining neutral
clauses once. Drop tautologies containing both pivot signs, deduplicate the
residual, and visit only variables occurring in the original input.
No polynomial bound for arbitrary SAT is asserted. -/

def dpNeutral (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.filter fun c => decide ((v,true) ∉ c ∧ (v,false) ∉ c)).map (dropPivot v)

def dpSide (v : Nat) (s : Bool) (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.filter fun c => decide ((v,s) ∈ c ∧ (v,!s) ∉ c)).map (dropPivot v)

def dpRaw (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  resolveBlocks (dpNeutral v F) (dpSide v true F) (dpSide v false F)

theorem dp_raw_pointwise (a : Nat → Bool) (v : Nat) (F : List (RClause Nat)) :
    cnfHolds a (dpRaw v F) ↔
      ∃ b : Bool, cnfHolds (Function.update a v b) F := by
  unfold dpRaw
  rw [resolve_blocks_correct]
  constructor
  · rintro ⟨b,hz,hp,hn⟩
    refine ⟨b, ?_⟩
    intro c hc
    apply (clause_update_iff a v b c).mpr
    by_cases ht : (v,true) ∈ c
    · by_cases hf : (v,false) ∈ c
      · left
        cases b
        · exact hf
        · exact ht
      · have hm : dropPivot v c ∈ dpSide v true F := by
          unfold dpSide
          exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
        rcases hp _ hm with hb | hs
        · exact Or.inl (by simpa [hb] using ht)
        · exact Or.inr hs
    · by_cases hf : (v,false) ∈ c
      · have hm : dropPivot v c ∈ dpSide v false F := by
          unfold dpSide
          exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
        rcases hn _ hm with hb | hs
        · exact Or.inl (by simpa [hb] using hf)
        · exact Or.inr hs
      · right
        apply hz
        unfold dpNeutral
        exact List.mem_map.mpr ⟨c, by simp [hc,ht,hf], rfl⟩
  · rintro ⟨b,h⟩
    refine ⟨b, ?_, ?_, ?_⟩
    · intro c hc
      unfold dpNeutral at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,true) ∉ d ∧ (v,false) ∉ d) := by simpa using hd
      have hh := (clause_update_iff a v b d).mp (h d hd'.1)
      cases b
      · exact hh.resolve_left hd'.2.2
      · exact hh.resolve_left hd'.2.1
    · intro c hc
      unfold dpSide at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,true) ∈ d ∧ (v,false) ∉ d) := by simpa using hd
      cases b
      · exact Or.inr (((clause_update_iff a v false d).mp (h d hd'.1)).resolve_left hd'.2.2)
      · exact Or.inl rfl
    · intro c hc
      unfold dpSide at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have hd' : d ∈ F ∧ ((v,false) ∈ d ∧ (v,true) ∉ d) := by simpa using hd
      cases b
      · exact Or.inl rfl
      · exact Or.inr (((clause_update_iff a v true d).mp (h d hd'.1)).resolve_left hd'.2.2)

def dpClean (F : List (RClause Nat)) : List (RClause Nat) :=
  (F.map List.eraseDups).eraseDups

theorem dp_clean_correct (a : Nat → Bool) (F : List (RClause Nat)) :
    cnfHolds a (dpClean F) ↔ cnfHolds a F := by
  constructor
  · intro h c hc
    have hm : c.eraseDups ∈ dpClean F := by
      unfold dpClean
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨l,hl,hv⟩ := h _ hm
    exact ⟨l, List.mem_eraseDups.mp hl, hv⟩
  · intro h c hc
    unfold dpClean at hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    obtain ⟨l,hl,hv⟩ := h d hd
    exact ⟨l, List.mem_eraseDups.mpr hl, hv⟩

def dpEliminate (v : Nat) (F : List (RClause Nat)) : List (RClause Nat) :=
  dpClean (dpRaw v F)

theorem dp_eliminate_sat (v : Nat) (F : List (RClause Nat)) :
    (∃ a : Nat → Bool, cnfHolds a (dpEliminate v F)) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨a,ha⟩
    have hr := (dp_clean_correct a (dpRaw v F)).mp ha
    obtain ⟨b,hb⟩ := (dp_raw_pointwise a v F).mp hr
    exact ⟨Function.update a v b,hb⟩
  · rintro ⟨a,ha⟩
    refine ⟨a, (dp_clean_correct a (dpRaw v F)).mpr ?_⟩
    exact (dp_raw_pointwise a v F).mpr ⟨a v, by simpa using ha⟩

/-- Exact number of clauses before deduplication, including neutral clauses once. -/
theorem dp_raw_size (v : Nat) (F : List (RClause Nat)) :
    (dpRaw v F).length = (dpNeutral v F).length +
      (dpSide v true F).length * (dpSide v false F).length :=
  resolve_blocks_size _ _ _

theorem dp_eliminate_cover (v : Nat) (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ v::vs) :
    ∀ c ∈ dpEliminate v F, ∀ l ∈ c, l.1 ∈ vs := by
  have group (p : RClause Nat → Bool) (d : RClause Nat)
      (hd : d ∈ (F.filter p).map (dropPivot v)) :
      ∀ l ∈ d, l.1 ∈ vs := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    intro l hl
    have hl' : l ∈ e ∧ l.1 ≠ v := by simpa [dropPivot] using hl
    rcases List.mem_cons.mp (h e (List.mem_filter.mp he).1 l hl'.1) with hv | hv
    · exact False.elim (hl'.2 hv)
    · exact hv
  intro c hc l hl
  unfold dpEliminate dpClean at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  have hl' : l ∈ d := List.mem_eraseDups.mp hl
  unfold dpRaw resolveBlocks at hd
  rcases List.mem_append.mp hd with hz | hcross
  · exact group _ d hz l hl'
  · obtain ⟨p,hpos,hm⟩ := List.mem_flatMap.mp hcross
    obtain ⟨q,hneg,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hl' with hpl | hql
    · exact group _ p hpos l hpl
    · exact group _ q hneg l hql

def dpSolve : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else dpSolve vs (dpEliminate v F)

theorem dp_solve_correct (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    dpSolve vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    cases F with
    | nil => simp [dpSolve, cnfHolds]
    | cons c cs =>
      constructor
      · simp [dpSolve]
      · rintro ⟨a,ha⟩
        obtain ⟨l,hl,_⟩ := ha c (by simp)
        have hh := h c (by simp) l hl
        simp at hh
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [dpSolve, he, hn]
    · rw [dpSolve, if_neg he, ih _ (dp_eliminate_cover v vs F h), dp_eliminate_sat]

def generalSATReduced (F : List (RClause Nat)) : Bool :=
  dpSolve ((F.flatMap fun c => c.map Prod.fst).eraseDups) F

/-- General finite CNF, no width or variable-number restriction. -/
theorem general_sat_reduced_correct (F : List (RClause Nat)) :
    generalSATReduced F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply dp_solve_correct
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem general_sat_reduced_agrees (F : List (RClause Nat)) :
    generalSATReduced F = generalSAT F := by
  have h := (general_sat_reduced_correct F).trans (general_sat_correct F).symm
  cases hr : generalSATReduced F <;> cases hg : generalSAT F <;> simp_all

#print axioms dp_raw_pointwise
#print axioms dp_clean_correct
#print axioms dp_eliminate_sat
#print axioms dp_raw_size
#print axioms dp_eliminate_cover
#print axioms dp_solve_correct
#print axioms general_sat_reduced_correct
#print axioms general_sat_reduced_agrees

/-! ## End-to-end execution cost of the existing solver

Unit-cost list-operation accounting model. The clause and literal visits,
materialized output slots, and left-hand append copies are charged.
This is not a claim of an exact CPU time or a TM2 polynomial-time theorem.
Numeric variable indices must also be charged by their encoded bit lengths
when translating this model to a bit-cost machine. -/

def cnfMass (F : List (RClause Nat)) : Nat :=
  (F.map (fun c => c.length + 1)).sum

def eliminationWork (v : Nat) (F : List (RClause Nat)) : Nat :=
  let P := restrictCNF v false F
  let N := restrictCNF v true F
  1 + 4 * cnfMass F + (P.length + 1) * (N.length + 1) +
    N.length * cnfMass P

/-- Accumulate the work of every elimination in the actual recursion. -/
def solveWork : Nat → List (RClause Nat) → Nat
  | 0, _ => 1
  | n+1, F => eliminationWork n F + solveWork n (eliminateCNF n F)

/-- Include the initial scan computing the variable-index bound. -/
def totalSATWork (F : List (RClause Nat)) : Nat :=
  1 + cnfMass F + solveWork (formulaBound F) F

theorem restrict_length_le (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    (restrictCNF v b F).length ≤ F.length := by
  simp only [restrictCNF, List.length_map]
  exact List.length_filter_le _ _

theorem elimination_length_le_square (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length ≤ F.length * F.length := by
  rw [eliminate_cnf_size]
  exact Nat.mul_le_mul (restrict_length_le v false F) (restrict_length_le v true F)

theorem elimination_work_ge_output (v : Nat) (F : List (RClause Nat)) :
    (eliminateCNF v F).length ≤ eliminationWork v F := by
  rw [eliminate_cnf_size]
  unfold eliminationWork
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem solve_work_ge_steps (n : Nat) (F : List (RClause Nat)) :
    n + 1 ≤ solveWork n F := by
  induction n generalizing F with
  | zero => simp [solveWork]
  | succ n ih =>
    have h := ih (eliminateCNF n F)
    simp only [solveWork, eliminationWork]
    omega

def peakEliminationWork : Nat → List (RClause Nat) → Nat
  | 0, _ => 0
  | n+1, F => max (eliminationWork n F)
      (peakEliminationWork n (eliminateCNF n F))

/-- Entire loop cost is at most number of iterations times peak step work,
    plus the final empty-list check. No promise on the peak is assumed. -/
theorem solve_work_le_peak (n : Nat) (F : List (RClause Nat)) :
    solveWork n F ≤ 1 + n * peakEliminationWork n F := by
  induction n generalizing F with
  | zero => simp [solveWork]
  | succ n ih =>
    let G := eliminateCNF n F
    let A := eliminationWork n F
    let B := peakEliminationWork n G
    have h : solveWork n G ≤ 1 + n * B := ih G
    have hmul : n * B ≤ n * max A B :=
      Nat.mul_le_mul_left n (Nat.le_max_right A B)
    have hmax : A ≤ max A B := Nat.le_max_left A B
    change A + solveWork n G ≤ 1 + (n+1) * max A B
    calc
      A + solveWork n G ≤ A + (1 + n * B) := Nat.add_le_add_left h A
      _ ≤ max A B + (1 + n * max A B) :=
        Nat.add_le_add hmax (Nat.add_le_add_left hmul 1)
      _ = 1 + (n+1) * max A B := by
        rw [Nat.succ_mul]
        ac_rfl

theorem total_work_le_peak (F : List (RClause Nat)) :
    totalSATWork F ≤ 2 + cnfMass F +
      formulaBound F * peakEliminationWork (formulaBound F) F := by
  have h := solve_work_le_peak (formulaBound F) F
  unfold totalSATWork
  omega

/-- The original implementation loops over numeric indices, even if absent.
    A single literal with a large binary-encoded index exposes this cost. -/
theorem singleton_index_work_lower (v : Nat) :
    v + 2 ≤ totalSATWork [[(v,true)]] := by
  have h := solve_work_ge_steps (formulaBound [[(v,true)]]) [[(v,true)]]
  have hb : formulaBound [[(v,true)]] = v+1 := by
    simp [formulaBound, clauseBound]
  rw [hb] at h
  unfold totalSATWork
  rw [hb]
  omega

theorem binary_index_work_lower (k : Nat) :
    2 ^ k + 2 ≤ totalSATWork [[(2^k,true)]] :=
  singleton_index_work_lower (2^k)

/-- Materialized residual CNF after all scheduled eliminations. -/
def finalResidual : Nat → List (RClause Nat) → List (RClause Nat)
  | 0, F => F
  | n+1, F => finalResidual n (eliminateCNF n F)

theorem final_residual_size_upper (n : Nat) (F : List (RClause Nat)) :
    (finalResidual n F).length ≤ F.length ^ (2^n) := by
  induction n generalizing F with
  | zero => simp [finalResidual]
  | succ n ih =>
    calc
      (finalResidual (n+1) F).length =
          (finalResidual n (eliminateCNF n F)).length := rfl
      _ ≤ (eliminateCNF n F).length ^ (2^n) := ih _
      _ ≤ (F.length * F.length) ^ (2^n) :=
        Nat.pow_le_pow_left (elimination_length_le_square n F) _
      _ = (F.length ^ 2) ^ (2^n) := by rw [pow_two]
      _ = F.length ^ (2^(n+1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega

#print axioms restrict_length_le
#print axioms elimination_length_le_square
#print axioms elimination_work_ge_output
#print axioms solve_work_ge_steps
#print axioms solve_work_le_peak
#print axioms total_work_le_peak
#print axioms singleton_index_work_lower
#print axioms binary_index_work_lower
#print axioms final_residual_size_upper

/-! ## Analysis of the maximum elimination cost C_max.

The peak is controlled by the maximum materialized formula mass. A dense
input family also shows why no polynomial peak bound holds for this raw
list algorithm: it repeatedly materializes redundant resolvents. -/

theorem cnf_length_le_mass (F : List (RClause Nat)) :
    F.length ≤ cnfMass F := by
  induction F with
  | nil => simp [cnfMass]
  | cons c F ih =>
    simp only [cnfMass, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem drop_pivot_length_le (v : Nat) (c : RClause Nat) :
    (dropPivot v c).length ≤ c.length := by
  unfold dropPivot
  exact List.length_filter_le _ _

theorem restrict_mass_le (v : Nat) (b : Bool) (F : List (RClause Nat)) :
    cnfMass (restrictCNF v b F) ≤ cnfMass F := by
  induction F with
  | nil => simp [restrictCNF, cnfMass]
  | cons c F ih =>
    have hd := drop_pivot_length_le v c
    by_cases h : (v,b) ∈ c
    · have he : restrictCNF v b (c::F) = restrictCNF v b F := by
        simp [restrictCNF, h]
      rw [he]
      change cnfMass (restrictCNF v b F) ≤ c.length + 1 + cnfMass F
      omega
    · have he : restrictCNF v b (c::F) = dropPivot v c :: restrictCNF v b F := by
        simp [restrictCNF, h]
      rw [he]
      change (dropPivot v c).length + 1 + cnfMass (restrictCNF v b F) ≤
        c.length + 1 + cnfMass F
      omega

def massCost (s : Nat) : Nat :=
  1 + 4*s + (s+1)*(s+1) + s*s

theorem mass_cost_mono {a b : Nat} (h : a ≤ b) : massCost a ≤ massCost b := by
  have h1 : 4*a ≤ 4*b := Nat.mul_le_mul_left 4 h
  have hs : a+1 ≤ b+1 := Nat.add_le_add_right h 1
  have h2 : (a+1)*(a+1) ≤ (b+1)*(b+1) := Nat.mul_le_mul hs hs
  have h3 : a*a ≤ b*b := Nat.mul_le_mul h h
  unfold massCost
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) h3

theorem elimination_work_le_mass (v : Nat) (F : List (RClause Nat)) :
    eliminationWork v F ≤ massCost (cnfMass F) := by
  let P := restrictCNF v false F
  let N := restrictCNF v true F
  let S := cnfMass F
  have hp : P.length ≤ S := (restrict_length_le v false F).trans (cnf_length_le_mass F)
  have hn : N.length ≤ S := (restrict_length_le v true F).trans (cnf_length_le_mass F)
  have hm : cnfMass P ≤ S := restrict_mass_le v false F
  have h1 : (P.length+1)*(N.length+1) ≤ (S+1)*(S+1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hp) (Nat.succ_le_succ hn)
  have h2 : N.length * cnfMass P ≤ S*S := Nat.mul_le_mul hn hm
  change 1 + 4*S + (P.length+1)*(N.length+1) + N.length*cnfMass P ≤ massCost S
  unfold massCost
  omega

def peakMass : Nat → List (RClause Nat) → Nat
  | 0, F => cnfMass F
  | n+1, F => max (cnfMass F) (peakMass n (eliminateCNF n F))

theorem peak_work_le_mass (n : Nat) (F : List (RClause Nat)) :
    peakEliminationWork n F ≤ massCost (peakMass n F) := by
  induction n generalizing F with
  | zero => simp [peakEliminationWork]
  | succ n ih =>
    let G := eliminateCNF n F
    change max (eliminationWork n F) (peakEliminationWork n G) ≤
      massCost (max (cnfMass F) (peakMass n G))
    exact max_le
      ((elimination_work_le_mass n F).trans
        (mass_cost_mono (Nat.le_max_left _ _)))
      ((ih G).trans (mass_cost_mono (Nat.le_max_right _ _)))

theorem total_work_le_peak_mass (F : List (RClause Nat)) :
    totalSATWork F ≤ 2 + cnfMass F +
      formulaBound F * massCost (peakMass (formulaBound F) F) := by
  exact (total_work_le_peak F).trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (peak_work_le_mass _ F)) _)

/-- Raw list elimination squares the number of empty clauses.
No simplification of these already contradictory clauses is performed. -/
def allEmpty (F : List (RClause Nat)) : Prop := ∀ c ∈ F, c = []

theorem restrict_all_empty (v : Nat) (b : Bool) (F : List (RClause Nat))
    (h : allEmpty F) : restrictCNF v b F = F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc : c = [] := h c (by simp)
    have ht : allEmpty F := by
      intro d hd
      exact h d (by simp [hd])
    subst c
    simpa [restrictCNF, dropPivot] using
      congrArg (List.cons ([] : RClause Nat)) (ih ht)

theorem eliminate_empty_length (v : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : (eliminateCNF v F).length = F.length * F.length := by
  rw [eliminate_cnf_size, restrict_all_empty v false F h, restrict_all_empty v true F h]

theorem eliminate_all_empty (v : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : allEmpty (eliminateCNF v F) := by
  intro c hc
  have hc' : c ∈ F.flatMap (fun p => F.map (fun q => p ++ q)) := by
    simpa [eliminateCNF, resolveBlocks, restrict_all_empty v false F h,
      restrict_all_empty v true F h] using hc
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  rw [h p hp, h q hq]
  rfl

theorem empty_residual_exact (n : Nat) (F : List (RClause Nat))
    (h : allEmpty F) : (finalResidual n F).length = F.length ^ (2^n) := by
  induction n generalizing F with
  | zero => simp [finalResidual]
  | succ n ih =>
    calc
      (finalResidual (n+1) F).length =
          (finalResidual n (eliminateCNF n F)).length := rfl
      _ = (eliminateCNF n F).length ^ (2^n) := ih _ (eliminate_all_empty n F h)
      _ = (F.length ^ 2) ^ (2^n) := by rw [eliminate_empty_length n F h, pow_two]
      _ = F.length ^ (2^(n+1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega

theorem residual_le_peak (n : Nat) (F : List (RClause Nat)) :
    (finalResidual (n+1) F).length ≤ peakEliminationWork (n+1) F := by
  induction n generalizing F with
  | zero =>
    change (eliminateCNF 0 F).length ≤
      max (eliminationWork 0 F) (peakEliminationWork 0 (eliminateCNF 0 F))
    exact (elimination_work_ge_output 0 F).trans (Nat.le_max_left _ _)
  | succ n ih =>
    change (finalResidual (n+1) (eliminateCNF (n+1) F)).length ≤
      max (eliminationWork (n+1) F) (peakEliminationWork (n+1) (eliminateCNF (n+1) F))
    exact (ih _).trans (Nat.le_max_right _ _)

/-- All variable indices 0 through n occur, so this is not the sparse-index issue. -/
def densePeakInput (n : Nat) : List (RClause Nat) :=
  ([(n,true),(n,false)] ++ (List.range n).map (fun i => (i,true))) :: [[],[]]

theorem dense_peak_initial (n : Nat) (b : Bool) :
    restrictCNF n b (densePeakInput n) = [[],[]] := by
  cases b <;> simp [densePeakInput, restrictCNF, dropPivot]

theorem dense_peak_first (n : Nat) :
    eliminateCNF n (densePeakInput n) = [[],[],[],[]] := by
  rw [eliminateCNF, dense_peak_initial, dense_peak_initial]
  rfl

theorem clause_bound_upper (c : RClause Nat) (n : Nat)
    (h : ∀ l ∈ c, l.1 < n) : clauseBound c ≤ n := by
  induction c with
  | nil => simp [clauseBound]
  | cons l c ih =>
    have hl := h l (by simp)
    have ht : ∀ x ∈ c, x.1 < n := by
      intro x hx
      exact h x (by simp [hx])
    change max (l.1+1) (clauseBound c) ≤ n
    exact max_le (by omega) (ih ht)

theorem dense_peak_bound (n : Nat) : formulaBound (densePeakInput n) = n+1 := by
  let C : RClause Nat := (List.range n).map (fun i => (i,true))
  have hc : clauseBound C ≤ n := by
    apply clause_bound_upper
    intro l hl
    change l ∈ (List.range n).map (fun i => (i,true)) at hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mp hi
  have hh : clauseBound C ≤ n+1 := hc.trans (Nat.le_succ n)
  change max (max (n+1) (max (n+1) (clauseBound C))) (max 0 (max 0 0)) = n+1
  simp [max_eq_left hh]

theorem dense_peak_mass (n : Nat) : cnfMass (densePeakInput n) = n+5 := by
  simp [densePeakInput, cnfMass]

/-- Explicit double-exponential peak lower bound for a linear-mass family.
It is a lower bound for THIS implementation, not for SAT in general. -/
theorem dense_peak_lower (n : Nat) :
    4 ^ (2^(n+1)) ≤ peakEliminationWork (formulaBound (densePeakInput (n+1)))
      (densePeakInput (n+1)) := by
  rw [dense_peak_bound]
  change 4 ^ (2^(n+1)) ≤ max (eliminationWork (n+1) (densePeakInput (n+1)))
    (peakEliminationWork (n+1) (eliminateCNF (n+1) (densePeakInput (n+1))))
  rw [dense_peak_first]
  have h : allEmpty ([[],[],[],[]] : List (RClause Nat)) := by simp [allEmpty]
  have he := empty_residual_exact (n+1) _ h
  have hp := residual_le_peak n ([[],[],[],[]] : List (RClause Nat))
  have hl : ([[],[],[],[]] : List (RClause Nat)).length = 4 := rfl
  rw [hl] at he
  rw [he] at hp
  exact hp.trans (Nat.le_max_right _ _)

#print axioms cnf_length_le_mass
#print axioms drop_pivot_length_le
#print axioms restrict_mass_le
#print axioms mass_cost_mono
#print axioms elimination_work_le_mass
#print axioms peak_work_le_mass
#print axioms total_work_le_peak_mass
#print axioms restrict_all_empty
#print axioms eliminate_empty_length
#print axioms eliminate_all_empty
#print axioms empty_residual_exact
#print axioms residual_le_peak
#print axioms dense_peak_initial
#print axioms dense_peak_first
#print axioms clause_bound_upper
#print axioms dense_peak_bound
#print axioms dense_peak_mass
#print axioms dense_peak_lower

/-! Final general-SAT certificate for the reduced solver.
The accounting charge below is an explicit size-based model for list
processing, including intermediate raw resolvents before deduplication.
It is NOT a proven TM2 runtime or a polynomial bound on all SAT inputs. -/

abbrev dpVariables (F : List (RClause Nat)) : List Nat :=
  (F.flatMap fun c => c.map Prod.fst).eraseDups

def dpPeak : List Nat → List (RClause Nat) → Nat
  | [], F => cnfMass F
  | v::vs, F =>
    if [] ∈ F then cnfMass F
    else max (cnfMass F + cnfMass (dpRaw v F))
      (dpPeak vs (dpEliminate v F))

def dpWork : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F)
    else massCost (cnfMass F + cnfMass (dpRaw v F)) +
      dpWork vs (dpEliminate v F)

def dpTotalWork (F : List (RClause Nat)) : Nat :=
  massCost (cnfMass F) + dpWork (dpVariables F) F

theorem dp_work_le_peak (vs : List Nat) (F : List (RClause Nat)) :
    dpWork vs F ≤ 1 + vs.length * massCost (dpPeak vs F) := by
  induction vs generalizing F with
  | nil => simp [dpWork]
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · simp only [dpWork, dpPeak, if_pos he, List.length_cons, Nat.succ_mul]
      omega
    · simp only [dpWork, dpPeak, if_neg he, List.length_cons]
      let s := cnfMass F + cnfMass (dpRaw v F)
      let G := dpEliminate v F
      let t := dpPeak vs G
      change massCost s + dpWork vs G ≤
        1 + (vs.length+1) * massCost (max s t)
      have hrec : dpWork vs G ≤ 1 + vs.length * massCost t := ih G
      have hleft : massCost s ≤ massCost (max s t) :=
        mass_cost_mono (Nat.le_max_left s t)
      have hright : vs.length * massCost t ≤
          vs.length * massCost (max s t) :=
        Nat.mul_le_mul_left _ (mass_cost_mono (Nat.le_max_right s t))
      calc
        massCost s + dpWork vs G ≤
          massCost s + (1 + vs.length * massCost t) :=
            Nat.add_le_add_left hrec _
        _ ≤ massCost (max s t) + (1 + vs.length * massCost (max s t)) :=
          Nat.add_le_add hleft (Nat.add_le_add_left hright 1)
        _ = 1 + (vs.length+1) * massCost (max s t) := by
          rw [Nat.succ_mul]
          ac_rfl

theorem dp_variables_length_le (F : List (RClause Nat)) :
    (dpVariables F).length ≤ cnfMass F := by
  have hflat : (F.flatMap fun c => c.map Prod.fst).length ≤ cnfMass F := by
    induction F with
    | nil => simp [cnfMass]
    | cons c F ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        cnfMass, List.map_cons, List.sum_cons] at *
      omega
  have dedupBound (n : Nat) (xs : List Nat) (h : xs.length ≤ n) :
      xs.eraseDups.length ≤ xs.length := by
    induction n generalizing xs with
    | zero =>
      cases xs with
      | nil => simp
      | cons a xs => simp at h
    | succ n ih =>
      cases xs with
      | nil => simp
      | cons a xs =>
        have hx : xs.length ≤ n := Nat.le_of_succ_le_succ h
        have hf : (xs.filter fun b => !b == a).length ≤ xs.length :=
          List.length_filter_le _ _
        have hr := ih (xs.filter fun b => !b == a) (hf.trans hx)
        simp only [List.eraseDups_cons, List.length_cons]
        exact Nat.succ_le_succ (hr.trans hf)
  have hd : (dpVariables F).length ≤
      (F.flatMap fun c => c.map Prod.fst).length :=
    dedupBound _ _ (Nat.le_refl _)
  exact hd.trans hflat

/-- One end-to-end statement: exact SAT, exact UNSAT, agreement with the
previous general solver, and total size-accounting upper bound.
The peak contains raw resolvents as well as retained clauses. -/
theorem general_sat_final (F : List (RClause Nat)) :
    (generalSATReduced F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (generalSATReduced F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    generalSATReduced F = generalSAT F ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) := by
  refine ⟨general_sat_reduced_correct F, ?_,
    general_sat_reduced_agrees F, ?_⟩
  · rw [general_sat_reduced_agrees]
    exact general_unsat_correct F
  · have h := dp_work_le_peak (dpVariables F) F
    have hk := Nat.mul_le_mul_right (massCost (dpPeak (dpVariables F) F))
      (dp_variables_length_le F)
    unfold dpTotalWork
    omega

#print axioms dp_work_le_peak
#print axioms dp_variables_length_le
#print axioms general_sat_final

/-! Stage 1: avoid cross-product materialization by traversing restricted
CNFs depth-first. This alternative trades the resolvent-size bottleneck
for the number of explored branches. Polynomial space does not imply
polynomial time. The following charges count list mass, not TM2 steps. -/

def branchSAT : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else
      if F.isEmpty then true else
        branchSAT vs (restrictCNF v false F) ||
        branchSAT vs (restrictCNF v true F)

theorem branch_sat_correct (vs : List Nat) (F : List (RClause Nat))
    (h : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ vs) :
    branchSAT vs F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  induction vs generalizing F with
  | nil =>
    simpa [branchSAT, dpSolve] using dp_solve_correct [] F h
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · have hn : ¬ ∃ a : Nat → Bool, cnfHolds a F := by
        rintro ⟨a,ha⟩
        simpa [clauseHolds] using ha [] he
      simp [branchSAT, he, hn]
    · cases F with
      | nil => simp [branchSAT, cnfHolds]
      | cons c cs =>
        let G := c::cs
        have cover (b : Bool) :
            ∀ d ∈ restrictCNF v b G, ∀ l ∈ d, l.1 ∈ vs := by
          intro d hd l hl
          obtain ⟨e,he',rfl⟩ := List.mem_map.mp hd
          have hl' : l ∈ e ∧ l.1 ≠ v := by simpa [dropPivot] using hl
          rcases List.mem_cons.mp
              (h e (List.mem_filter.mp he').1 l hl'.1) with hv | hv
          · exact False.elim (hl'.2 hv)
          · exact hv
        have h0 := ih _ (cover false)
        have h1 := ih _ (cover true)
        change branchSAT (v::vs) G = true ↔ ∃ a : Nat → Bool, cnfHolds a G
        have hne : G.isEmpty = false := rfl
        have heG : [] ∉ G := he
        have hs : branchSAT (v::vs) G =
            (branchSAT vs (restrictCNF v false G) ||
             branchSAT vs (restrictCNF v true G)) := by
          rw [branchSAT, if_neg heG]
          simp only [hne, Bool.false_eq_true, if_false]
        rw [hs, Bool.or_eq_true, h0, h1]
        constructor
        · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
          · exact ⟨Function.update a v false,
              (restrict_cnf_correct a v false G).mp ha⟩
          · exact ⟨Function.update a v true,
              (restrict_cnf_correct a v true G).mp ha⟩
        · rintro ⟨a,ha⟩
          have hu : cnfHolds (Function.update a v (a v)) G := by simpa using ha
          cases hb : a v
          · left
            exact ⟨a, (restrict_cnf_correct a v false G).mpr (by simpa [hb] using hu)⟩
          · right
            exact ⟨a, (restrict_cnf_correct a v true G).mpr (by simpa [hb] using hu)⟩

def branchGeneralSAT (F : List (RClause Nat)) : Bool :=
  branchSAT (dpVariables F) F

theorem branch_general_correct (F : List (RClause Nat)) :
    branchGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  apply branch_sat_correct
  intro c hc l hl
  apply List.mem_eraseDups.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

/-- Total residual mass along the largest root-to-leaf path of the full
restriction tree (an upper envelope even when branches are pruned). -/
def branchStackMass : List Nat → List (RClause Nat) → Nat
  | [], F => cnfMass F
  | v::vs, F => cnfMass F + max
      (branchStackMass vs (restrictCNF v false F))
      (branchStackMass vs (restrictCNF v true F))

theorem branch_stack_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchStackMass vs F ≤ (vs.length+1)*cnfMass F := by
  induction vs generalizing F with
  | nil => simp [branchStackMass]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left (vs.length+1) (restrict_mass_le v false F))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left (vs.length+1) (restrict_mass_le v true F))
    calc
      branchStackMass (v::vs) F ≤ cnfMass F + (vs.length+1)*cnfMass F :=
        Nat.add_le_add_left (max_le h0 h1) _
      _ = ((v::vs).length+1)*cnfMass F := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- Full-tree size charge. This includes both branches even when evaluation
short-circuits; it is a conservative envelope, not actual machine time. -/
def branchTreeCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F => massCost (cnfMass F) +
      branchTreeCharge vs (restrictCNF v false F) +
      branchTreeCharge vs (restrictCNF v true F)

theorem branch_tree_charge_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchTreeCharge vs F ≤ treeNodes vs.length * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [branchTreeCharge, treeNodes]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left (treeNodes vs.length)
        (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left (treeNodes vs.length)
        (mass_cost_mono (restrict_mass_le v true F)))
    calc
      branchTreeCharge (v::vs) F ≤ massCost (cnfMass F) +
          treeNodes vs.length * massCost (cnfMass F) +
          treeNodes vs.length * massCost (cnfMass F) :=
        Nat.add_le_add (Nat.add_le_add_left h0 _) h1
      _ = treeNodes (v::vs).length * massCost (cnfMass F) := by
        simp only [List.length_cons, treeNodes]
        ring

/-- Stage 1 final: retain the existing general-SAT semantics and replace the
materialized resolvent blow-up with a polynomial path-mass bound. The total
full-tree charge still has an exponential upper bound. -/
theorem branch_general_final (F : List (RClause Nat)) :
    (branchGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    branchGeneralSAT F = generalSATReduced F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    branchTreeCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) := by
  refine ⟨branch_general_correct F, ?_, ?_, branch_tree_charge_bound _ _⟩
  · have h := (branch_general_correct F).trans (general_sat_reduced_correct F).symm
    cases hb : branchGeneralSAT F <;> cases hd : generalSATReduced F <;> simp_all
  · exact (branch_stack_bound _ _).trans
      (Nat.mul_le_mul_right (cnfMass F) (Nat.add_le_add_right (dp_variables_length_le F) 1))

#print axioms branch_sat_correct
#print axioms branch_general_correct
#print axioms branch_stack_bound
#print axioms branch_tree_charge_bound
#print axioms branch_general_final

/-! Stage 2: count visited nodes of the actual short-circuit recursion,
not the number of stored clauses. The charge is still a list-size model. -/

def branchVisits : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then 1 else if F.isEmpty then 1 else
      1 + branchVisits vs (restrictCNF v false F) +
        (if branchSAT vs (restrictCNF v false F) then 0
         else branchVisits vs (restrictCNF v true F))

def branchCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F) else
      if F.isEmpty then massCost (cnfMass F) else
        massCost (cnfMass F) + branchCharge vs (restrictCNF v false F) +
          (if branchSAT vs (restrictCNF v false F) then 0
           else branchCharge vs (restrictCNF v true F))

theorem branch_charge_le_visits (vs : List Nat) (F : List (RClause Nat)) :
    branchCharge vs F ≤ branchVisits vs F * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [branchCharge, branchVisits]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v true F)))
    by_cases he : [] ∈ F
    · simp [branchCharge, branchVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [branchCharge, branchVisits, he, hz]
      · by_cases hb : branchSAT vs (restrictCNF v false F) = true
        · simp only [branchCharge, branchVisits, if_neg he, if_neg hz,
            if_pos hb, Nat.add_zero, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left h0 _
        · simp only [branchCharge, branchVisits, if_neg he, if_neg hz,
            if_neg hb, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.add_le_add_left h0 _) h1

theorem branch_visits_bound (vs : List Nat) (F : List (RClause Nat)) :
    branchVisits vs F ≤ treeNodes vs.length := by
  induction vs generalizing F with
  | nil => simp [branchVisits, treeNodes]
  | cons v vs ih =>
    have h0 := ih (restrictCNF v false F)
    have h1 := ih (restrictCNF v true F)
    by_cases he : [] ∈ F
    · simp only [branchVisits, if_pos he, List.length_cons, treeNodes]
      omega
    · by_cases hz : F.isEmpty = true
      · simp only [branchVisits, if_neg he, if_pos hz, List.length_cons, treeNodes]
        omega
      · by_cases hb : branchSAT vs (restrictCNF v false F) = true
        · simp only [branchVisits, if_neg he, if_neg hz, if_pos hb,
            List.length_cons, treeNodes, Nat.add_zero]
          omega
        · simp only [branchVisits, if_neg he, if_neg hz, if_neg hb,
            List.length_cons, treeNodes]
          omega

/-- Explicit exponential family for the current depth-first solver:
n tautological clauses, then two contradictory unit clauses on variable 0.
The tautologies are not removed by branchSAT before it visits their variables. -/
def branchHard : Nat → List (RClause Nat)
  | 0 => [[(0,true)],[(0,false)]]
  | n+1 => [(n+1,true),(n+1,false)] :: branchHard n

def hardOrder : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: hardOrder n

theorem branch_hard_bound (n : Nat) : boundedCNF (n+1) (branchHard n) := by
  induction n with
  | zero =>
    intro c hc l hl
    simp [branchHard] at hc
    rcases hc with rfl | rfl <;> simp at hl <;> subst l <;> decide
  | succ n ih =>
    intro c hc l hl
    rcases List.mem_cons.mp hc with rfl | hc
    · simp at hl
      rcases hl with rfl | rfl <;> omega
    · have h := ih c hc l hl
      omega

theorem branch_hard_nonempty (n : Nat) :
    (branchHard n).isEmpty = false ∧ [] ∉ branchHard n := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · rfl
    · simpa [branchHard] using ih.2

theorem restrict_absent_identity (v : Nat) (b : Bool) (F : List (RClause Nat))
    (h : boundedCNF v F) : restrictCNF v b F = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have hne : ∀ l ∈ c, l.1 ≠ v := by
      intro l hl he
      have hh := h c (by simp) l hl
      omega
    have hm : (v,b) ∉ c := by
      intro hm
      exact hne (v,b) hm rfl
    have hc : dropPivot v c = c := by
      unfold dropPivot
      apply List.filter_eq_self.mpr
      intro l hl
      simp [hne l hl]
    have ht : boundedCNF v cs := by
      intro d hd l hl
      exact h d (by simp [hd]) l hl
    have he : restrictCNF v b (c::cs) = dropPivot v c :: restrictCNF v b cs := by
      simp [restrictCNF, hm]
    rw [he, hc, ih ht]

theorem branch_hard_step (n : Nat) (b : Bool) :
    restrictCNF (n+1) b (branchHard (n+1)) = branchHard n := by
  have hm : (n+1,b) ∈ ([(n+1,true),(n+1,false)] : RClause Nat) := by
    cases b <;> simp
  have he : restrictCNF (n+1) b (branchHard (n+1)) =
      restrictCNF (n+1) b (branchHard n) := by
    simp [branchHard, restrictCNF, hm]
  rw [he, restrict_absent_identity _ _ _ (branch_hard_bound n)]

theorem branch_hard_rejects (n : Nat) :
    branchSAT (hardOrder n) (branchHard n) = false := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, branchSAT, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true, if_false,
      branch_hard_step, ih, Bool.false_or]

theorem branch_hard_visits (n : Nat) :
    branchVisits (hardOrder n) (branchHard n) = 2^(n+2)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, branchVisits, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true, if_false,
      branch_hard_step, branch_hard_rejects, Nat.add_zero, ih]
    have hp : 0 < 2^(n+2) := by positivity
    have hp' : (2 : Nat)^(n+1+2) = 2^(n+2)*2 := by
      rw [show n+1+2 = (n+2)+1 by omega, pow_succ]
    rw [hp']
    omega

theorem branch_hard_mass (n : Nat) : cnfMass (branchHard n) = 3*n+4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 3 + cnfMass (branchHard n) = 3*(n+1)+4
    omega

/-- Conditional cost-model connection; a polynomial visit bound would suffice.
No such bound is assumed to hold on all CNFs. -/
theorem branch_total_conditional (F : List (RClause Nat)) (B : Nat)
    (h : branchVisits (dpVariables F) F ≤ B) :
    branchCharge (dpVariables F) F ≤ B * massCost (cnfMass F) :=
  (branch_charge_le_visits _ _).trans (Nat.mul_le_mul_right _ h)

#print axioms branch_charge_le_visits
#print axioms branch_visits_bound
#print axioms branch_hard_bound
#print axioms branch_hard_nonempty
#print axioms restrict_absent_identity
#print axioms branch_hard_step
#print axioms branch_hard_rejects
#print axioms branch_hard_visits
#print axioms branch_hard_mass
#print axioms branch_total_conditional

/-! Restore the identical-residual reuse rule of the previous BUSY papers.
In the decision semiring, OR of two identical residual decisions is that
decision itself. This optimization does not assume a polynomial number of
distinct residuals. For counting, the two equal contributions must instead
be added (or multiplied by two). -/

def paperReuseSAT : List Nat → List (RClause Nat) → Bool
  | [], F => F.isEmpty
  | v::vs, F =>
    if [] ∈ F then false else if F.isEmpty then true else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then paperReuseSAT vs A
      else paperReuseSAT vs A || paperReuseSAT vs B

theorem paper_reuse_eq (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseSAT vs F = branchSAT vs F := by
  induction vs generalizing F with
  | nil => rfl
  | cons v vs ih =>
    by_cases he : [] ∈ F
    · simp [paperReuseSAT, branchSAT, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseSAT, branchSAT, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp [paperReuseSAT, branchSAT, he, hz, hab, ih]
        · simp [paperReuseSAT, branchSAT, he, hz, hab, ih]

def paperReuseGeneralSAT (F : List (RClause Nat)) : Bool :=
  paperReuseSAT (dpVariables F) F

theorem paper_reuse_general_correct (F : List (RClause Nat)) :
    paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F := by
  unfold paperReuseGeneralSAT
  rw [paper_reuse_eq]
  exact branch_general_correct F

def paperReuseVisits : List Nat → List (RClause Nat) → Nat
  | [], _ => 1
  | v::vs, F =>
    if [] ∈ F then 1 else if F.isEmpty then 1 else
      let A := restrictCNF v false F
      let B := restrictCNF v true F
      if A = B then 1 + paperReuseVisits vs A
      else 1 + paperReuseVisits vs A +
        (if paperReuseSAT vs A then 0 else paperReuseVisits vs B)

theorem paper_reuse_hard_visits (n : Nat) :
    paperReuseVisits (hardOrder n) (branchHard n) = n+2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [hardOrder, paperReuseVisits, if_neg (branch_hard_nonempty (n+1)).2]
    simp only [(branch_hard_nonempty (n+1)).1, Bool.false_eq_true,
      if_false, branch_hard_step, ih]
    simp only [if_true]
    omega

/-- The original obstruction family is handled exactly by the old
reuse rule, while both general correctness and the independent-component
and weighted-elimination identities remain available. -/
theorem paper_reuse_family_final (n : Nat) :
    cnfMass (branchHard n) = 3*n+4 ∧
    branchVisits (hardOrder n) (branchHard n) = 2^(n+2)-1 ∧
    paperReuseVisits (hardOrder n) (branchHard n) = n+2 ∧
    paperReuseSAT (hardOrder n) (branchHard n) = false := by
  refine ⟨branch_hard_mass n, branch_hard_visits n,
    paper_reuse_hard_visits n, ?_⟩
  rw [paper_reuse_eq, branch_hard_rejects]

#print axioms paper_reuse_eq
#print axioms paper_reuse_general_correct
#print axioms paper_reuse_hard_visits
#print axioms paper_reuse_family_final

/-! End-to-end accounting for the executable identical-residual solver.
Each visit charges for the restrictions, equality check and local list
processing. This is an explicit size-charge model, not a TM2 certificate. -/

def paperReuseCharge : List Nat → List (RClause Nat) → Nat
  | [], F => massCost (cnfMass F)
  | v::vs, F =>
    if [] ∈ F then massCost (cnfMass F) else
      if F.isEmpty then massCost (cnfMass F) else
        let A := restrictCNF v false F
        let B := restrictCNF v true F
        if A = B then massCost (cnfMass F) + paperReuseCharge vs A
        else massCost (cnfMass F) + paperReuseCharge vs A +
          (if paperReuseSAT vs A then 0 else paperReuseCharge vs B)

theorem paper_reuse_charge_bound (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseCharge vs F ≤ paperReuseVisits vs F * massCost (cnfMass F) := by
  induction vs generalizing F with
  | nil => simp [paperReuseCharge, paperReuseVisits]
  | cons v vs ih =>
    have h0 := (ih (restrictCNF v false F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v false F)))
    have h1 := (ih (restrictCNF v true F)).trans
      (Nat.mul_le_mul_left _ (mass_cost_mono (restrict_mass_le v true F)))
    by_cases he : [] ∈ F
    · simp [paperReuseCharge, paperReuseVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseCharge, paperReuseVisits, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
            if_neg hz, if_pos hab, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_left h0 _
        · by_cases hb : paperReuseSAT vs (restrictCNF v false F) = true
          · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
              if_neg hz, if_neg hab, if_pos hb, Nat.add_zero, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add_left h0 _
          · simp only [paperReuseCharge, paperReuseVisits, if_neg he,
              if_neg hz, if_neg hab, if_neg hb, Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add (Nat.add_le_add_left h0 _) h1

theorem paper_reuse_visits_le_branch (vs : List Nat) (F : List (RClause Nat)) :
    paperReuseVisits vs F ≤ branchVisits vs F := by
  induction vs generalizing F with
  | nil => simp [paperReuseVisits, branchVisits]
  | cons v vs ih =>
    have h0 := ih (restrictCNF v false F)
    have h1 := ih (restrictCNF v true F)
    by_cases he : [] ∈ F
    · simp [paperReuseVisits, branchVisits, he]
    · by_cases hz : F.isEmpty = true
      · simp [paperReuseVisits, branchVisits, he, hz]
      · by_cases hab : restrictCNF v false F = restrictCNF v true F
        · simp only [paperReuseVisits, branchVisits, if_neg he,
            if_neg hz, if_pos hab]
          omega
        · by_cases hb : branchSAT vs (restrictCNF v false F) = true
          · simp only [paperReuseVisits, branchVisits, if_neg he,
              if_neg hz, if_neg hab, paper_reuse_eq, if_pos hb, Nat.add_zero]
            omega
          · simp only [paperReuseVisits, branchVisits, if_neg he,
              if_neg hz, if_neg hab, paper_reuse_eq, if_neg hb]
            omega

theorem paper_reuse_hard_charge (n : Nat) :
    paperReuseCharge (hardOrder n) (branchHard n) ≤
      (n+2)*massCost (3*n+4) := by
  have h := paper_reuse_charge_bound (hardOrder n) (branchHard n)
  rw [paper_reuse_hard_visits, branch_hard_mass] at h
  exact h

/-- Final unconditional certificate for all finite CNFs: exact decision,
agreement, nonincreasing visits and the complete explicit size-charge
upper bound. This is not an assertion that every input takes polynomial time. -/
theorem paper_general_final (F : List (RClause Nat)) :
    (paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    paperReuseGeneralSAT F = generalSATReduced F ∧
    paperReuseVisits (dpVariables F) F ≤ branchVisits (dpVariables F) F ∧
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) := by
  have hcorrect := paper_reuse_general_correct F
  have hagree : paperReuseGeneralSAT F = generalSATReduced F := by
    have h := hcorrect.trans (general_sat_reduced_correct F).symm
    cases hp : paperReuseGeneralSAT F <;> cases hd : generalSATReduced F <;> simp_all
  refine ⟨hcorrect, ?_, hagree, paper_reuse_visits_le_branch _ _, ?_⟩
  · rw [hagree]
    exact (general_sat_final F).2.1
  · exact (paper_reuse_charge_bound _ _).trans
      (Nat.mul_le_mul_right _
        ((paper_reuse_visits_le_branch _ _).trans (branch_visits_bound _ _)))

#print axioms paper_reuse_charge_bound
#print axioms paper_reuse_visits_le_branch
#print axioms paper_reuse_hard_charge
#print axioms paper_general_final

/-! Connect the prior paper's bounded representation theorem to the
original witness-count specification and to the general CNF decision.
The representation hypothesis is pointwise, not merely agreement of answers.
The cell count is separate from the cost of constructing the representation. -/

theorem prior_table_exact_transport {k : Nat}
    (step : Fin k → Bool → Fin k) (out : Fin k → Bool)
    (s : Fin k) (n : Nat) (R : List Bool → Bool)
    (h : ∀ w, w.length ≤ n → accepts step out s w = R w) :
    (table step out n)[s.val] = count n R ∧
    (0 < (table step out n)[s.val] ↔
      ∃ w : List Bool, w.length ≤ n ∧ R w = true) ∧
    cells k n = k * (n+1) := by
  have hc : (table step out n)[s.val] = count n R :=
    (table_correct step out n s).trans
      (bounded_count_congr n (accepts step out s) R h)
  refine ⟨hc, ?_, cells_exact k n⟩
  rw [hc, count_pos]

theorem prior_table_polynomial_cells (k n C d : Nat)
    (h : k ≤ C * (n+1)^d) :
    cells k n ≤ C * (n+1)^(d+1) := by
  rw [cells_exact, pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (n+1) h

/-- Uniform bridge from the actual representation-based decider.
No polynomial-time fact is inferred from the cell count alone. -/
theorem prior_table_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (k : List Bool → Nat)
    (step : (x : List Bool) → Fin (k x) → Bool → Fin (k x))
    (out : (x : List Bool) → Fin (k x) → Bool)
    (s : (x : List Bool) → Fin (k x))
    (hrep : ∀ x w, w.length ≤ p.eval x.length →
      accepts (step x) (out x) (s x) w = R (x,w))
    (htime : IsPolyTime (fun x : List Bool =>
      decide (0 < (table (step x) (out x) (p.eval x.length))[(s x).val]))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ htime
  intro x
  rw [decide_eq_true_eq]
  exact (prior_table_exact_transport (step x) (out x) (s x)
    (p.eval x.length) (fun w => R (x,w)) (hrep x)).2.1

/-- Reuse all verified CNF paths and their explicit accounting bounds. -/
theorem prior_cnf_all_paths (F : List (RClause Nat)) :
    (paperReuseGeneralSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    paperReuseGeneralSAT F = generalSAT F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    paperReuseCharge (dpVariables F) F ≤
      paperReuseVisits (dpVariables F) F * massCost (cnfMass F) ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) := by
  have hp := paper_general_final F
  have hd := general_sat_final F
  have hb := branch_general_final F
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hd.2.2.1,
    hb.2.2.1, paper_reuse_charge_bound _ _, hd.2.2.2⟩

#print axioms prior_table_exact_transport
#print axioms prior_table_polynomial_cells
#print axioms prior_table_decider_transport
#print axioms prior_cnf_all_paths

/-! Concrete preprocessing machine for the known inclusion P ⊆ NP.
It removes the first component's outer delimiter and discards the second
component. It does not assume general polynomial-time machine composition. -/

private abbrev prefixMachine : Turing.FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m l :=
    if l = 0 then
      .pop false (fun _ b => b) (.branch (fun s => s == some true)
        (.pop false (fun _ b => b)
          (.push true (fun s => s.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0)))))
        (.load (fun _ => none) (.goto (fun _ => 1))))
    else if l = 1 then
      .pop false (fun _ b => b) (.branch Option.isSome
        (.load (fun _ => none) (.goto (fun _ => 1)))
        (.load (fun _ => none) (.goto (fun _ => 2))))
    else
      .pop true (fun _ b => b) (.branch Option.isSome
        (.push false (fun s => s.getD false)
          (.load (fun _ => none) (.goto (fun _ => 2))))
        (.load (fun _ => none) .halt))

private abbrev prefixCfg (l : Option (Fin 3)) (inp tmp : List Bool) :
    prefixMachine.Cfg :=
  ⟨l, none, fun k => if (show Bool from k) = true then tmp else inp⟩

/-- A concrete certificate for the preprocessing map, including the running time.
The polynomial is the encoded input length plus two. -/
noncomputable def prefixProjectionCertificate :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : List Bool → List Bool) Prod.fst := by
  let step := prefixMachine.step
  have one (a b : prefixMachine.Cfg) (h : step a = some b) :
      StateTransition.EvalsToInTime step a (some b) 1 :=
    ⟨⟨1, by exact h⟩, le_rfl⟩
  have readStep (b : Bool) (rest tmp : List Bool) :
      step (prefixCfg (some 0) (true::b::rest) tmp) =
        some (prefixCfg (some 0) rest (b::tmp)) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have readEnd (rest tmp : List Bool) :
      step (prefixCfg (some 0) (false::rest) tmp) =
        some (prefixCfg (some 1) rest tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have discardStep (b : Bool) (rest tmp : List Bool) :
      step (prefixCfg (some 1) (b::rest) tmp) =
        some (prefixCfg (some 1) rest tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have discardEnd (tmp : List Bool) :
      step (prefixCfg (some 1) [] tmp) =
        some (prefixCfg (some 2) [] tmp) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have restoreStep (b : Bool) (rest inp : List Bool) :
      step (prefixCfg (some 2) inp (b::rest)) =
        some (prefixCfg (some 2) (b::inp) rest) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have restoreEnd (inp : List Bool) :
      step (prefixCfg (some 2) inp []) =
        some (prefixCfg none inp []) := by
    apply congrArg some
    first
    | rfl
    | (simp [step, Turing.FinTM2.step, prefixMachine, prefixCfg, Turing.TM2.step,
        Turing.TM2.stepAux, Function.update] <;>
        congr 1 <;> (funext k; cases k <;> rfl))
    | (apply Turing.TM2.Cfg.ext <;>
        first | rfl | (funext k; change Bool at k; cases k <;> rfl))
  have reading (xs rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 0) (BitstringEncoding.delimit xs ++ rest) tmp)
        (some (prefixCfg (some 1) rest (xs.reverse ++ tmp))) (xs.length+1) := by
    induction xs generalizing tmp with
    | nil =>
      simpa [BitstringEncoding.delimit] using one _ _ (readEnd rest tmp)
    | cons b xs ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (readStep b (BitstringEncoding.delimit xs ++ rest) tmp))
        (ih (b::tmp))
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc,
        Nat.add_assoc] using h
  have discarding (rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 1) rest tmp) (some (prefixCfg (some 2) [] tmp))
        (rest.length+1) := by
    induction rest with
    | nil => exact one _ _ (discardEnd tmp)
    | cons b rest ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (discardStep b rest tmp)) ih
      simpa [Nat.add_assoc] using h
  have restoring (tmp inp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixCfg (some 2) inp tmp) (some (prefixCfg none (tmp.reverse ++ inp) []))
        (tmp.length+1) := by
    induction tmp generalizing inp with
    | nil => simpa using one _ _ (restoreEnd inp)
    | cons b tmp ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (restoreStep b tmp inp)) (ih (b::inp))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h
  have initial (xs : List Bool) :
      Turing.initList prefixMachine xs = prefixCfg (some 0) xs [] := by
    unfold Turing.initList prefixCfg
    congr 1 <;> (funext k; change Bool at k; cases k <;> rfl)
  have final (xs : List Bool) :
      Turing.haltList prefixMachine xs = prefixCfg none xs [] := by
    unfold Turing.haltList prefixCfg
    congr 1 <;> (funext k; change Bool at k; cases k <;> rfl)
  refine {
    tm := prefixMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := ?_ }
  intro a
  let xs := BitstringEncoding.bitEncode a.1
  let rest := BitstringEncoding.bitEncode a.2
  change StateTransition.EvalsToInTime step
    (Turing.initList prefixMachine (List.map id (BitstringEncoding.delimit xs ++ rest)))
    (some (Turing.haltList prefixMachine (List.map id xs)))
    ((Polynomial.X + 2 : Polynomial Nat).eval (BitstringEncoding.delimit xs ++ rest).length)
  rw [List.map_id, List.map_id, initial, final]
  have hr : StateTransition.EvalsToInTime step
      (prefixCfg (some 0) (BitstringEncoding.delimit xs ++ rest) [])
      (some (prefixCfg (some 1) rest xs.reverse)) (xs.length+1) := by
    simpa using reading xs rest []
  have hf : StateTransition.EvalsToInTime step
      (prefixCfg (some 2) [] xs.reverse) (some (prefixCfg none xs []))
      (xs.length+1) := by
    simpa using restoring xs.reverse []
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
    (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hr (discarding rest xs.reverse)) hf
  have ht :
      (Polynomial.X + 2 : Polynomial Nat).eval (BitstringEncoding.delimit xs ++ rest).length =
        (xs.length+1) + ((rest.length+1) + (xs.length+1)) := by
    simp [BitstringEncoding.length_delimit] <;> omega
  rw [ht]
  exact h

#print axioms prefixProjectionCertificate

/-- The certified prefix machine supplies the missing projection operation,
without assuming closure under general machine composition. -/
theorem prefix_projection_polytime :
    IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) :=
  ⟨prefixProjectionCertificate⟩

#print axioms prefix_projection_polytime

/-! Compose the previously verified prefix algorithm with an arbitrary
polynomial-time decision machine. The two auxiliary Boolean stacks are
disjoint from the decision machine's stacks. The old machine is simulated
one statement per step, so no general composition axiom is needed. -/

private abbrev prefixSimGamma (M : Turing.FinTM2) : Sum Bool M.K → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private abbrev prefixSimStacks (M : Turing.FinTM2) (inp tmp : List Bool)
    (T : (k : M.K) → List (M.Γ k)) :
    (k : Sum Bool M.K) → List (prefixSimGamma M k)
  | .inl false => inp
  | .inl true => tmp
  | .inr k => T k

private theorem prefix_sim_update_old (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (k : M.K) (v : List (M.Γ k)) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) v =
      prefixSimStacks M inp tmp (Function.update T k v) := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j =>
    by_cases h : j = k
    · subst j
      rw [Function.update_self]
      change v = Function.update T k v k
      rw [Function.update_self]
    · simp [prefixSimStacks, Function.update, h] <;> rfl

private theorem prefix_sim_update_input (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (v : List Bool) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inl false) v =
      prefixSimStacks M v tmp T := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j => simp [prefixSimStacks, Function.update] <;> rfl

private theorem prefix_sim_update_temp (M : Turing.FinTM2)
    (inp tmp : List Bool) (T : (k : M.K) → List (M.Γ k))
    (v : List Bool) :
    Function.update (prefixSimStacks M inp tmp T) (Sum.inl true) v =
      prefixSimStacks M inp v T := by
  funext j
  cases j with
  | inl b => cases b <;> simp [prefixSimStacks, Function.update] <;> rfl
  | inr j => simp [prefixSimStacks, Function.update] <;> rfl

private def prefixSimStmt (M : Turing.FinTM2) :
    Turing.TM2.Stmt M.Γ M.Λ M.σ →
    Turing.TM2.Stmt (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.inr k) (fun v => f v.2) (prefixSimStmt M q)
  | .peek k f q => .peek (.inr k) (fun v b => (v.1, f v.2 b)) (prefixSimStmt M q)
  | .pop k f q => .pop (.inr k) (fun v b => (v.1, f v.2 b)) (prefixSimStmt M q)
  | .load f q => .load (fun v => (v.1, f v.2)) (prefixSimStmt M q)
  | .branch f q r => .branch (fun v => f v.2) (prefixSimStmt M q) (prefixSimStmt M r)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

private def prefixSimCfg (M : Turing.FinTM2) (b : Option Bool)
    (inp tmp : List Bool) (c : M.Cfg) :
    Turing.TM2.Cfg (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ) :=
  ⟨c.l.map Sum.inr, (b, c.var), prefixSimStacks M inp tmp c.stk⟩

/-- Exact local simulation of every instruction of an arbitrary decision machine. -/
private theorem prefix_sim_aux (M : Turing.FinTM2)
    (q : Turing.TM2.Stmt M.Γ M.Λ M.σ)
    (b : Option Bool) (inp tmp : List Bool)
    (v : M.σ) (T : (k : M.K) → List (M.Γ k)) :
    Turing.TM2.stepAux (prefixSimStmt M q) (b,v) (prefixSimStacks M inp tmp T) =
      prefixSimCfg M b inp tmp (Turing.TM2.stepAux q v T) := by
  induction q generalizing v T with
  | push k f q ih =>
    simp only [prefixSimStmt, Turing.TM2.stepAux]
    change Turing.TM2.stepAux (prefixSimStmt M q) (b,v)
      (Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) (f v :: T k)) = _
    rw [prefix_sim_update_old]
    exact ih _ _
  | peek k f q ih =>
    exact ih _ _
  | pop k f q ih =>
    simp only [prefixSimStmt, Turing.TM2.stepAux]
    change Turing.TM2.stepAux (prefixSimStmt M q) (b, f v (T k).head?)
      (Function.update (prefixSimStacks M inp tmp T) (Sum.inr k) (T k).tail) = _
    rw [prefix_sim_update_old]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v <;>
      simp [prefixSimStmt, Turing.TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

private noncomputable abbrev prefixVerifierMachine (M : Turing.FinTM2)
    (e : M.Γ M.k₀ ≃ Bool) : Turing.FinTM2 := by
  letI : Fintype M.K := M.kFin
  letI : Fintype M.Λ := M.ΛFin
  letI : Fintype M.σ := M.σFin
  exact {
    K := Sum Bool M.K
    k₀ := .inl false
    k₁ := .inr M.k₁
    Γ := prefixSimGamma M
    Λ := Sum (Fin 3) M.Λ
    main := .inl 0
    σ := Option Bool × M.σ
    initialState := (none, M.initialState)
    Γk₀Fin := (inferInstance : Fintype Bool)
    m := fun l => match l with
      | .inr q => prefixSimStmt M (M.m q)
      | .inl p =>
        if p = 0 then
          .pop (.inl false) (fun v b => (b, v.2))
            (.branch (fun v => v.1 == some true)
              (.pop (.inl false) (fun v b => (b, v.2))
                (.push (.inl true) (fun v => v.1.getD false)
                  (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 0)))))
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 1))))
        else if p = 1 then
          .pop (.inl false) (fun v b => (b,v.2))
            (.branch (fun v => v.1.isSome)
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 1)))
              (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 2))))
        else
          .pop (.inl true) (fun v b => (b,v.2))
            (.branch (fun v => v.1.isSome)
              (.push (.inr M.k₀) (fun v => e.symm (v.1.getD false))
                (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 2))))
              (.load (fun _ => (none,M.initialState)) (.goto (fun _ => .inr M.main)))) }

private theorem prefix_sim_step (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (c : M.Cfg) :
    (prefixVerifierMachine M e).step (prefixSimCfg M none [] [] c) =
      (M.step c).map (prefixSimCfg M none [] []) := by
  rcases c with ⟨l,v,T⟩
  cases l with
  | none => rfl
  | some l =>
    change some (Turing.TM2.stepAux (prefixSimStmt M (M.m l)) (none,v)
        (prefixSimStacks M [] [] T)) =
      some (prefixSimCfg M none [] [] (Turing.TM2.stepAux (M.m l) v T))
    exact congrArg some (prefix_sim_aux M (M.m l) none [] [] v T)

private theorem prefix_sim_bind (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (c : Option M.Cfg) :
    (c.map (prefixSimCfg M none [] [])).bind (prefixVerifierMachine M e).step =
      (c.bind M.step).map (prefixSimCfg M none [] []) := by
  cases c with
  | none => rfl
  | some c => exact prefix_sim_step M e c

/-- Full preservation of the original machine's number of simulated steps. -/
private theorem prefix_sim_iterate (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (n : Nat) (c : Option M.Cfg) :
    (fun z : Option (prefixVerifierMachine M e).Cfg =>
      z.bind (prefixVerifierMachine M e).step)^[n] (c.map (prefixSimCfg M none [] [])) =
      ((fun z : Option M.Cfg => z.bind M.step)^[n] c).map (prefixSimCfg M none [] []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact prefix_sim_bind M e _

private theorem prefix_input_update (M : Turing.FinTM2)
    (inp inp' : List (M.Γ M.k₀)) :
    Function.update (Turing.initList M inp).stk M.k₀ inp' =
      (Turing.initList M inp').stk := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, Function.update, h]

private def prefixPrepCfg (M : Turing.FinTM2) (p : Fin 3)
    (inp tmp : List Bool) (old : List (M.Γ M.k₀)) :
    Turing.TM2.Cfg (prefixSimGamma M) (Sum (Fin 3) M.Λ) (Option Bool × M.σ) :=
  ⟨some (.inl p), (none,M.initialState),
    prefixSimStacks M inp tmp (Turing.initList M old).stk⟩

/-- Prefix processing is a linear-time front end of the actual decision machine. -/
private noncomputable def prefix_prep_steps (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs rest : List Bool) :
    StateTransition.EvalsToInTime (prefixVerifierMachine M e).step
      (prefixPrepCfg M 0 (BitstringEncoding.delimit xs ++ rest) [] [])
      (some (prefixSimCfg M none [] []
        (Turing.initList M (xs.map e.symm)))) (2*xs.length+rest.length+3) := by
  let step := (prefixVerifierMachine M e).step
  have one (a b : (prefixVerifierMachine M e).Cfg) (h : step a = some b) :
      StateTransition.EvalsToInTime step a (some b) 1 :=
    ⟨⟨1, h⟩, le_rfl⟩
  have readStep (b : Bool) (rest tmp : List Bool) :
      step (prefixPrepCfg M 0 (true::b::rest) tmp []) =
        some (prefixPrepCfg M 0 rest (b::tmp) []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux, prefixSimStacks,
      Function.update, prefix_sim_update_input, prefix_sim_update_temp] <;> rfl
  have readEnd (rest tmp : List Bool) :
      step (prefixPrepCfg M 0 (false::rest) tmp []) =
        some (prefixPrepCfg M 1 rest tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have discardStep (b : Bool) (rest tmp : List Bool) :
      step (prefixPrepCfg M 1 (b::rest) tmp []) =
        some (prefixPrepCfg M 1 rest tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have discardEnd (tmp : List Bool) :
      step (prefixPrepCfg M 1 [] tmp []) =
        some (prefixPrepCfg M 2 [] tmp []) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_input, prefixSimStacks] <;> rfl
  have inputTop (old : List (M.Γ M.k₀)) :
      (Turing.initList M old).stk M.k₀ = old := by
    simp [Turing.initList]
  have restoreStep (b : Bool) (tmp : List Bool) (old : List (M.Γ M.k₀)) :
      step (prefixPrepCfg M 2 [] (b::tmp) old) =
        some (prefixPrepCfg M 2 [] tmp (e.symm b::old)) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux,
      prefix_sim_update_temp, prefix_sim_update_old, prefix_input_update,
      prefixSimStacks, inputTop] <;> rfl
  have restoreEnd (old : List (M.Γ M.k₀)) :
      step (prefixPrepCfg M 2 [] [] old) =
        some (prefixSimCfg M none [] [] (Turing.initList M old)) := by
    simp [step, Turing.FinTM2.step, prefixVerifierMachine, prefixPrepCfg,
      Turing.TM2.step, Turing.TM2.stepAux, prefixSimCfg,
      prefix_sim_update_temp, prefixSimStacks, Turing.initList] <;> rfl
  have reading (ys rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 0 (BitstringEncoding.delimit ys ++ rest) tmp [])
        (some (prefixPrepCfg M 1 rest (ys.reverse ++ tmp) [])) (ys.length+1) := by
    induction ys generalizing tmp with
    | nil => simpa [BitstringEncoding.delimit] using one _ _ (readEnd rest tmp)
    | cons b ys ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (readStep b (BitstringEncoding.delimit ys ++ rest) tmp))
        (ih (b::tmp))
      simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc,
        Nat.add_assoc] using h
  have discarding (rest tmp : List Bool) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 1 rest tmp []) (some (prefixPrepCfg M 2 [] tmp []))
        (rest.length+1) := by
    induction rest with
    | nil => exact one _ _ (discardEnd tmp)
    | cons b rest ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (discardStep b rest tmp)) ih
      simpa [Nat.add_assoc] using h
  have restoring (tmp : List Bool) (old : List (M.Γ M.k₀)) :
      StateTransition.EvalsToInTime step
        (prefixPrepCfg M 2 [] tmp old)
        (some (prefixSimCfg M none [] []
          (Turing.initList M (tmp.reverse.map e.symm ++ old)))) (tmp.length+1) := by
    induction tmp generalizing old with
    | nil => simpa using one _ _ (restoreEnd old)
    | cons b tmp ih =>
      have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (one _ _ (restoreStep b tmp old)) (ih (e.symm b::old))
      simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc] using h
  have hr := reading xs rest []
  have hd := discarding rest xs.reverse
  have hf := restoring xs.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr hf
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _
    (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hr hd) hf
  convert h using 1 <;> omega

private theorem prefix_verifier_init (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs : List Bool) :
    Turing.initList (prefixVerifierMachine M e) xs = prefixPrepCfg M 0 xs [] [] := by
  unfold Turing.initList prefixPrepCfg
  congr 1
  funext k
  cases k with
  | inl b => cases b <;> rfl
  | inr k =>
    by_cases h : k = M.k₀
    · subst k
      simp [prefixSimStacks, prefixVerifierMachine, Turing.initList] <;> rfl
    · simp [prefixSimStacks, prefixVerifierMachine, Turing.initList, h] <;> rfl

private theorem prefix_verifier_halt (M : Turing.FinTM2) (e : M.Γ M.k₀ ≃ Bool)
    (xs : List (M.Γ M.k₁)) :
    Turing.haltList (prefixVerifierMachine M e) xs =
      prefixSimCfg M none [] [] (Turing.haltList M xs) := by
  unfold Turing.haltList prefixSimCfg
  congr 1
  funext k
  cases k with
  | inl b => cases b <;> rfl
  | inr k =>
    by_cases h : k = M.k₁
    · subst k
      simp [prefixSimStacks, prefixVerifierMachine]
    · simp [prefixSimStacks, prefixVerifierMachine, h]

private theorem prefix_poly_mono (p : Polynomial Nat) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    gcongr

set_option maxHeartbeats 1500000 in
/-- Concrete preprocessing followed by the supplied decision machine.
The time bound includes both preprocessing and the original machine. -/
noncomputable def prefixVerifierCertificate (L : DecisionProblem)
    (d : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) L) :
    Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) (fun z => L z.1) := by
  let M := d.tm
  let e := d.inputAlphabet
  let step := (prefixVerifierMachine M e).step
  refine {
    tm := prefixVerifierMachine M e
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := d.outputAlphabet
    time := Polynomial.X + 2 + d.time
    outputsFun := ?_ }
  intro z
  let xs := BitstringEncoding.bitEncode z.1
  let rest := BitstringEncoding.bitEncode z.2
  let input := BitstringEncoding.delimit xs ++ rest
  let out := (BitstringEncoding.bitEncode (L z.1)).map d.outputAlphabet.symm
  change StateTransition.EvalsToInTime step
    (Turing.initList (prefixVerifierMachine M e) (input.map id))
    (some (Turing.haltList (prefixVerifierMachine M e) out))
    ((Polynomial.X + 2 + d.time).eval input.length)
  rw [List.map_id, prefix_verifier_init, prefix_verifier_halt]
  have hp := prefix_prep_steps M e xs rest
  have hd : StateTransition.EvalsToInTime M.step
      (Turing.initList M (xs.map e.symm))
      (some (Turing.haltList M out)) (d.time.eval xs.length) := d.outputsFun z.1
  have hs : StateTransition.EvalsToInTime step
      (prefixSimCfg M none [] [] (Turing.initList M (xs.map e.symm)))
      (some (prefixSimCfg M none [] [] (Turing.haltList M out)))
      (d.time.eval xs.length) := by
    refine ⟨⟨hd.steps, ?_⟩, hd.steps_le_m⟩
    have hi := prefix_sim_iterate M e hd.steps
      (some (Turing.initList M (xs.map e.symm)))
    have he : (fun z : Option M.Cfg => z.bind M.step)^[hd.steps]
        (some (Turing.initList M (xs.map e.symm))) = some (Turing.haltList M out) :=
      hd.evals_in_steps
    rw [he] at hi
    exact hi
  have h := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hp hs
  have hlen : input.length = 2*xs.length+rest.length+1 := by
    simp [input, BitstringEncoding.length_delimit] <;> omega
  have ht := prefix_poly_mono d.time (show xs.length ≤ input.length by omega)
  refine ⟨h.toEvalsTo, ?_⟩
  have hb := h.steps_le_m
  have htwo : (2 : Polynomial Nat).eval input.length = 2 := by norm_num
  simp only [Polynomial.eval_add, Polynomial.eval_X, htwo]
  omega

/-- The known inclusion, without postulating polynomial-time machine composition. -/
theorem p_subset_np_explicit : P ⊆ NP := by
  intro L hL
  change IsPolyTime L at hL
  rcases hL with ⟨d⟩
  refine ⟨0, (fun z : List Bool × List Bool => L z.1), ⟨prefixVerifierCertificate L d⟩, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact hx

/-- After the explicit inclusion, only the universal decision obligation remains. -/
theorem final_collapse_iff : P = NP ↔ UniversalPolyDecision := by
  rw [universal_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    exact le_antisymm p_subset_np_explicit h

#print axioms prefix_sim_aux
#print axioms prefix_sim_iterate
#print axioms prefix_prep_steps
#print axioms prefixVerifierCertificate
#print axioms p_subset_np_explicit
#print axioms final_collapse_iff

/-! Uniform exact representation: discharge the representation obligation
for every bounded verifier. The full prefix state space is finite, but
may be exponential. Its existence is not a polynomial-time certificate. -/

theorem words_mem_iff (n : Nat) (w : List Bool) :
    w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      cases b <;> simp [words, List.mem_append, List.mem_map, ih]

theorem words_length_exact (n : Nat) :
    (words n).length = treeNodes n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.length_cons, List.length_append, List.length_map,
      treeNodes, ih]
    omega

/-- Construct the states explicitly as all prefixes of bounded length.
This closes exact representability for every predicate, not the time bound. -/
theorem universal_bounded_representation (n : Nat) (R : List Bool → Bool) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (∀ w, w.length ≤ n → accepts step out s w = R w) ∧
      k ≤ treeNodes n := by
  classical
  let B := (words n).toFinset
  let S := {w : List Bool // w ∈ B}
  letI : Fintype S := inferInstance
  let k := Fintype.card S
  let e : S ≃ Fin k := Fintype.equivFin S
  have memB (w : List Bool) : w ∈ B ↔ w.length ≤ n := by
    simpa [B] using words_mem_iff n w
  let root : S := ⟨[], (memB []).2 (by simp)⟩
  let step : Fin k → Bool → Fin k := fun a b =>
    if h : (e.symm a).val ++ [b] ∈ B then
      e ⟨(e.symm a).val ++ [b], h⟩
    else e root
  let out : Fin k → Bool := fun a => R (e.symm a).val
  have run (w : List Bool) (u : S) (h : u.val.length + w.length ≤ n) :
      (e.symm (w.foldl step (e u))).val = u.val ++ w := by
    induction w generalizing u with
    | nil => simp
    | cons b w ih =>
      have hb : u.val ++ [b] ∈ B := by
        apply (memB _).2
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      let v : S := ⟨u.val ++ [b], hb⟩
      have hs : step (e u) b = e v := by
        simp [step, v, hb]
      have hv : v.val.length + w.length ≤ n := by
        change (u.val ++ [b]).length + w.length ≤ n
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      rw [List.foldl_cons, hs, ih v hv]
      simp [v, List.append_assoc]
  refine ⟨k, step, out, e root, ?_, ?_⟩
  · intro w hw
    have hr := run w root (by simpa [root] using hw)
    change R (e.symm (w.foldl step (e root))).val = R w
    rw [hr]
    rfl
  · have hc : k = B.card := by
      change Fintype.card {w : List Bool // w ∈ B} = B.card
      simp
    rw [hc, ← words_length_exact n]
    exact List.toFinset_card_le _

/-- Connect the exact representation to the previously verified count
and table equations without assuming representability. -/
theorem universal_exact_table (n : Nat) (R : List Bool → Bool) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out n)[s.val] = count n R ∧
      (0 < (table step out n)[s.val] ↔
        ∃ w : List Bool, w.length ≤ n ∧ R w = true) ∧
      cells k n ≤ treeNodes n * (n+1) := by
  obtain ⟨k, step, out, s, hr, hk⟩ := universal_bounded_representation n R
  have ht := prior_table_exact_transport step out s n R hr
  refine ⟨k, step, out, s, ht.1, ht.2.1, ?_⟩
  rw [ht.2.2]
  exact Nat.mul_le_mul_right _ hk

#print axioms words_mem_iff
#print axioms words_length_exact
#print axioms universal_bounded_representation
#print axioms universal_exact_table

/-! Connect the original weighted projection, bounded-state count, and
all general CNF decision paths on the same compact variable encoding.
The variable list avoids dependence on the largest numeric variable label. -/

def wordAssignment : List Nat → List Bool → Nat → Bool
  | v::vs, b::bs => Function.update (wordAssignment vs bs) v b
  | _, _ => fun _ => false

theorem word_assignment_map (vs : List Nat) (a : Nat → Bool)
    (v : Nat) (hv : v ∈ vs) :
    wordAssignment vs (vs.map a) v = a v := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    simp only [List.map_cons, wordAssignment]
    by_cases h : v = u
    · subst v
      simp
    · rw [Function.update_of_ne h]
      exact ih ((List.mem_cons.mp hv).resolve_left h)

def cnfWord (F : List (RClause Nat)) (w : List Bool) : Bool :=
  (w.length == (dpVariables F).length) &&
    F.all (fun c => c.any (fun l => wordAssignment (dpVariables F) w l.1 == l.2))

theorem cnf_word_correct (F : List (RClause Nat)) (w : List Bool) :
    cnfWord F w = true ↔
      w.length = (dpVariables F).length ∧
        cnfHolds (wordAssignment (dpVariables F) w) F := by
  simp [cnfWord, cnfHolds, clauseHolds]

theorem cnf_word_exists (F : List (RClause Nat)) :
    (∃ w : List Bool, w.length ≤ (dpVariables F).length ∧ cnfWord F w = true) ↔
      ∃ a : Nat → Bool, cnfHolds a F := by
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨_, ((cnf_word_correct F w).mp hr).2⟩
  · rintro ⟨a, ha⟩
    let w := (dpVariables F).map a
    have hw : w.length = (dpVariables F).length := by simp [w]
    refine ⟨w, hw.le, (cnf_word_correct F w).mpr ⟨hw, ?_⟩⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := ha c hc
    have hmem : l.1 ∈ dpVariables F := by
      apply List.mem_eraseDups.mpr
      exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩
    exact ⟨l, hl, (word_assignment_map _ a _ hmem).trans hv⟩

/-- Rejecting all shorter witnesses makes the bounded count identical to
the original exact-length weighted elimination. -/
theorem count_exact_length (n : Nat) (R : List Bool → Bool)
    (h : ∀ w, w.length < n → R w = false) :
    count n R = sumBits n (fun w => if R w then 1 else 0) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h0 := h [] (by simp)
    have hf := ih (fun w => R (false::w)) (by
      intro w hw
      apply h
      simpa only [List.length_cons] using Nat.succ_lt_succ hw)
    have ht := ih (fun w => R (true::w)) (by
      intro w hw
      apply h
      simpa only [List.length_cons] using Nat.succ_lt_succ hw)
    simp only [count_split, sumBits, h0, Bool.false_eq_true, if_false, Nat.zero_add, hf, ht]

theorem cnf_word_count_projection (F : List (RClause Nat)) :
    count (dpVariables F).length (cnfWord F) =
      projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] := by
  rw [projectBits_exact]
  simp only [List.append_nil]
  apply count_exact_length
  intro w hw
  cases h : cnfWord F w with
  | false => rfl
  | true =>
    have he := ((cnf_word_correct F w).mp h).1
    omega

theorem cnf_word_count_pos (F : List (RClause Nat)) :
    0 < count (dpVariables F).length (cnfWord F) ↔
      ∃ a : Nat → Bool, cnfHolds a F :=
  (count_pos _ _).trans (cnf_word_exists F)

/-- All previous exact decision paths on one compact witness predicate. -/
theorem cnf_word_all_deciders (F : List (RClause Nat)) :
    (generalSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (generalSATReduced F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (branchGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (dpVariables F).length ≤ cnfMass F := by
  have h := (cnf_word_count_pos F).symm
  exact ⟨(general_sat_correct F).trans h, (general_sat_reduced_correct F).trans h,
    (branch_general_correct F).trans h, (paper_reuse_general_correct F).trans h,
    dp_variables_length_le F⟩

/-- The complete finite table, weighted projection and general SAT decisions
agree; the proven cost is the actual explicit cell bound, not polytime. -/
theorem cnf_word_all_tables (F : List (RClause Nat)) :
    ∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out (dpVariables F).length)[s.val] =
        projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] ∧
      (paperReuseGeneralSAT F = true ↔
        0 < (table step out (dpVariables F).length)[s.val]) ∧
      cells k (dpVariables F).length ≤
        treeNodes (dpVariables F).length * ((dpVariables F).length+1) := by
  obtain ⟨k, step, out, s, hc, hd, hb⟩ :=
    universal_exact_table (dpVariables F).length (cnfWord F)
  refine ⟨k, step, out, s, hc.trans (cnf_word_count_projection F), ?_, hb⟩
  rw [hc]
  exact (cnf_word_all_deciders F).2.2.2.1

/-- Transfer a genuinely certified encoded CNF implementation back to the
universal witness decision problem. No runtime assertion is inferred merely
from agreement of the four decision paths. -/
theorem prior_general_cnf_decider_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hreduction : ∀ x, (∃ a : Nat → Bool, cnfHolds a (encode x)) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (htime : IsPolyTime (fun x => paperReuseGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ htime
  intro x
  exact (paper_reuse_general_correct (encode x)).trans (hreduction x)

#print axioms word_assignment_map
#print axioms cnf_word_correct
#print axioms cnf_word_exists
#print axioms count_exact_length
#print axioms cnf_word_count_projection
#print axioms cnf_word_count_pos
#print axioms cnf_word_all_deciders
#print axioms cnf_word_all_tables
#print axioms prior_general_cnf_decider_transport

/-! Goal-directed backward reasoning, not proof by contradiction.
This is a diagnostic of the actual final goal. It does not add a theorem or
an axiom of P = NP. The previously unsuccessful refutation is superseded. -/

set_option maxHeartbeats 800000 in
example : True := by
  run_tac
    let saved ← Lean.Elab.Tactic.getGoals
    let target ← Lean.Elab.Tactic.elabTerm (← `(P = NP)) none
    let g ← Lean.Meta.mkFreshExprMVar target
    Lean.Elab.Tactic.setGoals [g.mvarId!]
    Lean.logInfo "BACKWARD_STEP_0: final target P = NP"
    Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
    Lean.Elab.Tactic.evalTactic (← `(tactic| apply conditional_collapse))
    Lean.logInfo "BACKWARD_STEP_1: obligations generated by the existing collapse theorem"
    Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
    let goals ← Lean.Elab.Tactic.getGoals
    match goals with
    | [gPN, gU] =>
      Lean.Elab.Tactic.setGoals [gPN]
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro L hL))
      Lean.Elab.Tactic.evalTactic (← `(tactic| change IsPolyTime L at hL))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        change ∃ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
          IsPolyTime R ∧ ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        refine ⟨0, (fun z : List Bool × List Bool => L z.1), ?_, ?_⟩))
      Lean.Elab.Tactic.evalTactic (← `(tactic| swap))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x; constructor))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro hx; exact ⟨[], by simp, hx⟩))
      Lean.Elab.Tactic.evalTactic (← `(tactic| rintro ⟨w, hw, hr⟩; exact hr))
      Lean.logInfo "BACKWARD_P_SUBSET_NP: zero-length witness correctness closed; projection machine obligation"
      Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
      Lean.Elab.Tactic.setGoals [gU]
      Lean.Elab.Tactic.evalTactic
        (← `(tactic| unfold UniversalPolyDecision; intro p R hR;
          refine exact_decider_transport p R
            (fun x => decide (0 < (words (p.eval x.length)).countP
              (fun w => R (x,w)))) ?_ ?_))
      Lean.Elab.Tactic.evalTactic (← `(tactic| swap))
      Lean.Elab.Tactic.evalTactic (← `(tactic| intro x))
      Lean.Elab.Tactic.evalTactic
        (← `(tactic| simp only [← count_exact, decide_eq_true_eq, count_pos]))
      Lean.logInfo "BACKWARD_STEP_2: executable candidate derived from existing enumeration specification"
      Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
      let obligations ← Lean.Elab.Tactic.getGoals
      if obligations.length == 1 then
        Lean.logInfo "BACKWARD_STEP_3: correctness discharged; inspect the sole remaining projection obligation"
        Lean.Elab.Tactic.evalTactic
          (← `(tactic| try (first | (assumption; done) | (solve_by_elim; done) |
            (exact?; done))))
        let remaining ← Lean.Elab.Tactic.getGoals
        if remaining.isEmpty then
          Lean.logInfo "BACKWARD_SEARCH: candidate proof requires separate declaration and axiom audit"
        else
          Lean.logInfo "BACKWARD_SEARCH: polynomial runtime not established"
          Lean.Elab.Tactic.evalTactic (← `(tactic| unfold IsPolyTime))
          Lean.logInfo "BACKWARD_STEP_4: original Turing-machine polynomial-time target"
          Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
          Lean.Elab.Tactic.evalTactic
            (← `(tactic| unfold IsPolyTimeWithEncoding; unfold IsPolyTime IsPolyTimeWithEncoding at hR))
          Lean.Elab.Tactic.evalTactic (← `(tactic| rcases hR with ⟨verifier⟩))
          Lean.Elab.Tactic.evalTactic (← `(tactic| apply Nonempty.intro))
          Lean.logInfo "BACKWARD_STEP_5: machine witness construction with concrete verifier available"
          Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
          Lean.Elab.Tactic.evalTactic (← `(tactic|
            refine { toTM2ComputableAux := ?_, time := ?_, outputsFun := ?_ }))
          Lean.logInfo "BACKWARD_STEP_6: machine, polynomial and certified execution fields"
          Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
          Lean.Elab.Tactic.evalTactic (← `(tactic|
            refine { tm := ?_, inputAlphabet := ?_, outputAlphabet := ?_ }))
          Lean.logInfo "BACKWARD_STEP_7: finite machine and alphabet construction; remaining goals are NOT proofs"
          Lean.Elab.Tactic.evalTactic (← `(tactic| trace_state))
      else
        Lean.logInfo "BACKWARD_SEARCH: more than one projection obligation remains"
    | _ => Lean.logInfo "BACKWARD_SEARCH: unexpected goal structure"
    Lean.Elab.Tactic.setGoals saved
  trivial


/-! Final integrated audit. All components are applications of the existing
audited theorems, with their original assumptions and cost models preserved. -/

/-- A single certificate for arbitrary finite CNF: all solver decisions,
exact counting/projection, a finite table, and the previous work bounds. -/
theorem final_integrated_general_sat (F : List (RClause Nat)) :
    (generalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F) ∧
    (generalSATReduced F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (branchGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = true ↔ 0 < count (dpVariables F).length (cnfWord F)) ∧
    (paperReuseGeneralSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    count (dpVariables F).length (cnfWord F) =
      projectBits (dpVariables F).length (fun w => if cnfWord F w then 1 else 0) [] ∧
    (dpVariables F).length ≤ cnfMass F ∧
    branchStackMass (dpVariables F) F ≤ (cnfMass F+1)*cnfMass F ∧
    paperReuseCharge (dpVariables F) F ≤
      paperReuseVisits (dpVariables F) F * massCost (cnfMass F) ∧
    dpTotalWork F ≤ massCost (cnfMass F) + 1 +
      cnfMass F * massCost (dpPeak (dpVariables F) F) ∧
    (∃ (k : Nat) (step : Fin k → Bool → Fin k) (out : Fin k → Bool) (s : Fin k),
      (table step out (dpVariables F).length)[s.val] =
        count (dpVariables F).length (cnfWord F) ∧
      cells k (dpVariables F).length ≤
        treeNodes (dpVariables F).length * ((dpVariables F).length+1)) := by
  have ha := cnf_word_all_deciders F
  have hb := prior_cnf_all_paths F
  obtain ⟨k, step, out, s, hc, _, hcells⟩ :=
    universal_exact_table (dpVariables F).length (cnfWord F)
  exact ⟨general_sat_correct F, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.1,
    cnf_word_count_projection F, ha.2.2.2.2, hb.2.2.2.1,
    hb.2.2.2.2.1, hb.2.2.2.2.2, ⟨k, step, out, s, hc, hcells⟩⟩

/-- The exact remaining machine-certificate condition, stated as a uniform
existence theorem for polynomial-time decision procedures. This is an
equivalence, not an assertion that the right-hand condition holds. -/
theorem final_integrated_complexity_iff :
    P = NP ↔
      ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
        IsPolyTime R →
        ∃ D : List Bool → Bool, IsPolyTime D ∧
          ∀ x, D x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  rw [final_collapse_iff]
  constructor
  · intro h p R hR
    refine ⟨(fun x => decide (0 < count (p.eval x.length) (fun w => R (x,w)))),
      h p R hR, ?_⟩
    intro x
    rw [decide_eq_true_eq, count_pos]
  · intro h p R hR
    obtain ⟨D, hD, hcorrect⟩ := h p R hR
    exact exact_decider_transport p R D hD hcorrect

#print axioms final_integrated_general_sat
#print axioms final_integrated_complexity_iff


/-! Original BUSY finite-CNF interface, matching main/Lean.lean at
1ced590fffb59a4ec7db9aff49a45af4295ebcf2. Import only its definitions
and exactness, not the assumed existence of its ETH backend. -/

abbrev PriorFiniteCNF (n : Nat) := List (List (Fin n × Bool))

def priorFiniteEval {n : Nat} (F : PriorFiniteCNF n)
    (a : Fin n → Bool) : Bool :=
  F.all fun c => c.any fun l => a l.1 == l.2

noncomputable def priorFiniteCount {n : Nat} (F : PriorFiniteCNF n) : Nat := by
  classical
  exact (Finset.univ.filter (fun a : Fin n → Bool => priorFiniteEval F a = true)).card

def priorNatCNF {n : Nat} (F : PriorFiniteCNF n) : List (RClause Nat) :=
  F.map (fun c => c.map (fun l => (l.1.val, l.2)))

theorem prior_finite_eval_iff {n : Nat} (F : PriorFiniteCNF n)
    (a : Nat → Bool) :
    priorFiniteEval F (fun i => a i.val) = true ↔ cnfHolds a (priorNatCNF F) := by
  constructor
  · intro h
    have h' : ∀ c ∈ F, ∃ l ∈ c, a l.1.val = l.2 := by
      simpa [priorFiniteEval] using h
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, he⟩ := h' d hd
    exact ⟨(l.1.val,l.2), List.mem_map.mpr ⟨l,hl,rfl⟩, he⟩
  · intro h
    have h' : ∀ c ∈ F, ∃ l ∈ c, a l.1.val = l.2 := by
      intro c hc
      have hm : c.map (fun l => (l.1.val,l.2)) ∈ priorNatCNF F :=
        List.mem_map.mpr ⟨c,hc,rfl⟩
      obtain ⟨l,hl,he⟩ := h _ hm
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      exact ⟨u,hu,he⟩
    simpa [priorFiniteEval] using h'

theorem prior_finite_count_pos {n : Nat} (F : PriorFiniteCNF n) :
    0 < priorFiniteCount F ↔ ∃ a : Nat → Bool, cnfHolds a (priorNatCNF F) := by
  classical
  unfold priorFiniteCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    have h := (Finset.mem_filter.mp ha).2
    let a' : Nat → Bool := fun v => if hv : v < n then a ⟨v,hv⟩ else false
    have he : (fun i : Fin n => a' i.val) = a := by
      funext i
      simp [a', i.isLt]
    refine ⟨a', (prior_finite_eval_iff F a').mp ?_⟩
    rw [he]
    exact h
  · rintro ⟨a,ha⟩
    exact ⟨fun i => a i.val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (prior_finite_eval_iff F a).mpr ha⟩⟩

/-- Reconnect the original exact count to every audited general SAT path.
The counts may differ by free-variable multiplicity, but positivity agrees. -/
theorem prior_finite_final_connection {n : Nat} (F : PriorFiniteCNF n) :
    (generalSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (generalSATReduced (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (branchGeneralSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) ∧
    (paperReuseGeneralSAT (priorNatCNF F) = true ↔ 0 < priorFiniteCount F) := by
  have h := (prior_finite_count_pos F).symm
  exact ⟨(general_sat_correct _).trans h, (general_sat_reduced_correct _).trans h,
    (branch_general_correct _).trans h, (paper_reuse_general_correct _).trans h⟩

#print axioms prior_finite_eval_iff
#print axioms prior_finite_count_pos
#print axioms prior_finite_final_connection

/-! Retest the actual unconditional goal after all previous connections.
This diagnostic deliberately does not declare P = NP on failed search. -/
set_option maxHeartbeats 500000 in
example : True := by
  first
  | have candidate : P = NP := by
      apply final_collapse_iff.mpr
      solve_by_elim
    trace "FINAL_UNCONDITIONAL_PROBE: candidate requires independent axiom audit"
    exact True.intro
  | trace "FINAL_UNCONDITIONAL_PROBE: existing theorem search did not close UniversalPolyDecision"
    exact True.intro

end StructuralPNP


/- Source: research/StructuralReduction.lean; blob cbdb2106fc74544a2788b15fbe24791346b401bd -/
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


/- Source: research/AdaptiveSAT.lean; blob 49e76014acdecd672e020f7b2686c25f372f6b35 -/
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


/- Source: research/GeometricSAT.lean; blob c4cc719776a4f52877d87450b004a8f03f218827 -/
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


/- Source: research/FinalSATGuarantee.lean; blob 78402d8b84d02f051c7fc608de22277e58936808 -/
namespace StructuralPNP
open ComplexityTheory

def finalSAT (F : List (RClause Nat)) : Bool :=
  paperReuseGeneralSAT F

theorem final_sat_exact (F : List (RClause Nat)) :
    finalSAT F = true ↔ ∃ a : Nat → Bool, cnfHolds a F :=
  paper_reuse_general_correct F

theorem final_unsat_exact (F : List (RClause Nat)) :
    finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F :=
  (paper_general_final F).2.1

theorem final_sat_geometric (F : List (RClause Nat)) :
    finalSAT F = true ↔ geoFeasible F :=
  (final_sat_exact F).trans (geo_cnf_iff F).symm

theorem final_sat_adaptive (F : List (RClause Nat)) :
    adaptiveGeneralSAT F = finalSAT F :=
  adaptive_agrees_with_original F

theorem final_sat_visit_bound (F : List (RClause Nat)) :
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) := by
  calc
    _ ≤ treeNodes (dpVariables F).length + 1 :=
      Nat.add_le_add_right
        ((paper_reuse_visits_le_branch _ _).trans (branch_visits_bound _ _)) 1
    _ = _ := treeNodes_exact _

theorem final_sat_charge_bound (F : List (RClause Nat)) :
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  (paper_general_final F).2.2.2.2

/-- Polynomial size-charge on any class with a proven polynomial visit bound.
This does not assert such a bound for unrestricted CNF, nor a TM2 runtime. -/
theorem final_sat_polynomial_charge_of_visits
    (F : List (RClause Nat)) (d : Nat)
    (h : paperReuseVisits (dpVariables F) F ≤ (cnfMass F + 1)^d) :
    paperReuseCharge (dpVariables F) F ≤
      (cnfMass F + 1)^d * massCost (cnfMass F) :=
  (paper_reuse_charge_bound _ _).trans (Nat.mul_le_mul_right _ h)

theorem final_sat_all_guarantees (F : List (RClause Nat)) :
    (finalSAT F = true ↔ geoFeasible F) ∧
    (finalSAT F = false ↔ ¬ ∃ a : Nat → Bool, cnfHolds a F) ∧
    adaptiveGeneralSAT F = finalSAT F ∧
    paperReuseVisits (dpVariables F) F + 1 ≤
      2 ^ ((dpVariables F).length + 1) ∧
    paperReuseCharge (dpVariables F) F ≤
      treeNodes (dpVariables F).length * massCost (cnfMass F) :=
  ⟨final_sat_geometric F, final_unsat_exact F, final_sat_adaptive F,
    final_sat_visit_bound F, final_sat_charge_bound F⟩

theorem final_sat_pnp_connection (h : GeoUniformCertificate) : P = NP :=
  GEO_P_EQ_NP_FROM_CERTIFICATE h

#print axioms final_sat_exact
#print axioms final_unsat_exact
#print axioms final_sat_geometric
#print axioms final_sat_adaptive
#print axioms final_sat_visit_bound
#print axioms final_sat_charge_bound
#print axioms final_sat_polynomial_charge_of_visits
#print axioms final_sat_all_guarantees
#print axioms final_sat_pnp_connection
end StructuralPNP


/- Source: research/ProjectedSAT.lean; blob 34afd16b8fbe387b546a947e102f7b5c265ed57b -/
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


/- Source: research/ProjectionLowerBound.lean; blob 628c37cefab6f3b1ba8f29d5b5c2c9a4ede5f056 -/
namespace StructuralPNP

/-- A compact selector system: some selected pair has both coordinates true. -/
def pairTarget {n : Nat} (a : Fin n × Bool → Bool) : Prop :=
  ∃ i : Fin n, a (i,false) = true ∧ a (i,true) = true

theorem selector_projection_exact {n : Nat} (a : Fin n × Bool → Bool) :
    (∃ s : Fin n → Bool, (∃ i, s i = true) ∧
      ∀ i, s i = true → a (i,false) = true ∧ a (i,true) = true) ↔
    pairTarget a := by
  classical
  constructor
  · rintro ⟨s,⟨i,hi⟩,hs⟩
    exact ⟨i,hs i hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨fun j => decide (j = i),⟨i,by simp⟩,?_⟩
    intro j hj
    have hji : j = i := of_decide_eq_true hj
    simpa [hji] using hi

def pairBad {n : Nat} (s : Fin n → Bool) (p : Fin n × Bool) : Bool :=
  decide (p.2 ≠ s p.1)

theorem pair_bad_not_target {n : Nat} (s : Fin n → Bool) :
    ¬ pairTarget (pairBad s) := by
  rintro ⟨i,h0,h1⟩
  cases hi : s i <;> simp [pairBad,hi] at h0 h1

theorem pair_bad_union_target {n : Nat} (s t : Fin n → Bool) (h : s ≠ t) :
    pairTarget (fun p => pairBad s p || pairBad t p) := by
  classical
  have hd : ∃ i, s i ≠ t i := by
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  obtain ⟨i,hi⟩ := hd
  refine ⟨i,?_⟩
  cases hs : s i <;> cases ht : t i <;> simp_all [pairBad]

theorem clause_false_on_union {V : Type} (a b : V → Bool) (c : RClause V)
    (ha : ¬ clauseHolds a c) (hb : ¬ clauseHolds b c) :
    ¬ clauseHolds (fun v => a v || b v) c := by
  rintro ⟨l,hl,hv⟩
  have h0 : a l.1 ≠ l.2 := fun he => ha ⟨l,hl,he⟩
  have h1 : b l.1 ≠ l.2 := fun he => hb ⟨l,hl,he⟩
  cases hA : a l.1 <;> cases hB : b l.1 <;> cases hL : l.2 <;>
    simp_all

/-- Any explicit CNF over the surviving coordinates representing the
projected selector system needs at least 2^n distinct clauses.
This is a representation lower bound, not a lower bound on all SAT solvers. -/
theorem projection_cnf_lower (n : Nat) (F : List (RClause (Fin n × Bool)))
    (h : ∀ a, cnfHolds a F ↔ pairTarget a) :
    2^n ≤ F.toFinset.card := by
  classical
  have badClause (s : Fin n → Bool) :
      ∃ c ∈ F, ¬ clauseHolds (pairBad s) c := by
    by_contra hn
    push_neg at hn
    exact pair_bad_not_target s ((h _).mp hn)
  let e : (Fin n → Bool) → {c : RClause (Fin n × Bool) // c ∈ F.toFinset} :=
    fun s => ⟨Classical.choose (badClause s),
      List.mem_toFinset.mpr (Classical.choose_spec (badClause s)).1⟩
  have he (s : Fin n → Bool) : ¬ clauseHolds (pairBad s) (e s).val :=
    (Classical.choose_spec (badClause s)).2
  have hinj : Function.Injective e := by
    intro s t heq
    by_contra hne
    have hc : (e s).val = (e t).val := congrArg Subtype.val heq
    have ht := he t
    rw [← hc] at ht
    have hu := pair_bad_union_target s t hne
    have hf := (h _).mpr hu
    have hm : (e s).val ∈ F := List.mem_toFinset.mp (e s).property
    exact clause_false_on_union _ _ _ (he s) ht (hf _ hm)
  have hcard := Fintype.card_le_of_injective e hinj
  have hdom : Fintype.card (Fin n → Bool) = 2^n := by simp
  have hcod : Fintype.card {c : RClause (Fin n × Bool) // c ∈ F.toFinset} =
      F.toFinset.card := Fintype.card_coe _
  rw [hdom, hcod] at hcard
  exact hcard

theorem projection_cnf_length_lower (n : Nat) (F : List (RClause (Fin n × Bool)))
    (h : ∀ a, cnfHolds a F ↔ pairTarget a) :
    2^n ≤ F.length :=
  (projection_cnf_lower n F h).trans (List.toFinset_card_le _)

#print axioms selector_projection_exact
#print axioms pair_bad_not_target
#print axioms pair_bad_union_target
#print axioms clause_false_on_union
#print axioms projection_cnf_lower
#print axioms projection_cnf_length_lower

end StructuralPNP


/- Source: research/FinalPNP.lean; blob e8794ca5c22f8f6151d6a32666cd90dbd113a3ad -/
namespace StructuralPNP
open ComplexityTheory

/-- Exact composition with the actual projected solver. IsPolyTime is
a property of a function (existence of a machine), not a bound on
the running time of a particular Lean implementation. -/
def ProjectedUniformCertificate : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ encode : List Bool → List (RClause Nat),
      (∀ x, geoFeasible (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      IsPolyTime (fun x => projectedGeneralSAT (encode x))

theorem projected_polytime_agrees (encode : List Bool → List (RClause Nat)) :
    IsPolyTime (fun x => projectedGeneralSAT (encode x)) ↔
    IsPolyTime (fun x => paperReuseGeneralSAT (encode x)) := by
  have he : (fun x => projectedGeneralSAT (encode x)) =
      (fun x => paperReuseGeneralSAT (encode x)) :=
    funext (fun x => projected_agrees_original (encode x))
  rw [he]

theorem projected_certificate_iff_geo :
    ProjectedUniformCertificate ↔ GeoUniformCertificate := by
  have he (encode : List Bool → List (RClause Nat)) :
      (fun x => projectedGeneralSAT (encode x)) =
        (fun x => adaptiveGeneralSAT (encode x)) :=
    funext (fun x => (projected_agrees_original (encode x)).trans
      (adaptive_agrees_with_original (encode x)).symm)
  constructor
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [he encode] at ht
    exact ⟨encode,hc,ht⟩
  · intro h p R hR
    obtain ⟨encode,hc,ht⟩ := h p R hR
    rw [← he encode] at ht
    exact ⟨encode,hc,ht⟩

theorem projected_final_transport (p : Polynomial Nat)
    (R : (List Bool × List Bool) → Bool)
    (encode : List Bool → List (RClause Nat))
    (hc : ∀ x, geoFeasible (encode x) ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
    (ht : IsPolyTime (fun x => projectedGeneralSAT (encode x))) :
    IsPolyTime (fun x : List Bool =>
      decide (0 < count (p.eval x.length) (fun w => R (x,w)))) := by
  apply exact_decider_transport p R _ ht
  intro x
  exact (projected_geometric_exact (encode x)).trans (hc x)

theorem PNP_FROM_PROJECTED_CERTIFICATE (h : ProjectedUniformCertificate) :
    P = NP := by
  apply final_collapse_iff.mpr
  intro p R hR
  obtain ⟨encode,hc,ht⟩ := h p R hR
  exact projected_final_transport p R encode hc ht

/-- Necessity only: assuming P=NP gives a polynomial decision D.
The constant-formula encoder below uses D itself, so it is NOT
an independent reduction or a construction of a SAT breakthrough. -/
theorem projected_certificate_of_pnp (h : P = NP) :
    ProjectedUniformCertificate := by
  intro p R hR
  obtain ⟨D,ht,hc⟩ := final_integrated_complexity_iff.mp h p R hR
  let encode : List Bool → List (RClause Nat) :=
    fun x => if D x then [] else [[]]
  have htrue : projectedGeneralSAT [] = true := by decide
  have hfalse : projectedGeneralSAT [[]] = false := by decide
  have he : (fun x => projectedGeneralSAT (encode x)) = D := by
    funext x
    cases hd : D x <;> simp [encode,hd,htrue,hfalse]
  refine ⟨encode,?_,?_⟩
  · intro x
    rw [← projected_geometric_exact (encode x)]
    change (fun y => projectedGeneralSAT (encode y)) x = true ↔ _
    rw [he]
    exact hc x
  · rw [he]
    exact ht

theorem FINAL_PNP_IFF_PROJECTED_CERTIFICATE :
    P = NP ↔ ProjectedUniformCertificate :=
  ⟨projected_certificate_of_pnp,PNP_FROM_PROJECTED_CERTIFICATE⟩

#print axioms projected_polytime_agrees
#print axioms projected_certificate_iff_geo
#print axioms projected_final_transport
#print axioms PNP_FROM_PROJECTED_CERTIFICATE
#print axioms projected_certificate_of_pnp
#print axioms FINAL_PNP_IFF_PROJECTED_CERTIFICATE
end StructuralPNP


/- Source: research/OptimizedKSAT.lean; blob 92c8ca2bc537656ebbd7a9f09d7361f4b7f324ac -/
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


/- Source: research/LogComponentReduction.lean; blob 6f01e8bdf333f8d7532a6065fd5975a80217c162 -/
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


/- Source: research/HemisphereSAT.lean; blob f1b0cc7f09889c63d83f7f65090f8479d0119241 -/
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
    change max 1 (cnfMass (fastClean (restrictCNF ((dpVariables F).headD 0) false F))) ≤ max 1 (cnfMass F)
    exact max_le_max le_rfl (Nat.le_of_lt h.2)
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


/- Source: research/PurePropagationPolyTime.lean; blob ee938961ed2d8fd3678f34555e7425f9f1e17046 -/
namespace PurePropagationPolyTime

abbrev Var := Nat
abbrev Val := Nat
abbrev DomainState := List (Var × List Val)

def domainMeasure (D : DomainState) : Nat :=
  D.foldl (fun acc pair => acc + pair.2.length) 0

structure PropagationEngine where
  step : DomainState → DomainState
  step_le : ∀ D, domainMeasure (step D) ≤ domainMeasure D

-- Count actual successful reductions, not an arbitrary existential witness.
def runCount (engine : PropagationEngine) (D : DomainState) : Nat × DomainState :=
  let E := engine.step D
  if h : domainMeasure E < domainMeasure D then
    let p := runCount engine E
    (p.1 + 1, p.2)
  else (0, D)
termination_by domainMeasure D

def runReduceOnly (engine : PropagationEngine) (D : DomainState) : DomainState :=
  (runCount engine D).2

theorem count_bound (engine : PropagationEngine) (D : DomainState) :
    (runCount engine D).1 ≤ domainMeasure D := by
  rw [runCount]
  split
  · rename_i h
    have ih := count_bound engine (engine.step D)
    simp only
    omega
  · simp
termination_by domainMeasure D

theorem fixed_measure (engine : PropagationEngine) (D : DomainState) :
    domainMeasure (engine.step (runReduceOnly engine D)) =
      domainMeasure (runReduceOnly engine D) := by
  unfold runReduceOnly
  rw [runCount]
  split
  · rename_i h
    exact fixed_measure engine (engine.step D)
  · rename_i h
    exact Nat.le_antisymm (engine.step_le D) (Nat.le_of_not_gt h)
termination_by domainMeasure D

def ValidInDomain (assign : Var → Val) (D : DomainState) : Prop :=
  ∀ v dom, (v, dom) ∈ D → assign v ∈ dom

theorem preserves (engine : PropagationEngine) (assign : Var → Val)
    (sound : ∀ D, ValidInDomain assign D → ValidInDomain assign (engine.step D))
    (D : DomainState) (h : ValidInDomain assign D) :
    ValidInDomain assign (runReduceOnly engine D) := by
  unfold runReduceOnly
  rw [runCount]
  split
  · exact preserves engine assign sound (engine.step D) (sound D h)
  · exact h
termination_by domainMeasure D

def isSolvedWithoutBranching (D : DomainState) : Bool :=
  D.all (fun p => p.2.length == 1)
def isContradiction (D : DomainState) : Bool :=
  D.any (fun p => p.2.isEmpty)

theorem contradiction_implies_unsat (assign : Var → Val) (D : DomainState)
    (h : isContradiction D = true) : ¬ ValidInDomain assign D := by
  intro hv
  unfold isContradiction at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨v, dom⟩, hm, he⟩ := h
  have hi := hv v dom hm
  simp at he
  subst dom
  simp at hi

def identityEngine : PropagationEngine := ⟨id, fun _ => Nat.le_refl _⟩
def unresolved : DomainState := [(0, [1,2])]

theorem incomplete_contract :
    runReduceOnly identityEngine unresolved = unresolved ∧
    isSolvedWithoutBranching unresolved = false ∧
    isContradiction unresolved = false := by
  constructor
  · unfold runReduceOnly
    rw [runCount]
    decide
  · decide

end PurePropagationPolyTime
#print axioms PurePropagationPolyTime.count_bound
#print axioms PurePropagationPolyTime.fixed_measure
#print axioms PurePropagationPolyTime.preserves
#print axioms PurePropagationPolyTime.contradiction_implies_unsat
#print axioms PurePropagationPolyTime.incomplete_contract


/- Source: research/GeneralPropagation.lean; blob 505c7f1703ec807bcb20d99529699805e27c4742 -/
namespace GeneralPropagation

-- A generic decision interface, independent of Sudoku and CNF syntax.
structure Engine (Input State : Type) where
  init : Input → State
  step : State → State
  measure : State → Nat
  nonincrease : ∀ s, measure (step s) ≤ measure s
  accept : State → Bool
  reject : State → Bool

def reduce (e : Engine I S) (s : S) : S :=
  if h : e.measure (e.step s) < e.measure s then
    reduce e (e.step s)
  else s
termination_by e.measure s

def decision (e : Engine I S) (i : I) : Bool :=
  e.accept (reduce e (e.init i))

-- Semantic adequacy is explicit, not inferred from termination.
theorem transport (e : Engine I S) (P : I → Prop)
    (accept_sound : ∀ i, e.accept (reduce e (e.init i)) = true → P i)
    (reject_sound : ∀ i, e.reject (reduce e (e.init i)) = true → ¬ P i)
    (complete : ∀ i, e.accept (reduce e (e.init i)) = true ∨
      e.reject (reduce e (e.init i)) = true)
    (i : I) : decision e i = true ↔ P i := by
  constructor
  · exact accept_sound i
  · intro hp
    rcases complete i with ha | hr
    · exact ha
    · exact False.elim (reject_sound i hr hp)

-- A concrete UNSAT formula with no initial unit clause.
def bad (a b : Bool) : Bool :=
  (a || b) && (a || !b) && (!a || b) && (!a || !b)

theorem bad_unsat (a b : Bool) : bad a b = false := by
  cases a <;> cases b <;> decide

def clauses : List (List (Nat × Bool)) :=
  [[(0,true),(1,true)],[(0,true),(1,false)],
   [(0,false),(1,true)],[(0,false),(1,false)]]

theorem no_unit : clauses.all (fun c => c.length == 2) = true := by decide

end GeneralPropagation
#print axioms GeneralPropagation.transport
#print axioms GeneralPropagation.bad_unsat
#print axioms GeneralPropagation.no_unit


/- Source: research/GeneralSudoku.lean; blob d588d09a19799bcf9f9abbe17074a377f0e3c01d -/

namespace GeneralSudoku

/-- Side length of a Sudoku with x by x blocks. -/
def side (x : Nat) : Nat := x*x

theorem side_succ (x : Nat) :
    side (x+1) = side x + 2*x + 1 := by
  unfold side
  ring

/-- A coordinate is represented by its block index and local index.
This avoids division and works uniformly at every positive block size. -/
abbrev Coord (x : Nat) := Fin x × Fin x
abbrev Board (x : Nat) := Coord x → Coord x → Coord x

def Valid {x : Nat} (B : Board x) : Prop :=
  (∀ r, Function.Injective (B r)) ∧
  (∀ c, Function.Injective (fun r => B r c)) ∧
  (∀ br bc : Fin x, Function.Injective
    (fun p : Coord x => B (br,p.1) (bc,p.2)))

/-- Digit coordinates are computed by two cyclic additions. -/
def canonical {x : Nat} [NeZero x] : Board x :=
  fun r c => (r.2 + c.1, r.1 + c.2)

theorem canonical_valid (x : Nat) [NeZero x] :
    Valid (canonical (x := x)) := by
  constructor
  · intro r a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change r.2 + a.1 = r.2 + b.1 at h1
    change r.1 + a.2 = r.1 + b.2 at h2
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
  · constructor
    · intro c a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.2 + c.1 = b.2 + c.1 at h1
      change a.1 + c.2 = b.1 + c.2 at h2
      exact Prod.ext (add_right_cancel h2) (add_right_cancel h1)
    · intro br bc a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.1 + bc = b.1 + bc at h1
      change br + a.2 = br + b.2 at h2
      exact Prod.ext (add_right_cancel h1) (add_left_cancel h2)

theorem all_positive_sizes (x : Nat) (hx : 0 < x) :
    ∃ B : Board x, Valid B := by
  letI : NeZero x := ⟨by omega⟩
  exact ⟨canonical,canonical_valid x⟩

theorem successor_size (x : Nat) :
    ∃ B : Board (x+1), Valid B :=
  all_positive_sizes (x+1) (by omega)

/-- Partial clues are arbitrary; the general completion problem retains them. -/
abbrev Clues (x : Nat) := Coord x → Coord x → Option (Coord x)
def Extends {x : Nat} (B : Board x) (C : Clues x) : Prop :=
  ∀ r c d, C r c = some d → B r c = d

def Completable {x : Nat} (C : Clues x) : Prop :=
  ∃ B : Board x, Valid B ∧ Extends B C

theorem canonical_clues_complete {x : Nat} [NeZero x] (C : Clues x)
    (h : Extends (canonical (x := x)) C) : Completable C :=
  ⟨canonical,canonical_valid x,h⟩

/-- Boolean one-hot encoding, with row, column and block uniqueness.
At least one digit and at most one digit per cell are explicit. -/
abbrev Bits (x : Nat) := Coord x → Coord x → Coord x → Prop

def OneHot {x : Nat} (A : Bits x) : Prop :=
  (∀ r c, ∃! d, A r c d) ∧
  (∀ r c e d, A r c d → A r e d → c = e) ∧
  (∀ c r e d, A r c d → A e c d → r = e) ∧
  (∀ (br bc : Fin x) (p q : Coord x) d,
    A (br,p.1) (bc,p.2) d → A (br,q.1) (bc,q.2) d → p = q)

theorem encoding_exact {x : Nat} (C : Clues x) :
    Completable C ↔ ∃ A : Bits x, OneHot A ∧
      (∀ r c d, C r c = some d → A r c d) := by
  classical
  constructor
  · rintro ⟨B,hB,hC⟩
    refine ⟨fun r c d => B r c = d, ?_, hC⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro r c
      exact ⟨B r c,rfl,fun d hd => hd.symm⟩
    · intro r c e d hc he
      exact hB.1 r (hc.trans he.symm)
    · intro c r e d hr he
      exact hB.2.1 c (hr.trans he.symm)
    · intro br bc p q d hp hq
      exact hB.2.2 br bc (hp.trans hq.symm)
  · rintro ⟨A,hA,hC⟩
    let B : Board x := fun r c => Classical.choose (hA.1 r c)
    have hB : ∀ r c, A r c (B r c) :=
      fun r c => (Classical.choose_spec (hA.1 r c)).1
    refine ⟨B,⟨?_,?_,?_⟩,?_⟩
    · intro r c e h
      exact hA.2.1 r c e (B r c) (hB r c) (h ▸ hB r e)
    · intro c r e h
      change B r c = B e c at h
      apply hA.2.2.1 c r e (B r c) (hB r c)
      rw [h]
      exact hB e c
    · intro br bc p q h
      change B (br,p.1) (bc,p.2) = B (br,q.1) (bc,q.2) at h
      apply hA.2.2.2 br bc p q (B (br,p.1) (bc,p.2)) (hB _ _)
      rw [h]
      exact hB _ _
    · intro r c d hd
      exact ((Classical.choose_spec (hA.1 r c)).2 d (hC r c d hd)).symm

theorem boolean_variable_count (x : Nat) :
    Fintype.card (Coord x × Coord x × Coord x) = x^6 := by
  simp [Coord,Fintype.card_prod]
  ring

#print axioms side_succ
#print axioms canonical_valid
#print axioms all_positive_sizes
#print axioms successor_size
#print axioms canonical_clues_complete
#print axioms encoding_exact
#print axioms boolean_variable_count
end GeneralSudoku


/- Source: research/GeneralSudokuVerified.lean; blob 464b8cf5cb758cd7b6d924aa2a00120fa325df65 -/
namespace GeneralSudokuVerified
abbrev Pos := Nat × Nat
abbrev DomainState := List (Pos × List Nat)

def isPeer (x : Nat) (a b : Pos) : Bool :=
  a != b && (a.1 == b.1 || a.2 == b.2 ||
    (a.1 / x == b.1 / x && a.2 / x == b.2 / x))

def IsValidSudoku (x : Nat) (assign : Pos → Nat) : Prop :=
  let n := x*x
  (∀ r c, r < n → c < n → 1 ≤ assign (r,c) ∧ assign (r,c) ≤ n) ∧
  (∀ a b, a.1 < n → a.2 < n → b.1 < n → b.2 < n →
    isPeer x a b = true → assign a ≠ assign b)

def ValidInDomain (assign : Pos → Nat) (D : DomainState) : Prop :=
  ∀ p dom, (p,dom) ∈ D → assign p ∈ dom

def domainMeasure (D : DomainState) : Nat :=
  D.foldl (fun acc p => acc + p.2.length) 0

def prunePeers (x : Nat) (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if isPeer x p q then (q,dom.filter (· != v)) else (q,dom))

def propagatePass (x : Nat) (D : DomainState) : DomainState :=
  D.foldl (fun acc (p,dom) => match dom with
    | [v] => prunePeers x p v acc
    | _ => acc) D

def reduceFuel (x : Nat) : Nat → DomainState → DomainState
  | 0, D => D
  | k+1, D =>
    let E := propagatePass x D
    if domainMeasure E < domainMeasure D then reduceFuel x k E else D

def reduce (x : Nat) (D : DomainState) : DomainState :=
  reduceFuel x (domainMeasure D) D

def hasEmpty (D : DomainState) : Bool := D.any (fun p => p.2.isEmpty)

def pickBranchVar (D : DomainState) : Option (Pos × List Nat) :=
  (D.filter (fun p => p.2.length > 1)).foldl (fun best curr =>
    match best with
    | none => some curr
    | some b => if curr.2.length < b.2.length then some curr else some b) none

def assignVar (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if q == p then (q,[v]) else (q,dom))

-- The original unrestricted strict-decrease statement is false:
-- duplicated coordinates with empty domains can increase the measure.
def duplicateState : DomainState := [((0,0),[1,2]),((0,0),[])]

theorem original_assignVar_lt_counterexample :
    ((0,0),[1,2]) ∈ duplicateState ∧
    1 < ([1,2] : List Nat).length ∧
    ¬ (domainMeasure (assignVar (0,0) 1 duplicateState) <
      domainMeasure duplicateState) := by decide

-- Structural fuel replaces the invalid mutual termination measure.
-- None on exhaustion is not claimed to establish UNSAT without a fuel bound proof.
def solveFuel (x : Nat) : Nat → DomainState → Option DomainState
  | 0, _ => none
  | k+1, D =>
    let E := reduce x D
    if hasEmpty E then none else
      match pickBranchVar E with
      | none => some E
      | some (p,dom) => dom.findSome? (fun v => solveFuel x k (assignVar p v E))

def solveExact (x : Nat) (D : DomainState) : Option DomainState :=
  solveFuel x (domainMeasure D + 1) D

def initDomain (x : Nat) (board : List (List Nat)) : DomainState :=
  let n := x*x
  let allVals := (List.range n).map (· + 1)
  (List.range n).flatMap (fun r =>
    (List.range n).map (fun c =>
      let cell := (board[r]?.getD [])[c]?.getD 0
      ((r,c), if cell != 0 then [cell] else allVals)))

def solveSudoku (x : Nat) (board : List (List Nat)) : Option (List (List Nat)) :=
  let n := x*x
  if x == 0 || board.length != n ||
    !(board.all (fun row => row.length == n && row.all (· ≤ n))) then none else
  match solveExact x (initDomain x board) with
  | none => none
  | some D => some ((List.range n).map (fun r =>
    (List.range n).map (fun c =>
      match D.find? (fun p => p.1 == (r,c)) with
      | some (_, [v]) => v
      | _ => 0)))

def sample4x4 : List (List Nat) :=
  [[1,0,0,4],[0,4,1,0],[2,0,4,0],[0,3,0,1]]

def sampleAnswer : List (List Nat) :=
  [[1,2,3,4],[3,4,1,2],[2,1,4,3],[4,3,2,1]]

theorem sample_exact : solveSudoku 2 sample4x4 = some sampleAnswer := by decide

theorem invalid_clue : solveSudoku 2 [[5,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] = none := by decide

#eval solveSudoku 2 sample4x4
#print axioms original_assignVar_lt_counterexample
#print axioms sample_exact
#print axioms invalid_clue
end GeneralSudokuVerified


/- Source: research/FinalSudokuSearch.lean; blob 367c9b4040d1988346d18a93341d111323f9db25 -/
namespace FinalSudokuSearch

-- Finite search tree: leaves are checked decisions, internal nodes enumerate alternatives.
inductive SearchTree where
  | leaf : Bool → SearchTree
  | fork : SearchTree → SearchTree → SearchTree

def solve : SearchTree → Bool
  | .leaf b => b
  | .fork l r => solve l || solve r

def HasSolution : SearchTree → Prop
  | .leaf b => b = true
  | .fork l r => HasSolution l ∨ HasSolution r

theorem exact (t : SearchTree) : solve t = true ↔ HasSolution t := by
  induction t with
  | leaf b => rfl
  | fork l r hl hr => simp [solve, HasSolution, Bool.or_eq_true, hl, hr]

def nodes : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => 1 + nodes l + nodes r

def visits : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => if solve l then 1 + visits l else 1 + visits l + visits r

theorem visits_le_nodes (t : SearchTree) : visits t ≤ nodes t := by
  induction t with
  | leaf b => simp [visits, nodes]
  | fork l r hl hr =>
    simp only [visits, nodes]
    split <;> omega

def fullFailure : Nat → SearchTree
  | 0 => .leaf false
  | n+1 => .fork (fullFailure n) (fullFailure n)

theorem failure (n : Nat) : solve (fullFailure n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullFailure, solve, ih]

theorem failure_visits (n : Nat) : visits (fullFailure n) = 2^(n+1)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 2^(n+1) := Nat.two_pow_pos _
    simp only [fullFailure, visits, failure, Bool.false_eq_true, if_false, ih]
    rw [Nat.pow_succ]
    omega

-- This is an abstract tree bound, not a Sudoku-specific lower bound.
-- To apply exactness to Sudoku, each fork must cover the valid completions
-- of its parent and each leaf must be checked against the original clues.
end FinalSudokuSearch
#print axioms FinalSudokuSearch.exact
#print axioms FinalSudokuSearch.visits_le_nodes
#print axioms FinalSudokuSearch.failure
#print axioms FinalSudokuSearch.failure_visits


/- Source: research/LeftToSolveCandidate.lean; blob 56348f6b8e5c32bf4a4239db38873dc688a0a5c5 -/

namespace FinalProof
def Soundness (sat solved contradiction : Prop) : Prop :=
  (solved → sat) ∧ (contradiction → ¬sat)
def Completeness (solved contradiction : Prop) : Prop :=
  solved ∨ contradiction
def CostCondition (n k c t : Int) : Prop :=
  1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ c ∧ 0 ≤ t ∧
  k ≤ n*n*n ∧ c ≤ n*n*n*n ∧ t ≤ k*c
theorem decrease (n m : Int)
    (h : 0 ≤ n ∧ 1 ≤ m ∧ m ≤ n) : n-m < n := by omega
theorem iteration (n k m : Int)
    (h : 1 ≤ n ∧ 0 ≤ k ∧ 0 ≤ m ∧ k+m ≤ n*n*n) :
    k ≤ n*n*n := by omega
theorem polynomial (n k c t : Int)
    (h : CostCondition n k c t) :
    t ≤ n*n*n*n*n*n*n := by
  rcases h with ⟨hn, hk, hc, ht, hkn, hcn, htc⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have h1 := Int.mul_le_mul_of_nonneg_right hkn hc
  have h2 := Int.mul_le_mul_of_nonneg_left hcn hn3
  have h3 := Int.le_trans htc (Int.le_trans h1 h2)
  simpa [Int.mul_assoc] using h3
theorem integrated (n k c t : Int)
    (sat solved contradiction : Prop)
    (hs : Soundness sat solved contradiction)
    (hc : Completeness solved contradiction)
    (ht : CostCondition n k c t) :
    (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
    t ≤ n*n*n*n*n*n*n := by
  rcases hs with ⟨h1, h2⟩
  refine ⟨?_, ?_, polynomial n k c t ht⟩
  · constructor
    · exact h1
    · intro h
      rcases hc with ha | hb
      · exact ha
      · exact False.elim (h2 hb h)
  · constructor
    · exact h2
    · intro h
      rcases hc with ha | hb
      · exact False.elim (h (h1 ha))
      · exact hb
theorem abstract_existence (n : Int) (sat : Prop) (hn : 1 ≤ n) :
    ∃ (k c t : Int) (solved contradiction : Prop),
      Soundness sat solved contradiction ∧
      Completeness solved contradiction ∧ CostCondition n k c t ∧
      (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
      t ≤ n*n*n*n*n*n*n := by
  classical
  refine ⟨0, 0, 0, sat, ¬sat, ?_⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 := Int.mul_nonneg hn0 hn0
  have hn3 := Int.mul_nonneg hn2 hn0
  have hn4 := Int.mul_nonneg hn3 hn0
  have hs : Soundness sat sat (¬sat) := ⟨fun h => h, fun h => h⟩
  have hc : Completeness sat (¬sat) := Classical.em sat
  have ht : CostCondition n 0 0 0 := by
    exact ⟨hn, by decide, by decide, by decide, hn3, hn4, by decide⟩
  exact ⟨hs, hc, ht, integrated n 0 0 0 sat sat (¬sat) hs hc ht⟩
theorem FINAL_EXISTENCE :
    ∀ (n : Int) (sat : Prop), 1 ≤ n →
      ∃ (k c t : Int) (solved contradiction : Prop),
        Soundness sat solved contradiction ∧
        Completeness solved contradiction ∧ CostCondition n k c t ∧
        (solved ↔ sat) ∧ (contradiction ↔ ¬sat) ∧
        t ≤ n*n*n*n*n*n*n := by
  exact abstract_existence
#print axioms FINAL_EXISTENCE
end FinalProof

namespace IntegratedResearch
open ComplexityTheory StructuralPNP

theorem official_target_iff_certificate :
    (¬ (type_of% @ComplexityTheory.P_ne_NP)) ↔ ProjectedUniformCertificate := by
  change (¬ (P ≠ NP)) ↔ ProjectedUniformCertificate
  classical
  constructor
  · intro h
    have hp : P = NP := Classical.byContradiction h
    exact FINAL_PNP_IFF_PROJECTED_CERTIFICATE.mp hp
  · intro h hn
    exact hn (PNP_FROM_PROJECTED_CERTIFICATE h)

#print axioms official_target_iff_certificate
end IntegratedResearch
