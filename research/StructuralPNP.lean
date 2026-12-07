import FormalConjecturesForMathlib.Computability.Complexity
import Mathlib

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
