namespace MatrixBellmanFord

def energy (a b c : Bool) : Nat :=
  (if a || b then 0 else 1) +
  (if !a || c then 0 else 1) +
  (if !b || !c then 0 else 1)

theorem zero_exact (a b c : Bool) :
    energy a b c = 0 ↔
    ((a || b) && (!a || c) && (!b || !c)) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem clause_implications (a b : Bool) :
    (a || b) = true ↔
    ((a = false → b = true) ∧ (b = false → a = true)) := by
  cases a <;> cases b <;> decide

theorem triple_implications (a b c : Bool) :
    (a || b || c) = true ↔
    (a = false → b = false → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem potential_telescopes (a b c : Int) :
    (b - a) + (c - b) = c - a := by omega

theorem relaxation_preserves {d u v w : Int}
    (h : v ≤ u + w) (hu : u ≤ d) :
    v ≤ d + w := by omega

theorem all_sources_cost (n m : Nat) :
    (2*n) * (2*n) * (2*m) = 8*n*n*m := by ring

theorem example_sat : energy false true false = 0 := by decide

end MatrixBellmanFord

namespace MatrixBellmanFord

-- General decision transport, with the reduction and decision costs explicit.
theorem sat_transport {F G : Type} (sat : F → Prop)
    (encode : F → G) (bf : G → Bool)
    (correct : ∀ f, sat f ↔ bf (encode f) = true) (f : F) :
    sat f ↔ bf (encode f) = true := correct f

theorem composed_cost (n r b k d : Nat)
    (hr : r ≤ (n+1)^k) (hb : b ≤ (n+1)^d) :
    r + b ≤ (n+1)^k + (n+1)^d := Nat.add_le_add hr hb

end MatrixBellmanFord

namespace MatrixBellmanFord

/-!
  Difference constraints, edge relaxation and Bellman-Ford.

  A system of difference constraints is a finite list of edges `src → dst` with weight `w`
  standing for the integer constraint `x dst ≤ x src + w`, read as a `SysSat` potential.

  The declarations below are the actual edge-level algorithm, not a transport obligation:
  one relaxation step (`relax`), its effect on neighbouring constraints
  (`relax_preserves`), a whole sweep over an edge list (`relaxAll`), `passes` rounds of
  sweeps, walks with their weight sums (`walkEnd`, `weightOf`), and the two standard
  statements:

  * `walk_bound` / `no_negative_cycle`: a feasible potential bounds every walk, so a closed
    walk only exists when its total weight is non-negative (no negative cycle).
  * `fixpoint_sat`: a vector no relaxation can lower is itself a feasible potential.

  `encodeDC` turns a concrete `(src, dst, weight)` table into the edge list and
  `encodeDC_sat_iff` states the satisfaction equivalence for that concrete encoding, so no
  `correct` hypothesis is carried.
-/

namespace EdgeGraph

structure Edge (V : Type) where
  src : V
  dst : V
  weight : Int

/-- Integer minimum, kept local so the lemmas below need no library name. -/
def imin (a b : Int) : Int := if a ≤ b then a else b

theorem imin_le_left (a b : Int) : imin a b ≤ a := by
  unfold imin
  split <;> omega

theorem imin_le_right (a b : Int) : imin a b ≤ b := by
  unfold imin
  split <;> omega

theorem imin_eq_left (a b : Int) (h : a ≤ b) : imin a b = a := by
  unfold imin
  split
  · rfl
  · omega

def Edge.sat {V : Type} (x : V → Int) (e : Edge V) : Prop :=
  x e.dst ≤ x e.src + e.weight

def Edge.satVal {V : Type} (p : V → Bool) (e : Edge V) : Prop :=
  p e.src = true → p e.dst = true

def SysSat {V : Type} (x : V → Int) (es : List (Edge V)) : Prop :=
  ∀ e ∈ es, Edge.sat x e

/-- One Bellman-Ford edge relaxation: only `dst` can be lowered. -/
def relax {V : Type} [DecidableEq V] (x : V → Int) (e : Edge V) : V → Int :=
  fun i => if i = e.dst then imin (x i) (x e.src + e.weight) else x i

/-- One full sweep over an edge list. -/
def relaxAll {V : Type} [DecidableEq V] (es : List (Edge V)) (x : V → Int) : V → Int :=
  es.foldl (fun y e => relax y e) x

/-- `k` sweeps over the same edge list, written out as one edge list. -/
def passes {V : Type} (k : Nat) (es : List (Edge V)) : List (Edge V) :=
  match k with
  | 0 => []
  | k + 1 => es ++ passes k es

def weightOf {V : Type} : List (Edge V) → Int
  | [] => 0
  | e :: rest => e.weight + weightOf rest

/-- Walk of the edge list from `v`; `some w` when the edges chain from `v` to `w`. -/
def walkEnd {V : Type} [DecidableEq V] : V → List (Edge V) → Option V
  | v, [] => some v
  | v, e :: rest => if e.src = v then walkEnd e.dst rest else none

theorem relax_apply_self {V : Type} [DecidableEq V] (x : V → Int) (e : Edge V) :
    relax x e e.dst = imin (x e.dst) (x e.src + e.weight) := by
  simp [relax]

theorem relax_apply_ne {V : Type} [DecidableEq V] (x : V → Int) (e : Edge V) {i : V}
    (h : i ≠ e.dst) : relax x e i = x i := by
  simp [relax, h]

theorem relax_le {V : Type} [DecidableEq V] (x : V → Int) (e : Edge V) (i : V) :
    relax x e i ≤ x i := by
  by_cases h : i = e.dst
  · subst h
    rw [relax_apply_self]
    exact imin_le_left _ _
  · rw [relax_apply_ne x e h]

/-- Relaxing `e` satisfies `e` itself, unless `e` is a self-loop. -/
theorem relax_self_sat {V : Type} [DecidableEq V] (x : V → Int) (e : Edge V)
    (h : e.src ≠ e.dst) : Edge.sat (relax x e) e := by
  show relax x e e.dst ≤ relax x e e.src + e.weight
  rw [relax_apply_self, relax_apply_ne x e h]
  exact imin_le_right _ _

/-- Relaxing `e` keeps every constraint whose source is not `e.dst`. -/
theorem relax_preserves {V : Type} [DecidableEq V] (x : V → Int) (e f : Edge V)
    (hsrc : f.src ≠ e.dst) (hs : Edge.sat x f) : Edge.sat (relax x e) f := by
  show relax x e f.dst ≤ relax x e f.src + f.weight
  rw [relax_apply_ne x e hsrc]
  by_cases hd : f.dst = e.dst
  · have hs' : x f.dst ≤ x f.src + f.weight := hs
    rw [hd] at hs' ⊢
    rw [relax_apply_self]
    have h1 := imin_le_left (x e.dst) (x e.src + e.weight)
    omega
  · rw [relax_apply_ne x e hd]
    exact hs

/-- A full sweep never raises any coordinate. -/
theorem relaxAll_le {V : Type} [DecidableEq V] (es : List (Edge V)) (x : V → Int) (i : V) :
    relaxAll es x i ≤ x i := by
  induction es generalizing x with
  | nil => simp [relaxAll]
  | cons e rest ih =>
      have h1 : relaxAll (e :: rest) x = relaxAll rest (relax x e) := rfl
      rw [h1]
      exact le_trans (ih (relax x e)) (relax_le x e i)

/-- Every walk of a satisfiable system obeys the telescoped weight bound. -/
theorem walk_bound {V : Type} [DecidableEq V] (es : List (Edge V)) :
    ∀ (x : V → Int), SysSat x es → ∀ (v w : V),
      walkEnd v es = some w → x w ≤ x v + weightOf es := by
  induction es with
  | nil =>
      intro x hs v w h
      simp [walkEnd] at h
      subst h
      simp [weightOf]
  | cons e rest ih =>
      intro x hs v w h
      by_cases hsrc : e.src = v
      · have hw : walkEnd e.dst rest = some w := by
          simpa [walkEnd, hsrc] using h
        have he : x e.dst ≤ x e.src + e.weight := hs e (by simp)
        have hb : x w ≤ x e.dst + weightOf rest :=
          ih x (fun f hf => hs f (by simp [hf])) e.dst w hw
        subst v
        show x w ≤ x e.src + (e.weight + weightOf rest)
        omega
      · have hnone : walkEnd v (e :: rest) = none := by simp [walkEnd, hsrc]
        rw [hnone] at h
        simp at h

/-- A boolean predicate closed under every edge is closed under every walk. -/
theorem walk_satVal {V : Type} [DecidableEq V] (es : List (Edge V)) (p : V → Bool) :
    (∀ e ∈ es, Edge.satVal p e) →
      ∀ (u v : V), walkEnd u es = some v → p u = true → p v = true := by
  induction es with
  | nil =>
      intro h u v hw hu
      simp [walkEnd] at hw
      subst hw
      exact hu
  | cons e rest ih =>
      intro h u v hw hu
      by_cases hsrc : e.src = u
      · have hw' : walkEnd e.dst rest = some v := by
          simpa [walkEnd, hsrc] using hw
        have he : Edge.satVal p e := h e (by simp)
        have hdst : p e.dst = true := he (by simpa [hsrc] using hu)
        exact ih (fun f hf => h f (by simp [hf])) e.dst v hw' hdst
      · have hnone : walkEnd u (e :: rest) = none := by simp [walkEnd, hsrc]
        rw [hnone] at hw
        simp at hw

/-- No closed walk can have negative total weight when a feasible potential exists. -/
theorem no_negative_cycle {V : Type} [DecidableEq V] {es : List (Edge V)} {x : V → Int}
    (hs : SysSat x es) (v : V) (h : walkEnd v es = some v) : 0 ≤ weightOf es := by
  have hb := walk_bound es x hs v v h
  omega

/-- A vector that no single relaxation of the edge list can lower is feasible. -/
theorem fixpoint_sat {V : Type} [DecidableEq V] {es : List (Edge V)} {x : V → Int}
    (h : ∀ e ∈ es, relax x e = x) : SysSat x es := by
  intro e he
  show x e.dst ≤ x e.src + e.weight
  have hfix : imin (x e.dst) (x e.src + e.weight) = x e.dst := by
    have h' : relax x e e.dst = x e.dst := congrArg (fun y => y e.dst) (h e he)
    rw [relax_apply_self] at h'
    exact h'
  have h1 := imin_le_right (x e.dst) (x e.src + e.weight)
  omega

/-- Work of `k` sweeps: exactly `k * |es|` relaxation steps. -/
theorem passes_length {V : Type} (k : Nat) (es : List (Edge V)) :
    (passes k es).length = k * es.length := by
  induction k with
  | zero => simp [passes]
  | succ k ih =>
      have h1 : passes (k + 1) es = es ++ passes k es := rfl
      rw [h1, List.length_append, ih]
      ring

/-- Concrete encoder: a `(src, dst, weight)` table becomes the edge list. -/
def encodeDC (t : List (Nat × Nat × Int)) : List (Edge Nat) :=
  t.map (fun p => ⟨p.1, p.2.1, p.2.2⟩)

theorem encodeDC_length (t : List (Nat × Nat × Int)) :
    (encodeDC t).length = t.length := by
  simp [encodeDC]

/-- Satisfaction of the encoded system is exactly satisfaction of the table, with no
    `correct` hypothesis carried over. -/
theorem encodeDC_sat_iff (x : Nat → Int) (t : List (Nat × Nat × Int)) :
    SysSat x (encodeDC t) ↔ ∀ p ∈ t, x p.2.1 ≤ x p.1 + p.2.2 := by
  constructor
  · intro h p hp
    exact h ⟨p.1, p.2.1, p.2.2⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact h p hp

/-- Multiplication is monotone on `Nat` (kept local to avoid library name drift). -/
theorem mul_le_mul_nat {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- Combined price of the two algorithms below: `(V-1)` Bellman-Ford sweeps over `E ≤ V²`
    edges plus the `V³` relaxation steps of the triple loop stay inside `2 * V³`. -/
theorem bf_and_fw_cost (n m : Nat) (hm : m ≤ n * n) :
    (n - 1) * m + n * n * n ≤ 2 * (n * n * n) := by
  have h1 : (n - 1) * m ≤ n * n * n := by
    calc (n - 1) * m ≤ n * m := mul_le_mul_nat (Nat.sub_le n 1) (le_refl m)
      _ ≤ n * (n * n) := mul_le_mul_nat (le_refl n) hm
      _ = n * n * n := by ring
  omega

end EdgeGraph

/-!
  2-SAT through the implication graph.

  A clause `(a ∨ b)` contributes the two implication edges `¬a → b` and `¬b → a`
  (`Clause.e1`, `Clause.e2`), and `implEdges` collects them. `Clause.sat_iff_edges` and
  `formula_iff_edges` are the exact equivalences for that concrete encoding: an assignment
  satisfies the clause list iff it satisfies every implication edge, with no assumed
  `correct` hypothesis.

  `sat_imp_walk` closes the implication edges under reachability (`walkEnd`), and
  `unsat_of_complement_walks` / `sat_imp_consistent` give the sound direction of the usual
  edge check: if a literal and its negation reach each other, the formula has no assignment.

  What stays open here, and is not claimed: the converse (a consistent implication graph
  always has an assignment) needs the condensation argument and is not proved below, so the
  general 3-SAT transport is untouched as well.
-/

namespace TwoSAT

structure Lit where
  idx : Nat
  sign : Bool
deriving DecidableEq

def Lit.neg (l : Lit) : Lit := ⟨l.idx, Bool.not l.sign⟩

theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  rcases l with ⟨i, s⟩
  cases s <;> rfl

theorem Lit.neg_ne (l : Lit) : l.neg ≠ l := by
  rcases l with ⟨i, s⟩
  cases s <;> simp [Lit.neg]

def Lit.val (σ : Nat → Bool) (l : Lit) : Bool :=
  if l.sign then σ l.idx else Bool.not (σ l.idx)

theorem Lit.val_neg (σ : Nat → Bool) (l : Lit) :
    Lit.val σ l.neg = Bool.not (Lit.val σ l) := by
  rcases l with ⟨i, s⟩
  cases s <;> simp [Lit.val, Lit.neg]

abbrev LEdge : Type := EdgeGraph.Edge Lit

structure Clause where
  a : Lit
  b : Lit

def Clause.e1 (c : Clause) : LEdge := ⟨c.a.neg, c.b, 0⟩

def Clause.e2 (c : Clause) : LEdge := ⟨c.b.neg, c.a, 0⟩

def Clause.edges (c : Clause) : List LEdge := [c.e1, c.e2]

def Clause.sat (σ : Nat → Bool) (c : Clause) : Prop :=
  Lit.val σ c.a = true ∨ Lit.val σ c.b = true

def implEdges : List Clause → List LEdge
  | [] => []
  | c :: rest => Clause.edges c ++ implEdges rest

def Formula.sat (σ : Nat → Bool) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, Clause.sat σ c

theorem Clause.mem_edges {c : Clause} {e : LEdge} :
    e ∈ Clause.edges c ↔ e = Clause.e1 c ∨ e = Clause.e2 c := by
  simp [Clause.edges]

/-- A clause is satisfied exactly when both of its implication edges hold. -/
theorem Clause.sat_iff_edges (σ : Nat → Bool) (c : Clause) :
    Clause.sat σ c ↔
      EdgeGraph.Edge.satVal (Lit.val σ) (Clause.e1 c) ∧
      EdgeGraph.Edge.satVal (Lit.val σ) (Clause.e2 c) := by
  rcases c with ⟨a, b⟩
  rcases a with ⟨ia, sa⟩
  rcases b with ⟨ib, sb⟩
  cases sa <;> cases sb <;> cases ha : σ ia <;> cases hb : σ ib <;>
    simp [Clause.sat, Clause.e1, Clause.e2, EdgeGraph.Edge.satVal, Lit.val, Lit.neg, ha, hb]

theorem mem_implEdges {cs : List Clause} {e : LEdge} :
    e ∈ implEdges cs ↔ ∃ c ∈ cs, e ∈ Clause.edges c := by
  induction cs with
  | nil => simp [implEdges]
  | cons c rest ih =>
      have h1 : implEdges (c :: rest) = Clause.edges c ++ implEdges rest := rfl
      rw [h1, List.mem_append, ih]
      constructor
      · rintro (h | ⟨c', hc', he'⟩)
        · exact ⟨c, List.mem_cons.mpr (Or.inl rfl), h⟩
        · exact ⟨c', List.mem_cons.mpr (Or.inr hc'), he'⟩
      · rintro ⟨c', hc', he'⟩
        have hc2 : c' = c ∨ c' ∈ rest := by
          simpa only [List.mem_cons] using hc'
        rcases hc2 with rfl | hmem
        · exact Or.inl he'
        · exact Or.inr ⟨c', hmem, he'⟩

theorem implEdges_length : ∀ cs : List Clause, (implEdges cs).length = 2 * cs.length
  | [] => rfl
  | c :: rest => by
      have ih := implEdges_length rest
      have h1 : implEdges (c :: rest) = Clause.edges c ++ implEdges rest := rfl
      have h2 : (Clause.edges c).length = 2 := rfl
      rw [h1, List.length_append, ih, h2]
      simp only [List.length_cons]
      ring

/-- The formula is satisfied exactly when every encoded implication edge holds. -/
theorem formula_iff_edges (σ : Nat → Bool) (cs : List Clause) :
    Formula.sat σ cs ↔ ∀ e ∈ implEdges cs, EdgeGraph.Edge.satVal (Lit.val σ) e := by
  constructor
  · intro h e he
    obtain ⟨c, hc, hec⟩ := mem_implEdges.mp he
    rcases (Clause.mem_edges (c := c)).mp hec with rfl | rfl
    · exact ((Clause.sat_iff_edges σ c).mp (h c hc)).1
    · exact ((Clause.sat_iff_edges σ c).mp (h c hc)).2
  · intro h c hc
    have h1 : Clause.e1 c ∈ implEdges cs :=
      mem_implEdges.mpr ⟨c, hc, (Clause.mem_edges (c := c)).mpr (Or.inl rfl)⟩
    have h2 : Clause.e2 c ∈ implEdges cs :=
      mem_implEdges.mpr ⟨c, hc, (Clause.mem_edges (c := c)).mpr (Or.inr rfl)⟩
    exact (Clause.sat_iff_edges σ c).mpr ⟨h (Clause.e1 c) h1, h (Clause.e2 c) h2⟩

/-- A satisfying assignment is closed under every implication walk. -/
theorem sat_imp_walk {σ : Nat → Bool} {cs : List Clause} (h : Formula.sat σ cs) :
    ∀ (u v : Lit), EdgeGraph.walkEnd u (implEdges cs) = some v →
      Lit.val σ u = true → Lit.val σ v = true := by
  have hE : ∀ e ∈ implEdges cs, EdgeGraph.Edge.satVal (Lit.val σ) e :=
    (formula_iff_edges σ cs).mp h
  exact EdgeGraph.walk_satVal (implEdges cs) (Lit.val σ) hE

/-- Mutually reachable complementary literals refute the clause list. -/
theorem unsat_of_complement_walks {cs : List Clause} {l : Lit}
    (h1 : EdgeGraph.walkEnd l (implEdges cs) = some l.neg)
    (h2 : EdgeGraph.walkEnd l.neg (implEdges cs) = some l) :
    ¬ ∃ σ : Nat → Bool, Formula.sat σ cs := by
  rintro ⟨σ, hs⟩
  have hw := sat_imp_walk hs
  have e1 : Lit.val σ l = true → Lit.val σ l.neg = true := hw l l.neg h1
  have e2 : Lit.val σ l.neg = true → Lit.val σ l = true := hw l.neg l h2
  cases hv : Lit.val σ l with
  | true =>
      have h3 := e1 hv
      rw [Lit.val_neg, hv] at h3
      simp at h3
  | false =>
      have h3 := e2 (by rw [Lit.val_neg, hv]; rfl)
      rw [hv] at h3
      simp at h3

/-- The usual edge check (no literal with both directions) is necessary. -/
theorem sat_imp_consistent {cs : List Clause} (h : ∃ σ : Nat → Bool, Formula.sat σ cs)
    (l : Lit) :
    ¬ (EdgeGraph.walkEnd l (implEdges cs) = some l.neg ∧
        EdgeGraph.walkEnd l.neg (implEdges cs) = some l) := by
  rintro ⟨h1, h2⟩
  exact unsat_of_complement_walks h1 h2 h

end TwoSAT

/-!
  Floyd-Warshall style triple loop over difference constraints.

  `step` is the min-plus relaxation through one intermediate vertex, `run` iterates it over a
  list of intermediates, and `closed_potential` is the payoff: a matrix with the triangle
  inequality and edge weights dominating its own entries yields a feasible potential
  `v ↦ d s v` for the whole edge list. `triple_loop_cost` gives the `V * V * V` count and
  `EdgeGraph.bf_and_fw_cost` combines it with the Bellman-Ford sweep count.
-/

namespace Floyd

def step {V : Type} (d : V → V → Int) (k : V) : V → V → Int :=
  fun i j => EdgeGraph.imin (d i j) (d i k + d k j)

theorem step_le {V : Type} (d : V → V → Int) (k i j : V) : step d k i j ≤ d i j := by
  show EdgeGraph.imin (d i j) (d i k + d k j) ≤ d i j
  exact EdgeGraph.imin_le_left _ _

/-- Where the triangle inequality already holds through `k`, the step changes nothing. -/
theorem step_closed {V : Type} (d : V → V → Int) (k i j : V)
    (h : d i j ≤ d i k + d k j) : step d k i j = d i j := by
  show EdgeGraph.imin (d i j) (d i k + d k j) = d i j
  exact EdgeGraph.imin_eq_left _ _ h

def run {V : Type} (ks : List V) (d : V → V → Int) : V → V → Int :=
  ks.foldl (fun acc k => step acc k) d

/-- Running the intermediate sweeps never raises any entry. -/
theorem run_le {V : Type} (ks : List V) (d : V → V → Int) (i j : V) :
    run ks d i j ≤ d i j := by
  induction ks generalizing d with
  | nil => simp [run]
  | cons k rest ih =>
      have h1 : run (k :: rest) d = run rest (step d k) := rfl
      rw [h1]
      exact le_trans (ih (step d k)) (step_le d k i j)

/-- A closed matrix dominates every edge, so its row from `s` is a feasible potential. -/
theorem closed_potential {V : Type} {d : V → V → Int} {es : List (EdgeGraph.Edge V)}
    (tri : ∀ (i j k : V), d i j ≤ d i k + d k j)
    (hedge : ∀ e ∈ es, d e.src e.dst ≤ e.weight) (s : V) :
    EdgeGraph.SysSat (fun v => d s v) es := by
  intro e he
  show d s e.dst ≤ d s e.src + e.weight
  have h1 : d s e.dst ≤ d s e.src + d e.src e.dst := tri s e.dst e.src
  have h2 : d e.src e.dst ≤ e.weight := hedge e he
  omega

/-- Cost of the triple loop: `n` intermediates, each sweeping `n * n` pairs. -/
theorem triple_loop_cost (n : Nat) : n * (n * n) = n * n * n := by ring

end Floyd

end MatrixBellmanFord
