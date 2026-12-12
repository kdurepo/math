import Mathlib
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

#print axioms core_retained
#print axioms equality_cut_bound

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
#print axioms SignedFold.folded_sat

#print axioms SignedFold.exact_fold
#print axioms SignedFold.row_sizes
#print axioms SignedFold.equality_cut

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
#print axioms chain_sat
#print axioms size_step
#print axioms bounded_spec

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
#print axioms decideSat_spec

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
#print axioms guardedSat_spec
#print axioms measure_spec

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
#print axioms stress_exact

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
#print axioms normalized_exact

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

#print axioms shortcut_spec
#print axioms same_input_separation
end Eliminate
end OMA.SwitchProjection
