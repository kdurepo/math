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
end Eliminate
end OMA.SwitchProjection
