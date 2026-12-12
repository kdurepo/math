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
end OMA.SwitchProjection
