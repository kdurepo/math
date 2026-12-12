import Mathlib

/- Standalone OMA research lemma. It concerns a SAT preprocessing rule. -/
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

-- A satisfiable 3-CNF on every n+3 variables. Every triple carries all
-- mixed-sign clauses. The two constant assignments satisfy it.
def mixed (V : Type) : Formula V :=
  {c | ∃ i j k : V, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
       ∃ b d : Bool, c = {(i,b),(j,!b),(k,d)}}

theorem constantModel (V : Type) : Sat (mixed V) := by
  refine ⟨fun _ => true, ?_⟩
  rintro c ⟨i,j,k,_,_,_,b,d,rfl⟩
  cases b
  · exact ⟨j,true,by simp,rfl⟩
  · exact ⟨i,true,by simp,rfl⟩

theorem obstruction (n : ℕ) (G : Set (Fin (n+3))) (hg : G.Nonempty)
    (ho : G ≠ Set.univ) : ¬ ∃ a, covers (mixed _) G a := by
  classical
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,hj⟩ := Set.nonempty_compl.mpr ho
  change j ∉ G at hj
  have ij : i ≠ j := by rintro rfl; contradiction
  have third : ∃ k : Fin (n+3), j ≠ k ∧ i ≠ k := by
    by_cases z : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,z.2,z.1⟩
    by_cases o : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,o.2,o.1⟩
    refine ⟨⟨2,by omega⟩,?_⟩
    have h0 : (0 : Fin (n+3)).val = 0 := rfl
    have h1 : (1 : Fin (n+3)).val = 1 := rfl
    have h2 : (⟨2,by omega⟩ : Fin (n+3)).val = 2 := rfl
    omega
  obtain ⟨k,jk,ik⟩ := third
  rintro ⟨a,ha⟩
  let c : Clause (Fin (n+3)) := {(i,!a i),(j,!(!a i)),(k,!a k)}
  have hc : c ∈ mixed _ := ⟨i,j,k,ij,jk,ik,!a i,!a k,rfl⟩
  obtain ⟨v,b,mem,hv,e⟩ := ha c hc ⟨i,!a i,by simp [c],hi⟩
  simp only [c, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp at e
  · contradiction
  · simp at e

theorem noProperProjection (n : ℕ) :
    ∃ F : Formula (Fin (n+3)), Sat F ∧
      ∀ G S p, G.Nonempty → G ≠ Set.univ → S ⊆ G → ¬ Sat (projected F G S p) := by
  refine ⟨mixed _,constantModel _,?_⟩
  intro G S p hg ho sub ok
  exact obstruction n G hg ho (combine _ _ _ _ sub ok)

-- A polynomial bound on assignment count once the remaining variables are small.
theorem residualBudget (n r d : ℕ) (h : r ≤ Nat.log 2 ((n+2)^d)) :
    Fintype.card (Fin r → Bool) ≤ (n+2)^d := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    (Nat.pow_log_le_self 2 (by positivity))

end OMA.SwitchProjection
