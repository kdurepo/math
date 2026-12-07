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
