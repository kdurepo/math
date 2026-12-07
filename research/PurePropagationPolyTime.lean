import Std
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
