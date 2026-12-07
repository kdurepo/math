namespace ConnectedReduction
open ComplexityTheory StructuralPNP IntegratedResearch

/-- The finite residual count after the original strong reduction. -/
def connectedReducedCount (F : StrongReduction.CNF) : Nat :=
  let G := encodeCNF (StrongReduction.strongReduce F)
  count (dpVariables G).length (cnfWord G)

theorem connected_reduced_exact (F : StrongReduction.CNF) :
    0 < connectedReducedCount F ↔ StrongReduction.Satisfiable F :=
  connected_reduced_count_decision F

/-- Explicit remaining machine-level obligation. The decision machine is
uniform in its input, and its correctness is required for every input.
This is a proposition to prove, not an assumed global theorem. -/
def ConnectedUniformMachine : Prop :=
  ∀ (p : Polynomial Nat) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R →
    ∃ (encode : List Bool → StrongReduction.CNF) (D : List Bool → Bool),
      IsPolyTime D ∧
      (∀ x, StrongReduction.Satisfiable (encode x) ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true) ∧
      (∀ x, D x = true ↔ 0 < connectedReducedCount (encode x))

theorem connected_uniform_positive (h : ConnectedUniformMachine) :
    PositiveA := by
  intro p R hR
  obtain ⟨encode,D,hD,hencode,hcount⟩ := h p R hR
  refine ⟨D,hD,?_⟩
  intro x
  exact (hcount x).trans ((connected_reduced_exact (encode x)).trans (hencode x))

theorem connected_uniform_equality (h : ConnectedUniformMachine) :
    P = NP :=
  positive_a_iff.mp (connected_uniform_positive h)

theorem connected_official_bridge (h : ConnectedUniformMachine) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro hne
  exact hne (connected_uniform_equality h)

/-- Necessity only: if equality holds, the decision itself can choose a
constant satisfiable or unsatisfiable CNF. This is not an independent
polynomial reduction or an implementation of the optimized Python solver. -/
theorem connected_uniform_of_equality (h : P = NP) :
    ConnectedUniformMachine := by
  intro p R hR
  obtain ⟨D,hD,hcorrect⟩ := (positive_a_iff.mpr h) p R hR
  let encode : List Bool → StrongReduction.CNF :=
    fun x => if D x then [] else [[]]
  have hy : StrongReduction.Satisfiable ([] : StrongReduction.CNF) :=
    ⟨fun _ => false, rfl⟩
  have hn : ¬ StrongReduction.Satisfiable ([[]] : StrongReduction.CNF) := by
    rintro ⟨a,ha⟩
    simp [StrongReduction.evalFormula, StrongReduction.evalClause] at ha
  have he (x : List Bool) :
      StrongReduction.Satisfiable (encode x) ↔ D x = true := by
    cases hd : D x <;> simp [encode,hd,hy,hn]
  exact ⟨encode,D,hD,fun x => (he x).trans (hcorrect x),
    fun x => (he x).symm.trans (connected_reduced_exact (encode x)).symm⟩

theorem connected_uniform_iff_official :
    ConnectedUniformMachine ↔ ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  constructor
  · exact connected_official_bridge
  · intro h
    apply connected_uniform_of_equality
    exact Classical.byContradiction h

end ConnectedReduction
