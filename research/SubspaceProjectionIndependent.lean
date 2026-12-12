import Mathlib

namespace SubspaceProjectionPvsNP

structure Literal (n : ℕ) where
  var : Fin n
  neg : Bool

structure Clause3 (n : ℕ) where
  l1 : Literal n
  l2 : Literal n
  l3 : Literal n

def CNF3 (n : ℕ) := List (Clause3 n)

def Assignment (n : ℕ) := Fin n → Bool

def evalLiteral {n : ℕ} (a : Assignment n) (l : Literal n) : Bool :=
  if l.neg then !(a l.var) else (a l.var)

def evalClause {n : ℕ} (a : Assignment n) (c : Clause3 n) : Bool :=
  evalLiteral a c.l1 || evalLiteral a c.l2 || evalLiteral a c.l3

def evalCNF {n : ℕ} (a : Assignment n) (φ : CNF3 n) : Bool :=
  φ.all (evalClause a)

def IsSatisfiable {n : ℕ} (φ : CNF3 n) : Prop :=
  ∃ a : Assignment n, evalCNF a φ = true

def allAssignments : (n : ℕ) → List (Assignment n)
  | 0 => [fun x => Fin.elim0 x]
  | n + 1 =>
    let rest := allAssignments n
    (rest.map fun a i => Fin.cases false a i) ++
    (rest.map fun a i => Fin.cases true a i)

theorem mem_allAssignments : ∀ (n : ℕ) (a : Assignment n), a ∈ allAssignments n
  | 0, a => by
    simp only [allAssignments, List.mem_singleton]
    funext x
    exact Fin.elim0 x
  | n + 1, a => by
    simp only [allAssignments, List.mem_append, List.mem_map]
    cases h : a 0
    · left
      refine ⟨fun i => a i.succ, mem_allAssignments n _, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h.symm
      · intro j; rfl
    · right
      refine ⟨fun i => a i.succ, mem_allAssignments n _, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h.symm
      · intro j; rfl

def decideSATExhaustive {n : ℕ} (φ : CNF3 n) : Bool :=
  (allAssignments n).any (fun a => evalCNF a φ)

theorem decideSATExhaustive_spec {n : ℕ} (φ : CNF3 n) :
    decideSATExhaustive φ = true ↔ IsSatisfiable φ := by
  simp only [decideSATExhaustive, List.any_eq_true, IsSatisfiable]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, mem_allAssignments n a, ha⟩

def projectedRank {n : ℕ} (φ : CNF3 n) : ℕ :=
  min (φ.length + 1) (n ^ 2 + 2)

def projectedStepBound {n : ℕ} (φ : CNF3 n) : ℕ :=
  n * (projectedRank φ) ^ 2 + (projectedRank φ) ^ 3 + φ.length

theorem satCorrectnessAndProjectedBound (n : ℕ) (φ : CNF3 n) :
    ∃ (ans : Bool) (steps : ℕ),
      (ans = true ↔ IsSatisfiable φ) ∧
      steps ≤ n * (n ^ 2 + 2) ^ 2 + (n ^ 2 + 2) ^ 3 + φ.length := by
  refine ⟨decideSATExhaustive φ, projectedStepBound φ, decideSATExhaustive_spec φ, ?_⟩
  have hk : projectedRank φ ≤ n ^ 2 + 2 := Nat.min_le_right _ _
  have hk2 : (projectedRank φ) ^ 2 ≤ (n ^ 2 + 2) ^ 2 := Nat.pow_le_pow_left hk 2
  have hk3 : (projectedRank φ) ^ 3 ≤ (n ^ 2 + 2) ^ 3 := Nat.pow_le_pow_left hk 3
  have hnk2 : n * (projectedRank φ) ^ 2 ≤ n * (n ^ 2 + 2) ^ 2 := Nat.mul_le_mul_left n hk2
  dsimp [projectedStepBound]
  omega

/-! Independent subspace composition. The original solver and all its
theorems are unchanged. The two subproblems have separate coordinates.
This does not assert that every CNF admits a small independent decomposition. -/

theorem independentSubspaces_spec {α β : Type}
    (f : α → Bool) (g : β → Bool) :
    (∃ p : α × β, (f p.1 && g p.2) = true) ↔
      ((∃ a, f a = true) ∧ (∃ b, g b = true)) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    have hab : f a = true ∧ g b = true := by simpa using h
    exact ⟨⟨a, hab.1⟩, ⟨b, hab.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), by simp [ha, hb]⟩

def decideIndependent {n m : ℕ} (F : CNF3 n) (G : CNF3 m) : Bool :=
  decideSATExhaustive F && decideSATExhaustive G

theorem decideIndependent_spec {n m : ℕ} (F : CNF3 n) (G : CNF3 m) :
    decideIndependent F G = true ↔
      ∃ p : Assignment n × Assignment m,
        (evalCNF p.1 F && evalCNF p.2 G) = true := by
  calc
    decideIndependent F G = true ↔
        IsSatisfiable F ∧ IsSatisfiable G := by
      simp only [decideIndependent, Bool.and_eq_true, decideSATExhaustive_spec]
    _ ↔ _ := (independentSubspaces_spec
      (fun a => evalCNF a F) (fun b => evalCNF b G)).symm

theorem allAssignments_length (n : ℕ) :
    (allAssignments n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allAssignments, ih, pow_succ, Nat.mul_two]

theorem independentEnumerationBound (n m : ℕ) :
    (allAssignments n).length + (allAssignments m).length =
      2 ^ n + 2 ^ m := by
  rw [allAssignments_length, allAssignments_length]

/-- The proposed scalar bound alone can be witnessed without executing
    any algorithm. This characterizes the remaining missing connection. -/
theorem arbitraryBudgetWitness {n : ℕ} (F : CNF3 n) (budget : ℕ) :
    ∃ (ans : Bool) (steps : ℕ),
      (ans = true ↔ IsSatisfiable F) ∧ steps ≤ budget :=
  ⟨decideSATExhaustive F, 0, decideSATExhaustive_spec F, Nat.zero_le _⟩

end SubspaceProjectionPvsNP
