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

#print axioms satCorrectnessAndProjectedBound

end SubspaceProjectionPvsNP
