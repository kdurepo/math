import Std
namespace FinalSudokuSearch

-- Finite search tree: leaves are checked decisions, internal nodes enumerate alternatives.
inductive SearchTree where
  | leaf : Bool → SearchTree
  | fork : SearchTree → SearchTree → SearchTree

def solve : SearchTree → Bool
  | .leaf b => b
  | .fork l r => solve l || solve r

def HasSolution : SearchTree → Prop
  | .leaf b => b = true
  | .fork l r => HasSolution l ∨ HasSolution r

theorem exact (t : SearchTree) : solve t = true ↔ HasSolution t := by
  induction t with
  | leaf b => rfl
  | fork l r hl hr => simp [solve, HasSolution, Bool.or_eq_true, hl, hr]

def nodes : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => 1 + nodes l + nodes r

def visits : SearchTree → Nat
  | .leaf _ => 1
  | .fork l r => if solve l then 1 + visits l else 1 + visits l + visits r

theorem visits_le_nodes (t : SearchTree) : visits t ≤ nodes t := by
  induction t with
  | leaf b => simp [visits, nodes]
  | fork l r hl hr =>
    simp only [visits, nodes]
    split <;> omega

def fullFailure : Nat → SearchTree
  | 0 => .leaf false
  | n+1 => .fork (fullFailure n) (fullFailure n)

theorem failure (n : Nat) : solve (fullFailure n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullFailure, solve, ih]

theorem failure_visits (n : Nat) : visits (fullFailure n) = 2^(n+1)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 2^(n+1) := Nat.two_pow_pos _
    simp only [fullFailure, visits, failure, Bool.false_eq_true, if_false, ih]
    rw [Nat.pow_succ]
    omega

-- This is an abstract tree bound, not a Sudoku-specific lower bound.
-- To apply exactness to Sudoku, each fork must cover the valid completions
-- of its parent and each leaf must be checked against the original clues.
end FinalSudokuSearch
#print axioms FinalSudokuSearch.exact
#print axioms FinalSudokuSearch.visits_le_nodes
#print axioms FinalSudokuSearch.failure
#print axioms FinalSudokuSearch.failure_visits
