import Std
namespace GeneralSudokuVerified
abbrev Pos := Nat × Nat
abbrev DomainState := List (Pos × List Nat)

def isPeer (x : Nat) (a b : Pos) : Bool :=
  a != b && (a.1 == b.1 || a.2 == b.2 ||
    (a.1 / x == b.1 / x && a.2 / x == b.2 / x))

def IsValidSudoku (x : Nat) (assign : Pos → Nat) : Prop :=
  let n := x*x
  (∀ r c, r < n → c < n → 1 ≤ assign (r,c) ∧ assign (r,c) ≤ n) ∧
  (∀ a b, a.1 < n → a.2 < n → b.1 < n → b.2 < n →
    isPeer x a b = true → assign a ≠ assign b)

def ValidInDomain (assign : Pos → Nat) (D : DomainState) : Prop :=
  ∀ p dom, (p,dom) ∈ D → assign p ∈ dom

def domainMeasure (D : DomainState) : Nat :=
  D.foldl (fun acc p => acc + p.2.length) 0

def prunePeers (x : Nat) (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if isPeer x p q then (q,dom.filter (· != v)) else (q,dom))

def propagatePass (x : Nat) (D : DomainState) : DomainState :=
  D.foldl (fun acc (p,dom) => match dom with
    | [v] => prunePeers x p v acc
    | _ => acc) D

def reduceFuel (x : Nat) : Nat → DomainState → DomainState
  | 0, D => D
  | k+1, D =>
    let E := propagatePass x D
    if domainMeasure E < domainMeasure D then reduceFuel x k E else D

def reduce (x : Nat) (D : DomainState) : DomainState :=
  reduceFuel x (domainMeasure D) D

def hasEmpty (D : DomainState) : Bool := D.any (fun p => p.2.isEmpty)

def pickBranchVar (D : DomainState) : Option (Pos × List Nat) :=
  (D.filter (fun p => p.2.length > 1)).foldl (fun best curr =>
    match best with
    | none => some curr
    | some b => if curr.2.length < b.2.length then some curr else some b) none

def assignVar (p : Pos) (v : Nat) (D : DomainState) : DomainState :=
  D.map (fun (q,dom) => if q == p then (q,[v]) else (q,dom))

-- The original unrestricted strict-decrease statement is false:
-- duplicated coordinates with empty domains can increase the measure.
def duplicateState : DomainState := [((0,0),[1,2]),((0,0),[])]

theorem original_assignVar_lt_counterexample :
    ((0,0),[1,2]) ∈ duplicateState ∧
    1 < ([1,2] : List Nat).length ∧
    ¬ (domainMeasure (assignVar (0,0) 1 duplicateState) <
      domainMeasure duplicateState) := by decide

-- Structural fuel replaces the invalid mutual termination measure.
-- None on exhaustion is not claimed to establish UNSAT without a fuel bound proof.
def solveFuel (x : Nat) : Nat → DomainState → Option DomainState
  | 0, _ => none
  | k+1, D =>
    let E := reduce x D
    if hasEmpty E then none else
      match pickBranchVar E with
      | none => some E
      | some (p,dom) => dom.findSome? (fun v => solveFuel x k (assignVar p v E))

def solveExact (x : Nat) (D : DomainState) : Option DomainState :=
  solveFuel x (domainMeasure D + 1) D

def initDomain (x : Nat) (board : List (List Nat)) : DomainState :=
  let n := x*x
  let allVals := (List.range n).map (· + 1)
  (List.range n).flatMap (fun r =>
    (List.range n).map (fun c =>
      let cell := (board[r]?.getD [])[c]?.getD 0
      ((r,c), if cell != 0 then [cell] else allVals)))

def solveSudoku (x : Nat) (board : List (List Nat)) : Option (List (List Nat)) :=
  let n := x*x
  if x == 0 || board.length != n ||
    !(board.all (fun row => row.length == n && row.all (· ≤ n))) then none else
  match solveExact x (initDomain x board) with
  | none => none
  | some D => some ((List.range n).map (fun r =>
    (List.range n).map (fun c =>
      match D.find? (fun p => p.1 == (r,c)) with
      | some (_, [v]) => v
      | _ => 0)))

def sample4x4 : List (List Nat) :=
  [[1,0,0,4],[0,4,1,0],[2,0,4,0],[0,3,0,1]]

def sampleAnswer : List (List Nat) :=
  [[1,2,3,4],[3,4,1,2],[2,1,4,3],[4,3,2,1]]

theorem sample_exact : solveSudoku 2 sample4x4 = some sampleAnswer := by decide

theorem invalid_clue : solveSudoku 2 [[5,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]] = none := by decide

#eval solveSudoku 2 sample4x4
#print axioms original_assignVar_lt_counterexample
#print axioms sample_exact
#print axioms invalid_clue
end GeneralSudokuVerified
