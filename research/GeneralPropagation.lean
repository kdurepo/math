import Std
namespace GeneralPropagation

-- A generic decision interface, independent of Sudoku and CNF syntax.
structure Engine (Input State : Type) where
  init : Input → State
  step : State → State
  measure : State → Nat
  nonincrease : ∀ s, measure (step s) ≤ measure s
  accept : State → Bool
  reject : State → Bool

def reduce (e : Engine I S) (s : S) : S :=
  if h : e.measure (e.step s) < e.measure s then
    reduce e (e.step s)
  else s
termination_by e.measure s

def decision (e : Engine I S) (i : I) : Bool :=
  e.accept (reduce e (e.init i))

-- Semantic adequacy is explicit, not inferred from termination.
theorem transport (e : Engine I S) (P : I → Prop)
    (accept_sound : ∀ i, e.accept (reduce e (e.init i)) = true → P i)
    (reject_sound : ∀ i, e.reject (reduce e (e.init i)) = true → ¬ P i)
    (complete : ∀ i, e.accept (reduce e (e.init i)) = true ∨
      e.reject (reduce e (e.init i)) = true)
    (i : I) : decision e i = true ↔ P i := by
  constructor
  · exact accept_sound i
  · intro hp
    rcases complete i with ha | hr
    · exact ha
    · exact False.elim (reject_sound i hr hp)

-- A concrete UNSAT formula with no initial unit clause.
def bad (a b : Bool) : Bool :=
  (a || b) && (a || !b) && (!a || b) && (!a || !b)

theorem bad_unsat (a b : Bool) : bad a b = false := by
  cases a <;> cases b <;> decide

def clauses : List (List (Nat × Bool)) :=
  [[(0,true),(1,true)],[(0,true),(1,false)],
   [(0,false),(1,true)],[(0,false),(1,false)]]

theorem no_unit : clauses.all (fun c => c.length == 2) = true := by decide

end GeneralPropagation
#print axioms GeneralPropagation.transport
#print axioms GeneralPropagation.bad_unsat
#print axioms GeneralPropagation.no_unit
