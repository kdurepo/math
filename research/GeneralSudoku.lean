import Mathlib

namespace GeneralSudoku

/-- Side length of a Sudoku with x by x blocks. -/
def side (x : Nat) : Nat := x*x

theorem side_succ (x : Nat) :
    side (x+1) = side x + 2*x + 1 := by
  unfold side
  ring

/-- A coordinate is represented by its block index and local index.
This avoids division and works uniformly at every positive block size. -/
abbrev Coord (x : Nat) := Fin x × Fin x
abbrev Board (x : Nat) := Coord x → Coord x → Coord x

def Valid {x : Nat} (B : Board x) : Prop :=
  (∀ r, Function.Injective (B r)) ∧
  (∀ c, Function.Injective (fun r => B r c)) ∧
  (∀ br bc : Fin x, Function.Injective
    (fun p : Coord x => B (br,p.1) (bc,p.2)))

/-- Digit coordinates are computed by two cyclic additions. -/
def canonical {x : Nat} [NeZero x] : Board x :=
  fun r c => (r.2 + c.1, r.1 + c.2)

theorem canonical_valid (x : Nat) [NeZero x] :
    Valid (canonical (x := x)) := by
  constructor
  · intro r a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change r.2 + a.1 = r.2 + b.1 at h1
    change r.1 + a.2 = r.1 + b.2 at h2
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
  · constructor
    · intro c a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.2 + c.1 = b.2 + c.1 at h1
      change a.1 + c.2 = b.1 + c.2 at h2
      exact Prod.ext (add_right_cancel h2) (add_right_cancel h1)
    · intro br bc a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change a.1 + bc = b.1 + bc at h1
      change br + a.2 = br + b.2 at h2
      exact Prod.ext (add_right_cancel h1) (add_left_cancel h2)

theorem all_positive_sizes (x : Nat) (hx : 0 < x) :
    ∃ B : Board x, Valid B := by
  letI : NeZero x := ⟨by omega⟩
  exact ⟨canonical,canonical_valid x⟩

theorem successor_size (x : Nat) :
    ∃ B : Board (x+1), Valid B :=
  all_positive_sizes (x+1) (by omega)

/-- Partial clues are arbitrary; the general completion problem retains them. -/
abbrev Clues (x : Nat) := Coord x → Coord x → Option (Coord x)
def Extends {x : Nat} (B : Board x) (C : Clues x) : Prop :=
  ∀ r c d, C r c = some d → B r c = d

def Completable {x : Nat} (C : Clues x) : Prop :=
  ∃ B : Board x, Valid B ∧ Extends B C

theorem canonical_clues_complete {x : Nat} [NeZero x] (C : Clues x)
    (h : Extends (canonical (x := x)) C) : Completable C :=
  ⟨canonical,canonical_valid x,h⟩

/-- Boolean one-hot encoding, with row, column and block uniqueness.
At least one digit and at most one digit per cell are explicit. -/
abbrev Bits (x : Nat) := Coord x → Coord x → Coord x → Prop

def OneHot {x : Nat} (A : Bits x) : Prop :=
  (∀ r c, ∃! d, A r c d) ∧
  (∀ r c e d, A r c d → A r e d → c = e) ∧
  (∀ c r e d, A r c d → A e c d → r = e) ∧
  (∀ (br bc : Fin x) (p q : Coord x) d,
    A (br,p.1) (bc,p.2) d → A (br,q.1) (bc,q.2) d → p = q)

theorem encoding_exact {x : Nat} (C : Clues x) :
    Completable C ↔ ∃ A : Bits x, OneHot A ∧
      (∀ r c d, C r c = some d → A r c d) := by
  classical
  constructor
  · rintro ⟨B,hB,hC⟩
    refine ⟨fun r c d => B r c = d, ?_, hC⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro r c
      exact ⟨B r c,rfl,fun d hd => hd.symm⟩
    · intro r c e d hc he
      exact hB.1 r (hc.trans he.symm)
    · intro c r e d hr he
      exact hB.2.1 c (hr.trans he.symm)
    · intro br bc p q d hp hq
      exact hB.2.2 br bc (hp.trans hq.symm)
  · rintro ⟨A,hA,hC⟩
    let B : Board x := fun r c => Classical.choose (hA.1 r c)
    have hB : ∀ r c, A r c (B r c) :=
      fun r c => (Classical.choose_spec (hA.1 r c)).1
    refine ⟨B,⟨?_,?_,?_⟩,?_⟩
    · intro r c e h
      exact hA.2.1 r c e (B r c) (hB r c) (h ▸ hB r e)
    · intro c r e h
      exact hA.2.2.1 c r e (B r c) (hB r c) (h ▸ hB e c)
    · intro br bc p q h
      exact hA.2.2.2 br bc p q (B (br,p.1) (bc,p.2))
        (hB _ _) (h ▸ hB _ _)
    · intro r c d hd
      exact ((Classical.choose_spec (hA.1 r c)).2 d (hC r c d hd)).symm

theorem boolean_variable_count (x : Nat) :
    Fintype.card (Coord x × Coord x × Coord x) = x^6 := by
  simp [Coord,Fintype.card_prod]
  ring

#print axioms side_succ
#print axioms canonical_valid
#print axioms all_positive_sizes
#print axioms successor_size
#print axioms canonical_clues_complete
#print axioms encoding_exact
#print axioms boolean_variable_count
end GeneralSudoku
