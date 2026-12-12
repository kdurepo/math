import Mathlib

namespace GateSAT

inductive Gate where
  | AND | OR | NOT | XOR | NAND | NOR | XNOR
  deriving DecidableEq, Repr

def gate (g : Gate) (a b : Int) : Int :=
  match g with
  | .AND => a*b
  | .OR => a+b-a*b
  | .NOT => 1-a
  | .XOR => a+b-2*a*b
  | .NAND => 1-a*b
  | .NOR => (1-a)*(1-b)
  | .XNOR => 1-a-b+2*a*b

def inputs (g : Gate) : List (List Int) :=
  match g with
  | .NOT => [[0], [1]]
  | _ => [[0,0], [0,1], [1,0], [1,1]]

def evaluate (g : Gate) (xs : List Int) : Int :=
  gate g (xs[0]?.getD 0) (xs[1]?.getD 0)

def reverse (g : Gate) (target : Int) :=
  (inputs g).filter (fun xs => evaluate g xs == target)

def solve (gs : List Gate) := gs.map (fun g => reverse g 1)

theorem reverse_exact (g : Gate) (xs : List Int) (target : Int) :
    xs ∈ reverse g target ↔ xs ∈ inputs g ∧ evaluate g xs = target := by
  simp [reverse]

def cost : List Gate → Nat
  | [] => 0
  | g :: gs => (inputs g).length + cost gs

theorem linear_bound (gs : List Gate) : cost gs ≤ 4 * gs.length := by
  induction gs with
  | nil => simp [cost]
  | cons g gs ih => cases g <;> simp [cost, inputs] <;> omega

theorem output_bound (gs : List Gate) :
    (solve gs).length = gs.length := by
  simp [solve]

theorem main (gs : List Gate) :
    cost gs ≤ 4 * gs.length ∧ (solve gs).length = gs.length ∧
    (∀ g xs target, xs ∈ reverse g target ↔ xs ∈ inputs g ∧ evaluate g xs = target) := by
  exact ⟨linear_bound gs, output_bound gs, reverse_exact⟩

#eval solve [.AND, .OR, .NOT, .XOR, .NAND, .NOR, .XNOR]
#print axioms main
end GateSAT

namespace GateSAT
variable {α : Type}
structure Constraint (α : Type) where
  g : Gate
  a : α
  b : α
  out : α

def bit (b : Bool) : Int := if b then 1 else 0

def vector (g : Gate) (a b : Bool) : List Int :=
  match g with
  | .NOT => [bit a]
  | _ => [bit a, bit b]

theorem vector_valid (g : Gate) (a b : Bool) :
    vector g a b ∈ inputs g := by
  cases g <;> cases a <;> cases b <;> decide

def holds (v : α → Bool) (c : Constraint α) : Prop :=
  evaluate c.g (vector c.g (v c.a) (v c.b)) = bit (v c.out)

abbrev Table (α : Type) := Constraint α × (List (List Int) × List (List Int))

def compileGate (c : Constraint α) : Table α :=
  (c, reverse c.g 0, reverse c.g 1)

def compile (cs : List (Constraint α)) : List (Table α) :=
  cs.map compileGate

def tableAccepts (v : α → Bool) (t : Table α) : Prop :=
  vector t.1.g (v t.1.a) (v t.1.b) ∈
    (if v t.1.out then t.2.2 else t.2.1)

theorem local_exact (v : α → Bool) (c : Constraint α) :
    tableAccepts v (compileGate c) ↔ holds v c := by
  cases h : v c.out <;>
    simp [tableAccepts, compileGate, holds, h, bit, reverse_exact, vector_valid]

def circuitSAT (cs : List (Constraint α)) (out : α) : Prop :=
  ∃ v : α → Bool, v out = true ∧ ∀ c ∈ cs, holds v c

def tableSAT (cs : List (Constraint α)) (out : α) : Prop :=
  ∃ v : α → Bool, v out = true ∧ ∀ t ∈ compile cs, tableAccepts v t

theorem network_exact (cs : List (Constraint α)) (v : α → Bool) :
    (∀ t ∈ compile cs, tableAccepts v t) ↔ (∀ c ∈ cs, holds v c) := by
  constructor
  · intro h c hc
    apply (local_exact v c).mp
    apply h (compileGate c)
    change compileGate c ∈ cs.map compileGate
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · intro h t ht
    change t ∈ cs.map compileGate at ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (local_exact v c).mpr (h c hc)

theorem circuit_sat_exact (cs : List (Constraint α)) (out : α) :
    tableSAT cs out ↔ circuitSAT cs out := by
  constructor
  · rintro ⟨v, hv, ht⟩
    exact ⟨v, hv, (network_exact cs v).mp ht⟩
  · rintro ⟨v, hv, hc⟩
    exact ⟨v, hv, (network_exact cs v).mpr hc⟩

def compileCost (cs : List (Constraint α)) : Nat :=
  2 * cost (cs.map Constraint.g)

theorem compile_linear (cs : List (Constraint α)) :
    compileCost cs ≤ 8 * cs.length := by
  have h := linear_bound (cs.map Constraint.g)
  simp only [List.length_map] at h
  unfold compileCost
  omega

theorem compile_length (cs : List (Constraint α)) :
    (compile cs).length = cs.length := by
  simp [compile]

theorem generalized_main (cs : List (Constraint α)) (out : α) :
    (tableSAT cs out ↔ circuitSAT cs out) ∧
    compileCost cs ≤ 8 * cs.length ∧ (compile cs).length = cs.length := by
  exact ⟨circuit_sat_exact cs out, compile_linear cs, compile_length cs⟩

#print axioms generalized_main
end GateSAT
