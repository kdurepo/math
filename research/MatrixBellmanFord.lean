namespace MatrixBellmanFord

def energy (a b c : Bool) : Nat :=
  (if a || b then 0 else 1) +
  (if !a || c then 0 else 1) +
  (if !b || !c then 0 else 1)

theorem zero_exact (a b c : Bool) :
    energy a b c = 0 ↔
    ((a || b) && (!a || c) && (!b || !c)) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem clause_implications (a b : Bool) :
    (a || b) = true ↔
    ((a = false → b = true) ∧ (b = false → a = true)) := by
  cases a <;> cases b <;> decide

theorem triple_implications (a b c : Bool) :
    (a || b || c) = true ↔
    (a = false → b = false → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem potential_telescopes (a b c : Int) :
    (b - a) + (c - b) = c - a := by omega

theorem relaxation_preserves {d u v w : Int}
    (h : v ≤ u + w) (hu : u ≤ d) :
    v ≤ d + w := by omega

theorem all_sources_cost (n m : Nat) :
    (2*n) * (2*n) * (2*m) = 8*n*n*m := by ring

theorem example_sat : energy false true false = 0 := by decide

end MatrixBellmanFord

namespace MatrixBellmanFord

-- General decision transport, with the reduction and decision costs explicit.
theorem sat_transport {F G : Type} (sat : F → Prop)
    (encode : F → G) (bf : G → Bool)
    (correct : ∀ f, sat f ↔ bf (encode f) = true) (f : F) :
    sat f ↔ bf (encode f) = true := correct f

theorem composed_cost (n r b k d : Nat)
    (hr : r ≤ (n+1)^k) (hb : b ≤ (n+1)^d) :
    r + b ≤ (n+1)^k + (n+1)^d := Nat.add_le_add hr hb

end MatrixBellmanFord
