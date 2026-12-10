import Mathlib

namespace BB1
/-- Two canonical blank-tape one-state machines: immediate halt or
    endless rightward motion. This is their halting-time model,
    not a formalization of arbitrary Turing machines. -/
def haltsAt (stop : Bool) (t : Nat) : Prop :=
  stop = true ∧ t = 1

theorem one_step (stop : Bool) (t : Nat) (h : haltsAt stop t) :
    t = 1 := h.2

theorem halts_iff (stop : Bool) :
    (∃ t, haltsAt stop t) ↔ stop = true := by
  constructor
  · rintro ⟨t, h⟩
    exact h.1
  · intro h
    exact ⟨1, h, rfl⟩

theorem pointwise (p : Nat → Bool) :
    (∀ n, p n = true) ↔
      (∀ n, ¬ ∃ t, haltsAt (!(p n)) t) := by
  constructor
  · intro h n hn
    have hb := (halts_iff (!(p n))).mp hn
    rw [h n] at hb
    contradiction
  · intro h n
    cases e : p n with
    | true => rfl
    | false =>
      exact False.elim (h n ⟨1, by simp [haltsAt, e]⟩)

theorem global_nonhalting_iff (P : Prop) :
    (P ↔ ¬ ∃ t, haltsAt false t) ↔ P := by
  simp [haltsAt]

theorem finite_prefix_insufficient (B : Nat) :
    ∃ p q : Nat → Bool,
      (∀ n ≤ B, p n = q n) ∧
      (∀ n, p n = true) ∧
      (∃ n, q n = false) := by
  refine ⟨fun _ => true, fun n => decide (n ≤ B), ?_, ?_, ?_⟩
  · intro n hn
    simp [hn]
  · intro n
    rfl
  · exact ⟨B+1, by simp⟩

theorem reduction_gives_decider {α : Type} (P : α → Prop)
    (encode : α → Bool)
    (correct : ∀ x, P x ↔ ¬ ∃ t, haltsAt (encode x) t) :
    ∀ x, P x ↔ (!(encode x)) = true := by
  intro x
  rw [correct x, halts_iff]
  cases encode x <;> simp

end BB1

/- Research draft: remote Lean checker returned no usable verdict.
   Not a proof of any of the open conjectures. -/
