import Mathlib

namespace InfiniteAlgebraCollatz

def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def family : ℕ → ℕ
  | 0 => 1
  | k+1 => 4 * family k + 1

theorem family_power (k : ℕ) : 3 * family k + 1 = 4 ^ (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [family, pow_succ]
    omega

theorem family_odd (k : ℕ) : family k % 2 = 1 := by
  cases k with
  | zero => decide
  | succ k => rw [family]; omega

theorem even_step (n : ℕ) : C (2*n) = n := by
  unfold C
  rw [if_pos (by omega : (2*n) % 2 = 0)]
  omega

theorem pow2_reaches_one (k : ℕ) : (C^[k]) (2^k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2^k) 2, even_step]
    exact ih

theorem family_reaches_one (k : ℕ) : (C^[2*(k+1)+1]) (family k) = 1 := by
  have hstep : C (family k) = 4^(k+1) := by
    unfold C
    rw [if_neg (by have h := family_odd k; omega : ¬ family k % 2 = 0)]
    exact family_power k
  rw [Function.iterate_succ_apply, hstep]
  have hp : 4^(k+1) = 2^(2*(k+1)) := by
    rw [pow_mul]
    rfl
  rw [hp]
  exact pow2_reaches_one _

noncomputable def counter : ℕ → Bool := by
  classical
  exact fun k => decide (¬ ∃ t : ℕ, (C^[t]) (family k) = 1)

theorem counter_zero : counter = fun _ => false := by
  classical
  funext k
  have h : ∃ t : ℕ, (C^[t]) (family k) = 1 := ⟨_, family_reaches_one k⟩
  simp [counter, h]

end InfiniteAlgebraCollatz
