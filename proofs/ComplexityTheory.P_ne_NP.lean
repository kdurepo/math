import PSubsetNP
import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# 가정 제거 진단 파일 (assumption-removal diagnostic)

이 파일은 `proofs/ComplexityTheory.P_ne_NP.lean` 을 **임시 진단 브랜치에서만** 대체한 것이다.
`main` 과 `research/p-vs-np` 는 건드리지 않는다.

A. 제시된 `elimination_time_bound` 그대로 (hs, ht 를 인자로 받는 조건부 산술 보조정리).
B. 그중 크기 상계 `hs` 를 빼면 같은 부등식은 **거짓**임을 커널로 반증 (sorry 없음).
C. 제시된 `conditional_disproof` 그대로 (가정 7개 -> ¬P_ne_NP). sorry 없이 컴파일되는지 확인.
D. 가정을 모두 빼고 `OMA.disproof` 를 시도했을 때 커널이 실제로 요구하는 목표.
-/

namespace BusyElimination

open ComplexityTheory

/- 제시된 산술 보조정리 (가정 hs, ht 를 인자로 받음). 마지막 대수 단계에서
   `nsmul_eq_mul` 이 `↑N` (Nat.cast) 을 남기므로 `push_cast` 로 지운 뒤 `ring`. -/

theorem elimination_time_bound
    (N C A k d : ℕ) (s t : ℕ → ℕ)
    (hs : ∀ i < N, s i ≤ C * N ^ k)
    (ht : ∀ i < N, t i ≤ A * (s i) ^ d) :
    (∑ i ∈ Finset.range N, t i) ≤
      (A * C ^ d) * N ^ (k * d + 1) := by
  calc
    (∑ i ∈ Finset.range N, t i)
        ≤ ∑ _i ∈ Finset.range N, A * (C * N ^ k) ^ d := by
          apply Finset.sum_le_sum
          intro i hi
          have h := Finset.mem_range.mp hi
          exact (ht i h).trans
            (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (hs i h) d))
    _ = (A * C ^ d) * N ^ (k * d + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          have h1 : (C * N ^ k) ^ d = C ^ d * N ^ (k * d) := by
            rw [mul_pow, ← pow_mul]
          rw [h1, pow_succ]
          ring

#print axioms elimination_time_bound

/- B. 크기 상계 `hs` 를 빼면 같은 결론은 거짓이다

`hs` 없이는 `s` 가 임의의 함수이므로 `t` 도 임의로 클 수 있다. 아래는 그 반증이다.
(N=2, C=1, A=1, k=0, d=0, s≡0, t≡5: 좌변 10, 우변 2) -/

theorem elimination_time_bound_without_size_hypothesis_fails :
    ¬ (∀ (N C A k d : ℕ) (s t : ℕ → ℕ),
        (∑ i ∈ Finset.range N, t i) ≤ (A * C ^ d) * N ^ (k * d + 1)) := by
  intro h
  have h2 := h 2 1 1 0 0 (fun _ => 0) (fun _ => 5)
  simp at h2

#print axioms elimination_time_bound_without_size_hypothesis_fails

/- C. 제시된 조건부 정리 그대로 -/

theorem sat_in_p_of_elimination
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (C A k d : ℕ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ N i, i < N → s N i ≤ C * N ^ k)
    (ht : ∀ N i, i < N → t N i ≤ A * (s N i) ^ d)
    (hTime : ∀ N, M.time N ≤ ∑ i ∈ Finset.range N, t N i) :
    SAT ∈ P := by
  change Nonempty (Turing.TM2ComputableInPolyTime
    (BitstringEncoding.bitEncode (α := List Bool))
    (BitstringEncoding.bitEncode (α := Bool)) SAT)
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.C (A * C ^ d) * Polynomial.X ^ (k * d + 1)
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact le_trans hr.steps_le_m
    (le_trans (hTime _) (elimination_time_bound _ C A k d _ _ (hs _) (ht _)))

theorem conditional_disproof
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (C A k d : ℕ) (s t : ℕ → ℕ → ℕ)
    (hs : ∀ N i, i < N → s N i ≤ C * N ^ k)
    (ht : ∀ N i, i < N → t N i ≤ A * (s N i) ^ d)
    (hTime : ∀ N, M.time N ≤ ∑ i ∈ Finset.range N, t N i)
    (hCookLevin : SAT ∈ P → NP ⊆ P)
    (hPNP : P ⊆ NP) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  intro h
  exact h (Set.Subset.antisymm hPNP
    (hCookLevin (sat_in_p_of_elimination SAT M C A k d s t hs ht hTime)))

#print axioms conditional_disproof

/- D-준비. 두 포함만 있으면 ¬P_ne_NP 가 닫힌다 (이것 자체는 가정 없이 증명) -/

theorem disproof_from_inclusions
    (hp : ComplexityTheory.P ⊆ ComplexityTheory.NP)
    (hq : ComplexityTheory.NP ⊆ ComplexityTheory.P) :
    ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  change ¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)
  intro h
  exact h (Set.Subset.antisymm hp hq)

#print axioms disproof_from_inclusions

end BusyElimination

/- D. 가정 없이 OMA.disproof 를 시도하면 커널이 정확히 무엇을 요구하는가 -/

namespace OMA

/-- 가정 없이 공식 목표를 닫으려는 시도. 남는 목표는 Lean 이 그대로 출력한다. -/
theorem disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  change ¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)
  intro h
  refine h (Set.Subset.antisymm ?_ ?_)
  all_goals trace_state

end OMA

namespace OMA

/-- `P ⊆ NP` 는 별도 인증서(`ComplexityTheory.P_subset_NP'`)로 이미 닫혀 있다고 하고,
그러면 커널이 요구하는 나머지 목표는 `NP ⊆ P` 하나뿐임을 보여 준다. -/
theorem disproof_with_certificate : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  apply BusyElimination.disproof_from_inclusions ComplexityTheory.P_subset_NP'
  all_goals trace_state

end OMA
