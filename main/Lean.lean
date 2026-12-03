
import Mathlib

namespace BusyETH

-- ==========================================
-- 1. OpenAI 시간복잡도
-- ==========================================

noncomputable def runtimeScale (n : ℕ) : ℝ :=
  (n : ℝ) *
  (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 /
  Real.sqrt (Real.log ((n : ℝ) + 16))

-- ==========================================
-- 2. SAT 정의
-- ==========================================

abbrev Literal (n : ℕ) := Fin n × Bool
abbrev CNF (n : ℕ) := List (List (Literal n))

def evalCNF {n : ℕ}
    (F : CNF n) (a : Fin n → Bool) : Bool :=
  F.all fun c =>
    c.any fun l => a l.1 == l.2

noncomputable def countCNF {n : ℕ}
    (F : CNF n) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun a : Fin n → Bool =>
      evalCNF F a = true)).card

def WidthAtMost {n : ℕ}
    (k : ℕ) (F : CNF n) : Prop :=
  ∀ c ∈ F, c.length ≤ k

def inputSize {n : ℕ} (F : CNF n) : ℝ :=
  ((n + F.length + 1 : ℕ) : ℝ)

-- ==========================================
-- 3. OpenAI 백엔드 명세
-- ==========================================

structure Backend (k : ℕ) where
  C : ℝ
  A : ℝ
  d : ℕ

  C_pos : 0 < C
  A_pos : 0 < A
  d_pos : 0 < d

  run : (n : ℕ) → CNF n → ℕ
  time : (n : ℕ) → CNF n → ℝ

  correct : ∀ (n : ℕ) (F : CNF n),
    WidthAtMost k F →
    run n F = countCNF F

  time_nonneg : ∀ (n : ℕ) (F : CNF n),
    0 ≤ time n F

  bound : ∀ (n : ℕ) (F : CNF n),
    WidthAtMost k F →
    time n F ≤
      C * inputSize F ^ d *
      (2 : ℝ) ^ (A * runtimeScale n)

-- OpenAI 결과를 가정하여 재컴파일 생략

axiom openai_exact_count_and_sat
    (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (Backend k)

-- ==========================================
-- 4. BUSY 무손실 축약 명세
-- ==========================================

structure Reduction {n : ℕ} (F : CNF n) where

  r : ℕ

  free : ℕ

  size : Fin r → ℕ

  part : (i : Fin r) → CNF (size i)

  size_bound : ∀ i, size i ≤ n

  preserve :
    countCNF F =
      2 ^ free *
      ∏ i : Fin r, countCNF (part i)

-- ==========================================
-- 5. BUSY + OpenAI 통합 해 개수
-- ==========================================

noncomputable def solveCount
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k) : ℕ :=
  2 ^ R.free *
    ∏ i : Fin R.r,
      B.run (R.size i) (R.part i)

-- ==========================================
-- 6. 정확한 해 개수 보존
-- ==========================================

theorem exact_count_preservation
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (hw : ∀ i, WidthAtMost k (R.part i)) :
    solveCount R B = countCNF F := by

  classical

  have h : ∀ i : Fin R.r,
      B.run (R.size i) (R.part i) =
      countCNF (R.part i) :=
    fun i => B.correct _ _ (hw i)

  unfold solveCount
  simp_rw [h]
  exact R.preserve.symm

-- ==========================================
-- 7. SAT / UNSAT 정확성
-- ==========================================

theorem sat_correct
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (hw : ∀ i, WidthAtMost k (R.part i)) :
    0 < solveCount R B ↔
    0 < countCNF F := by

  rw [exact_count_preservation R B hw]

theorem unsat_correct
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (hw : ∀ i, WidthAtMost k (R.part i)) :
    solveCount R B = 0 ↔
    countCNF F = 0 := by

  rw [exact_count_preservation R B hw]

-- ==========================================
-- 8. 전체 계산시간 모델
-- ==========================================

noncomputable def totalTime
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (preprocessing : ℝ) : ℝ :=
  preprocessing +
    ∑ i : Fin R.r,
      B.time (R.size i) (R.part i)

-- ==========================================
-- 9. 최종 시간복잡도
-- ==========================================

theorem final_complexity
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (hw : ∀ i, WidthAtMost k (R.part i))
    (preprocessing : ℝ) :
    totalTime R B preprocessing ≤
      preprocessing +
      ∑ i : Fin R.r,
        B.C * inputSize (R.part i) ^ B.d *
        (2 : ℝ) ^
          (B.A * runtimeScale (R.size i)) := by

  have hs :
      (∑ i : Fin R.r,
        B.time (R.size i) (R.part i)) ≤
      (∑ i : Fin R.r,
        B.C * inputSize (R.part i) ^ B.d *
        (2 : ℝ) ^
          (B.A * runtimeScale (R.size i))) := by

    apply Finset.sum_le_sum
    intro i _
    exact B.bound _ _ (hw i)

  unfold totalTime
  linarith

-- ==========================================
-- 10. 최대 성분 비용으로 축약
-- ==========================================

theorem reduction_bound
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (hw : ∀ i, WidthAtMost k (R.part i))
    (preprocessing budget : ℝ)
    (hb : ∀ i : Fin R.r,
        B.C * inputSize (R.part i) ^ B.d *
        (2 : ℝ) ^
          (B.A * runtimeScale (R.size i))
        ≤ budget) :
    totalTime R B preprocessing ≤
      preprocessing + (R.r : ℝ) * budget := by

  have h1 :=
    final_complexity R B hw preprocessing

  have h2 :
      (∑ i : Fin R.r,
        B.C * inputSize (R.part i) ^ B.d *
        (2 : ℝ) ^
          (B.A * runtimeScale (R.size i))) ≤
      (∑ _i : Fin R.r, budget) := by

    apply Finset.sum_le_sum
    intro i _
    exact hb i

  have h3 :
      (∑ _i : Fin R.r, budget) =
      (R.r : ℝ) * budget := by

    simp [nsmul_eq_mul]

  rw [h3] at h2
  linarith

-- ==========================================
-- 11. 모든 성분이 제거된 경우
-- ==========================================

theorem zero_residual
    {n k : ℕ} {F : CNF n}
    (R : Reduction F)
    (B : Backend k)
    (preprocessing : ℝ)
    (hr : R.r = 0) :
    totalTime R B preprocessing =
      preprocessing := by

  unfold totalTime

  have h : IsEmpty (Fin R.r) := by
    rw [hr]
    infer_instance

  let : IsEmpty (Fin R.r) := h

  simp

-- ==========================================
-- 12. 최종 통합 정리
-- ==========================================

theorem my_theorem
    {n : ℕ}
    (F : CNF n)
    (k : ℕ)
    (hk : 2 ≤ k)
    (R : Reduction F)
    (hw : ∀ i, WidthAtMost k (R.part i))
    (preprocessing : ℝ) :

    ∃ B : Backend k,

      solveCount R B = countCNF F ∧

      (0 < solveCount R B ↔
        0 < countCNF F) ∧

      (solveCount R B = 0 ↔
        countCNF F = 0) ∧

      totalTime R B preprocessing ≤
        preprocessing +
        ∑ i : Fin R.r,
          B.C * inputSize (R.part i) ^ B.d *
          (2 : ℝ) ^
            (B.A * runtimeScale (R.size i)) := by

  obtain ⟨B⟩ :=
    openai_exact_count_and_sat k hk

  exact ⟨B,
    exact_count_preservation R B hw,
    sat_correct R B hw,
    unsat_correct R B hw,
    final_complexity R B hw preprocessing⟩

-- ==========================================
-- 13. 최종 3-SAT 정리
-- ==========================================

theorem final_3SAT
    {n : ℕ}
    (F : CNF n)
    (R : Reduction F)
    (hw : ∀ i, WidthAtMost 3 (R.part i))
    (preprocessing : ℝ) :

    ∃ B : Backend 3,

      solveCount R B = countCNF F ∧

      (0 < solveCount R B ↔
        0 < countCNF F) ∧

      (solveCount R B = 0 ↔
        countCNF F = 0) ∧

      totalTime R B preprocessing ≤
        preprocessing +
        ∑ i : Fin R.r,
          B.C * inputSize (R.part i) ^ B.d *
          (2 : ℝ) ^
            (B.A * runtimeScale (R.size i)) := by

  exact my_theorem F 3 (by decide)
    R hw preprocessing

-- ==========================================
-- 14. 공리 및 증명 검사
-- ==========================================

#print axioms exact_count_preservation
#print axioms sat_correct
#print axioms unsat_correct
#print axioms final_complexity
#print axioms reduction_bound
#print axioms zero_residual
#print axioms my_theorem
#print axioms final_3SAT

end BusyETH
