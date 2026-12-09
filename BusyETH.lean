import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.Final

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.BusyETH

-- Actual upstream normalization, not the full Python BUSY pipeline.
def reduce {n : ℕ} (F : SAT.CNF (Fin n)) : SAT.CNF (Fin n) :=
  SAT.normalize F

theorem eval_preservation {n : ℕ} (F : SAT.CNF (Fin n))
    (a : SAT.Assignment (Fin n)) : (reduce F).eval a = F.eval a :=
  SAT.eval_normalize a F

theorem count_preservation {n : ℕ} (F : SAT.CNF (Fin n)) :
    SAT.count (reduce F) = SAT.count F := SAT.count_normalize F

theorem sat_preservation {n : ℕ} (F : SAT.CNF (Fin n)) :
    SAT.Satisfiable (reduce F) ↔ SAT.Satisfiable F :=
  SAT.satisfiable_normalize F

theorem unsat_preservation {n : ℕ} (F : SAT.CNF (Fin n)) :
    ¬ SAT.Satisfiable (reduce F) ↔ ¬ SAT.Satisfiable F :=
  not_congr (sat_preservation F)

theorem reduction_size {n : ℕ} (F : SAT.CNF (Fin n)) :
    (reduce F).card ≤ F.card :=
  Finset.card_le_card (SAT.normalize_subset F)

theorem reduction_width {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) : SAT.WidthAtMost k (reduce F) :=
  SAT.widthAtMost_of_subset (SAT.normalize_subset F) hw

theorem exact_decision {n : ℕ} (F : SAT.CNF (Fin n)) :
    0 < SAT.count (reduce F) ↔ SAT.Satisfiable F := by
  rw [count_preservation]
  exact SAT.count_pos_iff F

-- All n: same upstream machine, original count, and all-prefix space.
theorem backend_all (k : ℕ) (hk : 2 ≤ k) :
    ∃ (machine : Computation.PrimitiveMachine)
      (countTape answerTape : Fin machine.tapeCount)
      (C A S : ℝ) (d e : ℕ),
      0 < C ∧ 0 < A ∧ 0 < S ∧ 0 < d ∧ 0 < e ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
        ∃ (time : ℕ) (final : LocatedCfg machine),
          Computation.Trace (locatedStep machine) time
            (locatedInit machine (Encoding.encodeCNF (reduce F))) final ∧
          final.config.tapes countTape =
            Turing.Tape.mk₁ ((countWord (SAT.count F)).map some) ∧
          final.config.tapes answerTape =
            Turing.Tape.mk₁ [some (decide (0 < SAT.count F))] ∧
          final.config.state = Sum.inl (decide (0 < SAT.count F)) ∧
          BinaryArithmetic.toNat (countWord (SAT.count F)) = SAT.count F ∧
          (countWord (SAT.count F)).length ≤ n + 1 ∧
          (decide (0 < SAT.count F) = true ↔ SAT.Satisfiable F) ∧
          (time : ℝ) ≤ SqrtLog.Statement.runtimeBound C A d
            (Encoding.formulaBitLength (reduce F)) n ∧
          ∀ (prefixSteps : ℕ) (intermediate : LocatedCfg machine),
            prefixSteps ≤ time →
            Computation.Trace (locatedStep machine) prefixSteps
              (locatedInit machine (Encoding.encodeCNF (reduce F))) intermediate →
            (visitedSpace intermediate : ℝ) ≤
              S * ((Encoding.formulaBitLength (reduce F) : ℝ) + 1) ^ e := by
  obtain ⟨M, ct, atape, C, A, S, d, e, hC, hA, hS, hd, he, run⟩ :=
    exact_count_and_sat k hk
  refine ⟨M, ct, atape, C, A, S, d, e, hC, hA, hS, hd, he, ?_⟩
  intro n F hw
  obtain ⟨t, out, htrace, hcount, hans, hhalt, hdecode, hlength, ht, hs⟩ :=
    run n (reduce F) (reduction_width F hw)
  rw [count_preservation] at hcount hans hhalt hdecode hlength
  refine ⟨t, out, htrace, hcount, hans, hhalt, hdecode, hlength, ?_, ht, hs⟩
  simpa only [decide_eq_true_eq] using SAT.count_pos_iff F

/-- Reuse the original primitive machine and erase the located-space
instrumentation. This provides an actual execution certificate on the
normalized encoding, with the original (not polynomial) time bound. -/
theorem backend_primitive_decision (k : ℕ) (hk : 2 ≤ k) :
    ∃ (machine : Computation.PrimitiveMachine) (C A : ℝ) (d : ℕ),
      0 < C ∧ 0 < A ∧ 0 < d ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
        ∃ (answer : Bool) (time : ℕ),
          machine.OutputsInTime (Encoding.encodeCNF (reduce F)) answer time ∧
          (answer = true ↔ SAT.Satisfiable F) ∧
          (time : ℝ) ≤ SqrtLog.Statement.runtimeBound C A d
            (Encoding.formulaBitLength (reduce F)) n := by
  obtain ⟨M, ct, atape, C, A, S, d, e, hC, hA, hS, hd, he, run⟩ :=
    backend_all k hk
  refine ⟨M, C, A, d, hC, hA, hd, ?_⟩
  intro n F hw
  obtain ⟨t, out, htrace, hcount, hans, hhalt, hdecode, hlength, hsat, ht, hs⟩ :=
    run n F hw
  refine ⟨decide (0 < SAT.count F), t, ⟨out.config, ?_, hhalt⟩, hsat, ht⟩
  exact ⟨t, le_rfl, locatedTrace_erase htrace⟩

theorem primitive_3SAT := backend_primitive_decision 3 (by decide)

#print axioms backend_primitive_decision
#print axioms primitive_3SAT

-- Algebraic lemma: adding a polynomial overhead keeps the exponential scale.
-- This is a numerical inequality, not a proof of a preprocessing machine.
theorem add_polynomial_overhead (x z B C p t : ℝ) (d q : ℕ)
    (hx : 1 ≤ x) (hz : 1 ≤ z) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : p ≤ B * x ^ q) (ht : t ≤ C * x ^ d * z) :
    p + t ≤ (B + C) * x ^ (d + q) * z := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz
  have hd : x ^ d ≤ x ^ (d + q) := by
    rw [pow_add]
    calc
      x ^ d = x ^ d * 1 := by ring
      _ ≤ x ^ d * x ^ q :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hx) (pow_nonneg hx0 _)
  have hq : x ^ q ≤ x ^ (d + q) := by
    rw [Nat.add_comm d q, pow_add]
    calc
      x ^ q = x ^ q * 1 := by ring
      _ ≤ x ^ q * x ^ d :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hx) (pow_nonneg hx0 _)
  have hp' : B * x ^ q ≤ B * x ^ (d + q) * z := by
    calc
      B * x ^ q ≤ B * x ^ (d + q) := mul_le_mul_of_nonneg_left hq hB
      _ = B * x ^ (d + q) * 1 := by ring
      _ ≤ B * x ^ (d + q) * z :=
        mul_le_mul_of_nonneg_left hz (mul_nonneg hB (pow_nonneg hx0 _))
  have ht' : C * x ^ d * z ≤ C * x ^ (d + q) * z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC) hz0
  calc
    p + t ≤ B * x ^ q + C * x ^ d * z := add_le_add hp ht
    _ ≤ B * x ^ (d + q) * z + C * x ^ (d + q) * z := add_le_add hp' ht'
    _ = (B + C) * x ^ (d + q) * z := by ring

-- n >= 20: actual upstream ETH endpoint, with an explicitly assumed
-- polynomial preprocessing cost. No claim that 'pre' is a machine trace.
-- Backend space is proved; frontend space and full-machine composition
-- remain separate obligations.
theorem total_eth (k : ℕ) (hk : 2 ≤ k)
    (pre : (n : ℕ) → SAT.CNF (Fin n) → ℕ)
    (B : ℝ) (q : ℕ) (hB : 0 ≤ B)
    (hpre : ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
      (pre n F : ℝ) ≤ B * ((n + F.card + 1 : ℕ) : ℝ) ^ q) :
    ∃ (labels : ℕ) (program : BitProgram.Program 80 1220 labels)
      (C A S : ℝ) (d e : ℕ),
      program.outputStack = 1216 ∧
      0 < C ∧ 0 < A ∧ 0 < S ∧ 0 < d ∧ 0 < e ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), 20 ≤ n → SAT.WidthAtMost k F →
        ∃ (time : ℕ) (final : LocatedCfg (GuardedCompiler.primitive program)),
          Computation.Trace (locatedStep (GuardedCompiler.primitive program)) time
            (locatedInit (GuardedCompiler.primitive program)
              (Encoding.encodeCNF (reduce F))) final ∧
          final.config.tapes (256 : Fin 1220) =
            Turing.Tape.mk₁ ((countWord (SAT.count F)).map some) ∧
          final.config.tapes (1216 : Fin 1220) =
            Turing.Tape.mk₁ [some (decide (0 < SAT.count F))] ∧
          final.config.state = Sum.inl (decide (0 < SAT.count F)) ∧
          BinaryArithmetic.toNat (countWord (SAT.count F)) = SAT.count F ∧
          (countWord (SAT.count F)).length ≤ n + 1 ∧
          (decide (0 < SAT.count F) = true ↔ SAT.Satisfiable F) ∧
          (pre n F : ℝ) + (time : ℝ) ≤ C * ((n + F.card + 1 : ℕ) : ℝ) ^ d *
            (2 : ℝ) ^ (A * rho n) ∧
          ∀ (prefixSteps : ℕ)
            (intermediate : LocatedCfg (GuardedCompiler.primitive program)), prefixSteps ≤ time →
            Computation.Trace (locatedStep (GuardedCompiler.primitive program)) prefixSteps
              (locatedInit (GuardedCompiler.primitive program)
                (Encoding.encodeCNF (reduce F))) intermediate →
            (visitedSpace intermediate : ℝ) ≤ S * ((n + F.card + 1 : ℕ) : ℝ) ^ e := by
  obtain ⟨labels, program, C, A, S, d, e, hout, hC, hA, hS, hd, he, run⟩ :=
    exact_count_eth k hk
  refine ⟨labels, program, B + C, A, S, d + q, e,
    hout, add_pos_of_nonneg_of_pos hB hC, hA, hS, by omega, he, ?_⟩
  intro n F hn hw
  obtain ⟨t, out, htrace, hcount, hans, hhalt, hdecode, hlength, ht, hs⟩ :=
    run n (reduce F) hn (reduction_width F hw)
  rw [count_preservation] at hcount hans hhalt hdecode hlength
  have hsizeN : n + (reduce F).card + 1 ≤ n + F.card + 1 := by
    have := reduction_size F
    omega
  have hsize : ((n + (reduce F).card + 1 : ℕ) : ℝ) ≤
      ((n + F.card + 1 : ℕ) : ℝ) := by exact_mod_cast hsizeN
  have hx : (1 : ℝ) ≤ ((n + F.card + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + F.card + 1 by omega)
  have hz : (1 : ℝ) ≤ (2 : ℝ) ^ (A * rho n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hA.le (rho_nonneg n))
  have ht' : (t : ℝ) ≤ C * ((n + F.card + 1 : ℕ) : ℝ) ^ d *
      (2 : ℝ) ^ (A * rho n) := by
    apply ht.trans
    gcongr
  refine ⟨t, out, htrace, hcount, hans, hhalt, hdecode, hlength, ?_, ?_, ?_⟩
  · simpa only [decide_eq_true_eq] using SAT.count_pos_iff F
  · exact add_polynomial_overhead _ _ B C _ _ d q hx hz hB hC.le (hpre n F hw) ht'
  · intro p c hp htr
    apply (hs p c hp htr).trans
    gcongr

-- Unconditional backend specialization, every input size.
theorem final_3SAT := backend_all 3 (by decide)

#print axioms count_preservation
#print axioms reduction_width
#print axioms backend_all
#print axioms add_polynomial_overhead
#print axioms total_eth
#print axioms final_3SAT

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.BusyETH
