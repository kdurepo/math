
namespace StructuralPNP

/-- Candidate slots times a per-candidate budget, not machine execution time. -/
def handVerificationCharge (F : LCFormula) (k : Nat) : Nat :=
  lcSlots (lcOutput F) * lcWeight F ^ k

/-- Integer form of b ≤ c log₂ L, avoiding real logarithms. -/
theorem hand_polynomial_slots (F : LCFormula) (b c : Nat)
    (hsmall : lcSmall b F = true)
    (hlog : 2^b ≤ lcWeight F ^ c) :
    lcSlots (lcOutput F) ≤ lcWeight F ^ (1+c) := by
  calc
    lcSlots (lcOutput F) ≤ lcWeight F * 2^b :=
      lc_output_slots F b hsmall
    _ ≤ lcWeight F * lcWeight F ^ c :=
      Nat.mul_le_mul_left _ hlog
    _ = lcWeight F ^ (1+c) := by rw [pow_add, pow_one]

theorem hand_polynomial_verification_charge (F : LCFormula) (b c k : Nat)
    (hsmall : lcSmall b F = true)
    (hlog : 2^b ≤ lcWeight F ^ c) :
    handVerificationCharge F k ≤ lcWeight F ^ (1+c+k) := by
  unfold handVerificationCharge
  calc
    lcSlots (lcOutput F) * lcWeight F ^ k ≤
        lcWeight F ^ (1+c) * lcWeight F ^ k :=
      Nat.mul_le_mul_right _ (hand_polynomial_slots F b c hsmall hlog)
    _ = lcWeight F ^ (1+c+k) :=
      (pow_add (lcWeight F) (1+c) k).symm

theorem hand_exact_and_polynomial_charge (F : LCFormula) (b c k : Nat)
    (hsmall : lcSmall b F = true)
    (hlog : 2^b ≤ lcWeight F ^ c) :
    ((∀ G ∈ lcOutput F, lcSat G) ↔ lcSat F) ∧
    lcMass (lcOutput F) ≤ lcWeight F ∧
    handVerificationCharge F k ≤ lcWeight F ^ (1+c+k) :=
  ⟨lc_output_exact F, lc_output_mass F,
    hand_polynomial_verification_charge F b c k hsmall hlog⟩

/-- A single exponent for all inputs requires a uniform size certificate. -/
theorem hand_uniform_charge (c k : Nat)
    (h : ∀ F : LCFormula, ∃ b : Nat,
      lcSmall b F = true ∧ 2^b ≤ lcWeight F ^ c) :
    ∀ F : LCFormula, handVerificationCharge F k ≤ lcWeight F ^ (1+c+k) := by
  intro F
  obtain ⟨b,hs,hl⟩ := h F
  exact hand_polynomial_verification_charge F b c k hs hl

#print axioms hand_polynomial_slots
#print axioms hand_polynomial_verification_charge
#print axioms hand_exact_and_polynomial_charge
#print axioms hand_uniform_charge
end StructuralPNP
