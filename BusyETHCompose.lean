import Std

namespace BusyETHCompose

/-- Abstract exact counting composition; no assumed ETH theorem is asserted. -/
theorem compose {Input Residual : Type}
    (count : Input → Nat) (residualCount : Residual → Nat)
    (reduce : Input → Residual) (factor : Input → Nat)
    (backend : Residual → Nat)
    (preserve : ∀ x, count x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y)
    (x : Input) :
    factor x * backend (reduce x) = count x := by
  rw [correct, ← preserve]

theorem decision {Input Residual : Type}
    (count : Input → Nat) (residualCount : Residual → Nat)
    (reduce : Input → Residual) (factor : Input → Nat)
    (backend : Residual → Nat)
    (preserve : ∀ x, count x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y)
    (x : Input) :
    0 < factor x * backend (reduce x) ↔ 0 < count x := by
  rw [compose count residualCount reduce factor backend preserve correct x]

#print axioms compose
#print axioms decision
end BusyETHCompose
