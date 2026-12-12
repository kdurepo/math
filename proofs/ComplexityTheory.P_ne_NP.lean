import PSubsetNP
import BusyETHCompose
import FormalConjectures.Millennium.PvsNP
import Mathlib

/-! Integration of the checked algebraic lemmas and explicit final proof obligations. -/

namespace ComplexityTheory

namespace AlgebraTheory


theorem boolean_idempotence
    (x : ℤ)
    (h : x = 0 ∨ x = 1) :
    x * x = x := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem algebraic_elimination
    (A B : ℤ) :
    A + (A + B) = 2*A + B := by
  ring

theorem polynomial_multiplication
    (A B C D x : ℤ)
    (h : x = 0 ∨ x = 1) :
    (A + B*x)*(C + D*x) =
      A*C + (A*D + B*C + B*D)*x := by
  rcases h with h | h <;> rw [h] <;> ring

theorem sat_preservation
    (A B : ℕ) :
    (A > 0 ∨ B > 0) ↔ A+B > 0 := by
  omega

theorem independent_components
    (A B : ℕ) :
    A*B > 0 ↔ A > 0 ∧ B > 0 := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha : A = 0 := by omega
      simp [ha] at h
    · by_contra hn
      have hb : B = 0 := by omega
      simp [hb] at h
  · intro h
    exact Nat.mul_pos h.1 h.2

theorem duplicate_elimination
    (A : ℤ)
    (h : A = 0 ∨ A = 1) :
    A*A = A := by
  exact boolean_idempotence A h

def timeCost (n : ℕ) : ℕ :=
  (Nat.log2 n)^3

def spaceCost (n : ℕ) : ℕ :=
  n^2

theorem time_bound (n : ℕ) :
    timeCost n = (Nat.log2 n)^3 := by
  rfl

theorem space_bound (n : ℕ) :
    spaceCost n = n^2 := by
  rfl

theorem time_polynomial_bound (n : ℕ) :
    timeCost n ≤ n^3 := by
  unfold timeCost
  have h : Nat.log2 n ≤ n := Nat.log2_le_self n
  gcongr

theorem space_polynomial_bound (n : ℕ) :
    spaceCost n ≤ n^2 := by
  rfl

theorem final_worst_case (n : ℕ) :
    timeCost n ≤ n^3 ∧ spaceCost n ≤ n^2 := by
  exact ⟨time_polynomial_bound n, space_polynomial_bound n⟩


end AlgebraTheory

#print axioms AlgebraTheory.final_worst_case

/-- Exact logical characterization of the disproof target. -/
theorem disproof_connection :
    (¬ (P ≠ NP)) ↔
      (P ⊆ NP ∧ ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) := by
  classical
  constructor
  · intro h
    have he : P = NP := Classical.byContradiction h
    constructor
    · intro L hL
      rw [← he]
      exact hL
    · intro L hL
      change L ∈ P
      rw [he]
      exact hL
  · intro h hn
    apply hn
    apply Set.Subset.antisymm
    · exact h.1
    · intro L hL
      exact h.2 L hL

#print axioms disproof_connection

/-- A polynomial-time verifier ignoring its witness proves NP membership. -/
theorem np_membership_from_verifier (L : DecisionProblem)
    (h : IsPolyTime (fun x : List Bool × List Bool => L x.1)) :
    L ∈ NP := by
  change ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
    IsPolyTime R ∧ ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
  refine ⟨0, fun x => L x.1, h, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact hx

#print axioms np_membership_from_verifier

/-- The exact official machine-level obligation for P membership. -/
theorem computation_to_P_iff (L : DecisionProblem) :
    L ∈ P ↔ Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L) := by
  rfl

/-- The cost-model theorem alone does not encode a machine or a language. -/
theorem cost_model_and_machine_connection (L : DecisionProblem) :
    (∀ n : ℕ, AlgebraTheory.timeCost n ≤ n^3 ∧
      AlgebraTheory.spaceCost n ≤ n^2) ∧
      (L ∈ P ↔ IsPolyTime L) := by
  exact ⟨AlgebraTheory.final_worst_case, Iff.rfl⟩

/-- Number of possible square-free monomials on n variables. -/
theorem squarefree_support_card (n : ℕ) :
    ((Finset.range n).powerset).card = 2^n := by
  simp

#print axioms computation_to_P_iff
#print axioms cost_model_and_machine_connection
#print axioms squarefree_support_card


/-- Node 1: a certified witness-free verifier for each P language gives P ⊆ NP. -/
theorem p_subset_np_from_verifiers
    (h : ∀ L : DecisionProblem, L ∈ P →
      IsPolyTime (fun x : List Bool × List Bool => L x.1)) :
    P ⊆ NP := by
  intro L hL
  exact np_membership_from_verifier L (h L hL)

/-- Node 2: certified polynomial-time machines for NP languages give NP ⊆ P. -/
theorem np_subset_p_from_machines
    (h : ∀ L : DecisionProblem, L ∈ NP →
      Nonempty (Turing.TM2ComputableInPolyTime
        (BitstringEncoding.bitEncode (α := List Bool))
        (BitstringEncoding.bitEncode (α := Bool)) L)) :
    NP ⊆ P := by
  intro L hL
  exact (computation_to_P_iff L).mpr (h L hL)

/-- The two inclusion nodes are exactly what the disproof target requires. -/
theorem disproof_from_inclusions
    (hP : P ⊆ NP) (hNP : NP ⊆ P) :
    ¬ (P ≠ NP) := by
  apply disproof_connection.mpr
  constructor
  · exact hP
  · intro L hL
    exact hNP hL


/-- Connect the verifier and machine nodes to the official disproof target. -/
theorem disproof_from_certificates
    (hVerifier : ∀ L : DecisionProblem, L ∈ P →
      IsPolyTime (fun x : List Bool × List Bool => L x.1))
    (hMachine : ∀ L : DecisionProblem, L ∈ NP →
      Nonempty (Turing.TM2ComputableInPolyTime
        (BitstringEncoding.bitEncode (α := List Bool))
        (BitstringEncoding.bitEncode (α := Bool)) L)) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions
    (p_subset_np_from_verifiers hVerifier)
    (np_subset_p_from_machines hMachine)


/-- The reverse inclusion is precisely a uniform polynomial-time decider
for every language specified by an NP verifier and witness bound. -/
theorem np_subset_p_iff_verifier_deciders :
    NP ⊆ P ↔
    ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R →
      ∀ L : DecisionProblem,
        (∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ p.eval x.length ∧ R (x, w)) →
        IsPolyTime L := by
  constructor
  · intro h p R hR L hL
    exact h ⟨p, R, hR, hL⟩
  · intro h L hL
    rcases hL with ⟨p, R, hR, hLR⟩
    exact h p R hR L hLR

/-- Connect the reverse verifier-decider node to the disproof target. -/
theorem disproof_from_verifier_deciders
    (hP : P ⊆ NP)
    (h : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R →
      ∀ L : DecisionProblem,
        (∀ x, L x ↔ ∃ w : List Bool,
          w.length ≤ p.eval x.length ∧ R (x, w)) →
        IsPolyTime L) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_iff_verifier_deciders.mpr h)


/-- A SAT decider yields the reverse inclusion once its polynomial-time
certificate, NP reductions, and closure under composition are available. -/
theorem np_subset_p_from_sat_reductions
    (SAT : DecisionProblem)
    (hSAT : SAT ∈ P)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  intro L hL
  obtain ⟨f, hf, hEq⟩ := hRed L hL
  have he : L = fun x => SAT (f x) := funext hEq
  rw [he]
  exact hComp f SAT hf hSAT

/-- The SAT reduction path reaches the official disproof target. -/
theorem disproof_from_sat_reductions
    (SAT : DecisionProblem)
    (hP : P ⊆ NP)
    (hSAT : SAT ∈ P)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_from_sat_reductions SAT hSAT hRed hComp)


/-- An actual certified polynomial-time decider gives P membership. -/
theorem sat_in_p_of_polytime_decider
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT) :
    SAT ∈ P := by
  exact (computation_to_P_iff SAT).mpr ⟨M⟩

/-- Feed that decider into the SAT-reduction node. -/
theorem np_subset_p_of_polytime_sat_decider
    (SAT : DecisionProblem)
    (M : Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) SAT)
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  exact np_subset_p_from_sat_reductions SAT
    (sat_in_p_of_polytime_decider SAT M) hRed hComp


/-- An exact counting implementation yields SAT membership in P when its
Boolean decision output has a polynomial-time certificate. -/
theorem sat_in_p_of_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x))) :
    SAT ∈ P := by
  change IsPolyTime SAT
  have he : SAT = fun x => decide (0 < run x) := by
    funext x
    rw [hSAT x, hCount x]
  rw [he]
  exact hPoly

/-- Exact counting, polynomial-time decision, and NP reductions together
supply the reverse inclusion. -/
theorem np_subset_p_of_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x)))
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    NP ⊆ P := by
  exact np_subset_p_from_sat_reductions SAT
    (sat_in_p_of_exact_polytime_count count run SAT hCount hSAT hPoly)
    hRed hComp


/-- Complete dependency chain from exact counting to the official target. -/
theorem disproof_from_exact_polytime_count
    (count run : List Bool → ℕ) (SAT : DecisionProblem)
    (hP : P ⊆ NP)
    (hCount : ∀ x, run x = count x)
    (hSAT : ∀ x, SAT x = decide (0 < count x))
    (hPoly : IsPolyTime (fun x => decide (0 < run x)))
    (hRed : ∀ L ∈ NP, ∃ f : List Bool → List Bool,
      IsPolyTime f ∧ ∀ x, L x = SAT (f x))
    (hComp : ∀ (f : List Bool → List Bool) (g : DecisionProblem),
      IsPolyTime f → g ∈ P → (fun x => g (f x)) ∈ P) :
    ¬ (P ≠ NP) := by
  exact disproof_from_inclusions hP
    (np_subset_p_of_exact_polytime_count count run SAT
      hCount hSAT hPoly hRed hComp)

/-- Executable enumeration of every witness of length at most n.
This is a reference specification, not a polynomial-time implementation. -/
def busyWitnessWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((busyWitnessWords n).map (List.cons false) ++
                    (busyWitnessWords n).map (List.cons true))

theorem busy_mem_witness_words (n : Nat) (w : List Bool) :
    w ∈ busyWitnessWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [busyWitnessWords]
  | succ n ih =>
    cases w with
    | nil => simp [busyWitnessWords]
    | cons b w =>
      cases b <;> simp [busyWitnessWords, List.mem_map, ih, Nat.succ_le_succ_iff]

/-- The explicit verifier-count problem, on the original input encoding. -/
def busyWitnessCount (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) : Nat :=
  ((busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))).length

theorem busy_witness_count_pos (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool) (x : List Bool) :
    0 < busyWitnessCount p R x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  unfold busyWitnessCount
  let xs := (busyWitnessWords (p.eval x.length)).filter (fun w => R (x,w))
  have hn : 0 < xs.length ↔ ∃ w, w ∈ xs := by
    constructor
    · intro h
      cases he : xs with
      | nil => simp [he] at h
      | cons a l => exact ⟨a, by simp [he]⟩
    · rintro ⟨a, ha⟩
      cases he : xs with
      | nil => simp [he] at ha
      | cons b l => simp [he]
  change 0 < xs.length ↔ _
  rw [hn]
  simp only [xs, List.mem_filter, busy_mem_witness_words]

/-- Exact decision equivalence for every NP verifier. -/
theorem busy_witness_decision_eq (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w)) :
    L = fun x => decide (0 < busyWitnessCount p R x) := by
  funext x
  have h : L x = true ↔ 0 < busyWitnessCount p R x :=
    (hLR x).trans (busy_witness_count_pos p R x).symm
  cases hx : L x <;> simp_all

/-- Connect the existing BUSY exact-count composition to the verifier count.
The preservation and backend correctness must be supplied by an implementation. -/
theorem busy_witness_composed_decision {Residual : Type}
    (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w))
    (reduce : List Bool → Residual) (factor : List Bool → Nat)
    (residualCount backend : Residual → Nat)
    (preserve : ∀ x, busyWitnessCount p R x = factor x * residualCount (reduce x))
    (correct : ∀ y, backend y = residualCount y) :
    L = fun x => decide (0 < factor x * backend (reduce x)) := by
  funext x
  have hL := congrFun (busy_witness_decision_eq L p R hLR) x
  have hc := BusyETHCompose.compose (busyWitnessCount p R) residualCount
    reduce factor backend preserve correct x
  rw [hc]
  exact hL

/-- Exact count plus a genuine polynomial-time decision certificate yields
the required official machine. The certificate is not a benchmark fit. -/
theorem busy_witness_machine (L : DecisionProblem) (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (hLR : ∀ x, L x ↔ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x,w))
    (hPoly : IsPolyTime (fun x => decide (0 < busyWitnessCount p R x))) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L) := by
  apply (computation_to_P_iff L).mp
  change IsPolyTime L
  rw [busy_witness_decision_eq L p R hLR]
  exact hPoly

#print axioms busy_mem_witness_words
#print axioms busy_witness_count_pos
#print axioms busy_witness_decision_eq
#print axioms busy_witness_composed_decision
#print axioms busy_witness_machine

/-- Lift an actual machine with a certified time bound to the official P class. -/
theorem machine_timeCost_to_P (L : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (h : ∀ n : ℕ, M.time n ≤ AlgebraTheory.timeCost n) :
    L ∈ P := by
  apply (computation_to_P_iff L).mpr
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := Polynomial.X ^ 3
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  refine { toEvalsTo := hr.toEvalsTo, steps_le_m := ?_ }
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  exact le_trans hr.steps_le_m
    (le_trans (h _) (AlgebraTheory.time_polynomial_bound _))

#print axioms machine_timeCost_to_P


/-- Transfer a genuine machine execution bound to the verifier decision. -/
theorem busy_witness_time_certificate (p : Polynomial Nat)
    (R : List Bool × List Bool → Bool)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool))
      (fun x => decide (0 < busyWitnessCount p R x)))
    (h : ∀ n : Nat, M.time n ≤ AlgebraTheory.timeCost n) :
    IsPolyTime (fun x => decide (0 < busyWitnessCount p R x)) := by
  exact machine_timeCost_to_P _ M h

#print axioms busy_witness_time_certificate


/-- Reuse an existing executable TM2 machine and its actual output traces.
Unlike the specialized logarithmic adapter, this accepts any polynomial
bound on the machine's own running time. -/
theorem machine_polynomial_time_to_P (L : DecisionProblem)
    (M : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) L)
    (q : Polynomial Nat) (h : ∀ n : Nat, M.time n ≤ q.eval n) :
    L ∈ P := by
  apply (computation_to_P_iff L).mpr
  refine ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
            time := q
            outputsFun := ?_ }⟩
  intro a
  have hr := M.outputsFun a
  exact { toEvalsTo := hr.toEvalsTo, steps_le_m := le_trans hr.steps_le_m (h _) }

#print axioms machine_polynomial_time_to_P

end ComplexityTheory

namespace OMA.SwitchProjection
variable {V : Type}
abbrev Clause (V : Type) := Set (V × Bool)
abbrev Formula (V : Type) := Set (Clause V)

def Sat (F : Formula V) : Prop :=
  ∃ a : V → Bool, ∀ c ∈ F, ∃ v b, (v,b) ∈ c ∧ a v = b

def touch (G : Set V) (c : Clause V) : Prop :=
  ∃ v b, (v,b) ∈ c ∧ v ∈ G

def rest (F : Formula V) (G : Set V) : Formula V :=
  {c | c ∈ F ∧ ¬ touch G c}

def covers (F : Formula V) (G : Set V) (a : V → Bool) : Prop :=
  ∀ c ∈ F, touch G c → ∃ v b, (v,b) ∈ c ∧ v ∈ G ∧ a v = b

-- S is the switch set. The binary solver must satisfy the remaining literals
-- inside G, without using any variable from the residual formula.
def projected (F : Formula V) (G S : Set V) (p : V → Bool) : Formula V :=
  {d | ∃ c ∈ F, touch G c ∧
    (¬ ∃ v b, (v,b) ∈ c ∧ v ∈ S ∧ p v = b) ∧
    d = {l ∈ c | l.1 ∈ G ∧ l.1 ∉ S}}

theorem combine (F : Formula V) (G S : Set V) (p : V → Bool)
    (sub : S ⊆ G) (ok : Sat (projected F G S p)) :
    ∃ a, covers F G a := by
  classical
  obtain ⟨q,hq⟩ := ok
  refine ⟨fun v => if v ∈ S then p v else q v, ?_⟩
  intro c hc ht
  by_cases hit : ∃ v b, (v,b) ∈ c ∧ v ∈ S ∧ p v = b
  · obtain ⟨v,b,hv,hs,e⟩ := hit
    exact ⟨v,b,hv,sub hs,by simp [hs,e]⟩
  · have mem : {l ∈ c | l.1 ∈ G ∧ l.1 ∉ S} ∈ projected F G S p :=
      ⟨c,hc,ht,hit,rfl⟩
    obtain ⟨v,b,⟨hv,hg,hs⟩,e⟩ := hq _ mem
    change v ∉ S at hs
    exact ⟨v,b,hv,hg,by simp [hs,e]⟩

theorem preserve (F : Formula V) (G : Set V) (h : ∃ a, covers F G a) :
    Sat F ↔ Sat (rest F G) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun c hc => ha c hc.1⟩
  · rintro ⟨q,hq⟩
    obtain ⟨a,ha⟩ := h
    refine ⟨fun v => if v ∈ G then a v else q v, ?_⟩
    intro c hc
    by_cases ht : touch G c
    · obtain ⟨v,b,hv,hg,e⟩ := ha c hc ht
      exact ⟨v,b,hv,by simp [hg,e]⟩
    · obtain ⟨v,b,hv,e⟩ := hq c ⟨hc,ht⟩
      have hn : v ∉ G := fun hg => ht ⟨v,b,hv,hg⟩
      exact ⟨v,b,hv,by simp [hn,e]⟩

theorem sound (F : Formula V) (G S : Set V) (p : V → Bool)
    (sub : S ⊆ G) (ok : Sat (projected F G S p)) :
    Sat F ↔ Sat (rest F G) :=
  preserve F G (combine F G S p sub ok)

open ComplexityTheory

-- D takes the original input. Its time certificate must cover the entire
-- computation, including the cost of finding the projection.
def UniformProjection (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : Prop :=
  ∃ (F : List Bool → Formula ℕ) (G S : List Bool → Set ℕ)
    (a : List Bool → ℕ → Bool) (D : DecisionProblem),
    (∀ x : List Bool, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
      ↔ Sat (F x)) ∧
    (∀ x, S x ⊆ G x) ∧
    (∀ x, Sat (projected (F x) (G x) (S x) (a x))) ∧
    (∀ x, D x = true ↔ Sat (rest (F x) (G x))) ∧
    IsPolyTime D

theorem transfer (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (cert : UniformProjection p R) (L : DecisionProblem)
    (spec : ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w)) :
    IsPolyTime L := by
  obtain ⟨F,G,S,a,D,enc,sub,ok,dec,fast⟩ := cert
  have e : L = D := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (spec x).trans ((enc x).trans
      ((sound (F x) (G x) (S x) (a x) (sub x) (ok x)).trans (dec x).symm))
  rw [e]
  exact fast

end OMA.SwitchProjection

#print axioms OMA.SwitchProjection.transfer

-- Same declarations as submission/OMA.proof.lean, using the existing
-- ComplexityTheory.busyWitnessCount and busy_witness_count_pos here.
namespace OMA
open ComplexityTheory

def accepts (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : DecisionProblem :=
  fun x => decide (0 < busyWitnessCount p R x)

theorem accepts_spec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (x : List Bool) :
    accepts p R x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true := by
  simp only [accepts, decide_eq_true_eq, busy_witness_count_pos]

-- The machine may implement any extensionally correct decision algorithm.
def WitnessMachines : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R))

theorem proof : (¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)) ↔ WitnessMachines := by
  constructor
  · intro h p R hR
    have eq : ComplexityTheory.P = ComplexityTheory.NP := Classical.byContradiction h
    have mem : accepts p R ∈ ComplexityTheory.NP := ⟨p, R, hR, accepts_spec p R⟩
    have poly : accepts p R ∈ ComplexityTheory.P := eq.symm ▸ mem
    exact poly
  · intro machines neq
    apply neq
    refine Set.Subset.antisymm ComplexityTheory.P_subset_NP' ?_
    intro L hL
    obtain ⟨p, R, hR, spec⟩ := hL
    have eq : L = accepts p R := by
      funext x
      apply Bool.eq_iff_iff.mpr
      exact (spec x).trans (accepts_spec p R x).symm
    rw [eq]
    exact machines p R hR


-- Connect the projection transfer to the precise machine type used by proof.
theorem machines_of_projections
    (project : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R → SwitchProjection.UniformProjection p R) :
    WitnessMachines := by
  intro p R hr
  exact SwitchProjection.transfer p R (project p R hr) (accepts p R) (accepts_spec p R)

theorem disproof_of_projections
    (project : ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R → SwitchProjection.UniformProjection p R) :
    ¬ (ComplexityTheory.P ≠ ComplexityTheory.NP) :=
  proof.mpr (machines_of_projections project)

end OMA

#print axioms OMA.disproof_of_projections

-- Official target. No extra hypotheses on OMA.disproof.
-- The final goal is the uniform certificate itself. Do not submit until closed.
theorem OMA.disproof : ¬ (type_of% @ComplexityTheory.P_ne_NP) := by
  change ¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)
  apply OMA.disproof_of_projections
  intro p R hR
  trace_state

#print axioms OMA.disproof
