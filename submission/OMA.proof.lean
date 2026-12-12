import PSubsetNP
import Mathlib
import SATResearch

/- A characterization of P = NP for the Formal Conjectures definitions.
   OMA.proof is an equivalence. Neither implication supplies its own premise.
   Compile with the pinned PSubsetNP certificate as in oma-proof.yml. -/

namespace OMA
open ComplexityTheory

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
      cases b <;> simp [busyWitnessWords, List.mem_map, ih]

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
      | cons a l => exact ⟨a, by simp⟩
    · rintro ⟨a, ha⟩
      cases he : xs with
      | nil => simp [he] at ha
      | cons b l => simp
  change 0 < xs.length ↔ _
  rw [hn]
  simp only [xs, List.mem_filter, busy_mem_witness_words]


-- Enumerating all candidates is expensive even if the language is easy.
theorem enumeration_size (n : ℕ) :
    (busyWitnessWords n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [busyWitnessWords, List.length_cons, List.length_append, List.length_map]
    rw [pow_succ 2 (n+1)]
    omega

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

/- A direct, unconditional bound on the list enumerator. It does not bound
   every implementation of the same decision function. -/
theorem explicitEnumerationBarrier (C d : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, C * n^d < (busyWitnessWords n).length := by
  filter_upwards [Cut.dominates C d] with n h
  have e := enumeration_size n
  rw [pow_succ] at e
  omega

-- For each x, a Boolean gate is necessary for acceptance. A bounded witness
-- for the residual predicate must exist whenever that gate is true.
theorem gatedMachine (p : Polynomial ℕ) (gate : DecisionProblem)
    (fast : IsPolyTime gate) (test : List Bool × List Bool → Bool)
    (live : ∀ x, gate x = true → ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ test (x,w) = true) :
    IsPolyTime (accepts p (fun z => gate z.1 && test z)) := by
  have eq : accepts p (fun z => gate z.1 && test z) = gate := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [accepts_spec]
    constructor
    · rintro ⟨w, _, hw⟩
      exact (Bool.and_eq_true_iff.mp hw).1
    · intro hx
      obtain ⟨w, hw, ht⟩ := live x hx
      exact ⟨w, hw, Bool.and_eq_true_iff.mpr ⟨hx, ht⟩⟩
  rw [eq]
  exact fast

-- Concrete residual test: the witness must equal the input.
theorem copyWitness (gate : DecisionProblem) (fast : IsPolyTime gate) :
    IsPolyTime (accepts Polynomial.X
      (fun z => gate z.1 && decide (z.2 = z.1))) := by
  apply gatedMachine Polynomial.X gate fast (fun z => decide (z.2 = z.1))
  intro x _
  exact ⟨x, by simp, by simp⟩

-- Transfer an actual decision machine through a faithful block encoding.
theorem projectedMachine {V I : Type} (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (scope : I → Set V) (shared : Set V)
    (overlap : ∀ i j v, v ∈ scope i → v ∈ scope j → v ∉ shared → i = j)
    (ok : List Bool → I → (V → Bool) → Prop)
    (locality : ∀ x i a b, Set.EqOn a b (scope i) → ok x i a → ok x i b)
    (encode : ∀ x, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x,w) = true)
      ↔ ∃ a, ∀ i, ok x i a)
    (D : DecisionProblem) (fast : IsPolyTime D)
    (correct : ∀ x, D x = true ↔ ∃ s : V → Bool,
      ∀ i, ∃ a, Set.EqOn a s shared ∧ ok x i a) :
    IsPolyTime (accepts p R) := by
  have eq : accepts p R = D := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (accepts_spec p R x).trans ((encode x).trans
      ((Projection.glue scope shared overlap (ok x) (locality x)).trans (correct x).symm))
  rw [eq]
  exact fast

#print axioms OMA.explicitEnumerationBarrier
#print axioms OMA.gatedMachine
#print axioms OMA.copyWitness
#print axioms OMA.projectedMachine
#print axioms OMA.enumeration_size
#print axioms OMA.accepts_spec
#print axioms OMA.proof

/- Query model at one fixed x. The tree must work for every response table.
   It cannot inspect verifier code. No machine-time lower bound follows. -/
namespace Query
abbrev Word := List Bool

inductive Tree where
  | stop : Bool → Tree
  | ask : Word → Tree → Tree → Tree

def run (f : Word → Bool) : Tree → Bool
  | .stop b => b
  | .ask w yes no => if f w then run f yes else run f no

def path (f : Word → Bool) : Tree → List Word
  | .stop _ => []
  | .ask w yes no => w :: (if f w then path f yes else path f no)

def scan : List Word → Tree
  | [] => .stop false
  | w :: ws => .ask w (.stop true) (scan ws)

theorem scanSpec (f : Word → Bool) (ws : List Word) :
    run f (scan ws) = true ↔ ∃ w ∈ ws, f w = true := by
  induction ws with
  | nil => simp [run,scan]
  | cons w ws ih => cases e : f w <;> simp [scan,run,e,ih]

theorem scanDecides (p : Polynomial ℕ) (R : Word × Word → Bool) (x : Word) :
    run (fun w => R (x,w)) (scan (busyWitnessWords (p.eval x.length))) = accepts p R x := by
  apply Bool.eq_iff_iff.mpr
  simp only [scanSpec, busy_mem_witness_words, accepts_spec]

theorem scanUpper (f : Word → Bool) (ws : List Word) :
    (path f (scan ws)).length ≤ ws.length := by
  induction ws with
  | nil => simp [scan,path]
  | cons w ws ih => cases e : f w <;> simp [scan,path,e,ih]

theorem agree (t : Tree) (f g : Word → Bool)
    (h : ∀ w ∈ path f t, f w = g w) : run f t = run g t := by
  induction t with
  | stop b => rfl
  | ask w a b ia ib =>
    have e := h w (by simp [path])
    simp only [run, ← e]
    cases v : f w
    · exact ib (fun u hu => h u (by simp [path,v,hu]))
    · exact ia (fun u hu => h u (by simp [path,v,hu]))

theorem uniqueWords (n : ℕ) : (busyWitnessWords n).Nodup := by
  induction n with
  | zero => simp [busyWitnessWords]
  | succ n ih =>
    rw [busyWitnessWords,List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨ih.map (by simp [Function.Injective]),
      ih.map (by simp [Function.Injective]), ?_⟩⟩
    simp [List.mem_map]

def correct (n : ℕ) (t : Tree) : Prop :=
  ∀ f : Word → Bool, run f t = true ↔ ∃ w, w.length ≤ n ∧ f w = true

theorem lower (n : ℕ) (t : Tree) (h : correct n t) :
    2^(n+1) ≤ (path (fun _ => false) t).length + 1 := by
  have sub : busyWitnessWords n ⊆ path (fun _ => false) t := by
    intro w hw
    by_contra miss
    let g := fun u : Word => decide (u = w)
    have same := agree t (fun _ => false) g (by
      intro u hu
      have ne : u ≠ w := by rintro rfl; contradiction
      simp [g,ne])
    have yes := (h g).mpr ⟨w,(busy_mem_witness_words n w).mp hw,by simp [g]⟩
    rw [← same] at yes
    obtain ⟨_,_,bad⟩ := (h _).mp yes
    contradiction
  rw [← enumeration_size n]
  exact Nat.add_le_add_right ((uniqueWords n).subperm sub).length_le 1

theorem tight (n k : ℕ) :
    (∃ t, correct n t ∧ ∀ f, (path f t).length ≤ k) ↔ 2^(n+1) ≤ k+1 := by
  constructor
  · rintro ⟨t,h,b⟩
    exact (lower n t h).trans (Nat.add_le_add_right (b _) 1)
  · intro h
    refine ⟨scan (busyWitnessWords n), ?_, ?_⟩
    · intro f
      simp only [scanSpec,busy_mem_witness_words]
    · intro f
      have a := scanUpper f (busyWitnessWords n)
      have b := enumeration_size n
      omega

-- An input-specific cover may depend on the verifier's structure.
-- A positive candidate must have a positive representative. Negative
-- candidates need not preserve their values.
def Covers (n : ℕ) (f : Word → Bool) (reps : List Word) : Prop :=
  (∀ r ∈ reps, r.length ≤ n) ∧
  (∀ w : Word, w.length ≤ n → f w = true → ∃ r ∈ reps, f r = true)

theorem coverDecides (p : Polynomial ℕ) (R : Word × Word → Bool)
    (x : Word) (reps : List Word)
    (h : Covers (p.eval x.length) (fun w => R (x,w)) reps) :
    run (fun w => R (x,w)) (scan reps) = accepts p R x ∧
      (path (fun w => R (x,w)) (scan reps)).length ≤ reps.length := by
  refine ⟨Bool.eq_iff_iff.mpr ?_, scanUpper _ _⟩
  rw [scanSpec, accepts_spec]
  constructor
  · rintro ⟨r,hr,yes⟩
    exact ⟨r,h.1 r hr,yes⟩
  · rintro ⟨w,hw,yes⟩
    exact h.2 w hw yes

-- A concrete construction when the verifier sees only a prefix of the witness.
theorem prefixCover (n k : ℕ) (f : Word → Bool)
    (h : ∀ w : Word, w.length ≤ n → f w = f (w.take k)) :
    Covers n f (busyWitnessWords (min n k)) := by
  constructor
  · intro r hr
    exact ((busy_mem_witness_words _ _).mp hr).trans (min_le_left _ _)
  · intro w hw yes
    refine ⟨w.take k, (busy_mem_witness_words _ _).mpr ?_, (h w hw).symm.trans yes⟩
    simp only [List.length_take]
    omega

theorem prefixBudget (p : Polynomial ℕ) (R : Word × Word → Bool)
    (x : Word) (k d : ℕ)
    (h : ∀ w : Word, w.length ≤ p.eval x.length → R (x,w) = R (x,w.take k))
    (hk : 2^(k+1) ≤ (x.length+2)^d) :
    ∃ t, run (fun w => R (x,w)) t = accepts p R x ∧
      (path (fun w => R (x,w)) t).length < (x.length+2)^d := by
  let n := p.eval x.length
  obtain ⟨eq,hb⟩ := coverDecides p R x _ (prefixCover n k _ h)
  refine ⟨_,eq,?_⟩
  have le : 2^(min n k + 1) ≤ (x.length+2)^d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (min_le_right n k))).trans hk
  have hs := enumeration_size (min n k)
  omega

-- A short universal cover exists extensionally. Building it is the issue.
def pick (f : Word → Bool) : List Word → Option Word
  | [] => none
  | w :: ws => if f w then some w else pick f ws

theorem pickSpec (f : Word → Bool) (ws : List Word) :
    (∀ w ∈ (pick f ws).toList, w ∈ ws ∧ f w = true) ∧
    ((∃ w ∈ ws, f w = true) → ∃ r ∈ (pick f ws).toList, f r = true) := by
  induction ws with
  | nil => simp [pick]
  | cons w ws ih =>
    cases e : f w
    · simp only [pick,e, Bool.false_eq_true, if_false]
      constructor
      · intro r hr
        exact ⟨List.mem_cons_of_mem _ (ih.1 r hr).1, (ih.1 r hr).2⟩
      · rintro ⟨r,hr,yes⟩
        rcases List.mem_cons.mp hr with rfl | mem
        · simp [e] at yes
        · exact ih.2 ⟨r,mem,yes⟩
    · simp [pick,e]

theorem compress (n : ℕ) (f : Word → Bool) (ws : List Word)
    (h : Covers n f ws) :
    Covers n f (pick f ws).toList ∧ (pick f ws).toList.length ≤ 1 := by
  have s := pickSpec f ws
  refine ⟨⟨fun r hr => h.1 r (s.1 r hr).1,
    fun w hw yes => s.2 (h.2 w hw yes)⟩, ?_⟩
  cases pick f ws <;> simp

theorem oneRepresentative (n : ℕ) (f : Word → Bool) :
    Covers n f (pick f (busyWitnessWords n)).toList ∧
    (pick f (busyWitnessWords n)).toList.length ≤ 1 := by
  apply compress
  exact ⟨fun r hr => (busy_mem_witness_words n r).mp hr,
    fun w hw yes => ⟨w,(busy_mem_witness_words n w).mpr hw,yes⟩⟩

theorem copyBarrier (x : Word) (k : ℕ) (hk : k < x.length) :
    Covers x.length (fun w => decide (w = x)) [x] ∧
    ¬ Covers x.length (fun w => decide (w = x)) (busyWitnessWords k) := by
  constructor
  · exact ⟨by simp, fun _ _ _ => ⟨x,by simp,by simp⟩⟩
  · intro h
    obtain ⟨r,mem,eq⟩ := h.2 x le_rfl (by simp)
    have e : r = x := of_decide_eq_true eq
    subst r
    exact (Nat.not_le.mpr hk) ((busy_mem_witness_words k x).mp mem)

-- Number of verifier calls during the search, excluding list construction.
def calls (f : Word → Bool) : List Word → ℕ
  | [] => 0
  | w :: ws => if f w then 1 else calls f ws + 1

theorem buildCost (n : ℕ) :
    calls (fun _ => false) (busyWitnessWords n) + 1 = 2^(n+1) := by
  have all : ∀ ws, calls (fun _ => false) ws = ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [calls,ih]
  rw [all, enumeration_size]

end Query
#print axioms OMA.Query.pickSpec
#print axioms OMA.Query.compress
#print axioms OMA.Query.oneRepresentative
#print axioms OMA.Query.copyBarrier
#print axioms OMA.Query.buildCost
#print axioms OMA.Query.scanSpec
#print axioms OMA.Query.scanDecides
#print axioms OMA.Query.scanUpper
#print axioms OMA.Query.agree
#print axioms OMA.Query.uniqueWords
#print axioms OMA.Query.lower
#print axioms OMA.Query.tight
#print axioms OMA.Query.coverDecides
#print axioms OMA.Query.prefixCover
#print axioms OMA.Query.prefixBudget
namespace Local
open Turing

-- A local obligation for every configuration covered by the invariant.
def Budget {σ : Type} (step : σ → Option σ) (start goal : σ) (m : ℕ) : Prop :=
  ∃ inv : σ → ℕ → Prop, inv start m ∧
    ∀ s k, inv s k → s = goal ∨
      ∃ t j, step s = some t ∧ j < k ∧ inv t j

theorem budget_iff {σ : Type} (step : σ → Option σ) (start goal : σ) (m : ℕ) :
    Budget step start goal m ↔
    Nonempty (StateTransition.EvalsToInTime step start (some goal) m) := by
  let f : Option σ → Option σ := flip bind step
  constructor
  · rintro ⟨inv,h0,h⟩
    have reach : ∀ k s, inv s k → ∃ i ≤ k, f^[i] (some s) = some goal := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro s hs
        rcases h s k hs with rfl | ⟨t,j,e,ltj,ht⟩
        · exact ⟨0,Nat.zero_le _,rfl⟩
        obtain ⟨i,hi,eq⟩ := ih j ltj t ht
        refine ⟨i+1,by omega,?_⟩
        rw [Function.iterate_succ_apply, show f (some s) = some t from e]
        exact eq
    obtain ⟨i,le,eq⟩ := reach m start h0
    exact ⟨⟨⟨i,eq⟩,le⟩⟩
  · rintro ⟨r⟩
    refine ⟨fun s k => ∃ i ≤ k, f^[i] (some s) = some goal,
      ⟨r.steps,r.steps_le_m,r.evals_in_steps⟩, ?_⟩
    rintro s k ⟨i,le,eq⟩
    cases i with
    | zero => exact Or.inl (Option.some.inj eq)
    | succ i =>
      rw [Function.iterate_succ_apply] at eq
      cases e : step s with
      | none =>
        have hn : f^[i] none = none := Function.iterate_fixed (show f none = none from rfl) i
        rw [show f (some s) = none from e,hn] at eq
        contradiction
      | some t =>
        rw [show f (some s) = some t from e] at eq
        exact Or.inr ⟨t,i,rfl,by omega,i,le_rfl,eq⟩

def Certificate {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (D : α → β) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ x,
    Budget M.tm.step (initList M.tm ((ea x).map M.inputAlphabet.invFun))
      (haltList M.tm ((eb (D x)).map M.outputAlphabet.invFun)) (q.eval (ea x).length)

theorem certificate_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (D : α → β) :
    Certificate ea eb D ↔ Nonempty (TM2ComputableInPolyTime ea eb D) := by
  constructor
  · rintro ⟨M,q,h⟩
    exact ⟨⟨M,q,fun x => Classical.choice ((budget_iff ..).mp (h x))⟩⟩
  · rintro ⟨M⟩
    exact ⟨M.toTM2ComputableAux,M.time,fun x => (budget_iff ..).mpr ⟨M.outputsFun x⟩⟩
end Local

-- M and q must be fixed for the verifier before the input x is supplied.
def LocalMachines : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R)

theorem local_iff_witness : LocalMachines ↔ WitnessMachines := by
  constructor
  · intro h p R hr
    exact (Local.certificate_iff ..).mp (h p R hr)
  · intro h p R hr
    exact (Local.certificate_iff ..).mpr (h p R hr)

theorem local_target : (¬ (ComplexityTheory.P ≠ ComplexityTheory.NP)) ↔ LocalMachines :=
  proof.trans local_iff_witness.symm

-- Instantiation for witness equality with an existing polynomial gate.
theorem local_copy (gate : DecisionProblem) (fast : IsPolyTime gate) :
    Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool))
      (accepts Polynomial.X (fun z => gate z.1 && decide (z.2 = z.1))) :=
  (Local.certificate_iff ..).mpr (copyWitness gate fast)

#print axioms OMA.Local.budget_iff
#print axioms OMA.Local.certificate_iff
#print axioms OMA.local_iff_witness
#print axioms OMA.local_target
#print axioms OMA.local_copy
end OMA

namespace OMA
open ComplexityTheory Turing

-- The reference scan specifies only the required bit. M may use any algorithm.
-- A single verifier must defeat every machine and every polynomial clock.
theorem separation_iff :
    (ComplexityTheory.P ≠ ComplexityTheory.NP) ↔
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
      ∀ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∃ x : List Bool,
        ¬ Local.Budget M.tm.step
          (initList M.tm ((BitstringEncoding.bitEncode x).map M.inputAlphabet.invFun))
          (haltList M.tm ((BitstringEncoding.bitEncode
            (Query.run (fun w => R (x,w)) (Query.scan (busyWitnessWords (p.eval x.length))))).map
              M.outputAlphabet.invFun))
          (q.eval (BitstringEncoding.bitEncode x).length) := by
  simp only [Query.scanDecides]
  constructor
  · intro sep
    by_contra missing
    apply (local_target.mpr ?_) sep
    intro p R hr
    by_contra absent
    apply missing
    refine ⟨p,R,hr,?_⟩
    intro M q
    by_contra allGood
    apply absent
    exact ⟨M,q,fun x => Classical.byContradiction (fun h => allGood ⟨x,h⟩)⟩
  · rintro ⟨p,R,hr,fail⟩ eq
    obtain ⟨M,q,ok⟩ := local_target.mp (fun sep => sep eq) p R hr
    obtain ⟨x,bad⟩ := fail M q
    exact bad (ok x)

#print axioms OMA.separation_iff
end OMA

namespace OMA.Diagonal
open ComplexityTheory

-- At input length i, flip the i-th candidate's output on that input.
def flipAt (D : ℕ → DecisionProblem) : DecisionProblem :=
  fun x => !(D x.length x)

theorem misses (D : ℕ → DecisionProblem) (i : ℕ) :
    flipAt D (List.replicate i false) ≠ D i (List.replicate i false) := by
  simp only [flipAt,List.length_replicate]
  cases D i (List.replicate i false) <;> decide

theorem outside (D : ℕ → DecisionProblem)
    (covers : ∀ L : DecisionProblem, L ∈ ComplexityTheory.P → ∃ i, D i = L) :
    flipAt D ∉ ComplexityTheory.P := by
  intro h
  obtain ⟨i,e⟩ := covers _ h
  exact misses D i (congrFun e.symm _)

-- Fix one verifier before considering any decider. The disagreement input
-- may depend on the decider. No index or constraint on its length is needed.
theorem via_certificates
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (fast : IsPolyTime R)
    (miss : ∀ D : DecisionProblem, D ∈ ComplexityTheory.P →
      ∃ x : List Bool, D x ≠ accepts p R x) :
    ComplexityTheory.P ≠ ComplexityTheory.NP := by
  apply OMA.separation_iff.mpr
  refine ⟨p, R, fast, ?_⟩
  intro M q
  simp only [Query.scanDecides]
  by_contra allGood
  have cert : Local.Certificate (BitstringEncoding.bitEncode (α := List Bool))
      (BitstringEncoding.bitEncode (α := Bool)) (accepts p R) :=
    ⟨M, q, fun x => Classical.byContradiction (fun bad => allGood ⟨x, bad⟩)⟩
  obtain ⟨x, wrong⟩ := miss (accepts p R) ((Local.certificate_iff ..).mp cert)
  exact wrong rfl

-- Full traces with at least one bit per clock tick cannot cover even
-- the rejecting clock p+1. This says nothing about succinct certificates.
theorem full_trace_obstruction (p : Polynomial ℕ)
    (clock : ℕ → Polynomial ℕ) (out : ℕ → DecisionProblem)
    (delays : ∀ q : Polynomial ℕ, ∃ i, clock i = q ∧ ∀ x, out i x = false)
    (R : List Bool × List Bool → Bool)
    (ticks : ∀ x w : List Bool, R (x,w) = true →
      (clock x.length).eval x.length ≤ w.length) :
    ∃ x : List Bool, out x.length x = false ∧ accepts p R x = false := by
  obtain ⟨i,hi,no⟩ := delays (p + 1)
  let x : List Bool := List.replicate i false
  have len : x.length = i := by simp [x]
  refine ⟨x,by rw [len]; exact no x, Bool.eq_false_iff.mpr ?_⟩
  intro yes
  obtain ⟨w,b,h⟩ := (accepts_spec p R x).mp yes
  have t := ticks x w h
  rw [len,hi,Polynomial.eval_add,Polynomial.eval_one] at t
  rw [len] at b
  omega

#print axioms OMA.Diagonal.misses
#print axioms OMA.Diagonal.outside
#print axioms OMA.Diagonal.via_certificates
#print axioms OMA.Diagonal.full_trace_obstruction
end OMA.Diagonal
