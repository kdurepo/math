/-
Erdős–Gyárfás probe (Erdős problem 64), machine-checked finite facts.

Target (formal-conjectures, pinned commit 9097e2f, module
`FormalConjectures.ErdosProblems.«64»`):

  theorem erdos_64 :
      ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
          G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
              k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k

A counterexample is a finite graph with minimum degree at least 3 and no cycle
of length 4, 8, 16, 32, ... .  This file checks, by kernel evaluation
(`decide`, no imports, no axioms):

  `probe_four`              every graph on 4 vertices with minimum degree at
                            least 3 contains a 4-cycle (only K₄ qualifies).
  `petersen_no_four_cycle`  the Petersen graph is 3-regular and has no
                            4-cycle, so it is the first candidate to inspect.
  `petersen_eight_cycle`    it does contain the 8-cycle 0-1-2-3-4-9-7-5-0,
                            which is why the smallest 3-regular graph of girth
                            5 is not a counterexample.

The full finite search is in downloads/erdos_64_solve.py (orderly enumeration)
and downloads/erdos_probe_search.py (CEGAR on the repo's CNF solver): no
counterexample on n ≤ 15 vertices; the graph on 4 vertices is the only case
small enough to close by kernel evaluation inside a single Lean file, because
evaluating a 2^15-mask loop exceeds Lean's recursion depth.

Graphs are encoded as bit masks over the C(n,2) unordered pairs, in colex order:
the pair (i, j) with i < j has index  i*n - i*(i+1)/2 + (j - i - 1).
-/

namespace Erdos64Probe

/-- The list `[0, 1, ..., n-1]`, built from the core prelude only. -/
def rngFrom : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, k, acc => rngFrom f (k + 1) (k :: acc)

/-- The list `[n-1, ..., 1, 0]` (the order is irrelevant below). -/
def rng (n : Nat) : List Nat := rngFrom n 0 []

/-- Index of the pair `{i, j}` among the pairs of `Fin n` (`i ≠ j`). -/
def eidx (n i j : Nat) : Nat :=
  if i < j then i * n - i * (i + 1) / 2 + (j - i - 1)
  else j * n - j * (j + 1) / 2 + (i - j - 1)

/-- `true` when the mask `m` has the edge between `i` and `j` (`i ≠ j`). -/
def adj (n m i j : Nat) : Bool :=
  if i == j then false else (m / 2 ^ (eidx n i j)) % 2 == 1

/-- Number of neighbours of `v` in the graph on `n` vertices encoded by `m`. -/
def deg (n m v : Nat) : Nat :=
  (rng n).foldl (fun acc w => if adj n m v w then acc + 1 else acc) 0

/-- Every vertex of the graph encoded by `m` has degree at least `k`. -/
def minDegAtLeast (n m k : Nat) : Bool :=
  (rng n).all fun v => decide (k ≤ deg n m v)

/-- Four distinct vertices `a < b < c < d` spanning a 4-cycle, in one of the
three cyclic orders. -/
def has4 (n m : Nat) : Bool :=
  (rng n).any fun a =>
    (rng n).any fun b =>
      (rng n).any fun c =>
        (rng n).any fun d =>
          decide (a < b) && decide (b < c) && decide (c < d) &&
            ((adj n m a b && adj n m b c && adj n m c d && adj n m d a) ||
             (adj n m a b && adj n m b d && adj n m d c && adj n m c a) ||
             (adj n m a c && adj n m c b && adj n m b d && adj n m d a))

/-- Every graph on `n` vertices with minimum degree at least 3 has a 4-cycle,
i.e. no counterexample to Erdős 64 on `n` vertices when `n <= 7`. -/
def probe (n : Nat) : Bool :=
  (rng (2 ^ (n * (n - 1) / 2))).all fun m => !minDegAtLeast n m 3 || has4 n m

/-- Every graph on 4 vertices with minimum degree at least 3 has a 4-cycle. -/
theorem probe_four : probe 4 = true := by decide

/-- Edge list of the Petersen graph (smaller endpoint first). -/
def petersenEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8),
   (4, 9), (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)]

/-- Bit mask of the Petersen graph on 10 vertices. -/
def petersenMask : Nat :=
  petersenEdges.foldl (fun acc e => acc + 2 ^ (eidx 10 e.1 e.2)) 0

/-- The Petersen graph is 3-regular, so its minimum degree is 3. -/
theorem petersen_min_degree :
    minDegAtLeast 10 petersenMask 3 = true ∧
      (rng 10).all (fun v => deg 10 petersenMask v == 3) = true := by
  decide

/-- The Petersen graph has no 4-cycle. -/
theorem petersen_no_four_cycle : has4 10 petersenMask = false := by decide

/-- The Petersen graph contains the 8-cycle 0-1-2-3-4-9-7-5-0, so it is not a
counterexample to Erdős 64. -/
theorem petersen_eight_cycle :
    (adj 10 petersenMask 0 1 && adj 10 petersenMask 1 2 &&
      adj 10 petersenMask 2 3 && adj 10 petersenMask 3 4 &&
      adj 10 petersenMask 4 9 && adj 10 petersenMask 9 7 &&
      adj 10 petersenMask 7 5 && adj 10 petersenMask 5 0) = true := by
  decide

end Erdos64Probe
