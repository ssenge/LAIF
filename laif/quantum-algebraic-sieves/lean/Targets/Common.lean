import Mathlib
import QuantumSieve
import QuantumSieveAll

/-!
Shared definitions: cycle partitions, randomized Grover rounds (search over a
finite set with an unknown number of marked elements), and the sieve interfaces of the cited
results.  Everything here is a definition; no statement in this file needs a proof.
-/

namespace Targets

open Finset Real

/-- Number of edges of the closed walk `p` with both endpoints in `S`. -/
noncomputable def insideEdges {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (S : Finset V) : ℕ := by
  classical
  exact (p.edges.filter (fun e => decide (∀ v ∈ e, v ∈ S))).length

/-- Probability that a uniformly random subset of size `a` of an `n`-cycle with `s = a - m`
runs of consecutive elements has exactly `m` internal arcs, in the lower bound form
`C(a-1, s-1) C(n-a-1, s-1) / C(n, a)`, with `s = a - m`. -/
noncomputable def cycleP (n a m : ℕ) : ℝ :=
  (((a - 1).choose (a - m - 1) : ℕ) : ℝ) * (((n - a - 1).choose (a - m - 1) : ℕ) : ℝ)
    / ((n.choose a : ℕ) : ℝ)

/-- Probability that a uniformly random subset of size `p1 + 2 p2` of the `q p` elements covered by
a packing of `p` disjoint `q`-sets meets exactly `p0` sets in no element, `p1` sets in one element
and `p2` sets in two elements (and none in more): `p! / (p0! p1! p2!) q^{p1} C(q,2)^{p2}` over
`C(q p, p1 + 2 p2)`. -/
noncomputable def packP (q p p0 p1 p2 : ℕ) : ℝ :=
  ((p.choose p0 * (p - p0).choose p1 * q ^ p1 * (q.choose 2) ^ p2 : ℕ) : ℝ)
    / (((q * p).choose (p1 + 2 * p2) : ℕ) : ℝ)

/-- Failure probability of one randomized Grover round: the number `j` of Grover iterations is
uniform in `{0, ..., m - 1}` and the marked fraction is `sin θ ^ 2`. -/
noncomputable def roundFail (m : ℕ) (θ : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j ∈ range m, Real.cos ((2 * j + 1) * θ) ^ 2

/-- Failure probability of a schedule `ms` of independent randomized Grover rounds. -/
noncomputable def schedFail (ms : List ℕ) (θ : ℝ) : ℝ :=
  (ms.map fun m => roundFail m θ).prod

/-- Number of oracle calls of a schedule: round `i` with bound `m` makes at most `m` iterations
and one verification call. -/
def schedCalls (ms : List ℕ) : ℕ := (ms.map fun m => m + 1).sum

/-- Quantum search with an unknown number of marked elements, [3, Theorem 3 with a cutoff]:
there is a constant `C` such that for every lower bound `p` on the marked fraction there is a
schedule of at most `C / √p` Grover iterations that fails with probability at most `1/3` whenever
the marked fraction `sin θ ^ 2` is at least `p`.  Source: [3, Theorem 3] (expected time `(9/2) √(N/t)` for an unknown number `t` of marked
elements among `N`), followed by Markov's inequality. -/
def BBHT : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ ms : List ℕ, (∀ m ∈ ms, 1 ≤ m) ∧
    ((ms.sum : ℕ) : ℝ) ≤ C / Real.sqrt p ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ π / 2 → p ≤ Real.sin θ ^ 2 → schedFail ms θ ≤ 1 / 3

/-- Failure probability of the schedule `ms` when `t` of `N` elements are marked
(`sin θ ^ 2 = t / N`).  With `t = 0` it is `1`: nothing is accepted without a verified marked
element, which is the one-sided error of the algorithms. -/
noncomputable def markedFail (ms : List ℕ) (t N : ℕ) : ℝ :=
  schedFail ms (Real.arcsin (Real.sqrt ((t : ℝ) / N)))

/-- The schedule `ms` repeated `r` times (error reduction: failure probabilities multiply). -/
def rep (r : ℕ) (ms : List ℕ) : List ℕ := (List.replicate r ms).flatten

end Targets
