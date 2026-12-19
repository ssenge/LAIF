import U02C2_Cor2
import CollListG.Model

/-!
# Interface for the lower bound of Corollary 2 in the program query model

This module defines:
* `ProgEnv`, an execution environment for `CollListG.GProg` programs specifying per-query answer laws and
  query costs, with zero-cost queries required to have input-independent answer laws.
* `ProgAdm`, the query model `U02C2.AlgModel` induced by `GProg` programs executed in a fixed environment.
* `H_LZ`, the named hypothesis recording `[4, Theorem 12]` in its exact source regime.
* `I_Lower`, the interface statement for the lower bound of Corollary 2 in the program query model.
-/

namespace U02C9

open QueryModel QueryModel.Prog CollListG U02C2

/-- An execution environment for the query interface `GQ (Fin N) (Fin M)`: for every domain size `N` and
range size `M`, `ans N M f q` is the answer law of query `q` on input `f : Fin N → Fin M`, `cost N M q` is
the number of queries to `f` charged to `q`, and zero-cost queries have input-independent answer laws. -/
structure ProgEnv where
  ans : ∀ (N M : ℕ), (Fin N → Fin M) → (q : GQ (Fin N) (Fin M)) → PMF (GR (Fin N) (Fin M) q)
  cost : ∀ (N M : ℕ), GQ (Fin N) (Fin M) → ℕ
  zero_indep : ∀ N M q, cost N M q = 0 → ∀ f g, ans N M f q = ans N M g q

/-- The query model of `GProg` programs executed in environment `E`: an output law `law` is admissible at
query budget `T` if there exists a program `p : GProg (Fin N) (Fin M) (Out N)` (independent of `f`) whose
every run has `E.cost`-total at most `T` and whose output law on each `f` equals `law f`. -/
def ProgAdm (E : ProgEnv) : AlgModel := fun N M T law =>
  ∃ p : GProg (Fin N) (Fin M) (Out N),
    CostLE (E.cost N M) p T ∧ ∀ f, law f = lawOut (E.ans N M f) p

/-- Named hypothesis for `[4, Theorem 12]`.

Source statement (`[4, Theorem 12]`):
"For any quantum algorithm, given a random function f : X → Y where |Y| = N, it needs to make
Ω(j^(2/3) N^(1/3)) quantum queries to find j 2-collisions with constant probability."

Parameters and side conditions in this formalization:
* Domain and range: `X = Fin N` of arbitrary finite size `N` and `Y = Fin M` of size `M` (`[NeZero M]`;
  denoted `N` in `[4]`), with no relation assumed between `N` and `M`.
* Asymptotic threshold: `M₀ ≤ M` for the range size `M = |Y|`.
* Collisions: `1 ≤ j` pairwise disjoint 2-collisions of a uniformly random function `f : Fin N → Fin M`,
  measured by `U02C2.succProb j law`. In `[4, Section 4.3]`, the object is at least `j` distinct
  2-collisions; pairwise disjoint colliding pairs are in particular distinct 2-collisions.
* Success probability and query bound: for every constant `p₀ > 0`, there exist `c > 0` and `M₀ : ℕ` such
  that every admissible algorithm with `p₀ ≤ succProb j law` makes at least `c * j^(2/3) * M^(1/3)` queries. -/
def H_LZ (Adm : AlgModel) : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ →
    ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
      ∀ (N M : ℕ) [NeZero M] (j T : ℕ) (law : (Fin N → Fin M) → PMF (Out N)),
        M₀ ≤ M → 1 ≤ j → Adm N M T law → p₀ ≤ succProb j law →
        c * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ T

/-- Lower-bound interface for the program query model `ProgAdm E`.
Adapted from the existential form by fixing the explicit query model `ProgAdm E` rather than quantifying
existentially over an arbitrary `AlgModel`. -/
def I_Lower (E : ProgEnv) : Prop :=
  ZeroQuery (ProgAdm E) ∧ Cor2Lower (ProgAdm E)

/-- Existential form of the lower-bound interface, matching the uninstantiated signature over `AlgModel`. -/
def I_Lower_ex : Prop :=
  ∃ Adm : AlgModel, ZeroQuery Adm ∧ Cor2Lower Adm

end U02C9
