import Mathlib
import MlweC
import MlweG
import U11M4_Main
/-!
# Interface for Theorem 5(a) and Corollary 6 in the iteration world

`I_Prop22Fl Red Good C1 Ce` is the one-round statement of the iteration in the shape consumed by
`U11M4.iterCore_pointwise`: for every index `i` (a lattice together with a solver), the statement
`Good c P i r` is monotone in the radius, holds at some radius, propagates through each round at a
radius `r ≥ q`, and `Good` at every index at the radius `F` gives the reduction `Red c P F`.
-/
open Real MlweC MlweE MlweH

namespace U11N10

/-- The one-round statement in the shape of `U11M4.iterCore_pointwise` (monotonicity, initial
radius, one round at radius `r ≥ q`, link to the reduction). Written with the real types of the
project; the design catalogue gives it without the binders `ι`, `C1`, `Ce`. -/
def I_Prop22Fl {ι : ℕ → Par → Type} (Red : ℕ → Par → ℝ → Prop)
    (Good : ∀ c P, ι c P → ℝ → Prop) (C1 Ce : ℝ) : Prop :=
  (∀ c P i r r', Cond c P → 0 < r → r ≤ r' → Good c P i r → Good c P i r') ∧
  (∀ c P i, Cond c P → ∃ r0, 0 < r0 ∧ Good c P i r0) ∧
  (∀ c P i r, Cond c P → (P.q : ℝ) ≤ r →
      1 / sw C1 (kappa Ce P) P (r / P.q) ≤ r / sqrt 2 →
      Good c P i r → Good c P i (1 / sw C1 (kappa Ce P) P (r / P.q))) ∧
  (∀ c P F, Cond c P → (∀ i, Good c P i F) → Red c P F)

/-- The first three clauses of `I_Prop22Fl` (everything except the link to the reduction). -/
def I_Step {ι : ℕ → Par → Type} (Good : ∀ c P, ι c P → ℝ → Prop) (C1 Ce : ℝ) : Prop :=
  (∀ c P i r r', Cond c P → 0 < r → r ≤ r' → Good c P i r → Good c P i r') ∧
  (∀ c P i, Cond c P → ∃ r0, 0 < r0 ∧ Good c P i r0) ∧
  (∀ c P i r, Cond c P → (P.q : ℝ) ≤ r →
      1 / sw C1 (kappa Ce P) P (r / P.q) ≤ r / sqrt 2 →
      Good c P i r → Good c P i (1 / sw C1 (kappa Ce P) P (r / P.q)))

/-- The world predicate: under the standing conditions, for every index some radius `r ≤ F`
with `r > 0` has the property `Good`. -/
def RedRW {ι : ℕ → Par → Type} (Good : ∀ c P, ι c P → ℝ → Prop) (c : ℕ) (P : Par) (F : ℝ) :
    Prop :=
  Cond c P → ∀ i, ∃ r, 0 < r ∧ r ≤ F ∧ Good c P i r

end U11N10
