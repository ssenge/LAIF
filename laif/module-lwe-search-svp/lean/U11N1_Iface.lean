import Mathlib
import MlweJ
import U11M3_Dg

/-!
# Nearest-plane interface

Specification `I_NP` of a nearest-plane rounding map for a basis `b : Fin d → En n`:
range in the lattice `MlweJ.lat b`, translation equivariance by lattice vectors, and exact
recovery of any lattice vector within half of every orthogonalized basis norm.
-/

open MeasureTheory

namespace U11N1

/-- Ambient Euclidean space of dimension `n` (`En n` is `MlweJ.E n`). -/
abbrev En (n : ℕ) := U11M3.En n

/-- Nearest-plane specification for a basis `b : Fin d → En n` and a map `np : En n → En n`:
range in `MlweJ.lat b`, translation equivariance under lattice shifts, and exact recovery of
any lattice vector `x` whenever `‖t - x‖ < (1 / 2) * ‖b~_i‖` for every orthogonalized vector
`b~_i`. -/
def I_NP {n d : ℕ} (b : Fin d → En n) (np : En n → En n) : Prop :=
  (∀ t, np t ∈ MlweJ.lat b) ∧ (∀ t x, x ∈ MlweJ.lat b → np (t + x) = np t + x) ∧
  (∀ x ∈ MlweJ.lat b, ∀ t, (∀ i, ‖t - x‖ < (1/2) * ‖InnerProductSpace.gramSchmidt ℝ b i‖) → np t = x)

end U11N1
