import Mathlib
import CycA
import U12A1_Defs

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Fragments of the canonical filtration and Gaussian mass statements

Pointwise statements `CanonIsoAt`, `CanonFirstAt`, `CanonExistsAt`, `PoissonLowerAt` for a Euclidean
lattice `L`, and their global forms (quantified over all Euclidean lattices).
-/

open CycA

namespace U12A3
open U12A1

/-- Every isometry of `L` onto itself maps every term of a canonical chain of `L` onto itself.
(Canonical filtration, invariance under isometries.) -/
def CanonIsoAt (L : EucLat) : Prop :=
  ∀ C : Chain L, IsCanonChain L C → ∀ g : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (g x) (g y) = L.B x y) →
    ∀ i, (C.X i).map (g : L.Λ →ₗ[ℤ] L.Λ) = C.X i

/-- Corrected form of `CanonIsoAt`: the conclusion is required only for the terms `i ≤ C.s` of the
chain (the terms beyond `C.s` are not constrained by `IsCanonChain`). -/
def CanonIsoLeAt (L : EucLat) : Prop :=
  ∀ C : Chain L, IsCanonChain L C → ∀ g : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (g x) (g y) = L.B x y) →
    ∀ i, i ≤ C.s → (C.X i).map (g : L.Λ →ₗ[ℤ] L.Λ) = C.X i

theorem CanonIsoAt.toLe {L : EucLat} (h : CanonIsoAt L) : CanonIsoLeAt L :=
  fun C hC g hg i _ => h C hC g hg i

/-- For a canonical chain of `L` with `0 < C.s`, `ndmin L = ndQ L ⊥ (C.X 1)`. -/
def CanonFirstAt (L : EucLat) : Prop :=
  ∀ C : Chain L, IsCanonChain L C → 0 < C.s → ndmin L = ndQ L ⊥ (C.X 1)

/-- The lattice `L` has a canonical chain. -/
def CanonExistsAt (L : EucLat) : Prop := ∃ C : Chain L, IsCanonChain L C

/-- Lower bound for the Gaussian mass: `ρ_s(L) ≥ s^rk / sqrt(det)` for every `s > 0`. -/
def PoissonLowerAt (L : EucLat) : Prop :=
  ∀ s : ℝ, 0 < s →
    ENNReal.ofReal (s ^ rkL L ⊤ / Real.sqrt (detSq L ⊤)) ≤ rho L s ⊤

/-- Global form of `CanonIsoAt`. -/
def CanonIso : Prop := ∀ L : EucLat, CanonIsoAt L
/-- Global form of `CanonIsoLeAt`. -/
def CanonIsoLe : Prop := ∀ L : EucLat, CanonIsoLeAt L
/-- Global form of `CanonFirstAt`. -/
def CanonFirst : Prop := ∀ L : EucLat, CanonFirstAt L
/-- Global form of `CanonExistsAt`. -/
def CanonExists : Prop := ∀ L : EucLat, CanonExistsAt L
/-- Global form of `PoissonLowerAt`. -/
def PoissonLower : Prop := ∀ L : EucLat, PoissonLowerAt L

end U12A3
