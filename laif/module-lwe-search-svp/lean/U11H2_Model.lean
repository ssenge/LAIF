import Mathlib
import U11H2_Lattice

/-!
# The second-moment difference of an invariant function

A closed subgroup `G` of a Euclidean space `E`, a lattice `Λ ⊆ G`, and `m` independent
samples from the Gaussian distribution on `G` (density `exp(-π ‖g‖²)` with respect to Haar
measure on `G`). For a measurable `Φ : G^m → [0,1]` invariant under translations by `Λ^m`
with `F = E Φ(g) > 0`, the second-moment difference is the self-adjoint map

  `Γ = 2π [ (1/F) E[Φ(g) Σ_i g_i g_iᵀ] − E[Σ_i g_i g_iᵀ] ]`.

The structure `Model` carries `Γ` through its defining identity on bilinear forms.
The bound for `Γ` on the span of a sublattice is the named hypothesis `Lemma205`.
-/

open Real MeasureTheory

noncomputable section

namespace U11H2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian weight `exp(-π ‖x‖²)`. -/
def gaussW (x : E) : ENNReal := ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2))

/-- `μ` is the Gaussian distribution on the closed subgroup `G`: a multiple of the pushforward
of the Gaussian weight times a Haar measure of `G`. -/
def IsDG (G : AddSubgroup E) (μ : Measure E) : Prop :=
  ∃ (ν : Measure G) (c : ENNReal), ν.IsAddHaarMeasure ∧
    μ = c • Measure.map (Subtype.val : G → E) (ν.withDensity (fun g => gaussW (g : E)))

/-- The model of the second-moment difference: closed subgroup `G`, lattice `Λ ⊆ G`,
Gaussian law `μ` on `G`, an invariant function `Φ` of `m` samples, and the self-adjoint
map `Γ` defined by the second-moment identity. -/
structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  m : ℕ
  G : AddSubgroup E
  hG : IsClosed (G : Set E)
  Λ : Submodule ℤ E
  hΛ : IsLat Λ
  hΛG : ∀ x ∈ Λ, x ∈ G
  μ : Measure E
  [hprob : IsProbabilityMeasure μ]
  hμ : IsDG G μ
  Φ : (Fin m → E) → ℝ
  hΦm : Measurable Φ
  hΦ01 : ∀ g, 0 ≤ Φ g ∧ Φ g ≤ 1
  hΦinv : ∀ g : Fin m → E, (∀ i, g i ∈ G) → ∀ l : Fin m → E, (∀ i, l i ∈ Λ) →
    Φ (g + l) = Φ g
  Γ : E →ₗ[ℝ] E
  hΓ : ∀ w y : E, inner ℝ y (Γ w) =
    2 * π * ((∫ g, Φ g * ∑ i, inner ℝ (g i) w * inner ℝ (g i) y ∂(Measure.pi fun _ : Fin m => μ))
        / (∫ g, Φ g ∂(Measure.pi fun _ : Fin m => μ))
      - ∫ g, ∑ i, inner ℝ (g i) w * inner ℝ (g i) y ∂(Measure.pi fun _ : Fin m => μ))

attribute [instance] Model.hprob

/-- The acceptance probability `F = E Φ(g)`. -/
def Model.F (D : Model E) : ℝ := ∫ g, D.Φ g ∂(Measure.pi fun _ : Fin D.m => D.μ)

/-- Named hypothesis (Lemma 20.5 of the source, stated for the model above): if `F ≥ 1/2` and
`Λ'` is a sublattice of `Λ` with `ε̄ = rho_{√2}(Λ'* \ {0}) ≤ 1/2`, then
`‖Γ w‖ ≤ 21 m ε̄ ‖w‖` for all `w` in the real span of `Λ'`. -/
def Lemma205 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (D : Model E) (L' : Submodule ℤ E), L' ≤ D.Λ → 1 / 2 ≤ D.F →
    rho (Real.sqrt 2) (dualIn L' \ {0}) ≤ ENNReal.ofReal (1 / 2) →
    ∀ w ∈ Submodule.span ℝ (L' : Set E),
      ENNReal.ofReal ‖D.Γ w‖ ≤
        21 * (D.m : ENNReal) * rho (Real.sqrt 2) (dualIn L' \ {0}) * ENNReal.ofReal ‖w‖

end U11H2

end
