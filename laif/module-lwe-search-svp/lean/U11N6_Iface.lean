import Mathlib
import U11M3_Dg
import U11M3_SD

/-!
# Interface of the truncation of the discrete Gaussian

The tail function `Bf`, the Gaussian tail bound as a named hypothesis `Fact23bTail`, the
ball-truncated law `condLaw`, the finite ball `ballFin`, the statistical distance toolkit
statements used as arguments, and the target statement `I_Trunc`.
-/

open MeasureTheory Real

namespace U11N6

open U11M3

/-- The tail function `B(t) = t * sqrt (2 * pi * e) * exp (-pi * t^2)`. -/
noncomputable def Bf (t : ℝ) : ℝ := t * √(2 * π * Real.exp 1) * Real.exp (-π * t ^ 2)

/-- Gaussian masses, tail bound (Fact 2.3(b)). Source sentence: "For t ≥ 1/√(2π) and every
vector c, the points x ∈ Λ + c with ‖x‖ ≥ t √n s have Gaussian mass at most B(t)^n ρ_s(Λ)
under ρ_s". Here `Λ` is a lattice of rank at most `n` in `ℝ^n`, `ρ_s(x) = exp(-π ‖x‖² / s²)`,
the mass of a set is the sum of `ρ_s` over its points, and `B(t) = t √(2πe) e^{-π t²}`
(`Bf`). -/
def Fact23bTail : Prop :=
  ∀ {n : ℕ} (L : Submodule ℤ (En n)), IsLat L → ∀ {σ t : ℝ}, 0 < σ → 1 / √(2 * π) ≤ t →
    ∀ c : En n,
      ∑' x : L, (if t * √(n : ℝ) * σ ≤ ‖(x : En n) + c‖ then gw σ ((x : En n) + c) else 0)
        ≤ ENNReal.ofReal (Bf t ^ n) * ∑' x : L, gw σ (x : En n)

/-- The ball-truncated discrete Gaussian: `D_{L,σ}` conditioned on the closed ball of
radius `ρ` about the origin. -/
noncomputable def condLaw {n : ℕ} (L : Submodule ℤ (En n)) (σ ρ : ℝ) : Measure (En n) :=
  (dgM L σ 0 (Metric.closedBall 0 ρ))⁻¹ • (dgM L σ 0).restrict (Metric.closedBall 0 ρ)

/-- The lattice points of norm at most `ρ` form a finite set. -/
lemma ball_finite {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) (ρ : ℝ) :
    {x : En n | x ∈ L ∧ ‖x‖ ≤ ρ}.Finite := by
  have hs := (summable_gauss_lat hL 1 one_pos).tendsto_cofinite_zero
  have hev := hs.eventually (gt_mem_nhds (Real.exp_pos (-(ρ ^ 2))))
  rw [Filter.eventually_cofinite] at hev
  have hfin : {x : L | ¬ Real.exp (-1 * ‖(x : En n)‖ ^ 2) < Real.exp (-(ρ ^ 2))}.Finite := hev
  refine (hfin.image Subtype.val).subset ?_
  rintro x ⟨hx, hxρ⟩
  refine ⟨⟨x, hx⟩, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, not_lt]
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

open Classical in
/-- The finite set of lattice points of norm at most `ρ` (empty if `L` is not a lattice). -/
noncomputable def ballFin {n : ℕ} (L : Submodule ℤ (En n)) (ρ : ℝ) : Finset (En n) :=
  if h : IsLat L then (ball_finite h ρ).toFinset else ∅

/-- Statistical distance is non-increasing under measurable maps (toolkit statement). -/
def I_sd_map : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β),
  Measurable f → ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
  sdM (μ.map f) (ν.map f) ≤ sdM μ ν

/-- Statistical distance of finite products is at most the sum of the distances (toolkit
statement). -/
def I_sd_pi : Prop := ∀ {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
  (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
  sdM (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, sdM (μ i) (ν i)

/-- Distance between a probability measure and its conditioning on a set `A` is at most
the mass of the complement (toolkit statement). -/
def I_sd_cond : Prop := ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  (A : Set α), MeasurableSet A → 0 < μ A → sdM μ ((μ A)⁻¹ • μ.restrict A) ≤ (μ Aᶜ).toReal

/-- The truncation statement. For a lattice `L` in `ℝ^n`, `σ > 0`, `t ≥ 1/√(2π)` and the
radius `ρ = t √n σ`: the points of `ballFin L ρ` are lattice points of norm at most `ρ`, the
truncated law gives no mass outside `ballFin L ρ`, it is within `B(t)^n` of `D_{L,σ}`, `N`
independent draws are within `N B(t)^n`, and the mass of `D_{L,σ}` outside the ball is at
most `B(t)^n`. -/
def I_Trunc : Prop :=
  ∀ (_hT : Fact23bTail) {n : ℕ} (L : Submodule ℤ (En n)), IsLat L → ∀ {σ t : ℝ}, 0 < σ →
    1 / √(2 * π) ≤ t →
    (∀ x ∈ ballFin L (t * √(n : ℝ) * σ), x ∈ L ∧ ‖x‖ ≤ t * √(n : ℝ) * σ) ∧
    condLaw L σ (t * √(n : ℝ) * σ) ((ballFin L (t * √(n : ℝ) * σ) : Set (En n))ᶜ) = 0 ∧
    sdM (dgM L σ 0) (condLaw L σ (t * √(n : ℝ) * σ)) ≤ Bf t ^ n ∧
    (∀ N : ℕ, sdM (Measure.pi fun _ : Fin N => dgM L σ 0)
        (Measure.pi fun _ : Fin N => condLaw L σ (t * √(n : ℝ) * σ)) ≤ N * Bf t ^ n) ∧
    dgM L σ 0 (Metric.closedBall 0 (t * √(n : ℝ) * σ))ᶜ ≤ ENNReal.ofReal (Bf t ^ n)

end U11N6
