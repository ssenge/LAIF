import Mathlib

/-!
# The approximate Stein identity and its summed form

`Lemma55` is the statement of the approximate form of Stein's identity for a random element of a Euclidean
space that, on an event, is distributed as a mixture of discrete Gaussians on cosets of a lattice.  The
property "mixture of discrete Gaussians on cosets of a lattice with span `W` and with dual mass at most
`eb`" is a parameter `Mix`.  Summing over an orthonormal-type family of pairs gives the bound
`2 π m · 1.4 eb ≤ 9 m eb`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace U12Q5

variable {Ω : Type*} [MeasurableSpace Ω]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The component of `x` orthogonal to the subspace `W`. -/
noncomputable def perp (W : Submodule ℝ V) (x : V) : V := x - W.starProjection x

/-- Approximate form of Stein's identity (Lemma 5.5 of the source on Ajtai-type reductions below the smoothing
parameter; the hypothesis of the orthogonality estimate): let `g` be a random element of the Euclidean space `V` with
`E ‖g‖^2 < ∞`, let `W` be a subspace (the span of a lattice `N`), and suppose that on an event `A`, `g` is
distributed as a mixture of discrete Gaussians on cosets of `N` with `ρ_{√2}(N^* \ {0}) ≤ eb ≤ 1/2`
(the predicate `Mix g A W eb`).  Then for all unit vectors `p ∈ W` and `p'`, and all `c ∈ V`,
`| E[(⟨p, g⟩⟨p', g + c⟩ - ⟨p, p'⟩ / (2π)) 1_A] | ≤ eb · E[(1 + |⟨p', g⊥ + c⟩|) 1_A]`,
where `g⊥` is the component of `g` orthogonal to `W`.  (The bound is monotone in `eb`, so an upper bound for
the dual mass may be used.) -/
def Lemma55 (μ : Measure Ω) (Mix : (Ω → V) → Set Ω → Submodule ℝ V → ℝ → Prop) : Prop :=
  ∀ (g : Ω → V) (A : Set Ω) (W : Submodule ℝ V) (eb : ℝ),
    Measurable g → MeasurableSet A → Integrable (fun ω => ‖g ω‖ ^ 2) μ →
    Mix g A W eb → 0 ≤ eb → eb ≤ 1 / 2 →
    ∀ p ∈ W, ‖p‖ = 1 → ∀ p' : V, ‖p'‖ = 1 → ∀ c : V,
      |∫ ω in A, (⟪p, g ω⟫ * ⟪p', g ω + c⟫ - ⟪p, p'⟫ / (2 * Real.pi)) ∂μ|
        ≤ eb * ∫ ω in A, (1 + |⟪p', perp W (g ω) + c⟫|) ∂μ

lemma continuous_perp (W : Submodule ℝ V) : Continuous (perp W) := by
  unfold perp
  exact continuous_id.sub W.starProjection.continuous

lemma norm_perp_le (W : Submodule ℝ V) (x : V) : ‖perp W x‖ ≤ ‖x‖ := by
  unfold perp
  have : x - W.starProjection x = Wᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val]
  rw [this]
  exact Submodule.norm_starProjection_apply_le _ _

/-- `|y| ≤ 1.25 y^2 + 0.2`. -/
lemma abs_le_quad (y : ℝ) : |y| ≤ 1.25 * y ^ 2 + 0.2 := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (y - 0.4), sq_nonneg (y + 0.4)]

lemma pi_ge : (3.125 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]

/-- One term of the summed Stein bound: for a probability measure, a unit `p ∈ W`, a unit `p'` and a bound
`E ⟨p', g⊥⟩^2 ≤ 1/(2π)`, the Stein bound is at most `1.4 eb`. -/
lemma stein_term {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Mix : (Ω → V) → Set Ω → Submodule ℝ V → ℝ → Prop} (h55 : Lemma55 μ Mix)
    {g : Ω → V} {A : Set Ω} {W : Submodule ℝ V} {eb : ℝ}
    (hg : Measurable g) (hA : MeasurableSet A) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmix : Mix g A W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    {p p' : V} (hp : p ∈ W) (hp1 : ‖p‖ = 1) (hp'1 : ‖p'‖ = 1)
    (hmom : Integrable (fun ω => ⟪p', perp W (g ω)⟫ ^ 2) μ)
    (hmom2 : ∫ ω, ⟪p', perp W (g ω)⟫ ^ 2 ∂μ ≤ 1 / (2 * Real.pi)) :
    |∫ ω in A, (⟪p, g ω⟫ * ⟪p', g ω⟫ - ⟪p, p'⟫ / (2 * Real.pi)) ∂μ| ≤ eb * 1.4 := by
  have h := h55 g A W eb hg hA hg2 hmix hb0 hb p hp hp1 p' hp'1 0
  simp only [add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hb0)
  set y : Ω → ℝ := fun ω => ⟪p', perp W (g ω)⟫ with hy
  have hym : Measurable y := by
    have : Continuous fun x : V => ⟪p', perp W x⟫ :=
      (continuous_const.inner (continuous_perp W))
    exact this.measurable.comp hg
  have hint : Integrable (fun ω => (1.2:ℝ) + 1.25 * y ω ^ 2) μ :=
    (integrable_const _).add (hmom.const_mul _)
  have h1 : ∫ ω in A, (1 + |y ω|) ∂μ ≤ ∫ ω in A, ((1.2:ℝ) + 1.25 * y ω ^ 2) ∂μ := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun ω => by positivity
    · exact hint.integrableOn
    · exact ae_of_all _ fun ω => by have := abs_le_quad (y ω); linarith
  have h2 : ∫ ω in A, ((1.2:ℝ) + 1.25 * y ω ^ 2) ∂μ = 1.2 * μ.real A + 1.25 * ∫ ω in A, y ω ^ 2 ∂μ := by
    rw [integral_add (integrable_const _).integrableOn (hmom.const_mul _).integrableOn,
      integral_const, integral_const_mul]
    simp [Measure.real, mul_comm]
    exact Or.inl rfl
  have h3 : ∫ ω in A, y ω ^ 2 ∂μ ≤ ∫ ω, y ω ^ 2 ∂μ :=
    setIntegral_le_integral hmom (ae_of_all _ fun ω => sq_nonneg _)
  have h4 : μ.real A ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ A)
    simpa using this
  have h5 : 1.25 * (1 / (2 * Real.pi)) ≤ 0.2 := by
    have := pi_ge
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have : ∫ ω in A, y ω ^ 2 ∂μ ≤ 1 / (2 * Real.pi) := h3.trans hmom2
  linarith

end U12Q5
