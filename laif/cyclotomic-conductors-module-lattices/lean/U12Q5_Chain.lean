import U12Q5_Stein

/-!
# Summed Stein bounds

(1) For the family `p_i`, `p'_i` (`i ∈ ι`, `|ι| = m`) the quantity
`E[1_A (2π Σ_i ⟨p_i, g⟩⟨p'_i, g⟩ - m c₀)]` is at most `9 m eb` in absolute value, where `Σ_i ⟨p_i, p'_i⟩ = m c₀`,
and the derivative-type quantity `2π(E[1_A Q] - P(A) E[Q])` is at most `18 m eb` in absolute value.

(2) For disjoint events `A_z` indexed by a finite set `Z` of answers, with `f_z ∈ W` and `‖f_z‖^2, ‖f'_z‖^2 ≤ S ‖z‖^2`,
the sum over `z` of `E[1_{A_z} (2π/‖z‖^2)(⟨f_z, g⟩⟨f'_z, g⟩ - ⟨f_z, f'_z⟩/(2π))]` is at most `9 n^2 m eb` in absolute
value, when `S ≤ n` and `E ‖g‖^2 ≤ n m / (2π)`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace U12Q5

variable {Ω : Type*} [MeasurableSpace Ω]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma integrable_inner_mul {μ : Measure Ω} {g : Ω → V} (hg : Measurable g)
    (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ) (p p' : V) :
    Integrable (fun ω => ⟪p, g ω⟫ * ⟪p', g ω⟫) μ := by
  have hm : Measurable fun ω => ⟪p, g ω⟫ * ⟪p', g ω⟫ :=
    ((continuous_const.inner continuous_id).measurable.comp hg).mul
      ((continuous_const.inner continuous_id).measurable.comp hg)
  refine Integrable.mono' (hg2.const_mul (‖p‖ * ‖p'‖)) hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_real_inner_le_norm p (g ω)
  have h2 := abs_real_inner_le_norm p' (g ω)
  calc |⟪p, g ω⟫| * |⟪p', g ω⟫| ≤ (‖p‖ * ‖g ω‖) * (‖p'‖ * ‖g ω‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ‖p‖ * ‖p'‖ * ‖g ω‖ ^ 2 := by ring

lemma integrable_norm_of_sq {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → V} (hg : Measurable g)
    (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ) : Integrable (fun ω => ‖g ω‖) μ := by
  refine Integrable.mono' (hg2.add (integrable_const (1:ℝ))) hg.norm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖g ω‖ - 1)]

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Mix : (Ω → V) → Set Ω → Submodule ℝ V → ℝ → Prop}

lemma two_pi_mul_le : 2 * Real.pi * 1.4 ≤ 9 := by linarith [Real.pi_lt_d2]

/-- Summed Stein bound over a finite family. -/
theorem stein_sum (h55 : Lemma55 μ Mix) {ι : Type*} [Fintype ι]
    {g : Ω → V} {A : Set Ω} {W : Submodule ℝ V} {eb : ℝ}
    (hg : Measurable g) (hA : MeasurableSet A) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmix : Mix g A W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    (p p' : ι → V) (hp : ∀ i, p i ∈ W) (hp1 : ∀ i, ‖p i‖ = 1) (hp'1 : ∀ i, ‖p' i‖ = 1)
    (hmom : ∀ i, Integrable (fun ω => ⟪p' i, perp W (g ω)⟫ ^ 2) μ)
    (hmom2 : ∀ i, ∫ ω, ⟪p' i, perp W (g ω)⟫ ^ 2 ∂μ ≤ 1 / (2 * Real.pi)) :
    |∑ i, ∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ|
      ≤ eb * 1.4 * Fintype.card ι := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset ι), |∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ|
      ≤ eb * 1.4 := fun i _ =>
    stein_term h55 hg hA hg2 hmix hb0 hb (hp i) (hp1 i) (hp'1 i) (hmom i) (hmom2 i)
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_comm]

/-- The quantity `w^T E[1_A (2π X X^T - m Id)] v` is at most `9 m eb`. -/
theorem stein_form (h55 : Lemma55 μ Mix) {ι : Type*} [Fintype ι]
    {g : Ω → V} {A : Set Ω} {W : Submodule ℝ V} {eb : ℝ}
    (hg : Measurable g) (hA : MeasurableSet A) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmix : Mix g A W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    (p p' : ι → V) (hp : ∀ i, p i ∈ W) (hp1 : ∀ i, ‖p i‖ = 1) (hp'1 : ∀ i, ‖p' i‖ = 1)
    (hmom : ∀ i, Integrable (fun ω => ⟪p' i, perp W (g ω)⟫ ^ 2) μ)
    (hmom2 : ∀ i, ∫ ω, ⟪p' i, perp W (g ω)⟫ ^ 2 ∂μ ≤ 1 / (2 * Real.pi))
    (c0 : ℝ) (hsum : ∑ i, ⟪p i, p' i⟫ = Fintype.card ι * c0) :
    |∫ ω in A, (2 * Real.pi * ∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - Fintype.card ι * c0) ∂μ|
      ≤ 9 * Fintype.card ι * eb := by
  have hs := stein_sum h55 hg hA hg2 hmix hb0 hb p p' hp hp1 hp'1 hmom hmom2
  have hint : ∀ i, Integrable (fun ω => ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) μ := fun i =>
    integrable_inner_mul hg hg2 _ _
  have e0 : ∀ i, ∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ
      = ∫ ω in A, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫ ∂μ - ⟪p i, p' i⟫ / (2 * Real.pi) * μ.real A := by
    intro i
    rw [integral_sub (hint i).integrableOn (integrable_const _).integrableOn, setIntegral_const]
    simp [mul_comm]
  have e1 : ∑ i, ∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ
      = ∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - (∑ i, ⟪p i, p' i⟫) / (2 * Real.pi) * μ.real A := by
    simp_rw [e0]
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => (hint i).integrableOn),
      Finset.sum_div, Finset.sum_mul]
  have e2 : ∫ ω in A, (2 * Real.pi * ∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - Fintype.card ι * c0) ∂μ
      = 2 * Real.pi * ∑ i, ∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ := by
    rw [e1, hsum]
    rw [integral_sub ((integrable_finsetSum _ (fun i _ => (hint i))).const_mul _).integrableOn
      (integrable_const _).integrableOn, integral_const_mul, setIntegral_const]
    have : (2 * Real.pi) ≠ 0 := by positivity
    field_simp
    simp
    ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hcard : (0:ℝ) ≤ Fintype.card ι := by positivity
  calc 2 * Real.pi * |∑ i, ∫ ω in A, (⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - ⟪p i, p' i⟫ / (2 * Real.pi)) ∂μ|
      ≤ 2 * Real.pi * (eb * 1.4 * Fintype.card ι) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (2 * Real.pi * 1.4) * (Fintype.card ι * eb) := by ring
    _ ≤ 9 * (Fintype.card ι * eb) :=
        mul_le_mul_of_nonneg_right two_pi_mul_le (by positivity)
    _ = 9 * Fintype.card ι * eb := by ring

/-- Derivative form: `2π (E[1_A Q] - P(A) E[Q])` is at most `18 m eb` in absolute value. -/
theorem stein_deriv (h55 : Lemma55 μ Mix) {ι : Type*} [Fintype ι]
    {g : Ω → V} {A : Set Ω} {W : Submodule ℝ V} {eb : ℝ}
    (hg : Measurable g) (hA : MeasurableSet A) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmixA : Mix g A W eb) (hmixU : Mix g Set.univ W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    (p p' : ι → V) (hp : ∀ i, p i ∈ W) (hp1 : ∀ i, ‖p i‖ = 1) (hp'1 : ∀ i, ‖p' i‖ = 1)
    (hmom : ∀ i, Integrable (fun ω => ⟪p' i, perp W (g ω)⟫ ^ 2) μ)
    (hmom2 : ∀ i, ∫ ω, ⟪p' i, perp W (g ω)⟫ ^ 2 ∂μ ≤ 1 / (2 * Real.pi))
    (c0 : ℝ) (hsum : ∑ i, ⟪p i, p' i⟫ = Fintype.card ι * c0) :
    |2 * Real.pi * (∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ
        - μ.real A * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ)|
      ≤ 18 * Fintype.card ι * eb := by
  have hA' := stein_form h55 hg hA hg2 hmixA hb0 hb p p' hp hp1 hp'1 hmom hmom2 c0 hsum
  have hU' := stein_form h55 hg MeasurableSet.univ hg2 hmixU hb0 hb p p' hp hp1 hp'1 hmom hmom2 c0 hsum
  rw [Measure.restrict_univ] at hU'
  have hint : Integrable (fun ω => ∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) μ :=
    integrable_finsetSum _ (fun i _ => integrable_inner_mul hg hg2 _ _)
  have eA : ∫ ω in A, (2 * Real.pi * ∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - Fintype.card ι * c0) ∂μ
      = 2 * Real.pi * ∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0 * μ.real A := by
    rw [integral_sub (hint.const_mul _).integrableOn (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const]
    simp [mul_comm]
  have eU : ∫ ω, (2 * Real.pi * ∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫ - Fintype.card ι * c0) ∂μ
      = 2 * Real.pi * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0 := by
    rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul]
    simp
  rw [eA] at hA'
  rw [eU] at hU'
  have hF0 : 0 ≤ μ.real A := measureReal_nonneg
  have hF1 : μ.real A ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ A); simpa using this
  have e : 2 * Real.pi * (∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ
        - μ.real A * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ)
      = (2 * Real.pi * ∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0 * μ.real A)
        - μ.real A * (2 * Real.pi * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0) := by ring
  rw [e]
  have hcard : (0:ℝ) ≤ Fintype.card ι := by positivity
  have h1 : |μ.real A * (2 * Real.pi * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0)|
      ≤ 9 * Fintype.card ι * eb := by
    rw [abs_mul, abs_of_nonneg hF0]
    calc μ.real A * |_| ≤ 1 * (9 * Fintype.card ι * eb) :=
          mul_le_mul hF1 hU' (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ |(2 * Real.pi * ∫ ω in A, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0 * μ.real A)|
        + |μ.real A * (2 * Real.pi * ∫ ω, (∑ i, ⟪p i, g ω⟫ * ⟪p' i, g ω⟫) ∂μ - Fintype.card ι * c0)| :=
        abs_sub _ _
    _ ≤ 9 * Fintype.card ι * eb + 9 * Fintype.card ι * eb := add_le_add hA' h1
    _ = _ := by ring

/-- Scaling step: for `F ∈ W` and any `F'`, the Stein bound with the norms `‖F‖ ‖F'‖`. -/
lemma stein_scaled (h55 : Lemma55 μ Mix)
    {g : Ω → V} {A : Set Ω} {W : Submodule ℝ V} {eb : ℝ}
    (hg : Measurable g) (hA : MeasurableSet A) (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmix : Mix g A W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    {F F' : V} (hF : F ∈ W) :
    |∫ ω in A, (⟪F, g ω⟫ * ⟪F', g ω⟫ - ⟪F, F'⟫ / (2 * Real.pi)) ∂μ|
      ≤ ‖F‖ * ‖F'‖ * eb * ∫ ω in A, (1 + ‖g ω‖) ∂μ := by
  have hnn : 0 ≤ ∫ ω in A, (1 + ‖g ω‖) ∂μ :=
    integral_nonneg fun ω => by positivity
  by_cases h0 : F = 0 ∨ F' = 0
  · have : ∀ ω, ⟪F, g ω⟫ * ⟪F', g ω⟫ - ⟪F, F'⟫ / (2 * Real.pi) = 0 := by
      intro ω; rcases h0 with h | h <;> simp [h]
    simp only [this, integral_zero, abs_zero]
    positivity
  push_neg at h0
  obtain ⟨hF0, hF'0⟩ := h0
  have ha : 0 < ‖F‖ := norm_pos_iff.2 hF0
  have hb' : 0 < ‖F'‖ := norm_pos_iff.2 hF'0
  set p : V := ‖F‖⁻¹ • F with hpdef
  set p' : V := ‖F'‖⁻¹ • F' with hp'def
  have hFp : F = ‖F‖ • p := by simp [hpdef, smul_smul, ha.ne']
  have hF'p : F' = ‖F'‖ • p' := by simp [hp'def, smul_smul, hb'.ne']
  have hpW : p ∈ W := W.smul_mem _ hF
  have hp1 : ‖p‖ = 1 := by simp [hpdef, norm_smul, ha.ne']
  have hp'1 : ‖p'‖ = 1 := by simp [hp'def, norm_smul, hb'.ne']
  have key : ∀ ω, ⟪F, g ω⟫ * ⟪F', g ω⟫ - ⟪F, F'⟫ / (2 * Real.pi)
      = (‖F‖ * ‖F'‖) * (⟪p, g ω⟫ * ⟪p', g ω⟫ - ⟪p, p'⟫ / (2 * Real.pi)) := by
    intro ω
    conv_lhs => rw [hFp, hF'p]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [key]
  rw [integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F‖ * ‖F'‖)]
  have h := h55 g A W eb hg hA hg2 hmix hb0 hb p hpW hp1 p' hp'1 0
  simp only [add_zero] at h
  have hgi : Integrable (fun ω => 1 + ‖g ω‖) μ := (integrable_const _).add (integrable_norm_of_sq hg hg2)
  have h2 : ∫ ω in A, (1 + |⟪p', perp W (g ω)⟫|) ∂μ ≤ ∫ ω in A, (1 + ‖g ω‖) ∂μ := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun ω => by positivity
    · exact hgi.integrableOn
    · refine ae_of_all _ fun ω => ?_
      have := abs_real_inner_le_norm p' (perp W (g ω))
      have h3 := norm_perp_le W (g ω)
      rw [hp'1] at this
      linarith
  calc ‖F‖ * ‖F'‖ * |∫ ω in A, (⟪p, g ω⟫ * ⟪p', g ω⟫ - ⟪p, p'⟫ / (2 * Real.pi)) ∂μ|
      ≤ ‖F‖ * ‖F'‖ * (eb * ∫ ω in A, (1 + |⟪p', perp W (g ω)⟫|) ∂μ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ‖F‖ * ‖F'‖ * (eb * ∫ ω in A, (1 + ‖g ω‖) ∂μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hb0) (by positivity)
    _ = _ := by ring

/-- `∫ (1 + ‖g‖) ≤ 1.4 n m` when `E ‖g‖^2 ≤ n m / (2π)` and `n m ≥ 1`. -/
lemma integral_one_add_norm_le {g : Ω → V} (hg : Measurable g)
    (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ D / (2 * Real.pi)) :
    ∫ ω, (1 + ‖g ω‖) ∂μ ≤ 1.4 * D := by
  have hr : 0 < 0.4 * D := by positivity
  have hpt : ∀ ω, ‖g ω‖ ≤ (‖g ω‖ ^ 2 / (0.4 * D) + 0.4 * D) / 2 := by
    intro ω
    rw [div_add' _ _ _ hr.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g ω‖ - 0.4 * D)]
  have hi : Integrable (fun ω => (‖g ω‖ ^ 2 / (0.4 * D) + 0.4 * D) / 2) μ :=
    ((hg2.div_const _).add (integrable_const _)).div_const _
  have h1 : ∫ ω, ‖g ω‖ ∂μ ≤ ∫ ω, (‖g ω‖ ^ 2 / (0.4 * D) + 0.4 * D) / 2 ∂μ :=
    integral_mono (integrable_norm_of_sq hg hg2) hi hpt
  have h2 : ∫ ω, (‖g ω‖ ^ 2 / (0.4 * D) + 0.4 * D) / 2 ∂μ
      = ((∫ ω, ‖g ω‖ ^ 2 ∂μ) / (0.4 * D) + 0.4 * D) / 2 := by
    rw [integral_div, integral_add (hg2.div_const _) (integrable_const _), integral_div]
    simp
  have h3 : (∫ ω, ‖g ω‖ ^ 2 ∂μ) / (0.4 * D) ≤ 0.4 := by
    rw [div_le_iff₀ hr]
    have : D / (2 * Real.pi) ≤ 0.4 * (0.4 * D) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_d2]
    linarith
  rw [integral_add (integrable_const _) (integrable_norm_of_sq hg hg2)]
  simp
  nlinarith

/-- Sum over the answers: `Σ_z E[1_{A_z} (2π/‖z‖^2)(⟨f_z, g⟩⟨f'_z, g⟩ - ⟨f_z, f'_z⟩/(2π))]` is at most
`9 S D eb` in absolute value, when `‖f_z‖^2, ‖f'_z‖^2 ≤ S ‖z‖^2`, the events `A_z` are disjoint,
and `E ‖g‖^2 ≤ D/(2π)`, `D ≥ 1`. -/
theorem stein_answers (h55 : Lemma55 μ Mix) {Z : Type*} [Fintype Z]
    {g : Ω → V} {W : Submodule ℝ V} {eb : ℝ} {A : Z → Set Ω}
    (hg : Measurable g) (hA : ∀ z, MeasurableSet (A z)) (hdisj : Pairwise (Function.onFun Disjoint A))
    (hg2 : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hmix : ∀ z, Mix g (A z) W eb) (hb0 : 0 ≤ eb) (hb : eb ≤ 1 / 2)
    (f f' : Z → V) (zz : Z → ℝ) (hzz : ∀ z, 0 < zz z) (S D : ℝ) (hD1 : 1 ≤ D)
    (hfW : ∀ z, f z ∈ W) (hf : ∀ z, ‖f z‖ ^ 2 ≤ S * zz z) (hf' : ∀ z, ‖f' z‖ ^ 2 ≤ S * zz z)
    (hS0 : 0 ≤ S) (hD : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ D / (2 * Real.pi)) :
    |∑ z, ∫ ω in A z, (2 * Real.pi / zz z) *
        (⟪f z, g ω⟫ * ⟪f' z, g ω⟫ - ⟪f z, f' z⟫ / (2 * Real.pi)) ∂μ| ≤ 9 * S * D * eb := by
  have hgi : Integrable (fun ω => 1 + ‖g ω‖) μ := (integrable_const _).add (integrable_norm_of_sq hg hg2)
  have hterm : ∀ z, |∫ ω in A z, (2 * Real.pi / zz z) *
        (⟪f z, g ω⟫ * ⟪f' z, g ω⟫ - ⟪f z, f' z⟫ / (2 * Real.pi)) ∂μ|
      ≤ 2 * Real.pi * S * eb * ∫ ω in A z, (1 + ‖g ω‖) ∂μ := by
    intro z
    have hs := stein_scaled h55 hg (hA z) hg2 (hmix z) hb0 hb (F' := f' z) (hfW z)
    have hprod : ‖f z‖ * ‖f' z‖ ≤ S * zz z := by
      nlinarith [sq_nonneg (‖f z‖ - ‖f' z‖), hf z, hf' z]
    have hnn : 0 ≤ ∫ ω in A z, (1 + ‖g ω‖) ∂μ := integral_nonneg fun ω => by positivity
    rw [integral_const_mul, abs_mul, abs_of_nonneg (by have := hzz z; positivity :
      0 ≤ 2 * Real.pi / zz z)]
    have hz := hzz z
    calc 2 * Real.pi / zz z * |∫ ω in A z, (⟪f z, g ω⟫ * ⟪f' z, g ω⟫ - ⟪f z, f' z⟫ / (2 * Real.pi)) ∂μ|
        ≤ 2 * Real.pi / zz z * (‖f z‖ * ‖f' z‖ * eb * ∫ ω in A z, (1 + ‖g ω‖) ∂μ) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * Real.pi / zz z * (S * zz z * eb * ∫ ω in A z, (1 + ‖g ω‖) ∂μ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hb0) hnn
      _ = 2 * Real.pi * S * eb * ∫ ω in A z, (1 + ‖g ω‖) ∂μ := by field_simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [← Finset.mul_sum]
  have hU : ∑ z, ∫ ω in A z, (1 + ‖g ω‖) ∂μ = ∫ ω in (⋃ z ∈ (Finset.univ : Finset Z), A z), (1 + ‖g ω‖) ∂μ := by
    rw [integral_biUnion_finset _ (fun z _ => hA z) (fun x _ y _ hxy => hdisj hxy)
      (fun z _ => hgi.integrableOn)]
  have hle : ∫ ω in (⋃ z ∈ (Finset.univ : Finset Z), A z), (1 + ‖g ω‖) ∂μ ≤ ∫ ω, (1 + ‖g ω‖) ∂μ :=
    setIntegral_le_integral hgi (ae_of_all _ fun ω => by positivity)
  rw [hU]
  have h14 := integral_one_add_norm_le hg hg2 hD1 hD
  have hpre : 0 ≤ 2 * Real.pi * S * eb := by positivity
  calc 2 * Real.pi * S * eb * ∫ ω in (⋃ z ∈ (Finset.univ : Finset Z), A z), (1 + ‖g ω‖) ∂μ
      ≤ 2 * Real.pi * S * eb * (1.4 * D) := mul_le_mul_of_nonneg_left (hle.trans h14) hpre
    _ = (2 * Real.pi * 1.4) * (S * D * eb) := by ring
    _ ≤ 9 * (S * D * eb) := mul_le_mul_of_nonneg_right two_pi_mul_le (by positivity)
    _ = 9 * S * D * eb := by ring

end U12Q5
