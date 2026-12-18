import U11M6r_Main

/-!
# The second-moment bilinear form and operator `Gamma`

Along the path `M_μ = 1 + (e^{-μ} - 1) E_i` of linear maps on `E = V ⊕ R^N`, the second-moment
difference bilinear form `Bform E μ w y` is defined as
`2π ((∫ Φ0 · (∑_i ⟨g_i, w⟩ ⟨g_i, y⟩) · wt) / Fnum μ - (∫ (∑_i ⟨g_i, w⟩ ⟨g_i, y⟩) · wt) / Fden μ)`
with `g_i = M_μ (toES (u i))`.

This module establishes the integrability of the quadratic and exponent-derivative integrands,
bilinearity and symmetry of `Bform`, construction of the continuous linear operator `gammaOp E μ`
satisfying `⟨y, gammaOp E μ w⟩ = Bform E μ w y`, and continuity of `Fnum`, `Fden`, and `Bform`
in the parameter `μ`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace Topology

namespace U11M6

variable {n N : ℕ}

/-- The exponent derivative `τ(a, y) = -2π ∑_i ⟨M_a y_i, E_i (M_a y_i)⟩` along the path
`M_a = 1 + (e^{-a} - 1) E_i`. -/
def tau {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) (y : Fin m → VS n × RN N) : ℝ :=
  -2 * π * ∑ i, ⟪Mμ Ei a (toES n N (y i)), Ei (Mμ Ei a (toES n N (y i)))⟫

/-- The expectation `E[τ]` under the Gaussian weight `wt E.Ei μ / E.Fden μ`. -/
def Eτ (E : Exp n N) (μ : ℝ) : ℝ :=
  (∫ y, tau E.Ei μ y * wt E.Ei μ y ∂(νm E.b N E.m)) / E.Fden μ

/-- The weighted expectation `E[Φ0 · τ]` under `wt E.Ei μ / E.Fden μ`. -/
def EΦτ (E : Exp n N) (μ : ℝ) : ℝ :=
  (∫ y, E.Φ0 y * tau E.Ei μ y * wt E.Ei μ y ∂(νm E.b N E.m)) / E.Fden μ

/-- The second-moment difference bilinear form `Bform E μ w y` in slot coordinates. -/
def Bform (E : Exp n N) (μ : ℝ) (w y : ES n N) : ℝ :=
  2 * π *
    ((∫ u, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m)) / E.Fnum μ -
     (∫ u, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m)) / E.Fden μ)

/-! ### Positivity of the numerator and pointwise bounds -/

/-- Strict positivity of the unnormalized acceptance integral `E.Fnum μ`. -/
theorem Exp.Fnum_pos (E : Exp n N) (μ : ℝ) : 0 < E.Fnum μ := by
  have hden : 0 < E.Fden μ := E.Fden_pos μ
  have hhalf : 1 / 2 ≤ E.Fμ μ := E.Fμ_ge_half μ
  rw [Exp.Fμ, le_div_iff₀ hden] at hhalf
  linarith

private lemma abs_le_abs_add_one_of_mem_ball {μ a : ℝ} (ha : a ∈ Metric.ball μ 1) :
    |a| ≤ |μ| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq] at ha
  have hsplit : a = (a - μ) + μ := by ring
  calc |a| = |(a - μ) + μ| := by rw [← hsplit]
    _ ≤ |a - μ| + |μ| := abs_add_le (a - μ) μ
    _ ≤ |μ| + 1 := by linarith

private lemma norm_Mμ_toES_sq_le {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (a : ℝ) (g : VS n × RN N) :
    ‖Mμ Ei a (toES n N g)‖ ^ 2 ≤ 2 * Real.exp (2 * |a|) * ‖g‖ ^ 2 := by
  have hle := norm_Mμ_le hsa hidem a (toES n N g)
  have hsq : ‖Mμ Ei a (toES n N g)‖ ^ 2 ≤ Real.exp (2 * |a|) * ‖toES n N g‖ ^ 2 := by
    calc ‖Mμ Ei a (toES n N g)‖ ^ 2
        ≤ (Real.exp |a| * ‖toES n N g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = Real.exp (2 * |a|) * ‖toES n N g‖ ^ 2 := by
          rw [mul_pow, sq (Real.exp |a|), ← Real.exp_add]; congr 2; ring
  have hnorm : ‖toES n N g‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
    rw [norm_toES_sq]
    exact sum_sq_le_two_prod_norm_sq g
  calc ‖Mμ Ei a (toES n N g)‖ ^ 2
      ≤ Real.exp (2 * |a|) * ‖toES n N g‖ ^ 2 := hsq
    _ ≤ Real.exp (2 * |a|) * (2 * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = 2 * Real.exp (2 * |a|) * ‖g‖ ^ 2 := by ring

private lemma abs_sum_inner_mul_le {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) {m : ℕ}
    (a : ℝ) (u : Fin m → VS n × RN N) (w y : ES n N) :
    |∑ i, ⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫| ≤
      2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
  have h1 : |∑ i, ⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫| ≤
      ∑ i, |⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫| ≤
      ∑ i, 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have hw := abs_real_inner_le_norm (Mμ Ei a (toES n N (u i))) w
    have hy := abs_real_inner_le_norm (Mμ Ei a (toES n N (u i))) y
    have hnorm := norm_Mμ_toES_sq_le hsa hidem a (u i)
    calc |⟪Mμ Ei a (toES n N (u i)), w⟫| * |⟪Mμ Ei a (toES n N (u i)), y⟫|
        ≤ (‖Mμ Ei a (toES n N (u i))‖ * ‖w‖) * (‖Mμ Ei a (toES n N (u i))‖ * ‖y‖) :=
          mul_le_mul hw hy (abs_nonneg _) (by positivity)
      _ = ‖w‖ * ‖y‖ * ‖Mμ Ei a (toES n N (u i))‖ ^ 2 := by ring
      _ ≤ ‖w‖ * ‖y‖ * (2 * Real.exp (2 * |a|) * ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := by ring
  have hC : 0 ≤ 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ := by positivity
  calc |∑ i, ⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫|
      ≤ ∑ i, 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := h1.trans h2
    _ = 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * ∑ i, ‖u i‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC

private lemma inner_Ei_eq_norm_sq {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (x : ES n N) :
    ⟪x, Ei x⟫ = ‖Ei x‖ ^ 2 := by
  have hE : Ei (Ei x) = Ei x := by
    have := congrArg (fun T : ES n N →L[ℝ] ES n N => T x) hidem
    simpa using this
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have h1 := hs x (Ei x)
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [← real_inner_self_eq_norm_sq, h1, hE]

private lemma abs_tau_le {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) {m : ℕ}
    (a : ℝ) (u : Fin m → VS n × RN N) :
    |tau Ei a u| ≤ 4 * π * Real.exp (2 * |a|) * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
  unfold tau
  have hterm : ∀ i : Fin m,
      0 ≤ ⟪Mμ Ei a (toES n N (u i)), Ei (Mμ Ei a (toES n N (u i)))⟫ ∧
      ⟪Mμ Ei a (toES n N (u i)), Ei (Mμ Ei a (toES n N (u i)))⟫ ≤
        2 * Real.exp (2 * |a|) * ‖u i‖ ^ 2 := by
    intro i
    rw [inner_Ei_eq_norm_sq hsa hidem]
    have hsplit := norm_sq_split hsa hidem (Mμ Ei a (toES n N (u i)))
    have hle1 : ‖Ei (Mμ Ei a (toES n N (u i)))‖ ^ 2 ≤ ‖Mμ Ei a (toES n N (u i))‖ ^ 2 := by
      linarith [sq_nonneg ‖Mμ Ei a (toES n N (u i)) - Ei (Mμ Ei a (toES n N (u i)))‖]
    exact ⟨sq_nonneg _, hle1.trans (norm_Mμ_toES_sq_le hsa hidem a (u i))⟩
  have hsum_nn : 0 ≤ ∑ i, ⟪Mμ Ei a (toES n N (u i)), Ei (Mμ Ei a (toES n N (u i)))⟫ :=
    Finset.sum_nonneg fun i _ => (hterm i).1
  rw [abs_mul, abs_of_neg (by linarith [Real.pi_pos] : -2 * π < 0), abs_of_nonneg hsum_nn]
  have hsum_le : ∑ i, ⟪Mμ Ei a (toES n N (u i)), Ei (Mμ Ei a (toES n N (u i)))⟫ ≤
      2 * Real.exp (2 * |a|) * ∑ i, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hpi : 0 ≤ -(-2 * π) := by linarith [Real.pi_pos]
  calc -(-2 * π) * ∑ i, ⟪Mμ Ei a (toES n N (u i)), Ei (Mμ Ei a (toES n N (u i)))⟫
      ≤ -(-2 * π) * (2 * Real.exp (2 * |a|) * ∑ i, ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hpi
    _ = 4 * π * Real.exp (2 * |a|) * ∑ i, ‖u i‖ ^ 2 := by ring
    _ ≤ 4 * π * Real.exp (2 * |a|) * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-! ### Continuity of pointwise integrands -/

private lemma continuous_Mμ_eval_param (Ei : ES n N →L[ℝ] ES n N) (x : ES n N) :
    Continuous fun a : ℝ => Mμ Ei a x := by
  have heq : (fun a : ℝ => Mμ Ei a x) = fun a : ℝ => x + (Real.exp (-a) - 1) • Ei x :=
    funext fun a => Mμ_apply a x
  rw [heq]
  exact continuous_const.add
    (((Real.continuous_exp.comp continuous_neg).sub continuous_const).smul continuous_const)

private lemma continuous_wt_param {m : ℕ} (Ei : ES n N →L[ℝ] ES n N)
    (u : Fin m → VS n × RN N) :
    Continuous fun a : ℝ => wt Ei a u := by
  unfold wt
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((continuous_Mμ_eval_param Ei (toES n N (u i))).norm).pow 2))

private lemma continuous_wt_sample {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (wt Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold wt
  simp_rw [← toESL_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).norm).pow 2))

private lemma continuous_quad_param {m : ℕ} (Ei : ES n N →L[ℝ] ES n N)
    (u : Fin m → VS n × RN N) (w y : ES n N) :
    Continuous fun a : ℝ =>
      ∑ i, ⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫ :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_Mμ_eval_param Ei (toES n N (u i))).inner continuous_const).mul
      ((continuous_Mμ_eval_param Ei (toES n N (u i))).inner continuous_const)

private lemma continuous_quad_sample {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ)
    (w y : ES n N) :
    Continuous fun u : Fin m → VS n × RN N =>
      ∑ i, ⟪Mμ Ei a (toES n N (u i)), w⟫ * ⟪Mμ Ei a (toES n N (u i)), y⟫ := by
  simp_rw [← toESL_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).inner
      continuous_const).mul
    ((((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).inner
      continuous_const)

private lemma continuous_tau_sample {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (tau Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold tau
  simp_rw [← toESL_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h1 : Continuous fun u : Fin m → VS n × RN N => Mμ Ei a (toESL n N (u i)) :=
    ((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)
  exact h1.inner (Ei.continuous.comp h1)

/-! ### Integrability of quadratic and `tau` integrands -/

private lemma Exp.abs_Φ0_le_one (E : Exp n N) (u : Fin E.m → VS n × RN N) : |E.Φ0 u| ≤ 1 := by
  rw [abs_le]
  have hu := E.Φ0_bd u
  constructor <;> linarith

/-- Integrability of `Φ * (∑_i ⟨g_i, w⟩ ⟨g_i, y⟩) * wt` for any measurable bounded function `Φ`. -/
theorem integrable_quad_weighted (E : Exp n N) {Φ : (Fin E.m → VS n × RN N) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1) (μ : ℝ) (w y : ES n N) :
    Integrable (fun u =>
      Φ u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) *
        wt E.Ei μ u) (νm E.b N E.m) := by
  obtain ⟨c, hc, hdom⟩ := E.dom_wt μ
  have hdom1 := integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set C : ℝ := 2 * Real.exp (2 * |μ|) * ‖w‖ * ‖y‖
  have hmeas : AEStronglyMeasurable (fun u =>
      Φ u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) *
        wt E.Ei μ u) (νm E.b N E.m) :=
    ((hΦm.mul (continuous_quad_sample E.Ei μ w y).measurable).mul
      (continuous_wt_sample E.Ei μ).measurable).aestronglyMeasurable
  refine (hdom1.const_mul C).mono' hmeas (ae_of_all _ fun u => ?_)
  have hwt_pos : 0 < wt E.Ei μ u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hwt_pos.le]
  have hq := abs_sum_inner_mul_le E.Ei_sa E.Ei_idem μ u w y
  have hwt := hdom μ (Metric.mem_ball_self zero_lt_one) u
  have hC : 0 ≤ C := by positivity
  calc |Φ u| * |∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫| *
          wt E.Ei μ u
      ≤ 1 * (C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hΦb u) hq (abs_nonneg _) zero_le_one) hwt hwt_pos.le ?_
        positivity
    _ = C * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring

/-- Integrability of `E.Φ0 * (∑_i ⟨g_i, w⟩ ⟨g_i, y⟩) * wt`. -/
theorem integrable_quad_Φ0 (E : Exp n N) (μ : ℝ) (w y : ES n N) :
    Integrable (fun u =>
      E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) *
        wt E.Ei μ u) (νm E.b N E.m) :=
  integrable_quad_weighted E E.Φ0_meas E.abs_Φ0_le_one μ w y

/-- Integrability of `(∑_i ⟨g_i, w⟩ ⟨g_i, y⟩) * wt`. -/
theorem integrable_quad (E : Exp n N) (μ : ℝ) (w y : ES n N) :
    Integrable (fun u =>
      (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) *
        wt E.Ei μ u) (νm E.b N E.m) := by
  simpa only [one_mul] using
    integrable_quad_weighted E (Φ := fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num) μ w y

/-- Integrability of `Φ * tau * wt` for any measurable bounded function `Φ`. -/
theorem integrable_tau_weighted (E : Exp n N) {Φ : (Fin E.m → VS n × RN N) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1) (μ : ℝ) :
    Integrable (fun u => Φ u * tau E.Ei μ u * wt E.Ei μ u) (νm E.b N E.m) := by
  obtain ⟨c, hc, hdom⟩ := E.dom_wt μ
  have hdom1 := integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set C : ℝ := 4 * π * Real.exp (2 * |μ|)
  have hmeas : AEStronglyMeasurable (fun u => Φ u * tau E.Ei μ u * wt E.Ei μ u) (νm E.b N E.m) :=
    ((hΦm.mul (continuous_tau_sample E.Ei μ).measurable).mul
      (continuous_wt_sample E.Ei μ).measurable).aestronglyMeasurable
  refine (hdom1.const_mul C).mono' hmeas (ae_of_all _ fun u => ?_)
  have hwt_pos : 0 < wt E.Ei μ u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hwt_pos.le]
  have htau := abs_tau_le E.Ei_sa E.Ei_idem μ u
  have hwt := hdom μ (Metric.mem_ball_self zero_lt_one) u
  have hC : 0 ≤ C := by positivity
  calc |Φ u| * |tau E.Ei μ u| * wt E.Ei μ u
      ≤ 1 * (C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hΦb u) htau (abs_nonneg _) zero_le_one) hwt hwt_pos.le ?_
        positivity
    _ = C * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring

/-- Integrability of `tau * wt`. -/
theorem integrable_tau_wt (E : Exp n N) (μ : ℝ) :
    Integrable (fun u => tau E.Ei μ u * wt E.Ei μ u) (νm E.b N E.m) := by
  simpa only [one_mul] using
    integrable_tau_weighted E (Φ := fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num) μ

/-- Integrability of `E.Φ0 * tau * wt`. -/
theorem integrable_Φ0_tau_wt (E : Exp n N) (μ : ℝ) :
    Integrable (fun u => E.Φ0 u * tau E.Ei μ u * wt E.Ei μ u) (νm E.b N E.m) :=
  integrable_tau_weighted E E.Φ0_meas E.abs_Φ0_le_one μ

/-! ### Symmetry, bilinearity, and construction of `gammaOp` -/

/-- Symmetry of the bilinear form `Bform E μ`. -/
theorem Bform_symm (E : Exp n N) (μ : ℝ) (w y : ES n N) :
    Bform E μ w y = Bform E μ y w := by
  unfold Bform
  have hsum : ∀ u : Fin E.m → VS n × RN N,
      (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) =
      (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), y⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), w⟫) := fun u =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hsum]

/-- Additivity of `Bform E μ` in the second vector argument. -/
theorem Bform_add_right (E : Exp n N) (μ : ℝ) (w y₁ y₂ : ES n N) :
    Bform E μ w (y₁ + y₂) = Bform E μ w y₁ + Bform E μ w y₂ := by
  unfold Bform
  have h1 : (fun u : Fin E.m → VS n × RN N =>
      E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y₁ + y₂⟫) * wt E.Ei μ u) =
      fun u =>
        (E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y₁⟫) * wt E.Ei μ u) +
        (E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y₂⟫) * wt E.Ei μ u) := by
    funext u
    simp_rw [inner_add_right, mul_add, Finset.sum_add_distrib]
    ring
  have h2 : (fun u : Fin E.m → VS n × RN N =>
      (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y₁ + y₂⟫) * wt E.Ei μ u) =
      fun u =>
        ((∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y₁⟫) * wt E.Ei μ u) +
        ((∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y₂⟫) * wt E.Ei μ u) := by
    funext u
    simp_rw [inner_add_right, mul_add, Finset.sum_add_distrib]
    ring
  rw [h1, h2, integral_add (integrable_quad_Φ0 E μ w y₁) (integrable_quad_Φ0 E μ w y₂),
    integral_add (integrable_quad E μ w y₁) (integrable_quad E μ w y₂)]
  ring

/-- Homogeneity of `Bform E μ` in the second vector argument. -/
theorem Bform_smul_right (E : Exp n N) (μ : ℝ) (w : ES n N) (c : ℝ) (y : ES n N) :
    Bform E μ w (c • y) = c * Bform E μ w y := by
  unfold Bform
  have h1 : (fun u : Fin E.m → VS n × RN N =>
      E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), c • y⟫) * wt E.Ei μ u) =
      fun u => c * (E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u) := by
    funext u
    have hs : (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), c • y⟫) =
        c * ∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      ring
    rw [hs]
    ring
  have h2 : (fun u : Fin E.m → VS n × RN N =>
      (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), c • y⟫) * wt E.Ei μ u) =
      fun u => c * ((∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u) := by
    funext u
    have hs : (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), c • y⟫) =
        c * ∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ * ⟪Mμ E.Ei μ (toES n N (u i)), y⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      ring
    rw [hs]
    ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  ring

/-- Additivity of `Bform E μ` in the first vector argument. -/
theorem Bform_add_left (E : Exp n N) (μ : ℝ) (w₁ w₂ y : ES n N) :
    Bform E μ (w₁ + w₂) y = Bform E μ w₁ y + Bform E μ w₂ y := by
  rw [Bform_symm E μ (w₁ + w₂) y, Bform_add_right, Bform_symm E μ y w₁, Bform_symm E μ y w₂]

/-- Homogeneity of `Bform E μ` in the first vector argument. -/
theorem Bform_smul_left (E : Exp n N) (μ : ℝ) (c : ℝ) (w y : ES n N) :
    Bform E μ (c • w) y = c * Bform E μ w y := by
  rw [Bform_symm E μ (c • w) y, Bform_smul_right, Bform_symm E μ y w]

/-- The linear functional `y ↦ Bform E μ w y` on `ES n N`. -/
def BformRightLin (E : Exp n N) (μ : ℝ) (w : ES n N) : ES n N →ₗ[ℝ] ℝ where
  toFun y := Bform E μ w y
  map_add' y₁ y₂ := Bform_add_right E μ w y₁ y₂
  map_smul' c y := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact Bform_smul_right E μ w c y

/-- The linear map `Γ_μ` on `ES n N` representing `Bform E μ` via inner-product duality. -/
def gammaLin (E : Exp n N) (μ : ℝ) : ES n N →ₗ[ℝ] ES n N where
  toFun w := (InnerProductSpace.toDual ℝ (ES n N)).symm
    (LinearMap.toContinuousLinearMap (BformRightLin E μ w))
  map_add' w₁ w₂ := by
    refine ext_inner_right ℝ fun y => ?_
    rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact Bform_add_left E μ w₁ w₂ y
  map_smul' c w := by
    refine ext_inner_right ℝ fun y => ?_
    rw [RingHom.id_apply, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    exact Bform_smul_left E μ c w y

/-- The second-moment difference operator `Γ_μ : ES n N →L[ℝ] ES n N` uniquely characterized by
`⟨y, gammaOp E μ w⟩ = Bform E μ w y`. -/
def gammaOp (E : Exp n N) (μ : ℝ) : ES n N →L[ℝ] ES n N :=
  LinearMap.toContinuousLinearMap (gammaLin E μ)

/-- Characterizing inner-product identity for `gammaOp E μ`. -/
theorem inner_gammaOp (E : Exp n N) (μ : ℝ) (w y : ES n N) :
    ⟪y, gammaOp E μ w⟫ = Bform E μ w y := by
  rw [real_inner_comm]
  change ⟪(InnerProductSpace.toDual ℝ (ES n N)).symm
    (LinearMap.toContinuousLinearMap (BformRightLin E μ w)), y⟫ = Bform E μ w y
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-! ### Continuity of `Fnum`, `Fden`, and `Bform` in `μ` -/

private lemma continuous_weighted_wt (E : Exp n N) {Φ : (Fin E.m → VS n × RN N) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1) :
    Continuous fun μ : ℝ => ∫ u, Φ u * wt E.Ei μ u ∂(νm E.b N E.m) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  obtain ⟨c, hc, hdom⟩ := E.dom_wt μ₀
  have hdom0 : Integrable (fun u : Fin E.m → VS n × RN N => ∏ i, Real.exp (-c * ‖u i‖ ^ 2))
      (νm E.b N E.m) := by
    simpa only [pow_zero, one_mul] using integrable_dom (N := N) (m := E.m) E.hb 0 hc
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun a =>
      (hΦm.mul (continuous_wt_sample E.Ei a).measurable).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ zero_lt_one) fun a ha =>
      ae_of_all _ fun u => ?_)
    hdom0
    (ae_of_all _ fun u => (continuous_const.mul (continuous_wt_param E.Ei u)).continuousAt)
  have hwt_pos : 0 < wt E.Ei a u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt_pos.le]
  calc |Φ u| * wt E.Ei a u
      ≤ 1 * wt E.Ei a u := mul_le_mul_of_nonneg_right (hΦb u) hwt_pos.le
    _ = wt E.Ei a u := one_mul _
    _ ≤ ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := hdom a ha u

/-- Continuity of the numerator `E.Fnum` in `μ`. -/
theorem continuous_Fnum (E : Exp n N) : Continuous E.Fnum :=
  continuous_weighted_wt E E.Φ0_meas E.abs_Φ0_le_one

/-- Continuity of the denominator `E.Fden` in `μ`. -/
theorem continuous_Fden (E : Exp n N) : Continuous E.Fden := by
  have heq : E.Fden = fun μ => ∫ u, (1 : ℝ) * wt E.Ei μ u ∂(νm E.b N E.m) := by
    funext μ
    simp [Exp.Fden]
  rw [heq]
  exact continuous_weighted_wt E (Φ := fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num)

private lemma continuous_weighted_quad (E : Exp n N) {Φ : (Fin E.m → VS n × RN N) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1) (w y : ES n N) :
    Continuous fun μ : ℝ =>
      ∫ u, Φ u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  obtain ⟨c, hc, hdom⟩ := E.dom_wt μ₀
  have hdom1 := integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set C : ℝ := 2 * Real.exp (2 * (|μ₀| + 1)) * ‖w‖ * ‖y‖
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun a =>
      ((hΦm.mul (continuous_quad_sample E.Ei a w y).measurable).mul
        (continuous_wt_sample E.Ei a).measurable).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ zero_lt_one) fun a ha =>
      ae_of_all _ fun u => ?_)
    (hdom1.const_mul C)
    (ae_of_all _ fun u =>
      ((continuous_const.mul (continuous_quad_param E.Ei u w y)).mul
        (continuous_wt_param E.Ei u)).continuousAt)
  have hwt_pos : 0 < wt E.Ei a u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hwt_pos.le]
  have habs := abs_le_abs_add_one_of_mem_ball ha
  have hexp_le : Real.exp (2 * |a|) ≤ Real.exp (2 * (|μ₀| + 1)) :=
    Real.exp_le_exp.2 (by linarith)
  have hq : |∑ i, ⟪Mμ E.Ei a (toES n N (u i)), w⟫ * ⟪Mμ E.Ei a (toES n N (u i)), y⟫| ≤
      C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
    refine (abs_sum_inner_mul_le E.Ei_sa E.Ei_idem a u w y).trans ?_
    have hnn : 0 ≤ (1 + ∑ i : Fin E.m, ‖u i‖ ^ 2) ^ 1 := by
      rw [pow_one]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcoeff : 2 * Real.exp (2 * |a|) * ‖w‖ * ‖y‖ ≤ C := by
      simp only [C]
      gcongr
    exact mul_le_mul_of_nonneg_right hcoeff hnn
  have hwt := hdom a ha u
  have hC : 0 ≤ C := by positivity
  calc |Φ u| * |∑ i, ⟪Mμ E.Ei a (toES n N (u i)), w⟫ * ⟪Mμ E.Ei a (toES n N (u i)), y⟫| *
          wt E.Ei a u
      ≤ 1 * (C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hΦb u) hq (abs_nonneg _) zero_le_one) hwt hwt_pos.le ?_
        positivity
    _ = C * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring

/-- Continuity of `μ ↦ Bform E μ w y` for fixed vectors `w` and `y`. -/
theorem continuous_Bform (E : Exp n N) (w y : ES n N) :
    Continuous fun μ : ℝ => Bform E μ w y := by
  have h1 := continuous_weighted_quad E E.Φ0_meas E.abs_Φ0_le_one w y
  have h2 : Continuous fun μ : ℝ =>
      ∫ u, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m) := by
    have heq := continuous_weighted_quad E (Φ := fun _ => (1 : ℝ)) measurable_const
      (fun _ => by norm_num) w y
    simpa only [one_mul] using heq
  unfold Bform
  exact continuous_const.mul
    ((h1.div (continuous_Fnum E) fun μ => (E.Fnum_pos μ).ne').sub
      (h2.div (continuous_Fden E) fun μ => (E.Fden_pos μ).ne'))

end U11M6

end
