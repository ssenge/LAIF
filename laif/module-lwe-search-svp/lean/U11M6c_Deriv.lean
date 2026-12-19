import Mathlib
import U11M6b_Main

/-!
# Differentiation of the acceptance integrals along the path `M_a`

For the Gaussian weight `wt Ei a y = exp (-π ∑ ‖M_a y_i‖²)` over the measure `νm b N m`, the
numerator `∫ Φ0 · wt` and the denominator `∫ wt` are differentiable in `a`, with derivative
`∫ (-τ) · Φ0 · wt` and `∫ (-τ) · wt`, where `τ = -2π ∑ ⟨x_i, E x_i⟩`, `x_i = M_a y_i`.
The quotient `F = Fnum / Fden` is `C^1` with `F' = F · E[τ] - E_Φ[τ]`.
-/

noncomputable section

open Real MeasureTheory Set Filter Topology U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N m : ℕ}

/-- Scalar multiplication on `E` is continuous (it is bounded). -/
instance instContinuousSMulESc (n N : ℕ) : ContinuousSMul ℝ (ES n N) :=
  IsBoundedSMul.continuousSMul

/-- The derivative weight `τ(a,y) = -2π ∑_i ⟨x_i, E x_i⟩` with `x_i = M_a y_i`. -/
def tau (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) (y : Fin m → VS n × RN N) : ℝ :=
  -2 * π * ∑ i, inner ℝ (Mμ Ei a (toES n N (y i))) (Ei (Mμ Ei a (toES n N (y i))))

theorem Ei_Ei_apply {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei) (y : ES n N) :
    Ei (Ei y) = Ei y := by
  have := congrArg (fun T : ES n N →L[ℝ] ES n N => T y) hid
  simpa using this

theorem Ei_Mμ_apply {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei) (a : ℝ) (x : ES n N) :
    Ei (Mμ Ei a x) = Real.exp (-a) • Ei x := by
  rw [Mμ_apply, map_add, map_smul, Ei_Ei_apply hid, sub_smul, one_smul]
  abel

theorem hasDerivAt_Mμ_path (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) (x : ES n N) :
    HasDerivAt (fun t : ℝ => Mμ Ei t x) (((-Real.exp (-a) : ℝ)) • (Ei x : ES n N)) a := by
  have h : HasDerivAt (fun a : ℝ => Real.exp (-a) - 1) (-Real.exp (-a)) a := by
    have := (((hasDerivAt_id a).neg).exp).sub_const 1
    convert this using 1 <;> simp
  have e : (fun t : ℝ => Mμ Ei t x) = fun t : ℝ => x + (Real.exp (-t) - 1) • Ei x := by
    funext t
    simp only [Mμ, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
  rw [e]
  exact (h.smul_const (Ei x)).const_add x

theorem hasDerivAt_wt {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei) (a : ℝ)
    (y : Fin m → VS n × RN N) :
    HasDerivAt (fun t => wt Ei t y) (-(tau Ei a y) * wt Ei a y) a := by
  have hterm : ∀ i : Fin m, HasDerivAt (fun t => ‖Mμ Ei t (toES n N (y i))‖ ^ 2)
      (2 * inner ℝ (Mμ Ei a (toES n N (y i))) ((-Real.exp (-a)) • Ei (toES n N (y i)))) a :=
    fun i => (hasDerivAt_Mμ_path Ei a (toES n N (y i))).norm_sq
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have h2 := (hsum.const_mul (-π)).exp
  have e1 : (fun t => wt Ei t y) = fun t =>
      Real.exp (-π * ∑ i, ‖Mμ Ei t (toES n N (y i))‖ ^ 2) := rfl
  rw [e1]
  convert h2 using 1
  have : ∀ i : Fin m, inner ℝ (Mμ Ei a (toES n N (y i))) ((-Real.exp (-a)) • Ei (toES n N (y i)))
      = - inner ℝ (Mμ Ei a (toES n N (y i))) (Ei (Mμ Ei a (toES n N (y i)))) := by
    intro i
    rw [Ei_Mμ_apply hid, inner_smul_right, inner_smul_right]
    ring
  simp only [this, tau, wt, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem tau_term_le {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {a B : ℝ} (ha : |a| ≤ B) (g : VS n × RN N) :
    |inner ℝ (Mμ Ei a (toES n N g)) (Ei (Mμ Ei a (toES n N g)))| ≤
      ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2)) := by
  set x := toES n N g
  have h1 : ‖Mμ Ei a x‖ ≤ Real.exp B * ‖x‖ :=
    (norm_Mμ_le hsa hid a x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (norm_nonneg _))
  have h2 : ‖Mμ Ei a x‖ ^ 2 ≤ (Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2) := by
    calc ‖Mμ Ei a x‖ ^ 2 ≤ (Real.exp B * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (Real.exp B) ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ (Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [show ‖x‖ ^ 2 = ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2 from norm_toES_sq g]
          exact sum_sq_le_two_prod_norm_sq g
  calc |inner ℝ (Mμ Ei a x) (Ei (Mμ Ei a x))|
      ≤ ‖Mμ Ei a x‖ * ‖Ei (Mμ Ei a x)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Mμ Ei a x‖ * (‖Ei‖ * ‖Mμ Ei a x‖) :=
        mul_le_mul_of_nonneg_left (Ei.le_opNorm _) (norm_nonneg _)
    _ = ‖Ei‖ * ‖Mμ Ei a x‖ ^ 2 := by ring
    _ ≤ ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem abs_tau_le {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {a B : ℝ} (ha : |a| ≤ B) (y : Fin m → VS n × RN N) :
    |tau Ei a y| ≤ (4 * π * ‖Ei‖ * (Real.exp B) ^ 2) * (1 + ∑ i, ‖y i‖ ^ 2) := by
  unfold tau
  have hs : |∑ i, inner ℝ (Mμ Ei a (toES n N (y i))) (Ei (Mμ Ei a (toES n N (y i))))| ≤
      ∑ i, ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖y i‖ ^ 2)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => tau_term_le hsa hid ha (y i))
  have hsum : ∑ i : Fin m, ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖y i‖ ^ 2)) =
      2 * ‖Ei‖ * (Real.exp B) ^ 2 * ∑ i, ‖y i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [abs_mul, show |(-2 * π : ℝ)| = 2 * π by
    rw [abs_of_neg (by nlinarith [Real.pi_pos])]; ring]
  have hS : 0 ≤ ∑ i : Fin m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ ‖Ei‖ * (Real.exp B) ^ 2 := by positivity
  calc 2 * π * |∑ i, inner ℝ (Mμ Ei a (toES n N (y i))) (Ei (Mμ Ei a (toES n N (y i))))|
      ≤ 2 * π * (2 * ‖Ei‖ * (Real.exp B) ^ 2 * ∑ i, ‖y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hs.trans_eq hsum) (by positivity)
    _ ≤ (4 * π * ‖Ei‖ * (Real.exp B) ^ 2) * (1 + ∑ i, ‖y i‖ ^ 2) := by
        nlinarith [mul_nonneg Real.pi_pos.le hE, mul_nonneg (mul_nonneg Real.pi_pos.le hE) hS]

theorem continuous_tau (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (tau Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold tau
  simp_rw [← toESL_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h1 : Continuous fun u : Fin m → VS n × RN N => Mμ Ei a (toESL n N (u i)) :=
    ((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)
  exact h1.inner (Ei.continuous.comp h1)

theorem continuous_wt (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (wt Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold wt
  simp_rw [← toESL_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((((Mμ Ei a).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).norm).pow 2))

/-- Uniform polynomial-times-Gaussian bound for the derivative integrand near `μ`. -/
theorem deriv_dom {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {g : (Fin m → VS n × RN N) → ℝ} (hgb : ∀ y, |g y| ≤ 1) (μ : ℝ) :
    ∃ c > 0, ∃ K : ℝ, ∀ y : Fin m → VS n × RN N, ∀ x ∈ Metric.ball μ 1,
      ‖(-(tau Ei x y)) * g y * wt Ei x y‖ ≤
        K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) := by
  obtain ⟨c, hc, hdom⟩ := dom_wt (m := m) hsa hid μ
  refine ⟨c, hc, 4 * π * ‖Ei‖ * (Real.exp (|μ| + 1)) ^ 2, ?_⟩
  intro y x hx
  have hxa : |x| ≤ |μ| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    calc |x| = |(x - μ) + μ| := by rw [sub_add_cancel]
      _ ≤ |x - μ| + |μ| := abs_add_le _ _
      _ ≤ |μ| + 1 := by linarith
  have hw0 : 0 < wt Ei x y := Real.exp_pos _
  have hwd := hdom x hx y
  have ht := abs_tau_le hsa hid hxa y
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hw0]
  have hg1 := hgb y
  have hP : 0 ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hS : 0 ≤ 1 + ∑ i, ‖y i‖ ^ 2 := by positivity
  calc |tau Ei x y| * |g y| * wt Ei x y
      ≤ ((4 * π * ‖Ei‖ * (Real.exp (|μ| + 1)) ^ 2) * (1 + ∑ i, ‖y i‖ ^ 2)) * 1 *
        ∏ i, Real.exp (-c * ‖y i‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- Differentiation under the integral sign for `a ↦ ∫ g · wt a`, `g` measurable with `|g| ≤ 1`. -/
theorem hasDerivAt_integral_wt {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {g : (Fin m → VS n × RN N) → ℝ} (hg : Measurable g) (hgb : ∀ y, |g y| ≤ 1) (μ : ℝ) :
    HasDerivAt (fun a => ∫ y, g y * wt Ei a y ∂(νm b N m))
      (∫ y, (-(tau Ei μ y)) * g y * wt Ei μ y ∂(νm b N m)) μ := by
  obtain ⟨c, hc, K, hbd⟩ := deriv_dom hsa hid hgb μ
  have hint1 := integrable_dom (N := N) (m := m) hb 1 hc
  have hbound_int : Integrable (fun y : Fin m → VS n × RN N =>
      K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2))) (νm b N m) :=
    hint1.const_mul K
  have hmeasF : ∀ a, AEStronglyMeasurable (fun y => g y * wt Ei a y) (νm b N m) := fun a =>
    (hg.mul (continuous_wt Ei a).measurable).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (fun y => (-(tau Ei μ y)) * g y * wt Ei μ y) (νm b N m) :=
    (((continuous_tau Ei μ).measurable.neg.mul hg).mul
      (continuous_wt Ei μ).measurable).aestronglyMeasurable
  have hb' : ∀ y : Fin m → VS n × RN N, ∀ x ∈ Metric.ball μ 1,
      ‖(-(tau Ei x y)) * g y * wt Ei x y‖ ≤
        K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) := fun y x hx => hbd y x hx
  have hdiff : ∀ y : Fin m → VS n × RN N, ∀ x : ℝ,
      HasDerivAt (fun t => g y * wt Ei t y) ((-(tau Ei x y)) * g y * wt Ei x y) x := by
    intro y x
    have := (hasDerivAt_wt hid x y).const_mul (g y)
    convert this using 1
    ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := νm b N m)
    (F := fun a y => g y * wt Ei a y) (F' := fun a y => (-(tau Ei a y)) * g y * wt Ei a y)
    (x₀ := μ) (bound := fun y : Fin m → VS n × RN N =>
      K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)))
    (s := Metric.ball μ 1) (Metric.ball_mem_nhds μ one_pos) (Eventually.of_forall hmeasF)
    (integrable_wt hb hsa hid hg hgb μ) hmeasF'
    (Eventually.of_forall hb') hbound_int (Eventually.of_forall fun y x _ => hdiff y x)
  exact this.2

theorem continuous_tau_a (Ei : ES n N →L[ℝ] ES n N) (y : Fin m → VS n × RN N) :
    Continuous fun a : ℝ => tau Ei a y := by
  unfold tau
  simp only [Mμ_apply]
  fun_prop

theorem continuous_wt_a (Ei : ES n N →L[ℝ] ES n N) (y : Fin m → VS n × RN N) :
    Continuous fun a : ℝ => wt Ei a y := by
  unfold wt
  have hM : ∀ x : ES n N, Continuous fun a : ℝ => Mμ Ei a x := fun x => by
    have heq : (fun a : ℝ => Mμ Ei a x) = fun a : ℝ => x + (Real.exp (-a) - 1) • Ei x :=
      funext fun a => Mμ_apply a x
    rw [heq]
    exact continuous_const.add
      (((Real.continuous_exp.comp continuous_neg).sub continuous_const).smul continuous_const)
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ => ((hM (toES n N (y i))).norm).pow 2))

/-- The derivative integrand has a continuous integral in the parameter. -/
theorem continuous_integral_deriv {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {g : (Fin m → VS n × RN N) → ℝ} (hg : Measurable g) (hgb : ∀ y, |g y| ≤ 1) :
    Continuous fun μ : ℝ => ∫ y, (-(tau Ei μ y)) * g y * wt Ei μ y ∂(νm b N m) := by
  rw [continuous_iff_continuousAt]
  intro μ
  obtain ⟨c, hc, K, hbd⟩ := deriv_dom hsa hid hgb μ
  have hint1 := integrable_dom (N := N) (m := m) hb 1 hc
  refine continuousAt_of_dominated (bound := fun y : Fin m → VS n × RN N =>
      K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2))) ?_ ?_ (hint1.const_mul K) ?_
  · exact Eventually.of_forall fun x =>
      (((continuous_tau Ei x).measurable.neg.mul hg).mul
        (continuous_wt Ei x).measurable).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds μ one_pos] with x hx
    exact Eventually.of_forall fun y => hbd y x hx
  · refine Eventually.of_forall fun y => ?_
    exact ((((continuous_tau_a Ei y).neg.mul continuous_const).mul (continuous_wt_a Ei y))).continuousAt

end U11M6
