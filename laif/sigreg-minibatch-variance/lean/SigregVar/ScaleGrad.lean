import LejepaDyn.NullBias
import SigregVar.DoubleSum

/-!
# Minibatch SIGReg: the variance of the gradient in the scale direction

For a batch `x_1, …, x_N` the statistic of one slice is `T(x) = N ∫ e^{-t²/2} |φ_N(t) - e^{-t²/2}|² dt`
(`epT`), and `T(x) = (1/N) Σ_{j,k} H(x_j, x_k)` with the kernel `H` (`epT_eq_doubleSum`).

* `hasDerivAt_epT_scale`: the derivative in `s` at `s = 1` of `T(√s x)` is `(1/N) Σ_{j,k} G(x_j, x_k)` with
  `G(x, y) = (x ∂₁H + y ∂₂H)(x, y) / 2`.
* `integral_G`: `E G(x, Y) = √π e^{-x²/4} (x²/8 - 1/4) + (√π/4) (3/2)^{-3/2}` for `Y ~ N(0, 1)`.
* `variance_G1`, `scaleGamma_pos`: the variance of this projection is `γ > 0`.
* `variance_deriv_epT`: the exact variance of `T'(1)` for i.i.d. standard normal samples.
* `variance_deriv_epT_bound`: `|Var T'(1) - 4 N γ| ≤ K₀` for every `N ≥ 1`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace SigregVar

/-! ## Definitions -/

/-- The statistic of one slice: `N` times the weighted squared distance of the empirical characteristic function
of the batch to `e^{-t²/2}`. -/
noncomputable def epT {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) * ∫ t : ℝ, exp (-(t ^ 2 / 2)) * (((1 / N : ℝ) * ∑ j, cos (t * x j) - exp (-(t ^ 2 / 2))) ^ 2 +
    ((1 / N : ℝ) * ∑ j, sin (t * x j)) ^ 2)

/-- The kernel of the statistic. -/
noncomputable def kerH (x y : ℝ) : ℝ :=
  √(2 * π) * exp (-((x - y) ^ 2 / 2)) - √π * (exp (-(x ^ 2 / 4)) + exp (-(y ^ 2 / 4))) + √(2 * π / 3)

/-- The partial derivative of the kernel in its first argument. -/
noncomputable def d1H (x y : ℝ) : ℝ :=
  -(√(2 * π) * (x - y) * exp (-((x - y) ^ 2 / 2))) + √π / 2 * x * exp (-(x ^ 2 / 4))

/-- The partial derivative of the kernel in its second argument. -/
noncomputable def d2H (x y : ℝ) : ℝ :=
  √(2 * π) * (x - y) * exp (-((x - y) ^ 2 / 2)) + √π / 2 * y * exp (-(y ^ 2 / 4))

/-- The kernel of the derivative in the scale direction. -/
noncomputable def kerG (x y : ℝ) : ℝ := (x * d1H x y + y * d2H x y) / 2

/-- The first projection `G₁(x) = E G(x, Y)` in closed form. -/
noncomputable def projG (x : ℝ) : ℝ :=
  √π * exp (-(x ^ 2 / 4)) * (x ^ 2 / 8 - 1 / 4) + √π / 4 * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ))

/-- The variance `γ` of the first projection. -/
noncomputable def scaleGamma : ℝ :=
  π / 64 * (3 * (2 : ℝ) ^ (-(5 / 2 : ℝ)) - 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) + 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ))
    - ((3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) - 2 * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)

/-! ## Gaussian integrals -/

lemma integral_gaussian_weight (v : NNReal) (hv : v ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal 0 v) = (√(2 * π * v))⁻¹ * ∫ x, exp (-(x ^ 2 / (2 * v))) * f x := by
  rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal, sub_zero, smul_eq_mul, neg_div]
  ring

/-- `∫ e^{-t²/(2v)} cos(ut) dt = √(2πv) e^{-vu²/2}`. -/
lemma integral_weight_cos (v : NNReal) (hv : v ≠ 0) (u : ℝ) :
    ∫ t : ℝ, exp (-(t ^ 2 / (2 * v))) * cos (u * t) = √(2 * π * v) * exp (-(v * u ^ 2 / 2)) := by
  have h := (LejepaDyn.integral_cos_sin_gaussian v u).1
  rw [integral_gaussian_weight v hv] at h
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : √(2 * π * v) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← h, mul_inv_cancel_left₀ hs]

lemma integrable_weight_cos (a u : ℝ) (ha : 0 < a) :
    Integrable fun t : ℝ => exp (-(a * t ^ 2)) * cos (u * t) := by
  have h := integrable_exp_neg_mul_sq ha
  refine h.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [neg_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

lemma integral_cos1 (u : ℝ) :
    ∫ t : ℝ, exp (-((1 / 2) * t ^ 2)) * cos (u * t) = √(2 * π) * exp (-(u ^ 2 / 2)) := by
  have h := integral_weight_cos 1 one_ne_zero u
  simp only [NNReal.coe_one, mul_one, one_mul] at h
  rw [← h]; congr 1; funext t; congr 2; ring

lemma integral_cos2 (u : ℝ) :
    ∫ t : ℝ, exp (-(1 * t ^ 2)) * cos (u * t) = √π * exp (-(u ^ 2 / 4)) := by
  have h := integral_weight_cos (1 / 2) (by norm_num) u
  push_cast at h
  rw [show 2 * π * (1 / 2) = π by ring, show (1 / 2 : ℝ) * u ^ 2 / 2 = u ^ 2 / 4 by ring] at h
  rw [← h]; congr 1; funext t; congr 2; ring

lemma integral_cos3 :
    ∫ t : ℝ, exp (-((3 / 2) * t ^ 2)) = √(2 * π / 3) := by
  have h := integral_gaussian (3 / 2)
  rw [show π / (3 / 2) = 2 * π / 3 by ring] at h
  rw [← h]; congr 1; funext t; congr 1; ring

/-! ## The kernel form -/

theorem epT_eq_doubleSum {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : epT x = doubleSum kerH x := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set h : Fin N → Fin N → ℝ → ℝ := fun j k t =>
    exp (-((1 / 2) * t ^ 2)) * cos ((x j - x k) * t) - exp (-(1 * t ^ 2)) * cos (x j * t)
      - exp (-(1 * t ^ 2)) * cos (x k * t) + exp (-((3 / 2) * t ^ 2)) with hh
  have i1 : ∀ u, Integrable fun t : ℝ => exp (-((1 / 2) * t ^ 2)) * cos (u * t) :=
    fun u => integrable_weight_cos _ u (by norm_num)
  have i2 : ∀ u, Integrable fun t : ℝ => exp (-(1 * t ^ 2)) * cos (u * t) :=
    fun u => integrable_weight_cos _ u one_pos
  have i3 : Integrable fun t : ℝ => exp (-((3 / 2) * t ^ 2)) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq (b := 3 / 2) (by norm_num)
  have i12 : ∀ j k, Integrable fun t : ℝ => exp (-((1 / 2) * t ^ 2)) * cos ((x j - x k) * t)
      - exp (-(1 * t ^ 2)) * cos (x j * t) := fun j k => (i1 _).sub (i2 _)
  have i123 : ∀ j k, Integrable fun t : ℝ => exp (-((1 / 2) * t ^ 2)) * cos ((x j - x k) * t)
      - exp (-(1 * t ^ 2)) * cos (x j * t) - exp (-(1 * t ^ 2)) * cos (x k * t) :=
    fun j k => (i12 j k).sub (i2 _)
  have ih : ∀ j k, Integrable (h j k) := fun j k => (i123 j k).add i3
  have hint : ∀ j k, ∫ t, h j k t = kerH (x j) (x k) := by
    intro j k
    simp only [hh]
    rw [integral_add (i123 j k) i3, integral_sub (i12 j k) (i2 _), integral_sub (i1 _) (i2 _),
      integral_cos1, integral_cos2, integral_cos2, integral_cos3]
    unfold kerH; ring
  have hpt : ∀ t : ℝ, (N : ℝ) * (exp (-(t ^ 2 / 2)) * (((1 / N : ℝ) * ∑ j, cos (t * x j) - exp (-(t ^ 2 / 2))) ^ 2 +
      ((1 / N : ℝ) * ∑ j, sin (t * x j)) ^ 2)) = (1 / (N : ℝ)) * ∑ j, ∑ k, h j k t := by
    intro t
    have e1 : exp (-((1 / 2) * t ^ 2)) = exp (-(t ^ 2 / 2)) := by congr 1; ring
    have e2 : exp (-(1 * t ^ 2)) = exp (-(t ^ 2 / 2)) * exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : exp (-((3 / 2) * t ^ 2)) = exp (-(t ^ 2 / 2)) * exp (-(t ^ 2 / 2)) * exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    set g := exp (-(t ^ 2 / 2))
    set C := ∑ j, cos (t * x j) with hC
    set S := ∑ j, sin (t * x j) with hS
    have hjk : ∀ j k, h j k t = g * (cos (t * x j) * cos (t * x k) + sin (t * x j) * sin (t * x k))
        - g * g * cos (t * x j) - g * g * cos (t * x k) + g * g * g := by
      intro j k
      simp only [hh, e1, e2, e3]
      rw [show (x j - x k) * t = t * x j - t * x k by ring, cos_sub, mul_comm (x j) t, mul_comm (x k) t]
    have hsum : ∑ j, ∑ k, h j k t = g * (C * C + S * S) - g * g * (N * C) - g * g * (N * C)
        + N * N * (g * g * g) := by
      simp_rw [hjk, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← mul_sum, ← hC, ← hS]
      ring
    rw [hsum]; field_simp; ring
  unfold epT doubleSum
  rw [← integral_const_mul]
  simp_rw [hpt, ← hint]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ih j k]
  simp_rw [integral_finsetSum _ fun k _ => ih _ k]

/-! ## Target 1: the derivative in the scale direction -/

/-- `d1H` is the partial derivative of the kernel in the first argument. -/
lemma hasDerivAt_kerH_left (x y : ℝ) : HasDerivAt (fun u => kerH u y) (d1H x y) x := by
  have h1 : HasDerivAt (fun u : ℝ => -((u - y) ^ 2 / 2)) (-(x - y)) x := by
    refine ((((hasDerivAt_id x).sub_const y).pow 2).div_const 2).neg.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 4)) (-(x / 2)) x := by
    refine (((hasDerivAt_id x).pow 2).div_const 4).neg.congr_deriv ?_
    simp; ring
  have h := ((h1.exp.const_mul √(2 * π)).sub ((h2.exp.add_const (exp (-(y ^ 2 / 4)))).const_mul √π)).add_const
    √(2 * π / 3)
  refine h.congr_deriv ?_
  unfold d1H; ring

lemma kerH_comm (x y : ℝ) : kerH x y = kerH y x := by
  unfold kerH
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring, add_comm (exp (-(x ^ 2 / 4)))]

/-- `d2H` is the partial derivative of the kernel in the second argument. -/
lemma hasDerivAt_kerH_right (x y : ℝ) : HasDerivAt (fun u => kerH x u) (d2H x y) y := by
  have h := hasDerivAt_kerH_left y x
  have e : (fun u => kerH x u) = fun u => kerH u x := funext fun u => kerH_comm _ _
  rw [e]
  refine h.congr_deriv ?_
  unfold d1H d2H
  rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]; ring

lemma hasDerivAt_kerH_scale (x y : ℝ) :
    HasDerivAt (fun s => kerH (√s * x) (√s * y)) (kerG x y) 1 := by
  have hs : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id 1
  have e : (fun s => kerH (√s * x) (√s * y)) =ᶠ[nhds 1] fun s =>
      √(2 * π) * exp (-(s * (x - y) ^ 2 / 2)) - √π * (exp (-(s * x ^ 2 / 4)) + exp (-(s * y ^ 2 / 4)))
        + √(2 * π / 3) := by
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with s hs0
    unfold kerH
    rw [← mul_sub, mul_pow, mul_pow, mul_pow, sq_sqrt hs0.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have h1 := (((hs.mul_const ((x - y) ^ 2)).div_const 2).neg).exp
  have h2 := (((hs.mul_const (x ^ 2)).div_const 4).neg).exp
  have h3 := (((hs.mul_const (y ^ 2)).div_const 4).neg).exp
  have h := ((h1.const_mul √(2 * π)).sub ((h2.add h3).const_mul √π)).add_const √(2 * π / 3)
  refine h.congr_deriv ?_
  simp only [kerG, d1H, d2H, Pi.neg_apply, one_mul]
  ring

/-- **The derivative in the scale direction.** The derivative in `s` at `s = 1` of `T(√s x)` is the double-sum
statistic with kernel `G`. -/
theorem hasDerivAt_epT_scale {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    HasDerivAt (fun s => epT (fun j => √s * x j)) (doubleSum kerG x) 1 := by
  simp_rw [epT_eq_doubleSum hN]
  unfold doubleSum
  exact (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => hasDerivAt_kerH_scale (x j) (x k)).const_mul _

/-! ## Gaussian moments -/

/-- Exponential tilting of the standard normal law. -/
lemma integral_tilt {a b : ℝ} (hb : 0 ≤ b) (v : NNReal) (hv : (v : ℝ) = 1 / (1 + 2 * b)) (f : ℝ → ℝ) :
    ∫ y, f y * exp (-(b * (y - a) ^ 2)) ∂(gaussianReal 0 1)
      = √v * exp (-(b * a ^ 2 / (1 + 2 * b))) * ∫ y, f y ∂(gaussianReal (2 * b * a / (1 + 2 * b)) v) := by
  have h1b : 0 < 1 + 2 * b := by linarith
  have hv0 : (0 : ℝ) < v := by rw [hv]; positivity
  have hvne : v ≠ 0 := fun h => by simp [h] at hv0
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul hvne,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have hsv : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
  have hsq : √(2 * π * v) = √(2 * π) * √v := Real.sqrt_mul (by positivity) _
  have he : exp (-y ^ 2 / 2) * exp (-(b * (y - a) ^ 2))
      = exp (-(b * a ^ 2 / (1 + 2 * b))) * exp (-(y - 2 * b * a / (1 + 2 * b)) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add, ← Real.exp_add, hv]
    congr 1; field_simp; ring
  rw [hsq, mul_inv]
  calc (√(2 * π))⁻¹ * exp (-y ^ 2 / 2) * (f y * exp (-(b * (y - a) ^ 2)))
      = (√(2 * π))⁻¹ * f y * (exp (-y ^ 2 / 2) * exp (-(b * (y - a) ^ 2))) := by ring
    _ = _ := by rw [he]; field_simp

lemma integral_sq_sub (m c : ℝ) (v : NNReal) :
    ∫ y, (y - c) ^ 2 ∂(gaussianReal m v) = v + (m - c) ^ 2 := by
  have hL : MemLp (fun y : ℝ => y - c) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const c)
  have h := variance_eq_sub hL
  have hV : Var[fun y : ℝ => y - c; gaussianReal m v] = v := by
    simp only [sub_eq_add_neg]
    rw [variance_add_const (by fun_prop), variance_fun_id_gaussianReal]
  have hE : ∫ y, (y - c) ∂(gaussianReal m v) = m - c := by
    have i : Integrable (fun y : ℝ => y) (gaussianReal m v) :=
      (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    rw [integral_sub i (integrable_const c), integral_id_gaussianReal]
    simp
  rw [hV, hE] at h
  simp only [Pi.pow_apply] at h
  linarith

lemma integral_pow4 (v : NNReal) (hv : v ≠ 0) :
    ∫ y, y ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set b : ℝ := (2 * v)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hI : ∫ x : ℝ, exp (-(x ^ 2 / (2 * v))) * x ^ 4 = b ^ (-(5 / 2 : ℝ)) * (3 / 4 * √π) := by
    have h1 : ∫ x : ℝ, exp (-(x ^ 2 / (2 * v))) * x ^ 4
        = 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (4 : ℝ) * exp (-b * x ^ (2 : ℝ)) := by
      have := integral_comp_abs (f := fun x : ℝ => x ^ (4 : ℝ) * exp (-b * x ^ (2 : ℝ)))
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have e4 : |x| ^ (4 : ℝ) = x ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, ← abs_pow, abs_of_nonneg (by positivity)]
      have e2 : |x| ^ (2 : ℝ) = x ^ 2 := by rw [rpow_two, sq_abs]
      simp only [e4, e2]
      rw [mul_comm]; congr 2; rw [hb]; ring
    have hG : Real.Gamma (5 / 2) = 3 / 4 * √π := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [h1, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb0,
      show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num, show -((4 : ℝ) + 1) / 2 = -(5 / 2) by norm_num, hG]
    ring
  rw [integral_gaussian_weight v hv, hI]
  have hbinv : b⁻¹ = 2 * v := by rw [hb, inv_inv]
  have h52 : b ^ (-(5 / 2 : ℝ)) = (2 * v) ^ 2 * √(2 * v) := by
    rw [rpow_neg hb0.le, ← inv_rpow hb0.le, hbinv, show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num,
      rpow_add (by positivity), rpow_natCast, ← sqrt_eq_rpow]
  have hs : √(2 * π * v) = √(2 * v) * √π := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h1 : √(2 * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [h52, hs]; field_simp; ring

/-! ## Target 2: the first projection -/

lemma mul_exp_neg_le_one {u : ℝ} : u * exp (-u) ≤ 1 := by
  have h : u ≤ exp u := by linarith [add_one_le_exp u]
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos u)]; exact h

lemma sq_exp2_le (u : ℝ) : |u ^ 2 * exp (-(u ^ 2 / 2))| ≤ 2 := by
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_exp_neg_le_one (u := u ^ 2 / 2)]

lemma sq_exp4_le (u : ℝ) : |u ^ 2 * exp (-(u ^ 2 / 4))| ≤ 4 := by
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_exp_neg_le_one (u := u ^ 2 / 4)]

lemma kerG_eq (x y : ℝ) : kerG x y = -(√(2 * π) / 2) * ((x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)))
    + √π / 4 * (x ^ 2 * exp (-(x ^ 2 / 4))) + √π / 4 * (y ^ 2 * exp (-(y ^ 2 / 4))) := by
  unfold kerG d1H d2H; ring

lemma kerG_comm (x y : ℝ) : kerG x y = kerG y x := by
  rw [kerG_eq, kerG_eq, show (x - y) ^ 2 = (y - x) ^ 2 by ring]; ring

lemma measurable_kerG : Measurable (Function.uncurry kerG) := by
  have e : Function.uncurry kerG = fun p : ℝ × ℝ =>
      -(√(2 * π) / 2) * ((p.1 - p.2) ^ 2 * exp (-((p.1 - p.2) ^ 2 / 2)))
      + √π / 4 * (p.1 ^ 2 * exp (-(p.1 ^ 2 / 4))) + √π / 4 * (p.2 ^ 2 * exp (-(p.2 ^ 2 / 4))) :=
    funext fun p => kerG_eq p.1 p.2
  rw [e]; fun_prop

lemma abs_kerG_le (x y : ℝ) : |kerG x y| ≤ √(2 * π) + 2 * √π := by
  rw [kerG_eq]
  have h1 := sq_exp2_le (x - y)
  have h2 := sq_exp4_le x
  have h3 := sq_exp4_le y
  have a : 0 ≤ √(2 * π) := sqrt_nonneg _
  have b : 0 ≤ √π := sqrt_nonneg _
  have n1 : 0 ≤ (x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)) := by positivity
  have n2 : 0 ≤ x ^ 2 * exp (-(x ^ 2 / 4)) := by positivity
  have n3 : 0 ≤ y ^ 2 * exp (-(y ^ 2 / 4)) := by positivity
  replace h1 := (le_abs_self _).trans h1
  replace h2 := (le_abs_self _).trans h2
  replace h3 := (le_abs_self _).trans h3
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 a, mul_le_mul_of_nonneg_left h2 b,
    mul_le_mul_of_nonneg_left h3 b, mul_nonneg a n1, mul_nonneg b n2, mul_nonneg b n3]

lemma sqrt_two_thirds : √(2 / 3 : ℝ) * (2 / 3) = (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num), show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one, ← sqrt_eq_rpow, mul_comm]

/-- **The first projection.** `E G(x, Y) = √π e^{-x²/4} (x²/8 - 1/4) + (√π/4) (3/2)^{-3/2}`. -/
theorem integral_G (x : ℝ) : ∫ y, kerG x y ∂(gaussianReal 0 1) = projG x := by
  have m1 : Measurable fun y : ℝ => (x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)) := by fun_prop
  have m2 : Measurable fun y : ℝ => y ^ 2 * exp (-(y ^ 2 / 4)) := by fun_prop
  have i1 : Integrable (fun y : ℝ => (x - y) ^ 2 * exp (-((x - y) ^ 2 / 2))) (gaussianReal 0 1) :=
    integrable_of_abs_le m1 2 fun y => sq_exp2_le _
  have i2 : Integrable (fun y : ℝ => y ^ 2 * exp (-(y ^ 2 / 4))) (gaussianReal 0 1) :=
    integrable_of_abs_le m2 4 fun y => sq_exp4_le _
  have e1 : ∫ y, (x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)) ∂(gaussianReal 0 1)
      = √(1 / 2) * exp (-(x ^ 2 / 4)) * (1 / 2 + x ^ 2 / 4) := by
    have h := integral_tilt (a := x) (b := 1 / 2) (by norm_num) (1 / 2) (by norm_num) (fun y => (y - x) ^ 2)
    have e : (fun y : ℝ => (x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)))
        = fun y => (y - x) ^ 2 * exp (-(1 / 2 * (y - x) ^ 2)) := by
      funext y; congr 1
      · ring
      · congr 1; ring
    rw [e, h, integral_sq_sub]
    push_cast
    congr 2
    · congr 2; ring
    · ring
  have e2 : ∫ y, y ^ 2 * exp (-(y ^ 2 / 4)) ∂(gaussianReal 0 1) = (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hv : ((2 / 3 : NNReal) : ℝ) = 2 / 3 := by push_cast; rfl
    have h := integral_tilt (a := 0) (b := 1 / 4) (by norm_num) (2 / 3) (by rw [hv]; norm_num) (fun y => y ^ 2)
    have e : (fun y : ℝ => y ^ 2 * exp (-(y ^ 2 / 4))) = fun y => y ^ 2 * exp (-(1 / 4 * (y - 0) ^ 2)) := by
      funext y; congr 2; ring
    have h0 := integral_sq_sub (2 * (1 / 4) * 0 / (1 + 2 * (1 / 4))) 0 (2 / 3)
    simp only [sub_zero] at h0
    rw [e, h, h0, hv, ← sqrt_two_thirds]
    simp
  have j1 := i1.const_mul (-(√(2 * π) / 2))
  have j2 : Integrable (fun _ : ℝ => √π / 4 * (x ^ 2 * exp (-(x ^ 2 / 4)))) (gaussianReal 0 1) :=
    integrable_const _
  have j3 := i2.const_mul (√π / 4)
  have j12 : Integrable (fun y : ℝ => -(√(2 * π) / 2) * ((x - y) ^ 2 * exp (-((x - y) ^ 2 / 2)))
      + √π / 4 * (x ^ 2 * exp (-(x ^ 2 / 4)))) (gaussianReal 0 1) := j1.add j2
  simp_rw [kerG_eq x]
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul (-(√(2 * π) / 2)),
    integral_const_mul (√π / 4) (fun y : ℝ => y ^ 2 * exp (-(y ^ 2 / 4))), e1, e2,
    integral_const, probReal_univ, one_smul]
  unfold projG
  have h : √(2 * π) * √(1 / 2) = √π := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  linear_combination (-(exp (-(x ^ 2 / 4)) * (1 / 2 + x ^ 2 / 4) / 2)) * h

/-! ## Target 3: the variance of the projection -/

lemma measurable_projG : Measurable projG := by unfold projG; fun_prop

lemma abs_projG_le (x : ℝ) : |projG x| ≤ √(2 * π) + 2 * √π := by
  rw [← integral_G]
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := fun y => kerG x y)
    (C := √(2 * π) + 2 * √π) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_kerG_le x y)
  simpa [Real.norm_eq_abs] using h

lemma memLp_projG : MemLp projG 2 (gaussianReal 0 1) :=
  MemLp.of_bound measurable_projG.aestronglyMeasurable (√(2 * π) + 2 * √π)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_projG_le x)

/-- `Var G₁(X) = γ`. -/
theorem variance_G1 : Var[projG; gaussianReal 0 1] = scaleGamma := by
  set f : ℝ → ℝ := fun x => (x ^ 2 - 2) * exp (-(x ^ 2 / 4)) with hf
  have mf : Measurable f := by rw [hf]; fun_prop
  have bf : ∀ x, |f x| ≤ 6 := by
    intro x
    have h1 := sq_exp4_le x
    have h2 : exp (-(x ^ 2 / 4)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    rw [abs_le] at h1 ⊢
    simp only [hf]
    constructor <;> nlinarith [exp_pos (-(x ^ 2 / 4))]
  have hL : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound mf.aestronglyMeasurable 6 (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bf x)
  have hG : projG = fun x => √π / 8 * f x + √π / 4 * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    funext x; simp only [projG, hf]; ring
  have hmean : ∫ x, f x ∂(gaussianReal 0 1)
      = (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) - 2 * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hv : ((2 / 3 : NNReal) : ℝ) = 2 / 3 := by push_cast; rfl
    have h := integral_tilt (a := 0) (b := 1 / 4) (by norm_num) (2 / 3) (by rw [hv]; norm_num)
      (fun y => y ^ 2 - 2)
    have e : f = fun y => (y ^ 2 - 2) * exp (-(1 / 4 * (y - 0) ^ 2)) := by
      funext y; simp only [hf]; congr 2; ring
    have h0 := integral_sq_sub 0 0 (2 / 3)
    simp only [sub_zero] at h0
    have m0 : (2 * (1 / 4) * 0 / (1 + 2 * (1 / 4)) : ℝ) = 0 := by simp
    have i : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 (2 / 3)) :=
      (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
    rw [e, h, m0, integral_sub i (integrable_const _), h0, hv, ← sqrt_two_thirds]
    have h12 : (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √(2 / 3) := by
      rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num), show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num,
        ← sqrt_eq_rpow]
    rw [h12]
    simp
    ring
  have hsq : ∫ x, f x ^ 2 ∂(gaussianReal 0 1)
      = 3 * (2 : ℝ) ^ (-(5 / 2 : ℝ)) - 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) + 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hv : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by push_cast; rfl
    have h := integral_tilt (a := 0) (b := 1 / 2) (by norm_num) (1 / 2) (by rw [hv]; norm_num)
      (fun y => y ^ 4 - 4 * y ^ 2 + 4)
    have e : (fun x => f x ^ 2) = fun y => (y ^ 4 - 4 * y ^ 2 + 4) * exp (-(1 / 2 * (y - 0) ^ 2)) := by
      funext y
      have : exp (-(y ^ 2 / 4)) ^ 2 = exp (-(1 / 2 * (y - 0) ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      simp only [hf, mul_pow, this]; ring
    have h0 := integral_sq_sub 0 0 (1 / 2)
    simp only [sub_zero] at h0
    have m0 : (2 * (1 / 2) * 0 / (1 + 2 * (1 / 2)) : ℝ) = 0 := by simp
    have i2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 (1 / 2)) :=
      (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
    have i4 : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 (1 / 2)) := by
      have h4 := (memLp_id_gaussianReal' (μ := 0) (v := 1 / 2) 4 (by simp)).integrable_norm_pow (p := 4) (by norm_num)
      refine h4.congr (ae_of_all _ fun y => ?_)
      simp only [id, Real.norm_eq_abs]
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    have j2 := i2.const_mul 4
    have j42 : Integrable (fun y : ℝ => y ^ 4 - 4 * y ^ 2) (gaussianReal 0 (1 / 2)) := i4.sub j2
    rw [e, h, m0, integral_add j42 (integrable_const _), integral_sub i4 j2, integral_const_mul, h0,
      integral_pow4 _ (by norm_num), hv]
    have h12 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = √(1 / 2) := by
      rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num), ← sqrt_eq_rpow]; norm_num
    have h32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = √(1 / 2) / 2 := by
      rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, rpow_add two_pos, h12, rpow_neg_one]; ring
    have h52 : (2 : ℝ) ^ (-(5 / 2 : ℝ)) = √(1 / 2) / 4 := by
      rw [show (-(5 / 2) : ℝ) = -(3 / 2) + -1 by norm_num, rpow_add two_pos, h32, rpow_neg_one]; ring
    rw [h12, h32, h52]
    simp
    ring
  rw [hG, variance_add_const (mf.const_mul _).aestronglyMeasurable, variance_const_mul,
    variance_eq_sub hL]
  simp only [Pi.pow_apply]
  rw [hsq, hmean]
  unfold scaleGamma
  rw [div_pow, sq_sqrt pi_pos.le]; ring

/-- `γ > 0`. -/
theorem scaleGamma_pos : 0 < scaleGamma := by
  have h12 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = √2 / 2 := by
    rw [rpow_neg (by norm_num), ← sqrt_eq_rpow]
    have : √2 ≠ 0 := by positivity
    field_simp
    rw [sq_sqrt (by norm_num)]
  have h32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = √2 / 4 := by
    rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, rpow_add two_pos, h12, rpow_neg_one]; ring
  have h52 : (2 : ℝ) ^ (-(5 / 2 : ℝ)) = √2 / 8 := by
    rw [show (-(5 / 2) : ℝ) = -(3 / 2) + -1 by norm_num, rpow_add two_pos, h32, rpow_neg_one]; ring
  have k12 : (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √(2 / 3) := by
    rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num), show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num,
      ← sqrt_eq_rpow]
  have e : ((3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) - 2 * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 32 / 27 := by
    rw [← sqrt_two_thirds, k12,
      show √(2 / 3 : ℝ) * (2 / 3) - 2 * √(2 / 3) = -(4 / 3) * √(2 / 3) by ring, mul_pow,
      sq_sqrt (by norm_num)]
    norm_num
  have h2 : (7 / 5 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  unfold scaleGamma
  rw [e, h12, h32, h52]
  exact mul_pos (by positivity) (by linarith)

/-! ## Target 4: the variance of the derivative -/

/-- The mean of the first projection. -/
noncomputable def meanG : ℝ := ∫ x, projG x ∂(gaussianReal 0 1)

/-- The degenerate part of the kernel `G`. -/
noncomputable def kerK (x y : ℝ) : ℝ := kerG x y - projG x - projG y + meanG

lemma measurable_kerK : Measurable (Function.uncurry kerK) :=
  ((measurable_kerG.sub (measurable_projG.comp measurable_fst)).sub
    (measurable_projG.comp measurable_snd)).add_const meanG

lemma abs_kerK_le : ∃ B, ∀ x y, |kerK x y| ≤ B := by
  refine ⟨(√(2 * π) + 2 * √π) + (√(2 * π) + 2 * √π) + (√(2 * π) + 2 * √π) + |meanG|, fun x y => ?_⟩
  unfold kerK
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_projG_le _))
  exact (abs_sub _ _).trans (add_le_add (abs_kerG_le _ _) (abs_projG_le _))

lemma kerK_comm (x y : ℝ) : kerK x y = kerK y x := by
  unfold kerK; rw [kerG_comm]; ring

lemma kerK_degenerate (x : ℝ) : ∫ y, kerK x y ∂(gaussianReal 0 1) = 0 := by
  have i1 : Integrable (fun y => kerG x y) (gaussianReal 0 1) :=
    integrable_of_abs_le (measurable_kerG.comp (measurable_const.prodMk measurable_id)) _ (abs_kerG_le x)
  have i2 : Integrable (fun _ : ℝ => projG x) (gaussianReal 0 1) := integrable_const _
  have i3 : Integrable projG (gaussianReal 0 1) := memLp_projG.integrable one_le_two
  have i12 : Integrable (fun y => kerG x y - projG x) (gaussianReal 0 1) := i1.sub i2
  have i123 : Integrable (fun y => kerG x y - projG x - projG y) (gaussianReal 0 1) := i12.sub i3
  unfold kerK
  rw [integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2, integral_G]
  simp [meanG]

lemma doubleSum_kerG_eq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    doubleSum kerG x = doubleSum kerK x + 2 * ∑ j, (projG (x j) - meanG) + N * meanG := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ j k : Fin N, kerG (x j) (x k) = kerK (x j) (x k) + projG (x j) + projG (x k) - meanG := by
    intro j k; unfold kerK; ring
  unfold doubleSum
  simp_rw [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  field_simp
  ring

section Variance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {X : Fin N → Ω → ℝ}

/-- The covariance of the degenerate part with one term of the linear part. -/
lemma integral_kerK_mul (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = gaussianReal 0 1) (j k l : Fin N) :
    ∫ ω, kerK (X j ω) (X k ω) * (projG (X l ω) - meanG) ∂μ
      = if j = l ∧ k = l then ∫ x, kerK x x * (projG x - meanG) ∂(gaussianReal 0 1) else 0 := by
  obtain ⟨B, hB⟩ := abs_kerK_le
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  set g : ℝ → ℝ := fun x => projG x - meanG with hg
  have mg : Measurable g := measurable_projG.sub_const _
  set C := (√(2 * π) + 2 * √π) + |meanG|
  have bg : ∀ x, |g x| ≤ C := fun x => (abs_sub _ _).trans (add_le_add (abs_projG_le _) le_rfl)
  have mdiag : Measurable fun x => kerK x x := measurable_kerK.comp (measurable_id.prodMk measurable_id)
  have hg0 : ∫ x, g x ∂(gaussianReal 0 1) = 0 := by
    rw [hg, integral_sub (memLp_projG.integrable one_le_two) (integrable_const _)]
    simp [meanG]
  have hdg : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have free : ∀ a b : Fin N, a ≠ b → a ≠ l →
      ∫ ω, kerK (X a ω) (X b ω) * g (X l ω) ∂μ = 0 := by
    intro a b hab hal
    have hb : b ∈ ({b, l} : Finset (Fin N)) := mem_insert_self _ _
    have hl : l ∈ ({b, l} : Finset (Fin N)) := mem_insert_of_mem (mem_singleton_self _)
    have : IsProbabilityMeasure ((gaussianReal 0 1).map fun x : ℝ => (x, x)) :=
      (Measure.isProbabilityMeasure_map_iff hdg.aemeasurable).2 inferInstance
    have mF : Measurable (Function.uncurry fun (v : ({b, l} : Finset (Fin N)) → ℝ × ℝ) (z : ℝ × ℝ) =>
        kerK z.1 (v ⟨b, hb⟩).1 * g (v ⟨l, hl⟩).1) := by
      have h1 : Measurable fun p : (({b, l} : Finset (Fin N)) → ℝ × ℝ) × (ℝ × ℝ) => (p.2.1, (p.1 ⟨b, hb⟩).1) :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst))
      exact (measurable_kerK.comp h1).mul
        (mg.comp (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)))
    exact integral_free (μ := μ) (P := (gaussianReal 0 1).map fun x : ℝ => (x, x))
      (Z := fun i ω => (X i ω, X i ω)) (fun i => hdg.comp (hX i))
      (hind.comp (fun _ x => (x, x)) fun _ => hdg)
      (fun i => by rw [← hlaw i, Measure.map_map hdg (hX i)]; rfl) a {b, l}
      (by simp [hab, hal])
      (F := fun v z => kerK z.1 (v ⟨b, hb⟩).1 * g (v ⟨l, hl⟩).1) mF (B * C)
      (fun v z => by
        rw [abs_mul]; exact mul_le_mul (hB _ _) (bg _) (abs_nonneg _) hB0)
      (fun v => by
        have m : Measurable fun z : ℝ × ℝ => kerK z.1 (v ⟨b, hb⟩).1 * g (v ⟨l, hl⟩).1 :=
          (measurable_kerK.comp (measurable_fst.prodMk measurable_const)).mul_const _
        rw [integral_map hdg.aemeasurable m.aestronglyMeasurable, integral_mul_const]
        simp_rw [kerK_comm _ (v ⟨b, hb⟩).1]
        rw [kerK_degenerate, zero_mul])
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have m : Measurable fun x => kerK x x * g x := mdiag.mul mg
    rw [← hlaw k, integral_map (hX k).aemeasurable m.aestronglyMeasurable]
  · by_cases hjk : j = k
    · subst hjk
      have hjl : j ≠ l := fun e => h ⟨e, e⟩
      have hi : IndepFun (fun ω => kerK (X j ω) (X j ω)) (fun ω => g (X l ω)) μ :=
        (hind.indepFun hjl).comp mdiag mg
      rw [hi.integral_fun_mul_eq_mul_integral (mdiag.comp (hX j)).aestronglyMeasurable
        (mg.comp (hX l)).aestronglyMeasurable,
        show ∫ ω, g (X l ω) ∂μ = 0 by
          rw [← hg0, ← hlaw l, integral_map (hX l).aemeasurable mg.aestronglyMeasurable], mul_zero]
    · by_cases hjl : j = l
      · have hkl : k ≠ l := fun e => hjk (hjl.trans e.symm)
        have := free k j (Ne.symm hjk) hkl
        simp_rw [kerK_comm (X k _)] at this
        exact this
      · exact free j k hjk hjl

/-- **Exact variance.** For i.i.d. standard normal samples,
`Var T'(1) = 4 N γ + 2 (1 - 1/N) E K(X,Y)² + Var K(X,X) / N + 4 E[K(X,X) (G₁(X) - E G₁)]`. -/
theorem variance_deriv_epT (hN : 0 < N) (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = gaussianReal 0 1) :
    Var[fun ω => deriv (fun s => epT (fun j => √s * X j ω)) 1; μ]
      = 4 * N * scaleGamma
        + (2 * (1 - 1 / (N : ℝ)) * ∫ x, ∫ y, kerK x y ^ 2 ∂(gaussianReal 0 1) ∂(gaussianReal 0 1))
        + Var[fun x => kerK x x; gaussianReal 0 1] / N
        + 4 * ∫ x, kerK x x * (projG x - meanG) ∂(gaussianReal 0 1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨B, hB⟩ := abs_kerK_le
  set g : ℝ → ℝ := fun x => projG x - meanG with hg
  have mg : Measurable g := measurable_projG.sub_const _
  have hgL : MemLp g 2 (gaussianReal 0 1) := memLp_projG.sub (memLp_const _)
  have bg : ∀ x, |g x| ≤ (√(2 * π) + 2 * √π) + |meanG| :=
    fun x => (abs_sub _ _).trans (add_le_add (abs_projG_le _) le_rfl)
  set A : Ω → ℝ := fun ω => doubleSum kerK (fun j => X j ω) with hA
  set L : Ω → ℝ := fun ω => ∑ j, g (X j ω) with hL
  have mA : Measurable A := by
    rw [hA]; unfold doubleSum
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      measurable_kerK.comp ((hX j).prodMk (hX k)))
  have hLj : ∀ j, MemLp (fun ω => g (X j ω)) 2 μ := fun j =>
    MemLp.of_bound (mg.comp (hX j)).aestronglyMeasurable _
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact bg _)
  have LL : MemLp L 2 μ := memLp_finsetSum _ fun j _ => hLj j
  have hi : ∀ j k l : Fin N, Integrable (fun ω => kerK (X j ω) (X k ω) * g (X l ω)) μ := by
    intro j k l
    have m : Measurable fun ω => kerK (X j ω) (X k ω) * g (X l ω) :=
      (measurable_kerK.comp ((hX j).prodMk (hX k))).mul (mg.comp (hX l))
    refine integrable_of_abs_le m (B * ((√(2 * π) + 2 * √π) + |meanG|)) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (hB _ _) (bg _) (abs_nonneg _) (le_trans (abs_nonneg _) (hB 0 0))
  have AL : MemLp A 2 μ := by
    refine MemLp.of_bound mA.aestronglyMeasurable
      (|1 / (N : ℝ)| * ∑ _j : Fin N, ∑ _k : Fin N, B) (ae_of_all _ fun ω => ?_)
    have h : |∑ j, ∑ k, kerK (X j ω) (X k ω)| ≤ ∑ _j : Fin N, ∑ _k : Fin N, B :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hB _ _))
    rw [Real.norm_eq_abs]
    simp only [hA, doubleSum]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hD : (fun ω => deriv (fun s => epT (fun j => √s * X j ω)) 1)
      = fun ω => (A ω + 2 * L ω) + N * meanG := by
    funext ω
    rw [(hasDerivAt_epT_scale hN _).deriv, doubleSum_kerG_eq hN]
  have h2L : MemLp (fun ω => 2 * L ω) 2 μ := LL.const_mul 2
  have hsum : MemLp (fun ω => A ω + 2 * L ω) 2 μ := AL.add h2L
  have hVA : Var[A; μ] = 2 * (1 - 1 / (N : ℝ)) * ∫ x, ∫ y, kerK x y ^ 2 ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
      + Var[fun x => kerK x x; gaussianReal 0 1] / N :=
    var_doubleSum hN hX hind hlaw measurable_kerK ⟨B, hB⟩ kerK_comm kerK_degenerate
  have hg0 : ∫ x, g x ∂(gaussianReal 0 1) = 0 := by
    rw [hg, integral_sub (memLp_projG.integrable one_le_two) (integrable_const _)]
    simp [meanG]
  have hEL : ∫ ω, L ω ∂μ = 0 := by
    rw [hL, integral_finsetSum _ fun j _ => (hLj j).integrable one_le_two]
    refine sum_eq_zero fun j _ => ?_
    rw [← hg0, ← hlaw j, integral_map (hX j).aemeasurable mg.aestronglyMeasurable]
  have hVg : Var[g; gaussianReal 0 1] = scaleGamma := by
    rw [← variance_G1, hg]
    simp only [sub_eq_add_neg]
    exact variance_add_const measurable_projG.aestronglyMeasurable _
  have hVL : Var[L; μ] = N * scaleGamma := by
    have hp : Set.Pairwise (↑(univ : Finset (Fin N))) fun i j =>
        IndepFun (fun ω => g (X i ω)) (fun ω => g (X j ω)) μ :=
      fun i _ j _ hij => (hind.indepFun hij).comp mg mg
    have h := IndepFun.variance_sum (s := univ) (fun j _ => hLj j) hp
    have e : L = ∑ j, fun ω => g (X j ω) := by
      funext ω; simp [hL]
    have hv : ∀ j, Var[fun ω => g (X j ω); μ] = scaleGamma := by
      intro j
      rw [← hVg, ← hlaw j]
      exact (variance_map mg.aemeasurable (hX j).aemeasurable).symm
    rw [e, h]
    simp [hv]
  have hC : cov[A, L; μ] = ∫ x, kerK x x * g x ∂(gaussianReal 0 1) := by
    rw [covariance_eq_sub AL LL, hEL, mul_zero, sub_zero]
    have e : ∀ ω, (A * L) ω = (1 / (N : ℝ)) * ∑ j, ∑ k, ∑ l, kerK (X j ω) (X k ω) * g (X l ω) := by
      intro ω
      simp only [Pi.mul_apply, hA, hL, doubleSum, mul_assoc, sum_mul]
      simp_rw [mul_sum]
    simp_rw [e]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hi j k l]
    simp_rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi _ k l,
      integral_finsetSum _ fun l _ => hi _ _ l, hg, integral_kerK_mul hX hind hlaw, ite_and]
    rw [sum_congr rfl fun j _ => sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hD, variance_add_const hsum.aestronglyMeasurable, variance_fun_add AL h2L, variance_const_mul,
    covariance_const_mul_right, hVA, hVL, hC]
  ring

/-- **The variance of the scale gradient.** There is a constant `K₀` such that `|Var T'(1) - 4 N γ| ≤ K₀` for
every `N ≥ 1` and every batch of i.i.d. standard normal samples. -/
theorem variance_deriv_epT_bound : ∃ K₀ : ℝ, ∀ (N : ℕ), 1 ≤ N →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin N → Ω → ℝ),
      (∀ j, Measurable (X j)) → iIndepFun X μ → (∀ j, μ.map (X j) = gaussianReal 0 1) →
      |Var[fun ω => deriv (fun s => epT (fun j => √s * X j ω)) 1; μ] - 4 * N * scaleGamma| ≤ K₀ := by
  set E := ∫ x, ∫ y, kerK x y ^ 2 ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) with hE
  set V := Var[fun x => kerK x x; gaussianReal 0 1] with hV
  set c := ∫ x, kerK x x * (projG x - meanG) ∂(gaussianReal 0 1) with hc
  refine ⟨2 * |E| + |V| + 4 * |c|, fun N hN Ω _ μ _ X hX hind hlaw => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [variance_deriv_epT (by omega) hX hind hlaw, ← hE, ← hV, ← hc]
  have h1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1
  have h0 : (0 : ℝ) ≤ 1 / N := by positivity
  have a : |2 * (1 - 1 / (N : ℝ)) * E| ≤ 2 * |E| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 - 1 / N))]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have b : |V / N| ≤ |V| := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) hN1
  have d : |4 * c| = 4 * |c| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show 4 * (N : ℝ) * scaleGamma + 2 * (1 - 1 / (N : ℝ)) * E + V / N + 4 * c - 4 * N * scaleGamma
    = 2 * (1 - 1 / (N : ℝ)) * E + V / N + 4 * c by ring]
  calc _ ≤ |2 * (1 - 1 / (N : ℝ)) * E + V / N| + |4 * c| := abs_add_le _ _
    _ ≤ (|2 * (1 - 1 / (N : ℝ)) * E| + |V / N|) + |4 * c| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith

end Variance

/-! ## Non-vacuity -/

/-- For every `N` there is a batch of `N` i.i.d. standard normal samples. -/
lemma exists_normal_batch (N : ℕ) :
    let μ : Measure (Fin N → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let X : Fin N → (Fin N → ℝ) → ℝ := fun j ω => ω j
    (∀ j, Measurable (X j)) ∧ iIndepFun X μ ∧ (∀ j, μ.map (X j) = gaussianReal 0 1) := by
  intro μ X
  refine ⟨fun j => measurable_pi_apply j, ?_, fun j => (measurePreserving_eval _ j).map_eq⟩
  exact iIndepFun_pi (μ := fun _ : Fin N => gaussianReal 0 1) (X := fun _ => id) fun _ => aemeasurable_id

/-- The bound has content: the hypotheses hold for product batches, and the variance of the derivative exceeds
any given constant for a suitable `N`, so it is not identically zero and not bounded in `N`. -/
theorem variance_deriv_epT_content (M : ℝ) : ∃ N : ℕ, 1 ≤ N ∧
    M < Var[fun ω : Fin N → ℝ => deriv (fun s => epT (fun j => √s * ω j)) 1;
      Measure.pi fun _ => gaussianReal 0 1] := by
  obtain ⟨K₀, hK⟩ := variance_deriv_epT_bound.{0}
  have hg := scaleGamma_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + K₀) / (4 * scaleGamma))
  refine ⟨n + 1, by omega, ?_⟩
  obtain ⟨h1, h2, h3⟩ := exists_normal_batch (n + 1)
  have h := hK (n + 1) (by omega) _ _ _ h1 h2 h3
  have hn' : M + K₀ < 4 * ((n + 1 : ℕ) : ℝ) * scaleGamma := by
    rw [div_lt_iff₀ (by positivity)] at hn
    push_cast; nlinarith
  have := (abs_le.1 h).1
  linarith

end SigregVar
