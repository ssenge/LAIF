import Mathlib
import U11M6a_Exp
import U11M6f_Gauss
import U11M6f_Struct

/-!
# The second-moment operator of the acceptance weight

The bilinear form of the covariance-type operator `Γ_μ` of the weighted sample: the difference of
the second moments of the rescaled samples `g_i = M_μ y_i` under the acceptance-weighted and the
plain Gaussian weight, times `2π`. Both moment integrals exist because the weight has a Gaussian
dominator. The operator `Γ_μ` is the symmetric operator representing the form.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

namespace Exp

variable (E : Exp n N)

/-- The rescaled sample `g_i = M_μ y_i`. -/
def gx (μ : ℝ) (u : Fin E.m → VS n × RN N) (i : Fin E.m) : ES n N :=
  Mμ E.Ei μ (toES n N (u i))

/-- The second moment integrand `∑_i ⟨g_i, w⟩ ⟨g_i, y⟩`. -/
def Sf (μ : ℝ) (w y : ES n N) (u : Fin E.m → VS n × RN N) : ℝ :=
  ∑ i, ⟪E.gx μ u i, w⟫ * ⟪E.gx μ u i, y⟫

/-- The bilinear form of `Γ_μ`. -/
def Bform (μ : ℝ) (w y : ES n N) : ℝ :=
  2 * π * ((∫ u, E.Φ0 u * E.Sf μ w y u * wt E.Ei μ u ∂(νm E.b N E.m)) / E.Fnum μ -
    (∫ u, E.Sf μ w y u * wt E.Ei μ u ∂(νm E.b N E.m)) / E.Fden μ)

theorem toES_cont (i : Fin E.m) : Continuous fun u : Fin E.m → VS n × RN N => toES n N (u i) :=
  (toESL n N).continuous.comp (continuous_apply i)

theorem gx_cont (μ : ℝ) (i : Fin E.m) : Continuous fun u => E.gx μ u i :=
  (Mμ E.Ei μ).continuous.comp (E.toES_cont i)

theorem Sf_cont (μ : ℝ) (w y : ES n N) : Continuous (E.Sf μ w y) := by
  unfold Sf
  refine continuous_finsetSum _ fun i _ => ?_
  have := E.gx_cont μ i
  fun_prop

theorem wt_cont (μ : ℝ) : Continuous (wt E.Ei μ : (Fin E.m → VS n × RN N) → ℝ) := by
  unfold wt
  refine Real.continuous_exp.comp (Continuous.mul continuous_const ?_)
  refine continuous_finsetSum _ fun i _ => ?_
  have := (E.gx_cont μ i)
  unfold gx at this
  exact this.norm.pow 2

theorem abs_Sf_le (μ : ℝ) (w y : ES n N) (u : Fin E.m → VS n × RN N) :
    |E.Sf μ w y u| ≤ (2 * Real.exp (2 * |μ|) * ‖w‖ * ‖y‖) * ∑ i, ‖u i‖ ^ 2 := by
  have hg : ∀ i, ‖E.gx μ u i‖ ^ 2 ≤ 2 * Real.exp (2 * |μ|) * ‖u i‖ ^ 2 := by
    intro i
    have h1 := norm_Mμ_le E.Ei_sa E.Ei_idem μ (toES n N (u i))
    have h2 : ‖toES n N (u i)‖ ^ 2 ≤ 2 * ‖u i‖ ^ 2 := by
      have := Gc.norm_toES_sq (n := n) (N := N) (u i)
      have h3 := Gc.sum_sq_le_two_prod_norm_sq (u i)
      calc ‖toES n N (u i)‖ ^ 2 = ‖(u i).1‖ ^ 2 + ‖(u i).2‖ ^ 2 := this
        _ ≤ _ := h3
    have h4 : ‖E.gx μ u i‖ ^ 2 ≤ (Real.exp |μ| * ‖toES n N (u i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖E.gx μ u i‖ ^ 2 ≤ (Real.exp |μ| * ‖toES n N (u i)‖) ^ 2 := h4
      _ = Real.exp (2 * |μ|) * ‖toES n N (u i)‖ ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (2 * |μ|) * (2 * ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by ring
  calc |E.Sf μ w y u| ≤ ∑ i, |⟪E.gx μ u i, w⟫ * ⟪E.gx μ u i, y⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖E.gx μ u i‖ ^ 2 * (‖w‖ * ‖y‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := abs_real_inner_le_norm (E.gx μ u i) w
        have h2 := abs_real_inner_le_norm (E.gx μ u i) y
        calc |⟪E.gx μ u i, w⟫| * |⟪E.gx μ u i, y⟫|
            ≤ (‖E.gx μ u i‖ * ‖w‖) * (‖E.gx μ u i‖ * ‖y‖) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ ≤ ∑ i, (2 * Real.exp (2 * |μ|) * ‖u i‖ ^ 2) * (‖w‖ * ‖y‖) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hg i) (by positivity)
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem integrable_Sf (μ : ℝ) (w y : ES n N) {φ : (Fin E.m → VS n × RN N) → ℝ}
    (hφm : Measurable φ) (hφ : ∀ u, |φ u| ≤ 1) :
    Integrable (fun u => φ u * E.Sf μ w y u * wt E.Ei μ u) (νm E.b N E.m) := by
  obtain ⟨c, hc, hdom⟩ := Gc.dom_wt (m := E.m) E.Ei_sa E.Ei_idem μ
  have hint : Integrable (fun u : Fin E.m → VS n × RN N =>
      (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) (νm E.b N E.m) :=
    Gc.integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set K : ℝ := 2 * Real.exp (2 * |μ|) * ‖w‖ * ‖y‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hmeas : AEStronglyMeasurable (fun u => φ u * E.Sf μ w y u * wt E.Ei μ u) (νm E.b N E.m) :=
    ((hφm.mul (E.Sf_cont μ w y).measurable).mul (E.wt_cont μ).measurable).aestronglyMeasurable
  refine (hint.const_mul K).mono' hmeas (ae_of_all _ fun u => ?_)
  have hw : wt E.Ei μ u ≤ ∏ i, Real.exp (-c * ‖u i‖ ^ 2) :=
    hdom μ (Metric.mem_ball_self one_pos) u
  have hwpos : 0 < wt E.Ei μ u := Real.exp_pos _
  have hS := E.abs_Sf_le μ w y u
  have hsum : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hwpos]
  have hprod : 0 ≤ ∏ i, Real.exp (-c * ‖u i‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  calc |φ u| * |E.Sf μ w y u| * wt E.Ei μ u
      ≤ 1 * (K * ∑ i, ‖u i‖ ^ 2) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hφ u) hS (abs_nonneg _) zero_le_one) hw hwpos.le ?_
        positivity
    _ ≤ K * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by
        rw [pow_one, one_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

theorem Sf_add_left (μ : ℝ) (w1 w2 y : ES n N) (u : Fin E.m → VS n × RN N) :
    E.Sf μ (w1 + w2) y u = E.Sf μ w1 y u + E.Sf μ w2 y u := by
  unfold Sf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_right]; ring

theorem Sf_smul_left (μ : ℝ) (c : ℝ) (w y : ES n N) (u : Fin E.m → VS n × RN N) :
    E.Sf μ (c • w) y u = c * E.Sf μ w y u := by
  unfold Sf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right]; ring

theorem Sf_symm (μ : ℝ) (w y : ES n N) (u : Fin E.m → VS n × RN N) :
    E.Sf μ w y u = E.Sf μ y w u := by
  unfold Sf
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem Φ0_abs (u : Fin E.m → VS n × RN N) : |E.Φ0 u| ≤ 1 := by
  have := E.Φ0_bd u
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem integrable_num (μ : ℝ) (w y : ES n N) :
    Integrable (fun u => E.Φ0 u * E.Sf μ w y u * wt E.Ei μ u) (νm E.b N E.m) :=
  E.integrable_Sf μ w y E.Φ0_meas E.Φ0_abs

theorem integrable_den (μ : ℝ) (w y : ES n N) :
    Integrable (fun u => E.Sf μ w y u * wt E.Ei μ u) (νm E.b N E.m) := by
  have := E.integrable_Sf μ w y (φ := fun _ => 1) measurable_const (fun _ => by simp)
  simpa using this

theorem Bform_add_left (μ : ℝ) (w1 w2 y : ES n N) :
    E.Bform μ (w1 + w2) y = E.Bform μ w1 y + E.Bform μ w2 y := by
  unfold Bform
  have h1 : (fun u => E.Φ0 u * E.Sf μ (w1 + w2) y u * wt E.Ei μ u) =
      fun u => E.Φ0 u * E.Sf μ w1 y u * wt E.Ei μ u + E.Φ0 u * E.Sf μ w2 y u * wt E.Ei μ u := by
    funext u; rw [E.Sf_add_left]; ring
  have h2 : (fun u => E.Sf μ (w1 + w2) y u * wt E.Ei μ u) =
      fun u => E.Sf μ w1 y u * wt E.Ei μ u + E.Sf μ w2 y u * wt E.Ei μ u := by
    funext u; rw [E.Sf_add_left]; ring
  rw [h1, h2, integral_add (E.integrable_num μ w1 y) (E.integrable_num μ w2 y),
    integral_add (E.integrable_den μ w1 y) (E.integrable_den μ w2 y), add_div, add_div]
  ring

theorem Bform_smul_left (μ c : ℝ) (w y : ES n N) :
    E.Bform μ (c • w) y = c * E.Bform μ w y := by
  unfold Bform
  have h1 : (fun u => E.Φ0 u * E.Sf μ (c • w) y u * wt E.Ei μ u) =
      fun u => c * (E.Φ0 u * E.Sf μ w y u * wt E.Ei μ u) := by
    funext u; rw [E.Sf_smul_left]; ring
  have h2 : (fun u => E.Sf μ (c • w) y u * wt E.Ei μ u) =
      fun u => c * (E.Sf μ w y u * wt E.Ei μ u) := by
    funext u; rw [E.Sf_smul_left]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  ring

theorem Bform_symm (μ : ℝ) (w y : ES n N) : E.Bform μ w y = E.Bform μ y w := by
  unfold Bform
  simp_rw [E.Sf_symm μ w y]

theorem Bform_add_right (μ : ℝ) (w y1 y2 : ES n N) :
    E.Bform μ w (y1 + y2) = E.Bform μ w y1 + E.Bform μ w y2 := by
  rw [E.Bform_symm, E.Bform_add_left, E.Bform_symm μ y1, E.Bform_symm μ y2]

theorem Bform_smul_right (μ c : ℝ) (w y : ES n N) :
    E.Bform μ w (c • y) = c * E.Bform μ w y := by
  rw [E.Bform_symm, E.Bform_smul_left, E.Bform_symm μ y]

/-- The linear functional `y ↦ B(w, y)`. -/
def Bfun (μ : ℝ) (w : ES n N) : ES n N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => E.Bform μ w y
      map_add' := E.Bform_add_right μ w
      map_smul' := fun c y => by simpa using E.Bform_smul_right μ c w y }

/-- The operator `Γ_μ` representing the form `Bform`. -/
def gammaOp (μ : ℝ) : ES n N →L[ℝ] ES n N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (InnerProductSpace.toDual ℝ (ES n N)).symm (E.Bfun μ w)
      map_add' := fun w1 w2 => by
        rw [← map_add]; congr 1; ext y
        simp [Bfun, E.Bform_add_left]
      map_smul' := fun c w => by
        rw [← map_smul]; congr 1; ext y
        simp [Bfun, E.Bform_smul_left] }

theorem inner_gammaOp (μ : ℝ) (w y : ES n N) : ⟪E.gammaOp μ w, y⟫ = E.Bform μ w y := by
  show ⟪(InnerProductSpace.toDual ℝ (ES n N)).symm (E.Bfun μ w), y⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem gamma_sa_symm (μ : ℝ) : (E.gammaOp μ).toLinearMap.IsSymmetric := by
  intro w y
  show ⟪E.gammaOp μ w, y⟫ = ⟪w, E.gammaOp μ y⟫
  rw [E.inner_gammaOp, ← real_inner_comm, E.inner_gammaOp, E.Bform_symm]

/-- The field `Γ_sa` of the slot model. -/
theorem gamma_sa (μ : ℝ) : IsSelfAdjoint (E.gammaOp μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact E.gamma_sa_symm μ

/-- The rotation of a sample tuple. -/
def rotY (u : Fin E.m → VS n × RN N) : Fin E.m → VS n × RN N :=
  fun i => ofES n N (E.R (toES n N (u i)))

theorem rotY_meas : Measurable E.rotY := by
  have : E.rotY = fun y i => Prod.map E.Alin E.Blin (y i) := funext E.rot_eq
  rw [this]
  exact (continuous_pi fun i => (E.Alin_cont.prodMap E.Blin_cont).comp
    (continuous_apply i)).measurable

theorem gx_rot (μ : ℝ) (u : Fin E.m → VS n × RN N) (i : Fin E.m) :
    E.gx μ (E.rotY u) i = E.R (E.gx μ u i) := by
  unfold gx rotY
  rw [toES_ofES, E.Mμ_comm_R (N_pos E)]

theorem Sf_rot (μ : ℝ) (w y : ES n N) (u : Fin E.m → VS n × RN N) :
    E.Sf μ (E.R w) (E.R y) (E.rotY u) = E.Sf μ w y u := by
  unfold Sf
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E.gx_rot, E.hR, E.hR]

theorem integral_rot (f : (Fin E.m → VS n × RN N) → ℝ) (hf : Measurable f) :
    ∫ u, f (E.rotY u) ∂(νm E.b N E.m) = ∫ u, f u ∂(νm E.b N E.m) := by
  have h := integral_map (μ := νm E.b N E.m) E.rotY_meas.aemeasurable
    (f := f) (by rw [show Measure.map E.rotY (νm E.b N E.m) = νm E.b N E.m from E.gmeas_rot]
                 exact hf.aestronglyMeasurable)
  rw [show Measure.map E.rotY (νm E.b N E.m) = νm E.b N E.m from E.gmeas_rot] at h
  exact h.symm

theorem Bform_rot (μ : ℝ) (w y : ES n N) :
    E.Bform μ (E.R w) (E.R y) = E.Bform μ w y := by
  unfold Bform
  have hnum : ∫ u, E.Φ0 u * E.Sf μ (E.R w) (E.R y) u * wt E.Ei μ u ∂(νm E.b N E.m) =
      ∫ u, E.Φ0 u * E.Sf μ w y u * wt E.Ei μ u ∂(νm E.b N E.m) := by
    rw [← E.integral_rot (fun u => E.Φ0 u * E.Sf μ (E.R w) (E.R y) u * wt E.Ei μ u)
      (((E.Φ0_meas).mul (E.Sf_cont μ _ _).measurable).mul (E.wt_cont μ).measurable)]
    refine integral_congr_ae ?_
    filter_upwards [E.Φ0_rot] with u hu
    show E.Φ0 (E.rotY u) * E.Sf μ (E.R w) (E.R y) (E.rotY u) * wt E.Ei μ (E.rotY u) = _
    have hw : wt E.Ei μ (E.rotY u) = wt E.Ei μ u := E.wt_rot μ u
    have hu' : E.Φ0 (E.rotY u) = E.Φ0 u := hu
    rw [E.Sf_rot, hw, hu']
  have hden : ∫ u, E.Sf μ (E.R w) (E.R y) u * wt E.Ei μ u ∂(νm E.b N E.m) =
      ∫ u, E.Sf μ w y u * wt E.Ei μ u ∂(νm E.b N E.m) := by
    rw [← E.integral_rot (fun u => E.Sf μ (E.R w) (E.R y) u * wt E.Ei μ u)
      ((E.Sf_cont μ _ _).measurable.mul (E.wt_cont μ).measurable)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show E.Sf μ (E.R w) (E.R y) (E.rotY u) * wt E.Ei μ (E.rotY u) = _
    have hw : wt E.Ei μ (E.rotY u) = wt E.Ei μ u := E.wt_rot μ u
    rw [E.Sf_rot, hw]
  rw [hnum, hden]

/-- `Γ_μ` commutes with the rotation `R`. -/
theorem gamma_comm_R (μ : ℝ) : Commute (E.gammaOp μ).toLinearMap E.R := by
  apply LinearMap.ext
  intro w
  show E.gammaOp μ (E.R w) = E.R (E.gammaOp μ w)
  have key : ∀ y', ⟪y', E.gammaOp μ (E.R w) - E.R (E.gammaOp μ w)⟫ = 0 := by
    intro y'
    obtain ⟨y, rfl⟩ := E.R_surjective (N_pos E) y'
    have e1 : ⟪E.R y, E.gammaOp μ (E.R w)⟫ = E.Bform μ w y := by
      rw [real_inner_comm, E.inner_gammaOp, E.Bform_rot]
    have e2 : ⟪E.R y, E.R (E.gammaOp μ w)⟫ = E.Bform μ w y := by
      rw [E.hR, real_inner_comm, E.inner_gammaOp]
    rw [inner_sub_right, e1, e2, sub_self]
  have := key (E.gammaOp μ (E.R w) - E.R (E.gammaOp μ w))
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

end Exp

end U11M6
