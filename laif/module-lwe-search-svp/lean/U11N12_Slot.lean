import Mathlib
import U11N12_Iface
import U11M6d_Main
import U11M6f_Main
import U11AD_Prop209
import U11AD_Dec
import U11G_Main
import U11G_NonVac

/-!
# Slot model assembly from a slot experiment

Combines the analytic and algebraic properties of an experiment `E : U11M6.Exp n N`:

* equality of the two second-moment operators `E.gammaOp μ = U11M6.gammaOp E μ`;
* differentiability of the acceptance probability `I_DerivF E` and its logarithmic derivative
  `HasDerivWithinAt E.lnF (trE (E.Ei ∘L gammaOp E μ)) (Icc 0 (hh N)) μ`;
* scalar compression `I_EGE E` and the slot offset identity `I_KG E`;
* assembly into `slotModel_of_experiment E : U11G.SlotModel n N` and connection to
  `U11AD.prop209b_of_h2`;
* concrete instances on `U11M6.exExp` (constant acceptance, `t = 0`, non-decodable) and
  `U11M6.exExpNonConst` (non-constant acceptance, `0 < t 0`).
-/

noncomputable section

open Real MeasureTheory Set Filter Topology U11G U11H3
open scoped RealInnerProductSpace

namespace U11N12

variable {n N : ℕ}

/-! ## Identification of the second-moment operators -/

/-- The second-moment operators constructed in `U11M6f_Gamma` (`E.gammaOp`) and `U11M6d_Gamma`
(`U11M6.gammaOp E`) agree pointwise. -/
theorem exp_gammaOp_eq (E : U11M6.Exp n N) (μ : ℝ) :
    E.gammaOp μ = U11M6.gammaOp E μ := by
  ext w
  refine ext_inner_right ℝ fun y => ?_
  rw [E.inner_gammaOp μ w y, ← real_inner_comm (U11M6.gammaOp E μ w) y,
    U11M6.inner_gammaOp E μ w y]
  rfl

/-! ## Derivative of `F` and `ln F` (`I_DerivF`) -/

private lemma ei_ei_apply {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei) (y : ES n N) :
    Ei (Ei y) = Ei y := by
  have := congrArg (fun T : ES n N →L[ℝ] ES n N => T y) hid
  simpa using this

private lemma ei_Mμ_apply {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei) (a : ℝ) (x : ES n N) :
    Ei (U11M6.Mμ Ei a x) = Real.exp (-a) • Ei x := by
  rw [U11M6.Mμ_apply, map_add, map_smul, ei_ei_apply hid, sub_smul, one_smul]
  abel

private lemma hasDerivAt_Mμ_path (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) (x : ES n N) :
    HasDerivAt (fun t : ℝ => U11M6.Mμ Ei t x)
      (((-Real.exp (-a) : ℝ)) • (Ei x : ES n N)) a := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1) (-Real.exp (-a)) a := by
    have := (((hasDerivAt_id a).neg).exp).sub_const 1
    convert this using 1 <;> simp
  have e : (fun t : ℝ => U11M6.Mμ Ei t x) =
      fun t : ℝ => x + (Real.exp (-t) - 1) • Ei x := by
    funext t
    simp only [U11M6.Mμ, add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, smul_apply]
  rw [e]
  exact (h.smul_const (Ei x)).const_add x

private lemma hasDerivAt_wt_path {m : ℕ} {Ei : ES n N →L[ℝ] ES n N} (hid : Ei ∘L Ei = Ei)
    (a : ℝ) (y : Fin m → VS n × RN N) :
    HasDerivAt (fun t => U11M6.wt Ei t y) (-(U11M6.tau Ei a y) * U11M6.wt Ei a y) a := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t => ‖U11M6.Mμ Ei t (U11M6.toES n N (y i))‖ ^ 2)
        (2 * inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N (y i)))
          ((-Real.exp (-a)) • Ei (U11M6.toES n N (y i)))) a :=
    fun i => (hasDerivAt_Mμ_path Ei a (U11M6.toES n N (y i))).norm_sq
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have h2 := (hsum.const_mul (-π)).exp
  change HasDerivAt (fun t => Real.exp (-π * ∑ i, ‖U11M6.Mμ Ei t (U11M6.toES n N (y i))‖ ^ 2)) _ a
  convert h2 using 1
  have hinner : ∀ i : Fin m,
      inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N (y i)))
        ((-Real.exp (-a)) • Ei (U11M6.toES n N (y i))) =
      -inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N (y i)))
        (Ei (U11M6.Mμ Ei a (U11M6.toES n N (y i)))) := by
    intro i
    rw [ei_Mμ_apply hid, inner_smul_right, inner_smul_right]
    ring
  simp only [hinner, U11M6.tau, U11M6.wt, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private lemma abs_tau_bound {m : ℕ} {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) {a B : ℝ} (ha : |a| ≤ B)
    (y : Fin m → VS n × RN N) :
    |U11M6.tau Ei a y| ≤ (4 * π * ‖Ei‖ * (Real.exp B) ^ 2) * (1 + ∑ i, ‖y i‖ ^ 2) := by
  have hterm : ∀ g : VS n × RN N,
      |inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N g)) (Ei (U11M6.Mμ Ei a (U11M6.toES n N g)))| ≤
        ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2)) := by
    intro g
    set x := U11M6.toES n N g
    have h1 : ‖U11M6.Mμ Ei a x‖ ≤ Real.exp B * ‖x‖ :=
      (U11M6.norm_Mμ_le hsa hid a x).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (norm_nonneg _))
    have h2 : ‖U11M6.Mμ Ei a x‖ ^ 2 ≤ (Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2) := by
      calc ‖U11M6.Mμ Ei a x‖ ^ 2 ≤ (Real.exp B * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (Real.exp B) ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ (Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show ‖x‖ ^ 2 = ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2 from U11M6.norm_toES_sq g]
            exact U11M6.sum_sq_le_two_prod_norm_sq g
    calc |inner ℝ (U11M6.Mμ Ei a x) (Ei (U11M6.Mμ Ei a x))|
        ≤ ‖U11M6.Mμ Ei a x‖ * ‖Ei (U11M6.Mμ Ei a x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖U11M6.Mμ Ei a x‖ * (‖Ei‖ * ‖U11M6.Mμ Ei a x‖) :=
          mul_le_mul_of_nonneg_left (Ei.le_opNorm _) (norm_nonneg _)
      _ = ‖Ei‖ * ‖U11M6.Mμ Ei a x‖ ^ 2 := by ring
      _ ≤ ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  unfold U11M6.tau
  have hs : |∑ i, inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N (y i)))
        (Ei (U11M6.Mμ Ei a (U11M6.toES n N (y i))))| ≤
      ∑ i, ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖y i‖ ^ 2)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm (y i))
  have hsum : ∑ i : Fin m, ‖Ei‖ * ((Real.exp B) ^ 2 * (2 * ‖y i‖ ^ 2)) =
      2 * ‖Ei‖ * (Real.exp B) ^ 2 * ∑ i, ‖y i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [abs_mul, show |(-2 * π : ℝ)| = 2 * π by
    rw [abs_of_neg (by nlinarith [Real.pi_pos])]; ring]
  have hS : 0 ≤ ∑ i : Fin m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ ‖Ei‖ * (Real.exp B) ^ 2 := by positivity
  calc 2 * π * |∑ i, inner ℝ (U11M6.Mμ Ei a (U11M6.toES n N (y i)))
          (Ei (U11M6.Mμ Ei a (U11M6.toES n N (y i))))|
      ≤ 2 * π * (2 * ‖Ei‖ * (Real.exp B) ^ 2 * ∑ i, ‖y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hs.trans_eq hsum) (by positivity)
    _ ≤ (4 * π * ‖Ei‖ * (Real.exp B) ^ 2) * (1 + ∑ i, ‖y i‖ ^ 2) := by
        nlinarith [mul_nonneg Real.pi_pos.le hE, mul_nonneg (mul_nonneg Real.pi_pos.le hE) hS]

private lemma continuous_tau_sample {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (U11M6.tau Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold U11M6.tau
  simp_rw [← U11M6.toESL_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h1 : Continuous fun u : Fin m → VS n × RN N =>
      U11M6.Mμ Ei a (U11M6.toESL n N (u i)) :=
    ((U11M6.Mμ Ei a).continuous.comp (U11M6.toESL n N).continuous).comp (continuous_apply i)
  exact h1.inner (Ei.continuous.comp h1)

private lemma continuous_wt_sample {m : ℕ} (Ei : ES n N →L[ℝ] ES n N) (a : ℝ) :
    Continuous (U11M6.wt Ei a : (Fin m → VS n × RN N) → ℝ) := by
  unfold U11M6.wt
  simp_rw [← U11M6.toESL_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((((U11M6.Mμ Ei a).continuous.comp (U11M6.toESL n N).continuous).comp
          (continuous_apply i)).norm).pow 2))

private lemma hasDerivAt_integral_wt_slot {m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {g : (Fin m → VS n × RN N) → ℝ} (hg : Measurable g) (hgb : ∀ y, |g y| ≤ 1) (μ : ℝ) :
    HasDerivAt (fun a => ∫ y, g y * U11M6.wt Ei a y ∂(U11M6.νm b N m))
      (∫ y, (-(U11M6.tau Ei μ y)) * g y * U11M6.wt Ei μ y ∂(U11M6.νm b N m)) μ := by
  obtain ⟨c, hc, hdom⟩ := U11M6.dom_wt (m := m) hsa hid μ
  set K : ℝ := 4 * π * ‖Ei‖ * (Real.exp (|μ| + 1)) ^ 2
  have hint1 := U11M6.integrable_dom (N := N) (m := m) hb 1 hc
  have hbound_int : Integrable (fun y : Fin m → VS n × RN N =>
      K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2))) (U11M6.νm b N m) :=
    hint1.const_mul K
  have hmeasF : ∀ a, AEStronglyMeasurable (fun y => g y * U11M6.wt Ei a y) (U11M6.νm b N m) :=
    fun a => (hg.mul (continuous_wt_sample Ei a).measurable).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun y => (-(U11M6.tau Ei μ y)) * g y * U11M6.wt Ei μ y) (U11M6.νm b N m) :=
    (((continuous_tau_sample Ei μ).measurable.neg.mul hg).mul
      (continuous_wt_sample Ei μ).measurable).aestronglyMeasurable
  have hbd : ∀ y : Fin m → VS n × RN N, ∀ x ∈ Metric.ball μ 1,
      ‖(-(U11M6.tau Ei x y)) * g y * U11M6.wt Ei x y‖ ≤
        K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) := by
    intro y x hx
    have hxa : |x| ≤ |μ| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      calc |x| = |(x - μ) + μ| := by rw [sub_add_cancel]
        _ ≤ |x - μ| + |μ| := abs_add_le _ _
        _ ≤ |μ| + 1 := by linarith
    have hw0 : 0 < U11M6.wt Ei x y := Real.exp_pos _
    have hwd := hdom x hx y
    have ht := abs_tau_bound hsa hid hxa y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hw0]
    have hg1 := hgb y
    have hP : 0 ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hS : 0 ≤ 1 + ∑ i, ‖y i‖ ^ 2 := by positivity
    calc |U11M6.tau Ei x y| * |g y| * U11M6.wt Ei x y
        ≤ (K * (1 + ∑ i, ‖y i‖ ^ 2)) * 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2) := by gcongr
      _ = K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) := by ring
  have hdiff : ∀ y : Fin m → VS n × RN N, ∀ x : ℝ,
      HasDerivAt (fun t => g y * U11M6.wt Ei t y)
        ((-(U11M6.tau Ei x y)) * g y * U11M6.wt Ei x y) x := by
    intro y x
    have := (hasDerivAt_wt_path hid x y).const_mul (g y)
    convert this using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := U11M6.νm b N m)
    (F := fun a y => g y * U11M6.wt Ei a y)
    (F' := fun a y => (-(U11M6.tau Ei a y)) * g y * U11M6.wt Ei a y)
    (x₀ := μ) (bound := fun y : Fin m → VS n × RN N =>
      K * ((1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)))
    (s := Metric.ball μ 1) (Metric.ball_mem_nhds μ one_pos) (Eventually.of_forall hmeasF)
    (U11M6.integrable_wt hb hsa hid hg hgb μ) hmeasF'
    (Eventually.of_forall hbd) hbound_int (Eventually.of_forall fun y x _ => hdiff y x)).2

/-- Discharges `I_DerivF` for any slot experiment `E`: `F'(μ) = F(μ) E[τ] - E_Φ[τ]`. -/
theorem adapt_DerivF (E : U11M6.Exp n N) : I_DerivF E := by
  intro μ
  have hΦabs : ∀ y, |E.Φ0 y| ≤ 1 := fun y => by
    rw [abs_le]; have := E.Φ0_bd y; constructor <;> linarith
  have hnum : HasDerivAt E.Fnum
      (-(∫ y, E.Φ0 y * U11M6.tau E.Ei μ y * U11M6.wt E.Ei μ y ∂(U11M6.νm E.b N E.m))) μ := by
    have h := hasDerivAt_integral_wt_slot E.hb E.Ei_sa E.Ei_idem E.Φ0_meas hΦabs μ
    refine h.congr_deriv ?_
    rw [← integral_neg]
    congr 1; funext y; ring
  have hden : HasDerivAt E.Fden
      (-(∫ y, U11M6.tau E.Ei μ y * U11M6.wt E.Ei μ y ∂(U11M6.νm E.b N E.m))) μ := by
    have h := hasDerivAt_integral_wt_slot (m := E.m) E.hb E.Ei_sa E.Ei_idem
      (g := fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num) μ
    have heq : E.Fden = fun a =>
        ∫ y : Fin E.m → VS n × RN N, (1 : ℝ) * U11M6.wt E.Ei a y ∂(U11M6.νm E.b N E.m) := by
      funext a; simp [U11M6.Exp.Fden]
    rw [heq]
    refine h.congr_deriv ?_
    rw [← integral_neg]
    congr 1; funext y; ring
  have hDpos : 0 < E.Fden μ := E.Fden_pos μ
  have hdiv := hnum.div hden hDpos.ne'
  show HasDerivAt (fun a => E.Fnum a / E.Fden a) _ μ
  refine hdiv.congr_deriv ?_
  simp only [U11M6.Exp.Fμ, U11M6.Eτ, U11M6.EΦτ]
  have hDne : E.Fden μ ≠ 0 := hDpos.ne'
  field_simp
  ring

/-- Derivative of `ln F` along the slot segment `[0, hh N]`: `(ln F)'(μ) = tr(E_i Γ_μ)`. -/
theorem lnF_deriv_of_exp (E : U11M6.Exp n N) :
    ∀ μ ∈ Icc 0 (hh N),
      HasDerivWithinAt E.lnF (trE (E.Ei ∘L U11M6.gammaOp E μ)) (Icc 0 (hh N)) μ := by
  intro μ _
  have hFpos : 0 < E.Fμ μ := lt_of_lt_of_le (by norm_num) (E.Fμ_ge_half μ)
  have hlog : HasDerivAt (fun a => Real.log (E.Fμ a))
      ((E.Fμ μ * U11M6.Eτ E μ - U11M6.EΦτ E μ) / E.Fμ μ) μ :=
    (adapt_DerivF E μ).log hFpos.ne'
  have hval : (E.Fμ μ * U11M6.Eτ E μ - U11M6.EΦτ E μ) / E.Fμ μ =
      trE (E.Ei ∘L U11M6.gammaOp E μ) := by
    rw [U11M6.tr_Ei_Gamma E μ]
    have hFne : E.Fμ μ ≠ 0 := hFpos.ne'
    field_simp
  rw [hval] at hlog
  exact hlog.hasDerivWithinAt

/-! ## Scalar compression (`I_EGE`) and slot offset identity (`I_KG`) -/

/-- Discharges `I_EGE` for any slot experiment `E` from `U11M6.EGE_field`. -/
theorem adapt_EGE (E : U11M6.Exp n N) : I_EGE E := by
  intro μ hμ
  rw [← exp_gammaOp_eq E μ]
  exact U11M6.EGE_field E μ hμ

private def projRSlot (n N : ℕ) : ES n N →L[ℝ] ES n N :=
  (U11M6.toESL n N) ∘L
    ((0 : ES n N →L[ℝ] VS n).prod (WithLp.sndL 2 ℝ (VS n) (RN N)))

private lemma projRSlot_apply (x : ES n N) :
    projRSlot n N x = U11M6.toES n N (0, (WithLp.ofLp x).2) := rfl

private lemma projRSlot_isSymmetric (n N : ℕ) : (projRSlot n N).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, projRSlot_apply, U11M6.toES, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, zero_add]

private lemma R_comm_projRSlot (E : U11M6.Exp n N) :
    Commute E.R (projRSlot n N).toLinearMap := by
  apply LinearMap.ext
  intro x
  change E.R (projRSlot n N x) = projRSlot n N (E.R x)
  have h1 := E.R_block 0 (WithLp.ofLp x).2
  have h2 := E.R_block (WithLp.ofLp x).1 (WithLp.ofLp x).2
  have hx : U11M6.toES n N ((WithLp.ofLp x).1, (WithLp.ofLp x).2) = x := rfl
  rw [hx] at h2
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · have := congrArg Prod.fst h1
    simpa [U11M6.ofES, projRSlot_apply, U11M6.toES] using this
  · have ha := congrArg Prod.snd h1
    have hb := congrArg Prod.snd h2
    simpa [U11M6.ofES, projRSlot_apply, U11M6.toES] using ha.trans hb.symm

private lemma snd_gammaOp_e0 (E : U11M6.Exp n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    {μ : ℝ} (hμ : μ ∈ Icc 0 (hh N)) :
    (WithLp.ofLp (U11M6.gammaOp E μ (U11M6.toES n N (0, E.e)))).2 =
      ((1 / 2 : ℝ) * trE (E.Ei ∘L U11M6.gammaOp E μ)) • E.e := by
  set e0 : ES n N := U11M6.toES n N (0, E.e)
  set Γ : ES n N →L[ℝ] ES n N := U11M6.gammaOp E μ
  have hc : Commute Γ.toLinearMap E.R := by
    rw [show Γ = E.gammaOp μ from (exp_gammaOp_eq E μ).symm]
    exact U11M6.gamma_comm_R E μ
  have hEG : E.Ei ∘L Γ ∘L E.Ei = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • E.Ei :=
    adapt_EGE E μ hμ
  have hEi_e0 : E.Ei e0 = e0 := E.Ei_e
  have he0_mem : e0 ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) := by
    have hm := E.hEi.1 e0
    change E.Ei e0 ∈ _ at hm
    rw [hEi_e0] at hm
    obtain ⟨z, _, hPz⟩ := Submodule.mem_map.1 hm
    rw [← hPz]
    exact E.hP.1 z
  have hΓe0_mem : Γ e0 ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) :=
    U11V2.Gam_mem hc he0_mem
  have hproj_mem : projRSlot n N (Γ e0) ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) :=
    U11V2.Gam_mem (R_comm_projRSlot E).symm hΓe0_mem
  have hEi_proj : E.Ei (projRSlot n N (Γ e0)) = projRSlot n N (Γ e0) := by
    have h1 : E.P (projRSlot n N (Γ e0)) = projRSlot n N (Γ e0) := E.hP.2.1 _ hproj_mem
    have h2 : projRSlot n N (Γ e0) ∈ (U11V2.coordPart E.R e0).map E.P :=
      Submodule.mem_map.2 ⟨projRSlot n N (Γ e0), hnoise _, h1⟩
    exact E.hEi.2.1 _ h2
  have hsplit : Γ e0 = U11M6.toES n N ((WithLp.ofLp (Γ e0)).1, 0) + projRSlot n N (Γ e0) := by
    apply (WithLp.ext_iff 2).2
    exact Prod.ext (by simp [projRSlot_apply, U11M6.toES]) (by simp [projRSlot_apply, U11M6.toES])
  have hEi_lhs : E.Ei (Γ e0) = projRSlot n N (Γ e0) := by
    conv_lhs => rw [hsplit]
    rw [map_add, (E.Ei_noise _).1, zero_add, hEi_proj]
  have hEi_rhs : E.Ei (Γ e0) = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • e0 := by
    have h := DFunLike.congr_fun hEG e0
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hEi_e0] at h
    exact h
  have hEq : projRSlot n N (Γ e0) = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • e0 :=
    hEi_lhs.symm.trans hEi_rhs
  have h2 := congrArg (fun z => (WithLp.ofLp z).2) hEq
  simpa only [projRSlot_apply, WithLp.ofLp_smul, Prod.smul_snd, e0, U11M6.toES,
    WithLp.ofLp_toLp] using h2

/-- Discharges `I_KG` for any slot experiment `E` whose rotation generates the noise subspace from
`e` and whose module inner product maps `e` to `Pi u0` at the slot projection `Pi u0`. -/
theorem adapt_KG (E : U11M6.Exp n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    (hip_e : ∀ w : VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0)) :
    I_KG E := by
  intro μ hμ
  set x : ES n N := U11M6.gammaOp E μ (WithLp.toLp 2 ((0 : VS n), E.e))
  have hsnd : (WithLp.ofLp x).2 = ((1 / 2 : ℝ) * trE (E.Ei ∘L U11M6.gammaOp E μ)) • E.e :=
    snd_gammaOp_e0 E hnoise hμ
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hK : inner ℝ (E.Kmap w) x =
      inner ℝ w (WithLp.ofLp x).1 - inner ℝ (E.ipm (E.u0 - E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [U11M6.Exp.Kmap, U11M6.Kof, ContinuousLinearMap.comp_apply, U11M6.toESL_apply,
      U11M6.toES, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hJ : inner ℝ (E.Jμ μ w) x =
      inner ℝ w (WithLp.ofLp x).1 -
        inner ℝ (E.ipm (E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [U11M6.Exp.Jμ, U11M6.Jof, U11M6.ubarOf, ContinuousLinearMap.comp_apply,
      U11M6.toESL_apply, U11M6.toES, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hub : E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0 =
      (E.u0 - E.Pi E.u0) + Real.exp (-μ) • E.Pi E.u0 := by
    rw [sub_smul, one_smul]; abel
  rw [hK, hJ, hub, map_add, map_smul, add_apply,
    smul_apply, inner_add_left, real_inner_smul_left, hsnd]
  simp_rw [real_inner_smul_right]
  rw [hip_e w]
  ring

/-! ## Assembly of `SlotModel` and connection to `U11AD.prop209b_of_h2` -/

/-- Full slot model constructed from a slot experiment `E : U11M6.Exp n N`. -/
def slotModel_of_experiment (E : U11M6.Exp n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    (hip_e : ∀ w : VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0)) :
    U11G.SlotModel n N where
  Ei := E.Ei
  Pi := E.Pi
  e := E.e
  u0 := E.u0
  K := E.Kmap
  J := E.Jμ
  Γ := U11M6.gammaOp E
  t := fun μ => trE (E.Ei ∘L U11M6.gammaOp E μ)
  lnF := E.lnF
  lnF0 := E.lnF0
  spanX := E.spanX
  Smooth := E.Smooth
  Ei_sa := E.Ei_sa
  Ei_idem := E.Ei_idem
  Ei_tr := E.Ei_tr
  Pi_sa := E.Pi_sa
  Pi_idem := E.Pi_idem
  Ei_e := E.Ei_e
  e_norm := E.e_norm
  Γ_sa := U11M6.gamma_sa E
  Γ_cont := U11M6.gamma_cont E
  J_cont := U11M6.J_cont E
  t_def := fun _ => rfl
  EGE := adapt_EGE E
  KG := adapt_KG E hnoise hip_e
  lnF_deriv := lnF_deriv_of_exp E

/-- Feeds the assembled `SlotModel` into `U11AD.prop209b_of_h2` to obtain `Prop209b` from the
classical hypotheses `LinearImagesSub`, `Cor54a`, and `Lemma205`. -/
theorem prop209b_of_slotModel
    (hLI : LinearImagesSub (VS n) (ES n N))
    (hC : Cor54a (ES n N))
    (hL : Lemma205 (ES n N))
    (E : U11M6.Exp n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    (hip_e : ∀ w : VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0))
    (seg : ℝ → U11H2.Triple (VS n) (ES n N))
    {ε σ₀ : ℝ} {m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : U11H2.epsP ε n ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ (VS n)) (hX'X : ∀ μ, 0 ≤ μ → μ ≤ hh N → X' ≤ (seg μ).X)
    (hrk : U11H2.rk X' ≤ n) (hsm : U11H2.SmoothAt ε (σ₀ / 2) X')
    (hM : U11AD.SegMatch (slotModel_of_experiment E hnoise hip_e) seg X') :
    (slotModel_of_experiment E hnoise hip_e).Prop209b (m' : ℝ) (U11H2.epsP ε n) :=
  U11AD.prop209b_of_h2 hLI hC hL (slotModel_of_experiment E hnoise hip_e) seg
    hε0 hε1 hε' hσ₀ hm hwidth hcbar X' hX'X hrk hsm hM

/-! ## Concrete instances of `slotModel_of_experiment` -/

lemma exExp_hnoise :
    ∀ r : RN 2, U11M6.toES 16 2 (0, r) ∈
      U11V2.coordPart U11M6.exExp.R (U11M6.toES 16 2 (0, U11M6.exExp.e)) := by
  intro r
  change U11M6.toES 16 2 (0, r) ∈ U11V2.coordPart U11M6.Rex (U11M6.toES 16 2 (0, U11G.eEx))
  rw [U11M6.coordPart_eq_plane, U11M6.mem_plane_iff]
  rfl

lemma exExp_hip_e :
    ∀ w : VS 16, inner ℝ (U11M6.exExp.ipm (U11M6.exExp.Pi U11M6.exExp.u0) w) U11M6.exExp.e =
      inner ℝ w (U11M6.exExp.Pi U11M6.exExp.u0) := by
  intro w
  change inner ℝ ((0 : VS 16 →ₗ[ℝ] (VS 16 →L[ℝ] RN 2)) _ w) U11G.eEx =
    inner ℝ w (ContinuousLinearMap.id ℝ (VS 16) 0)
  simp

/-- Slot model of the constant-acceptance experiment `U11M6.exExp`. -/
def slotModel_exExp : U11G.SlotModel 16 2 :=
  slotModel_of_experiment U11M6.exExp exExp_hnoise exExp_hip_e

/-- Slot model of the non-constant-acceptance experiment `U11M6.exExpNonConst`. -/
def slotModel_exExpNonConst : U11G.SlotModel 16 2 :=
  slotModel_of_experiment U11M6.exExpNonConst exExp_hnoise exExp_hip_e

/-- Non-vacuity of `slotModel_of_experiment`: on `exExpNonConst`, the slot trace `t 0` is strictly
positive. -/
theorem slotModel_exExpNonConst_t_pos : 0 < slotModel_exExpNonConst.t 0 :=
  U11M6.tr_Ei_gamma_exExpNonConst_pos

/-- Constant acceptance (`Φ0 ≡ 1`) forces `t μ = 0` and `Θ = 0`, so the segment is not decodable
for any positive gap `ϖ`. -/
theorem slotModel_exExp_not_decodable {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ¬ slotModel_exExp.Decodable ϖ := by
  have ht0 : ∀ μ, slotModel_exExp.t μ = 0 := fun μ =>
    U11M6.gamma_const_tr_zero U11M6.exExp μ 1 (fun _ => rfl)
  have hΘ0 : slotModel_exExp.Θ = 0 := by
    unfold U11G.SlotModel.Θ
    simp [ht0]
  intro hdec
  have hge := hdec.1
  rw [hΘ0] at hge
  have hhh : 0 < hh 2 := by linarith [U11G.hh2_ge]
  have hth : 0 < theta0 2 ϖ := by unfold theta0; positivity
  linarith

end U11N12

end
