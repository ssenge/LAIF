import FinIdent.Score
import FinIdent.Penalty

/-!
# The penalty expansion for LeJEPA with a fixed SIGReg weight

The latent space is `ℝ^N` with the standard Gaussian law `γ`. A field `v` preserves `γ` if `div v(x) = ⟪x, v(x)⟫`.

* `gauss_div`: Gaussian integration by parts, `∫ (div V - ⟪x, V⟫) dγ = 0`.
* `flow_map_eq`, `law_invariant`: the flow of a `γ`-preserving field keeps `γ`, so the population penalty and the
  expectation of the residual do not depend on the deformation parameter.
* `iota_formula`: the exact derivative of the empirical penalty for every sample size.
* `product_remainder`: a product of two centred empirical means has first absolute moment of order `1/n`.
* `grad_expansion`: the gradient of the penalized empirical loss is the empirical mean of `ζ` plus a remainder of
  order `1/n`.
* `cov_zero`, `var_zeta`, `penalized_variance`: the loss derivative is uncorrelated with the residual, hence the
  variance identity.
-/

namespace FinIdent

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

/-- The latent space `ℝ^N`. -/
abbrev Lat (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The standard Gaussian law on `ℝ^N`. -/
abbrev gam (N : ℕ) : Measure (Lat N) := stdGaussian (Lat N)

variable {N : ℕ}

/-- The Gaussian weight. -/
def wgt (x : Lat N) : ℝ := Real.exp (-‖x‖ ^ 2 / 2)

/-- The normalizing constant of the Gaussian density. -/
def kap (N : ℕ) : ℝ := (√(2 * π))⁻¹ ^ N

lemma kap_pos : 0 < kap N := by unfold kap; positivity

lemma continuous_wgt : Continuous (wgt (N := N)) := by unfold wgt; fun_prop

lemma lintegral_fin_prod : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ t, f i t
  | 0, f, _ => by simp [volume_pi, Measure.pi_of_empty]
  | n + 1, f, hf => by
      have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
      have hm : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)) :=
        Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
      rw [← lintegral_fin_prod n _ fun i => hf i.succ]
      exact lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable

lemma pi_gauss_eq (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      = (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, gaussianPDF 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (x i))
      = fun x => ∏ i, (s i).indicator (gaussianPDF 0 1) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h, lintegral_fin_prod n _ (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), gaussianReal_apply 0 one_ne_zero]

lemma prod_pdf_eq (x : Fin N → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) = ENNReal.ofReal (kap N * wgt (WithLp.toLp 2 x)) := by
  have h : ∀ i, gaussianPDF 0 1 (x i) = ENNReal.ofReal ((√(2 * π))⁻¹ * Real.exp (-(x i) ^ 2 / 2)) := by
    intro i; simp [gaussianPDF, gaussianPDFReal]
  simp only [h]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  unfold kap wgt
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Finset.sum_div, Finset.sum_neg_distrib, neg_div]

/-- The density of `γ` with respect to Lebesgue measure. -/
lemma gam_eq : gam N = volume.withDensity (fun x => ENNReal.ofReal (kap N * wgt x)) := by
  have hm := PiLp.volume_preserving_toLp (Fin N)
  have hmeas : Measurable (fun x : Lat N => ENNReal.ofReal (kap N * wgt x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)
  unfold gam
  rw [← map_pi_eq_stdGaussian, pi_gauss_eq]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs), withDensity_apply _ hs,
    ← hm.setLIntegral_comp_preimage hs hmeas]
  exact lintegral_congr fun x => prod_pdf_eq x

lemma integral_gam {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Lat N → F) :
    ∫ x, f x ∂(gam N) = ∫ x, (kap N * wgt x) • f x := by
  have hm : Measurable (fun x : Lat N => ENNReal.ofReal (kap N * wgt x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)
  rw [gam_eq, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : 0 ≤ kap N * wgt x := mul_nonneg kap_pos.le (Real.exp_nonneg _)
  simp only [ENNReal.toReal_ofReal this]

lemma integrable_wgt_mul {f : Lat N → ℝ} (hf : Integrable f (gam N)) : Integrable (fun x => wgt x * f x) := by
  have hm : Measurable (fun x : Lat N => ENNReal.ofReal (kap N * wgt x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)
  rw [gam_eq, integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  have h := hf.const_mul (kap N)⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  have : 0 ≤ kap N * wgt x := mul_nonneg kap_pos.le (Real.exp_nonneg _)
  have hk : kap N ≠ 0 := kap_pos.ne'
  simp only [ENNReal.toReal_ofReal this, smul_eq_mul]
  field_simp

/-! ## Polynomial growth -/

/-- Polynomial growth. -/
def PolyBd {F : Type*} [NormedAddCommGroup F] (f : Lat N → F) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k

lemma PolyBd.mk' {F : Type*} [NormedAddCommGroup F] {f : Lat N → F} (C : ℝ) (k : ℕ)
    (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) : PolyBd f := ⟨C, k, h⟩

lemma PolyBd.nonneg {F : Type*} [NormedAddCommGroup F] {f : Lat N → F} (h : PolyBd f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨C, k, h⟩ := h
  refine ⟨max C 0, le_max_right _ _, k, fun x => (h x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma PolyBd.of_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : Lat N → F} {g : Lat N → G}
    (hg : PolyBd g) (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : PolyBd f := by
  obtain ⟨C, k, hC⟩ := hg
  refine ⟨c * C, k, fun x => (h x).trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) hc

lemma PolyBd.const {F : Type*} [NormedAddCommGroup F] (c : F) : PolyBd (fun _ : Lat N => c) :=
  ⟨‖c‖, 0, fun _ => by simp⟩

lemma PolyBd.id' : PolyBd (fun x : Lat N => x) := ⟨1, 1, fun x => by simp⟩

lemma PolyBd.add {F : Type*} [NormedAddCommGroup F] {f g : Lat N → F} (hf : PolyBd f) (hg : PolyBd g) :
    PolyBd (fun x => f x + g x) := by
  obtain ⟨C, hC, k, h⟩ := hf.nonneg
  obtain ⟨D, hD, l, h'⟩ := hg.nonneg
  refine ⟨C + D, max k l, fun x => (norm_add_le _ _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact add_le_add ((h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC))
    ((h' x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hD))

lemma PolyBd.neg {F : Type*} [NormedAddCommGroup F] {f : Lat N → F} (hf : PolyBd f) : PolyBd (fun x => -f x) :=
  hf.of_le 1 zero_le_one (fun x => by simp)

lemma PolyBd.sub {F : Type*} [NormedAddCommGroup F] {f g : Lat N → F} (hf : PolyBd f) (hg : PolyBd g) :
    PolyBd (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma PolyBd.mul_norm {F G H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {f : Lat N → F} {g : Lat N → G} {h : Lat N → H} (hf : PolyBd f) (hg : PolyBd g) (c : ℝ) (hc : 0 ≤ c)
    (hh : ∀ x, ‖h x‖ ≤ c * (‖f x‖ * ‖g x‖)) : PolyBd h := by
  obtain ⟨C, hC, k, h1⟩ := hf.nonneg
  obtain ⟨D, hD, l, h2⟩ := hg.nonneg
  refine ⟨c * (C * D), k + l, fun x => (hh x).trans ?_⟩
  have := mul_le_mul (h1 x) (h2 x) (norm_nonneg _) (by positivity)
  calc c * (‖f x‖ * ‖g x‖) ≤ c * ((C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l)) :=
        mul_le_mul_of_nonneg_left this hc
    _ = c * (C * D) * (1 + ‖x‖) ^ (k + l) := by rw [pow_add]; ring

lemma PolyBd.mul {f g : Lat N → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun x => f x * g x) :=
  hf.mul_norm hg 1 zero_le_one (fun x => by rw [one_mul, norm_mul])

lemma PolyBd.const_mul {f : Lat N → ℝ} (hf : PolyBd f) (c : ℝ) : PolyBd (fun x => c * f x) :=
  (PolyBd.const c).mul hf

lemma PolyBd.inner {f g : Lat N → Lat N} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun x => ⟪f x, g x⟫) :=
  hf.mul_norm hg 1 zero_le_one (fun x => by rw [one_mul]; exact norm_inner_le_norm _ _)

lemma integrable_one_add_norm_pow (k : ℕ) : Integrable (fun x : Lat N => (1 + ‖x‖) ^ k) (gam N) := by
  have h1 : MemLp (fun x : Lat N => 1 + ‖x‖) (k : ℝ≥0∞) (gam N) :=
    (memLp_const 1).add (IsGaussian.memLp_id (gam N) k (by simp)).norm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  refine (h1.integrable_norm_pow hk.ne').congr (ae_of_all _ fun x => ?_)
  simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)]

lemma PolyBd.integrable {F : Type*} [NormedAddCommGroup F] {f : Lat N → F} (hf : PolyBd f)
    (hm : AEStronglyMeasurable f (gam N)) : Integrable f (gam N) := by
  obtain ⟨C, k, h⟩ := hf
  exact ((integrable_one_add_norm_pow k).const_mul C).mono' hm (ae_of_all _ h)

lemma PolyBd.memLp_two {f : Lat N → ℝ} (hf : PolyBd f) (hm : AEStronglyMeasurable f (gam N)) :
    MemLp f 2 (gam N) := by
  rw [memLp_two_iff_integrable_sq hm]
  have := (hf.mul hf).integrable (hm.mul hm)
  simpa [sq] using this

/-! ## Gaussian integration by parts -/

/-- The divergence of a field. -/
def dvg (V : Lat N → Lat N) (x : Lat N) : ℝ := ∑ i, fderiv ℝ V x (EuclideanSpace.single i 1) i

/-- A continuously differentiable field of polynomial growth with derivative of polynomial growth. -/
structure PolyField (V : Lat N → Lat N) : Prop where
  smooth : ContDiff ℝ 1 V
  bd : PolyBd V
  bd' : PolyBd (fderiv ℝ V)

/-- A `γ`-preserving field with polynomial growth: `div v(x) = ⟪x, v(x)⟫`. -/
structure GammaField (v : Lat N → Lat N) : Prop extends PolyField v where
  dvg_eq : ∀ x, dvg v x = ⟪x, v x⟫

lemma PolyField.bd_partial {V : Lat N → Lat N} (hV : PolyField V) (i : Fin N) :
    PolyBd (fun x => fderiv ℝ V x (EuclideanSpace.single i 1) i) :=
  hV.bd'.of_le 1 zero_le_one (fun x => by
    rw [one_mul]
    refine (PiLp.norm_apply_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    simp)

lemma PolyField.cont_partial {V : Lat N → Lat N} (hV : PolyField V) (i : Fin N) :
    Continuous (fun x => fderiv ℝ V x (EuclideanSpace.single i 1) i) := by
  have h := hV.smooth.continuous_fderiv one_ne_zero
  exact (PiLp.continuous_apply 2 _ i).comp (h.clm_apply continuous_const)

lemma PolyBd.apply_coord {V : Lat N → Lat N} (hV : PolyBd V) (i : Fin N) : PolyBd (fun x => V x i) :=
  hV.of_le 1 zero_le_one (fun x => by rw [one_mul]; exact PiLp.norm_apply_le _ i)

lemma hasFDerivAt_wgt (x : Lat N) : HasFDerivAt (wgt (N := N)) (-(wgt x) • innerSL ℝ x) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg).mul_const (2 : ℝ)⁻¹).exp
  have e : (wgt (N := N)) = fun y => Real.exp (-‖y‖ ^ 2 * 2⁻¹) := by
    funext y; simp [wgt, div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ?_
  simp

/-- Gaussian integration by parts: `∫ (div V - ⟪x, V x⟫) dγ = 0`. -/
theorem gauss_div {V : Lat N → Lat N} (hV : PolyField V) :
    ∫ x, (dvg V x - ⟪x, V x⟫) ∂(gam N) = 0 := by
  have hc : Continuous V := hV.smooth.continuous
  set F : Fin N → Lat N → ℝ := fun i x => V x i * wgt x with hF
  set G : Fin N → Lat N → ℝ := fun i x =>
    wgt x * (fderiv ℝ V x (EuclideanSpace.single i 1) i - x i * V x i) with hG
  have hFd : ∀ i x, HasFDerivAt (F i) (V x i • (-(wgt x) • innerSL ℝ x)
      + wgt x • ((EuclideanSpace.proj i).comp (fderiv ℝ V x))) x := by
    intro i x
    have h1 : HasFDerivAt (fun y => V y i) ((EuclideanSpace.proj i).comp (fderiv ℝ V x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        ((hV.smooth.differentiable one_ne_zero) x).hasFDerivAt
    exact h1.mul (hasFDerivAt_wgt x)
  have hFG : ∀ i x, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = G i x := by
    intro i x
    rw [(hFd i x).fderiv]
    simp [hG, EuclideanSpace.inner_single_right]
    ring
  have hGi : ∀ i, Integrable (G i) := by
    intro i
    refine integrable_wgt_mul (PolyBd.integrable ?_ ?_)
    · exact (hV.bd_partial i).sub (((PolyBd.id' (N := N)).apply_coord i).mul (hV.bd.apply_coord i))
    · exact ((hV.cont_partial i).sub ((PiLp.continuous_apply 2 _ i).mul
        ((PiLp.continuous_apply 2 _ i).comp hc))).aestronglyMeasurable
  have hFi : ∀ i, Integrable (F i) := by
    intro i
    have : Integrable (fun x => wgt x * V x i) :=
      integrable_wgt_mul (PolyBd.integrable (hV.bd.apply_coord i)
        ((PiLp.continuous_apply 2 _ i).comp hc).aestronglyMeasurable)
    exact this.congr (ae_of_all _ fun x => mul_comm _ _)
  have h0 : ∀ i, ∫ x, G i x = 0 := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Lat N)))
      (f := F i) (g := fun _ => (1 : ℝ)) (v := EuclideanSpace.single i 1)
      (by simpa only [hFG, mul_one] using hGi i) (by simp) (by simpa using hFi i)
      (fun x _ => (hFd i x).differentiableAt) (fun x _ => differentiableAt_const _)
    simp only [hFG, mul_one, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero,
      integral_zero] at h
    exact neg_eq_zero.mp h.symm
  rw [integral_gam]
  have : (fun x => (kap N * wgt x) • (dvg V x - ⟪x, V x⟫)) = fun x => kap N * ∑ i, G i x := by
    funext x
    have hin : ⟪x, V x⟫ = ∑ i, x i * V x i := by
      rw [PiLp.inner_apply]; simp [mul_comm]
    rw [smul_eq_mul, mul_assoc, hin, dvg, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [this, integral_const_mul, integral_finsetSum _ (fun i _ => hGi i)]
  simp [h0]

/-- Stein identity for a `γ`-preserving field: `∫ Df(x) v(x) dγ = 0`. -/
theorem stein_gamma {v : Lat N → Lat N} (hv : GammaField v) (f : Lat N → ℝ) (hf : ContDiff ℝ 1 f)
    (hfb : PolyBd f) (hfb' : PolyBd (fderiv ℝ f)) : ∫ x, fderiv ℝ f x (v x) ∂(gam N) = 0 := by
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdv : Differentiable ℝ v := hv.smooth.differentiable one_ne_zero
  have hD : ∀ x, fderiv ℝ (fun y => f y • v y) x = f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x) :=
    fun x => fderiv_fun_smul (hdf x) (hdv x)
  have hP : PolyField (fun y => f y • v y) := by
    refine ⟨hf.smul hv.smooth, hfb.mul_norm hv.bd 1 zero_le_one (fun x => by rw [one_mul, norm_smul]), ?_⟩
    have e : fderiv ℝ (fun y => f y • v y) = fun x => f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x) :=
      funext hD
    rw [e]
    refine PolyBd.add ?_ ?_
    · exact hfb.mul_norm hv.bd' 1 zero_le_one (fun x => by rw [one_mul, norm_smul])
    · exact hfb'.mul_norm hv.bd 1 zero_le_one (fun x => by
        rw [one_mul, ContinuousLinearMap.norm_smulRight_apply])
  have h := gauss_div hP
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hdvg : dvg (fun y => f y • v y) x = f x * dvg v x + fderiv ℝ f x (v x) := by
    have hsum : fderiv ℝ f x (v x) = ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) * v x i := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (v x)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    rw [hsum, dvg, dvg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hD]
  show fderiv ℝ f x (v x) = dvg (fun y => f y • v y) x - ⟪x, f x • v x⟫
  rw [hdvg, hv.dvg_eq, real_inner_smul_right]
  ring

/-! ## The pair law -/

/-- The second view `ρ z + √(1 - ρ²) w`. -/
def view (ρ : ℝ) (z w : Lat N) : Lat N := ρ • z + √(1 - ρ ^ 2) • w

/-- The law of the pair of views. -/
def pairLaw (N : ℕ) (ρ : ℝ) : Measure (Lat N × Lat N) :=
  ((gam N).prod (gam N)).map (fun p => (p.1, view ρ p.1 p.2))

lemma measurable_pairMap (ρ : ℝ) : Measurable (fun p : Lat N × Lat N => (p.1, view ρ p.1 p.2)) := by
  unfold view; fun_prop

instance (ρ : ℝ) : IsProbabilityMeasure (pairLaw N ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pairMap ρ).aemeasurable).mpr inferInstance

lemma pairLaw_fst (ρ : ℝ) : MeasurePreserving Prod.fst (pairLaw N ρ) (gam N) := by
  refine ⟨measurable_fst, ?_⟩
  rw [pairLaw, Measure.map_map measurable_fst (measurable_pairMap ρ)]
  have : (Prod.fst ∘ fun p : Lat N × Lat N => (p.1, view ρ p.1 p.2)) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod]; simp

lemma gam_map_neg : (gam N).map (fun x => -x) = gam N := by
  have := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Lat N))
  simpa using this

lemma pairLaw_swap (ρ : ℝ) (h : ρ ^ 2 ≤ 1) : (pairLaw N ρ).map Prod.swap = pairLaw N ρ := by
  have hρ : -1 ≤ ρ ∧ ρ ≤ 1 := by
    constructor <;> nlinarith
  have hs : Real.sin (Real.arccos ρ) = √(1 - ρ ^ 2) := Real.sin_arccos ρ
  have hcos : Real.cos (Real.arccos ρ) = ρ := Real.cos_arccos hρ.1 hρ.2
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  set R : Lat N × Lat N → Lat N × Lat N := fun p => (view ρ p.1 p.2, √(1 - ρ ^ 2) • p.1 - ρ • p.2) with hR
  have hRm : Measurable R := by rw [hR]; unfold view; fun_prop
  have hRinv : ((gam N).prod (gam N)).map R = (gam N).prod (gam N) := by
    have h1 := IsGaussian.map_rotation_eq_self (μ := gam N) integral_id_stdGaussian (Real.arccos ρ)
    have h2 : ((gam N).prod (gam N)).map (Prod.map id (fun x : Lat N => -x)) = (gam N).prod (gam N) := by
      rw [← Measure.map_prod_map (gam N) (gam N) measurable_id measurable_neg, Measure.map_id, gam_map_neg]
    have hR' : R = (Prod.map id (fun x : Lat N => -x)) ∘
        (ContinuousLinearMap.rotation (Real.arccos ρ)) := by
      funext p
      simp only [hR, view, Function.comp_apply, ContinuousLinearMap.rotation_apply, Prod.map_apply, id_eq,
        hs, hcos, neg_add_rev, Prod.mk.injEq, true_and, neg_smul, neg_neg]
      abel
    rw [hR', ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2]
  have hcomp : Prod.swap ∘ (fun p : Lat N × Lat N => (p.1, view ρ p.1 p.2))
      = (fun p : Lat N × Lat N => (p.1, view ρ p.1 p.2)) ∘ R := by
    funext p
    have key : ρ • view ρ p.1 p.2 + √(1 - ρ ^ 2) • (√(1 - ρ ^ 2) • p.1 - ρ • p.2) = p.1 := by
      unfold view
      match_scalars
      · linear_combination hs2
      · ring
    simp only [Function.comp_apply, Prod.swap_prod_mk, hR]
    exact Prod.ext rfl key.symm
  rw [pairLaw, Measure.map_map measurable_swap (measurable_pairMap ρ), hcomp,
    ← Measure.map_map (measurable_pairMap ρ) hRm, hRinv]

lemma pairLaw_snd (ρ : ℝ) (h : ρ ^ 2 ≤ 1) : MeasurePreserving Prod.snd (pairLaw N ρ) (gam N) := by
  refine ⟨measurable_snd, ?_⟩
  have := (pairLaw_fst (N := N) ρ).map_eq
  rw [← pairLaw_swap ρ h, Measure.map_map measurable_fst measurable_swap] at this
  exact this

/-! ## Vanishing covariance -/

/-- The derivative of the normalized loss at the identity encoder along `v`. -/
def gfun (v : Lat N → Lat N) (ρ : ℝ) (p : Lat N × Lat N) : ℝ := lossDeriv ρ p.1 p.2 (v p.1) (v p.2)

/-- The score of the pair along `v`. -/
def sfun (v : Lat N → Lat N) (ρ : ℝ) (p : Lat N × Lat N) : ℝ := score ρ p.1 p.2 (v p.1) (v p.2)

lemma gfun_eq (v : Lat N → Lat N) (ρ : ℝ) (p : Lat N × Lat N) :
    gfun v ρ p = 2 * ρ * (⟪p.1, v p.1⟫ + ⟪p.2, v p.2⟫) - 2 * (⟪p.1, v p.2⟫ + ⟪p.2, v p.1⟫) := by
  simp only [gfun, lossDeriv, inner_sub_left, inner_sub_right]
  ring

/-- The conditional expectation of the loss derivative given the first view is zero. -/
theorem integral_gfun_view {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : ρ ^ 2 ≤ 1)
    (x : Lat N) : ∫ w, gfun v ρ (x, view ρ x w) ∂(gam N) = 0 := by
  set s := √(1 - ρ ^ 2) with hs
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hvc : Continuous v := hv.smooth.continuous
  have haff : PolyBd (fun w : Lat N => view ρ x w) :=
    (PolyBd.const (ρ • x)).add (PolyBd.id'.of_le ‖s‖ (norm_nonneg _) (fun w => by rw [norm_smul]))
  have hcomp : ∀ {F : Type} [NormedAddCommGroup F] (f : Lat N → F), PolyBd f →
      PolyBd (fun w => f (view ρ x w)) := by
    intro F _ f hf
    obtain ⟨C, hC, k, h⟩ := hf.nonneg
    obtain ⟨D, hD, l, h'⟩ := haff.nonneg
    refine ⟨C * (1 + D) ^ k, l * k, fun w => (h _).trans ?_⟩
    have h1' : (1 : ℝ) ≤ (1 + ‖w‖) ^ l := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have : 1 + ‖view ρ x w‖ ≤ (1 + D) * (1 + ‖w‖) ^ l := by
      have := h' w; nlinarith
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this k) hC
  have hvw : PolyBd (fun w => v (view ρ x w)) := hcomp v hv.bd
  have hvwc : Continuous (fun w => v (view ρ x w)) := by unfold view; fun_prop
  have hfd : ∀ w, HasFDerivAt (fun w => v (view ρ x w)) (s • fderiv ℝ v (view ρ x w)) w := by
    intro w
    have ha : HasFDerivAt (fun w : Lat N => view ρ x w) (s • ContinuousLinearMap.id ℝ (Lat N)) w :=
      ((hasFDerivAt_id w).const_smul s).const_add (ρ • x)
    refine (((hv.smooth.differentiable one_ne_zero) _).hasFDerivAt.comp w ha).congr_fderiv ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hP : PolyField (fun w => v (view ρ x w)) := by
    refine ⟨?_, hvw, ?_⟩
    · exact hv.smooth.comp (contDiff_const.add (contDiff_id.const_smul s))
    · have e : fderiv ℝ (fun w => v (view ρ x w)) = fun w => s • fderiv ℝ v (view ρ x w) :=
        funext fun w => (hfd w).fderiv
      rw [e]
      exact (hcomp _ hv.bd').of_le ‖s‖ (norm_nonneg _) (fun w => by rw [norm_smul])
  have hdv : ∀ w, dvg (fun w => v (view ρ x w)) w = s * ⟪view ρ x w, v (view ρ x w)⟫ := by
    intro w
    rw [← hv.dvg_eq, dvg, dvg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hfd w).fderiv]; simp
  -- integrability
  have iD : Integrable (fun w => ⟪view ρ x w, v (view ρ x w)⟫) (gam N) :=
    (haff.inner hvw).integrable (by unfold view; fun_prop : Continuous _).aestronglyMeasurable
  have iW : Integrable (fun w => ⟪w, v (view ρ x w)⟫) (gam N) :=
    (PolyBd.id'.inner hvw).integrable (by unfold view; fun_prop : Continuous _).aestronglyMeasurable
  have iV : Integrable (fun w => v (view ρ x w)) (gam N) := hvw.integrable hvwc.aestronglyMeasurable
  have iX : Integrable (fun w => ⟪x, v (view ρ x w)⟫) (gam N) := iV.const_inner x
  have iw : Integrable (fun w : Lat N => w) (gam N) :=
    PolyBd.id'.integrable continuous_id.aestronglyMeasurable
  have iY : Integrable (fun w => ⟪view ρ x w, v x⟫) (gam N) :=
    (haff.inner (PolyBd.const (v x))).integrable (by unfold view; fun_prop : Continuous _).aestronglyMeasurable
  have hdiv := gauss_div hP
  simp only [hdv] at hdiv
  rw [integral_sub (iD.const_mul s) iW, integral_const_mul] at hdiv
  set D := ∫ w, ⟪view ρ x w, v (view ρ x w)⟫ ∂(gam N) with hDdef
  set X := ∫ w, ⟪x, v (view ρ x w)⟫ ∂(gam N) with hXdef
  have hD : D = ρ * X + s * (s * D) := by
    have hW : ∫ w, ⟪w, v (view ρ x w)⟫ ∂(gam N) = s * D := by linarith
    conv_lhs => rw [hDdef]
    have : (fun w => ⟪view ρ x w, v (view ρ x w)⟫)
        = fun w => ρ * ⟪x, v (view ρ x w)⟫ + s * ⟪w, v (view ρ x w)⟫ := by
      funext w
      conv_lhs => arg 2; rw [view]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [this, integral_add (iX.const_mul ρ) (iW.const_mul s), integral_const_mul, integral_const_mul, hW]
  have hkey : ρ * D = X := by
    have h2 : ρ * (ρ * D) = ρ * X := by linear_combination hD + D * hs2
    exact mul_left_cancel₀ h0 h2
  have hY : ∫ w, ⟪view ρ x w, v x⟫ ∂(gam N) = ρ * ⟪x, v x⟫ := by
    have : (fun w => ⟪view ρ x w, v x⟫) = fun w => ρ * ⟪x, v x⟫ + s * ⟪v x, w⟫ := by
      funext w
      rw [view, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm w]
    rw [this, integral_add (integrable_const _) ((iw.const_inner (v x)).const_mul s), integral_const,
      integral_const_mul, integral_inner iw, integral_id_stdGaussian]
    simp
  have hg : (fun w => gfun v ρ (x, view ρ x w)) = fun w =>
      2 * ρ * (⟪x, v x⟫ + ⟪view ρ x w, v (view ρ x w)⟫)
        - 2 * (⟪x, v (view ρ x w)⟫ + ⟪view ρ x w, v x⟫) := by
    funext w; rw [gfun_eq]
  have i1 : Integrable (fun w => 2 * ρ * (⟪x, v x⟫ + ⟪view ρ x w, v (view ρ x w)⟫)) (gam N) :=
    ((integrable_const _).add iD).const_mul _
  have i2 : Integrable (fun w => 2 * (⟪x, v (view ρ x w)⟫ + ⟪view ρ x w, v x⟫)) (gam N) :=
    (iX.add iY).const_mul _
  rw [hg, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) iD, integral_add iX iY, hY, integral_const, ← hDdef, ← hXdef]
  simp only [probReal_univ, one_smul]
  linear_combination (2 : ℝ) * hkey

lemma memLp_gfun {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h1 : ρ ^ 2 ≤ 1) :
    MemLp (gfun v ρ) 2 (pairLaw N ρ) := by
  have hvc : Continuous v := hv.smooth.continuous
  have hq : MemLp (fun x => ⟪x, v x⟫) 2 (gam N) :=
    (PolyBd.id'.inner hv.bd).memLp_two (by fun_prop : Continuous _).aestronglyMeasurable
  have hid : MemLp (fun x : Lat N => ‖x‖) 2 (gam N) := IsGaussian.memLp_two_id.norm
  have hf := pairLaw_fst (N := N) ρ
  have hs := pairLaw_snd (N := N) ρ h1
  have hmix : ∀ (P Q : Lat N × Lat N → Lat N), MeasurePreserving P (pairLaw N ρ) (gam N) →
      MeasurePreserving Q (pairLaw N ρ) (gam N) → MemLp (fun p => ⟪P p, v (Q p)⟫) 2 (pairLaw N ρ) := by
    intro P Q hP hQ
    have h4a : MemLp (fun x : Lat N => ‖x‖) 4 (gam N) := (IsGaussian.memLp_id (gam N) 4 (by simp)).norm
    obtain ⟨C, hC, k, h⟩ := hv.bd.nonneg
    have h4b : MemLp (fun x => ‖v x‖) 4 (gam N) := by
      have h1' : MemLp (fun x : Lat N => 1 + ‖x‖) ((4 * k : ℕ) : ℝ≥0∞) (gam N) :=
        (memLp_const 1).add (IsGaussian.memLp_id (gam N) _ (ENNReal.natCast_ne_top _)).norm
      have h2' : MemLp (fun x : Lat N => (1 + ‖x‖) ^ k) 4 (gam N) := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simpa using memLp_const (1 : ℝ)
        have := h1'.norm_rpow_div (k : ℝ≥0∞)
        have e : ((4 * k : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) = 4 := by
          push_cast
          exact ENNReal.mul_div_cancel_right (by exact_mod_cast hk.ne') (by simp)
        rw [e] at this
        refine this.ae_eq (ae_of_all _ fun x => ?_)
        simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)]
      refine (h2'.const_mul C).mono' hvc.norm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simpa using h x
    have hA : MemLp (fun p => ‖P p‖) 4 (pairLaw N ρ) := h4a.comp_measurePreserving hP
    have hB : MemLp (fun p => ‖v (Q p)‖) 4 (pairLaw N ρ) := h4b.comp_measurePreserving hQ
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
    have hAB : MemLp (fun p => ‖P p‖ * ‖v (Q p)‖) 2 (pairLaw N ρ) := hA.mul' hB
    refine hAB.mono' ?_ (ae_of_all _ fun p => norm_inner_le_norm _ _)
    exact hP.measurable.aestronglyMeasurable.inner
      (hvc.comp_aestronglyMeasurable hQ.measurable.aestronglyMeasurable)
  have h := ((((hq.comp_measurePreserving hf).add (hq.comp_measurePreserving hs)).const_mul (2 * ρ)).sub
    (((hmix Prod.fst Prod.snd hf hs).add (hmix Prod.snd Prod.fst hs hf)).const_mul 2))
  refine h.ae_eq (ae_of_all _ fun p => ?_)
  rw [gfun_eq]; simp

/-- The loss derivative is orthogonal to every square integrable function of the first view. -/
theorem integral_gfun_fst {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : ρ ^ 2 ≤ 1)
    (r : Lat N → ℝ) (hr : MemLp r 2 (gam N)) : ∫ p, gfun v ρ p * r p.1 ∂(pairLaw N ρ) = 0 := by
  have hi : Integrable (fun p => gfun v ρ p * r p.1) (pairLaw N ρ) :=
    (memLp_gfun hv ρ h1).integrable_mul (hr.comp_measurePreserving (pairLaw_fst ρ))
  have hi' := hi
  rw [pairLaw] at hi' ⊢
  have h2 : Integrable (fun q : Lat N × Lat N => gfun v ρ (q.1, view ρ q.1 q.2) * r (q.1, view ρ q.1 q.2).1)
      ((gam N).prod (gam N)) := hi'.comp_measurable (measurable_pairMap ρ)
  rw [integral_map (measurable_pairMap ρ).aemeasurable hi'.aestronglyMeasurable, integral_prod _ h2]
  simp only [integral_mul_const, integral_gfun_view hv ρ h0 h1, zero_mul, integral_zero]

lemma gfun_swap (v : Lat N → Lat N) (ρ : ℝ) (p : Lat N × Lat N) : gfun v ρ p.swap = gfun v ρ p := by
  simp only [gfun_eq, Prod.fst_swap, Prod.snd_swap]; ring

theorem integral_gfun_snd {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : ρ ^ 2 ≤ 1)
    (r : Lat N → ℝ) (hr : MemLp r 2 (gam N)) : ∫ p, gfun v ρ p * r p.2 ∂(pairLaw N ρ) = 0 := by
  have hsw : MeasurePreserving Prod.swap (pairLaw N ρ) (pairLaw N ρ) := ⟨measurable_swap, pairLaw_swap ρ h1⟩
  have h := hsw.integral_comp (MeasurableEquiv.prodComm (α := Lat N) (β := Lat N)).measurableEmbedding
    (fun p => gfun v ρ p * r p.1)
  simp only [Prod.fst_swap, gfun_swap] at h
  rw [h]; exact integral_gfun_fst hv ρ h0 h1 r hr

/-- **Vanishing covariance**: the loss derivative and the score are orthogonal to `r(x) + r(x')` for every
`r ∈ L²(γ)`, and the loss derivative has mean zero. -/
theorem cov_zero {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : ρ ^ 2 ≤ 1)
    (r : Lat N → ℝ) (hr : MemLp r 2 (gam N)) :
    ∫ p, gfun v ρ p * (r p.1 + r p.2) ∂(pairLaw N ρ) = 0 ∧
      ∫ p, sfun v ρ p * (r p.1 + r p.2) ∂(pairLaw N ρ) = 0 ∧
      ∫ p, gfun v ρ p ∂(pairLaw N ρ) = 0 := by
  have i1 : Integrable (fun p => gfun v ρ p * r p.1) (pairLaw N ρ) :=
    (memLp_gfun hv ρ h1).integrable_mul (hr.comp_measurePreserving (pairLaw_fst ρ))
  have i2 : Integrable (fun p => gfun v ρ p * r p.2) (pairLaw N ρ) :=
    (memLp_gfun hv ρ h1).integrable_mul (hr.comp_measurePreserving (pairLaw_snd ρ h1))
  have hg : ∫ p, gfun v ρ p * (r p.1 + r p.2) ∂(pairLaw N ρ) = 0 := by
    simp only [mul_add]
    rw [integral_add i1 i2, integral_gfun_fst hv ρ h0 h1 r hr, integral_gfun_snd hv ρ h0 h1 r hr, add_zero]
  refine ⟨hg, ?_, ?_⟩
  · have : (fun p => sfun v ρ p * (r p.1 + r p.2))
        = fun p => (ρ / (2 * (1 - ρ ^ 2))) * (gfun v ρ p * (r p.1 + r p.2)) := by
      funext p
      have : sfun v ρ p = (ρ / (2 * (1 - ρ ^ 2))) * gfun v ρ p := by
        rcases eq_or_ne (1 - ρ ^ 2) 0 with h | h
        · simp [sfun, score, h]
        · rw [gfun, lossDeriv_eq_score ρ h0 h, sfun]
          field_simp
      rw [this, mul_assoc]
    rw [this, integral_const_mul, hg, mul_zero]
  · have := integral_gfun_fst hv ρ h0 h1 (fun _ => 1) (memLp_const 1)
    simpa using this

/-! ## Flows of `γ`-preserving fields and law invariance -/

/-- `T` is a global twice continuously differentiable flow of the field `v`. -/
structure IsFlow (v : Lat N → Lat N) (T : ℝ → Lat N → Lat N) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ s t x, T (s + t) x = T s (T t x)
  smooth : ContDiff ℝ 2 (fun p : ℝ × Lat N => T p.1 p.2)
  deriv : ∀ x, HasDerivAt (fun θ => T θ x) (v x) 0

lemma IsFlow.hasDerivAt {v T} (hT : IsFlow (N := N) v T) (θ : ℝ) (x : Lat N) :
    HasDerivAt (fun t => T t x) (v (T θ x)) θ := by
  have h : HasDerivAt (fun t => T (t - θ) (T θ x)) (v (T θ x)) θ := by
    have h0 : HasDerivAt (fun t => T t (T θ x)) (v (T θ x)) (θ - θ) := by
      rw [sub_self]; exact hT.deriv _
    exact HasDerivAt.comp_sub_const θ θ h0
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show T t x = T (t - θ) (T θ x)
  rw [← hT.add, sub_add_cancel]

lemma IsFlow.contDiff_right {v T} (hT : IsFlow (N := N) v T) (θ : ℝ) : ContDiff ℝ 2 (T θ) :=
  hT.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma IsFlow.continuous_left {v T} (hT : IsFlow (N := N) v T) (x : Lat N) : Continuous (fun θ => T θ x) :=
  (hT.smooth.continuous).comp (continuous_id.prodMk continuous_const)

/-- The derivative in time of the spatial derivative of the flow at time zero is `Dv`. -/
lemma IsFlow.hasDerivAt_fderiv {v T} (hT : IsFlow (N := N) v T) (hv : Differentiable ℝ v) (y : Lat N) :
    HasDerivAt (fun h => fderiv ℝ (T h) y) (fderiv ℝ v y) 0 := by
  set F : ℝ × Lat N → Lat N := fun p => T p.1 p.2 with hF
  have hF2 : ContDiff ℝ 2 F := hT.smooth
  have hFd : Differentiable ℝ F := hF2.differentiable two_ne_zero
  have hFd' : Differentiable ℝ (fderiv ℝ F) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ F (0, y) :=
    hF2.contDiffAt.isSymmSndFDerivAt (by simp)
  have hx : ∀ h, fderiv ℝ (T h) y = (fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Lat N)) := by
    intro h
    have : HasFDerivAt (T h) ((fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Lat N))) y :=
      (hFd (h, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right h y)
    exact this.fderiv
  have ht : ∀ z, fderiv ℝ F (0, z) ((1 : ℝ), 0) = v z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => F (t, z)) (fderiv ℝ F (0, z) ((1 : ℝ), 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, z)) (0 : ℝ) (hFd (0, z)).hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
    exact h1.unique (hT.deriv z)
  have h2 : HasDerivAt (fun h => fderiv ℝ F (h, y)) (fderiv ℝ (fderiv ℝ F) (0, y) ((1 : ℝ), 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, y)) (0 : ℝ) (hFd' (0, y)).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
  have h3 := h2.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ (Lat N)))
  rw [ContinuousLinearMap.comp_zero, add_zero] at h3
  have h4 : (fderiv ℝ (fderiv ℝ F) (0, y) ((1 : ℝ), 0)).comp (ContinuousLinearMap.inr ℝ ℝ (Lat N))
      = fderiv ℝ v y := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h5 : HasFDerivAt (fun z => fderiv ℝ F (0, z) ((1 : ℝ), 0))
        (((fderiv ℝ (fderiv ℝ F) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Lat N))).flip ((1 : ℝ), 0)) y := by
      have h6 : HasFDerivAt (fun z => fderiv ℝ F (0, z))
          ((fderiv ℝ (fderiv ℝ F) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ (Lat N))) y :=
        (hFd' (0, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)
      have h7 := h6.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Lat N)) y)
      rw [ContinuousLinearMap.comp_zero, zero_add] at h7
      exact h7
    have h8 : fderiv ℝ v y = ((fderiv ℝ (fderiv ℝ F) (0, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Lat N))).flip ((1 : ℝ), 0) := by
      have : (fun z => fderiv ℝ F (0, z) ((1 : ℝ), 0)) = v := funext ht
      rw [this] at h5
      exact h5.fderiv
    rw [h8]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply]
    exact hsym.eq _ _
  rw [h4] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall hx)

/-- The derivative of a determinant at the identity is the trace. -/
lemma hasDerivAt_det_one {n : Type*} [Fintype n] [DecidableEq n] (A : ℝ → Matrix n n ℝ) (B : Matrix n n ℝ)
    (h0 : A 0 = 1) (hA : ∀ i j, HasDerivAt (fun h => A h i j) (B i j) 0) :
    HasDerivAt (fun h => (A h).det) (∑ i, B i i) 0 := by
  have h : HasDerivAt (fun h => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, A h (σ i) i)
      (∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) • B (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd (fun i _ => hA (σ i) i)).const_mul _
  have e : (∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) • B (σ i) i) = ∑ i, B i i := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply, h0,
        Matrix.one_apply_eq, Finset.prod_const_one, one_smul]
    · intro σ _ hσ
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      have : ∃ j, j ≠ i ∧ σ j ≠ j := by
        obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
          by_contra hc
          push Not at hc
          exact hσ (Equiv.ext hc)
        by_cases hai : a = i
        · refine ⟨σ a, ?_, fun h => ha (σ.injective h)⟩
          rw [← hai]; exact ha
        · exact ⟨a, hai, ha⟩
      obtain ⟨j, hji, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (by rw [h0, Matrix.one_apply_ne hj]), zero_smul]
    · simp
  rw [e] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show (A t).det = _
  rw [Matrix.det_apply']

/-- Liouville: along the flow of a `γ`-preserving field, `det DT_θ(x) · wgt(T_θ x) = wgt x`. -/
lemma IsFlow.det_mul_wgt {v T} (hT : IsFlow (N := N) v T) (hv : GammaField v) (θ : ℝ) (x : Lat N) :
    (fderiv ℝ (T θ) x).det * wgt (T θ x) = wgt x := by
  set b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis with hb
  have hdv : Differentiable ℝ v := hv.smooth.differentiable one_ne_zero
  have hdT : ∀ s y, DifferentiableAt ℝ (T s) y := fun s y =>
    ((hT.contDiff_right s).differentiable two_ne_zero) y
  have hT0 : T 0 = id := funext hT.zero
  have hdet : ∀ y, HasDerivAt (fun h => (fderiv ℝ (T h) y).det) ⟪y, v y⟫ 0 := by
    intro y
    set A : ℝ → Matrix (Fin N) (Fin N) ℝ := fun h =>
      LinearMap.toMatrix b b (fderiv ℝ (T h) y : Lat N →ₗ[ℝ] Lat N) with hA
    have hA0 : A 0 = 1 := by
      simp only [hA, hT0, fderiv_id]
      exact LinearMap.toMatrix_id b
    have hAij : ∀ i j, HasDerivAt (fun h => A h i j) (fderiv ℝ v y (EuclideanSpace.single j 1) i) 0 := by
      intro i j
      have h1 := (hT.hasDerivAt_fderiv hdv y).clm_apply (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single j (1 : ℝ)))
      rw [map_zero, add_zero] at h1
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
      simp [hA, hb, LinearMap.toMatrix_apply]
    have h := hasDerivAt_det_one A (Matrix.of fun i j => fderiv ℝ v y (EuclideanSpace.single j 1) i) hA0 hAij
    have e : ∑ i, Matrix.of (fun i j => fderiv ℝ v y (EuclideanSpace.single j 1) i) i i = ⟪y, v y⟫ := by
      rw [← hv.dvg_eq]; rfl
    rw [e] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show (fderiv ℝ (T t) y).det = (A t).det
    rw [hA, LinearMap.det_toMatrix]
  set G : ℝ → ℝ := fun s => (fderiv ℝ (T s) x).det * wgt (T s x) with hG
  have hGd : ∀ s, HasDerivAt G 0 s := by
    intro s
    set y := T s x with hy
    have h1 : HasDerivAt (fun h => (fderiv ℝ (T h) y).det * wgt (T h y)) 0 0 := by
      have hw : HasDerivAt (fun h => wgt (T h y)) (-(wgt y) * ⟪y, v y⟫) 0 := by
        have := (hasFDerivAt_wgt (T 0 y)).comp_hasDerivAt (0 : ℝ) (hT.deriv y)
        simp only [hT.zero] at this
        simpa [Function.comp_def] using this
      have h := (hdet y).mul hw
      have e1 : (fderiv ℝ (T 0) y).det = 1 := by
        rw [hT0, fderiv_id]; exact LinearMap.det_id
      rw [e1, hT.zero] at h
      have e2 : ⟪y, v y⟫ * wgt y + 1 * (-(wgt y) * ⟪y, v y⟫) = 0 := by ring
      rw [e2] at h
      exact h
    have h2 : HasDerivAt (fun t => ((fderiv ℝ (T (t - s)) y).det * wgt (T (t - s) y)) *
        (fderiv ℝ (T s) x).det) 0 s := by
      have h1' : HasDerivAt (fun h => (fderiv ℝ (T h) y).det * wgt (T h y)) 0 (s - s) := by
        rw [sub_self]; exact h1
      have := (HasDerivAt.comp_sub_const s s h1').mul_const (fderiv ℝ (T s) x).det
      rwa [zero_mul] at this
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have hcomp : T t = T (t - s) ∘ T s := by
      funext z; rw [Function.comp_apply, ← hT.add, sub_add_cancel]
    have hf : fderiv ℝ (T t) x = (fderiv ℝ (T (t - s)) y).comp (fderiv ℝ (T s) x) := by
      rw [hcomp]; exact fderiv_comp x (hdT _ _) (hdT _ _)
    have hd : (fderiv ℝ (T t) x).det = (fderiv ℝ (T (t - s)) y).det * (fderiv ℝ (T s) x).det := by
      rw [hf]; exact LinearMap.det_comp _ _
    have hTt : T t x = T (t - s) y := by rw [hcomp]; rfl
    show G t = _
    simp only [hG, hd, hTt]; ring
  have hconst : G θ = G 0 :=
    is_const_of_deriv_eq_zero (fun s => (hGd s).differentiableAt) (fun s => (hGd s).deriv) θ 0
  have h0 : G 0 = wgt x := by
    have : (fderiv ℝ (T 0) x).det = 1 := by rw [hT0, fderiv_id]; exact LinearMap.det_id
    simp only [hG, this, hT.zero, one_mul]
  rw [← h0, ← hconst]

/-- The flow of a `γ`-preserving field keeps the standard Gaussian law. -/
theorem flow_map_eq {v T} (hT : IsFlow (N := N) v T) (hv : GammaField v) (θ : ℝ) :
    (gam N).map (T θ) = gam N := by
  have hc : Continuous (T θ) := (hT.contDiff_right θ).continuous
  have hinv : ∀ x, T (-θ) (T θ x) = x := fun x => by rw [← hT.add, neg_add_cancel, hT.zero]
  have hinv' : ∀ x, T θ (T (-θ) x) = x := fun x => by rw [← hT.add, add_neg_cancel, hT.zero]
  have hinj : Set.InjOn (T θ) Set.univ := fun a _ b _ h => by rw [← hinv a, h, hinv b]
  have himg : T θ '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact Function.Surjective.range_eq fun y => ⟨_, hinv' y⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hc.measurable, gam_eq]
  have hm : Measurable (fun x : Lat N => ENNReal.ofReal (kap N * wgt x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)
  have hfT : Measurable (fun a => f (T θ a)) := hf.comp hc.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hfT, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Lat N)) MeasurableSet.univ
    (f := T θ) (f' := fun x => fderiv ℝ (T θ) x)
    (fun x _ => (((hT.contDiff_right θ).differentiable two_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun y => ENNReal.ofReal (kap N * wgt y) * f y)
  rw [himg, Measure.restrict_univ] at h
  simp only [Pi.mul_apply]
  rw [h]
  refine lintegral_congr fun x => ?_
  have hd := hT.det_mul_wgt hv θ x
  have hpos : 0 ≤ (fderiv ℝ (T θ) x).det := by
    by_contra hcon
    have : (fderiv ℝ (T θ) x).det * wgt (T θ x) < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp hcon) (Real.exp_pos _)
    rw [hd] at this
    exact absurd this (not_lt.mpr (Real.exp_nonneg _))
  rw [abs_of_nonneg hpos, ← mul_assoc, ← ENNReal.ofReal_mul hpos]
  congr 2
  rw [← hd]; ring

/-! ## The sliced penalty -/

/-- The characteristic function of `N(0, 1)`. -/
def gch (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)

/-- The population sliced statistic of a law. -/
def Spop {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (μ : Measure (Lat N)) : ℝ :=
  (1 / M) * ∑ j, ∫ t, ‖(∫ y, Complex.exp (((t * ⟪u j, y⟫ : ℝ) : ℂ) * Complex.I) ∂μ) - (gch t : ℂ)‖ ^ 2 ∂ν

/-- The empirical characteristic function along the direction `u`. -/
def phihat {n : ℕ} (u : Lat N) (y : Fin n → Lat N) (t : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, Complex.exp (((t * ⟪u, y i⟫ : ℝ) : ℂ) * Complex.I)

/-- The empirical sliced statistic. -/
def Sn {M n : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (y : Fin n → Lat N) : ℝ :=
  (1 / M) * ∑ j, ∫ t, ‖phihat (u j) y t - (gch t : ℂ)‖ ^ 2 ∂ν

/-- The influence function of the penalty gradient. -/
def iotaF {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (v : Lat N → Lat N) (a : ℝ) (y : Lat N) : ℝ :=
  -(2 * a / M) * ∑ j, ⟪u j, v y⟫ * ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν

/-- The first centred empirical mean, of the exponential. -/
def Aemp {n : ℕ} (u : Lat N) (a : ℝ) (y : Fin n → Lat N) (t : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, (Complex.exp (((t * a * ⟪u, y i⟫ : ℝ) : ℂ) * Complex.I) - (gch (a * t) : ℂ))

/-- The second empirical mean, of the derivative of the exponential. -/
def Bemp {n : ℕ} (u : Lat N) (v : Lat N → Lat N) (a : ℝ) (y : Fin n → Lat N) (t : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, ((t * a * ⟪u, v (y i)⟫ : ℝ) : ℂ) * Complex.I
    * Complex.exp (((t * a * ⟪u, y i⟫ : ℝ) : ℂ) * Complex.I)

/-- The remainder: the product of the two empirical means. -/
def remS {M n : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (v : Lat N → Lat N) (a : ℝ) (y : Fin n → Lat N) : ℝ :=
  (1 / M) * ∑ j, ∫ t, 2 * ((starRingEnd ℂ) (Aemp (u j) a y t) * Bemp (u j) v a y t).re ∂ν

lemma integrable_abs_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν] (h : Integrable (fun t => t ^ 2) ν) :
    Integrable (fun t : ℝ => |t|) ν := by
  refine ((integrable_const 1).add h).mono' continuous_abs.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
  nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]

lemma norm_mean_le {n : ℕ} (f : Fin n → ℂ) (b : Fin n → ℝ) (h : ∀ i, ‖f i‖ ≤ b i) :
    ‖(n : ℂ)⁻¹ * ∑ i, f i‖ ≤ (n : ℝ)⁻¹ * ∑ i, b i := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)) (by positivity)

lemma norm_mean_le_const {n : ℕ} (f : Fin n → ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) :
    ‖(n : ℂ)⁻¹ * ∑ i, f i‖ ≤ c := by
  refine (norm_mean_le f (fun _ => c) h).trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simpa using hc
  · simp [hn.ne']

lemma norm_gch_le (t : ℝ) : ‖(gch t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, gch, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg t]

lemma norm_Aemp_le {n : ℕ} (u : Lat N) (a : ℝ) (y : Fin n → Lat N) (t : ℝ) : ‖Aemp u a y t‖ ≤ 2 := by
  refine norm_mean_le_const _ 2 zero_le_two fun i => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I]
  linarith [norm_gch_le (a * t)]

lemma norm_Bterm_le (u w z : Lat N) (hu : ‖u‖ = 1) (a t : ℝ) :
    ‖((t * a * ⟪u, w⟫ : ℝ) : ℂ) * Complex.I * Complex.exp (((t * a * ⟪u, z⟫ : ℝ) : ℂ) * Complex.I)‖
      ≤ |t| * |a| * ‖w‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, mul_one, mul_one,
    Real.norm_eq_abs, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [hu] using abs_real_inner_le_norm u w

lemma norm_Bemp_le {n : ℕ} (u : Lat N) (hu : ‖u‖ = 1) (v : Lat N → Lat N) (a : ℝ) (y : Fin n → Lat N) (t : ℝ) :
    ‖Bemp u v a y t‖ ≤ |t| * (|a| * ((n : ℝ)⁻¹ * ∑ i, ‖v (y i)‖)) := by
  refine (norm_mean_le _ (fun i => |t| * |a| * ‖v (y i)‖) fun i => norm_Bterm_le u _ _ hu a t).trans_eq ?_
  rw [← Finset.mul_sum]; ring

/-- **Exact expansion of the penalty gradient**, for every sample size: the derivative in `θ` of the empirical
statistic of `a T_θ(y)` at `0` is the empirical mean of `ι` plus the integrated product of the two empirical means.
-/
theorem iota_formula {M n : ℕ} (u : Fin M → Lat N) (hu : ∀ j, ‖u j‖ = 1) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v T} (hT : IsFlow (N := N) v T) (hv : Continuous v) (a : ℝ)
    (y : Fin n → Lat N) :
    (∀ j x, HasDerivAt (fun θ => ⟪u j, a • T θ x⟫) (a * ⟪u j, v x⟫) 0) ∧
    HasDerivAt (fun θ => Sn u ν (fun i => a • T θ (y i)))
      ((n : ℝ)⁻¹ * ∑ i, iotaF u ν v a (y i) + remS u ν v a y) 0 := by
  have hdir : ∀ (j : Fin M) (x : Lat N) (θ : ℝ),
      HasDerivAt (fun θ => ⟪u j, a • T θ x⟫) (a * ⟪u j, v (T θ x)⟫) θ := by
    intro j x θ
    have h := (hasDerivAt_const θ (u j)).inner ℝ ((hT.hasDerivAt θ x).const_smul a)
    rw [inner_zero_left, add_zero, real_inner_smul_right] at h
    exact h
  refine ⟨fun j x => by simpa [hT.zero] using hdir j x 0, ?_⟩
  have habs := integrable_abs_of_sq hν
  -- a bound for the field along the orbits of the sample
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ θ ∈ Metric.closedBall (0 : ℝ) 1, ‖v (T θ (y i))‖ ≤ B := by
    have : ∀ i, ∃ C, ∀ θ ∈ Metric.closedBall (0 : ℝ) 1, ‖v (T θ (y i))‖ ≤ C := fun i =>
      (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
        (hv.comp (hT.continuous_left (y i))).continuousOn
    choose C hC using this
    refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i θ hθ => (hC i θ hθ).trans ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  set F : Fin M → ℝ → ℝ → ℂ := fun j θ t =>
    phihat (u j) (fun i => a • T θ (y i)) t - (gch t : ℂ) with hF
  set F' : Fin M → ℝ → ℝ → ℂ := fun j θ t => (n : ℂ)⁻¹ * ∑ i,
    Complex.exp (((t * ⟪u j, a • T θ (y i)⟫ : ℝ) : ℂ) * Complex.I)
      * (((t * (a * ⟪u j, v (T θ (y i))⟫) : ℝ) : ℂ) * Complex.I) with hF'
  have hFd : ∀ j t θ, HasDerivAt (fun θ => F j θ t) (F' j θ t) θ := by
    intro j t θ
    refine (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)).sub_const _
    exact ((((hdir j (y i) θ).const_mul t).ofReal_comp).mul_const Complex.I).cexp
  have hFc : ∀ j θ, Continuous (F j θ) := by
    intro j θ; simp only [hF, phihat, gch]; fun_prop
  have hF'c : ∀ j θ, Continuous (F' j θ) := by
    intro j θ; simp only [hF']; fun_prop
  have hFb : ∀ j θ t, ‖F j θ t‖ ≤ 2 := by
    intro j θ t
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖phihat (u j) (fun i => a • T θ (y i)) t‖ ≤ 1 :=
      norm_mean_le_const _ 1 zero_le_one fun i => (Complex.norm_exp_ofReal_mul_I _).le
    linarith [norm_gch_le t]
  have hF'b : ∀ j t, ∀ θ ∈ Metric.closedBall (0 : ℝ) 1, ‖F' j θ t‖ ≤ |t| * (|a| * B) := by
    intro j t θ hθ
    refine norm_mean_le_const _ _ (by positivity) fun i => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu j, one_mul]; exact hB i θ hθ
  have hD : ∀ j, Integrable (fun t => 2 * ⟪F j 0 t, F' j 0 t⟫) ν ∧
      HasDerivAt (fun θ => ∫ t, ‖F j θ t‖ ^ 2 ∂ν) (∫ t, 2 * ⟪F j 0 t, F' j 0 t⟫ ∂ν) 0 := by
    intro j
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun θ t => ‖F j θ t‖ ^ 2)
      (F' := fun θ t => 2 * ⟪F j θ t, F' j θ t⟫) (bound := fun t => 2 * (2 * (|t| * (|a| * B))))
      (s := Metric.closedBall (0 : ℝ) 1) (x₀ := 0)
      (Metric.closedBall_mem_nhds _ one_pos)
      (Filter.Eventually.of_forall fun θ => ((hFc j θ).norm.pow 2).aestronglyMeasurable) ?_
      (continuous_const.mul ((hFc j 0).inner (hF'c j 0))).aestronglyMeasurable
      (ae_of_all _ fun t θ hθ => ?_) (((habs.mul_const _).const_mul _).const_mul _)
      (ae_of_all _ fun t θ _ => (hFd j t θ).norm_sq)
    · refine Integrable.of_bound ((hFc j 0).norm.pow 2).aestronglyMeasurable (2 ^ 2) (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb j 0 t) 2
    · rw [norm_mul, Real.norm_two]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) zero_le_two
      exact mul_le_mul (hFb j θ t) (hF'b j t θ hθ) (norm_nonneg _) zero_le_two
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hD j).2).const_mul (1 / (M : ℝ))
  -- identification of the derivative
  set I1 : Fin M → Fin n → ℝ → ℝ := fun j i t =>
    (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y i⟫) with hI1
  have hI1i : ∀ j i, Integrable (I1 j i) ν := by
    intro j i
    refine (habs.const_mul 2).mono' ?_ (ae_of_all _ fun t => ?_)
    · simp only [hI1, gch]
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    have h1 : |gch (a * t) - gch t| ≤ 2 := by
      have h2 := norm_gch_le (a * t)
      have h3 := norm_gch_le t
      rw [Complex.norm_real, Real.norm_eq_abs] at h2 h3
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, hI1, abs_mul, abs_mul]
    calc |gch (a * t) - gch t| * |t| * |Real.sin (t * a * ⟪u j, y i⟫)| ≤ 2 * |t| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (Real.abs_sin_le_one _) (abs_nonneg _)
            (by positivity)
      _ = 2 * |t| := mul_one _
  set L : Fin M → ℝ → ℝ := fun j t => (n : ℝ)⁻¹ * ∑ i, -(2 * a * ⟪u j, v (y i)⟫) * I1 j i t with hL
  set Q : Fin M → ℝ → ℝ := fun j t =>
    2 * ((starRingEnd ℂ) (Aemp (u j) a y t) * Bemp (u j) v a y t).re with hQ
  have hLi : ∀ j, Integrable (L j) ν := fun j =>
    (integrable_finsetSum _ fun i _ => (hI1i j i).const_mul _).const_mul _
  have hsplit : ∀ j t, 2 * ⟪F j 0 t, F' j 0 t⟫ = L j t + Q j t := by
    intro j t
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [hF', hL, hQ, Bemp]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hin : ∀ i, t * ⟪u j, a • y i⟫ = t * a * ⟪u j, y i⟫ := fun i => by
      rw [real_inner_smul_right]; ring
    have e1 : F j 0 t = Aemp (u j) a y t + ((gch (a * t) - gch t : ℝ) : ℂ) := by
      simp only [hF, phihat, Aemp, hT.zero, hin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_sub, inv_mul_cancel_left₀ hn']
      push_cast; ring
    have e2 : F' j 0 t = Bemp (u j) v a y t := by
      simp only [hF', Bemp, hT.zero, hin]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have e3 : (Bemp (u j) v a y t).re
        = (n : ℝ)⁻¹ * ∑ i, -(t * a * ⟪u j, v (y i)⟫ * Real.sin (t * a * ⟪u j, y i⟫)) := by
      have hc : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [Bemp, hc, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]
      ring
    have e4 : (gch (a * t) - gch t) * (Bemp (u j) v a y t).re * 2 = L j t := by
      rw [e3]
      simp only [hL, hI1, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, Complex.inner, ← e4, hQ]
    simp only []
    rw [map_add, Complex.conj_ofReal, mul_comm (Bemp (u j) v a y t), add_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    ring
  have hQi : ∀ j, Integrable (Q j) ν := by
    intro j
    refine ((hD j).1.sub (hLi j)).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply, hsplit j t]; ring
  have hval : (1 / (M : ℝ)) * ∑ j, ∫ t, 2 * ⟪F j 0 t, F' j 0 t⟫ ∂ν
      = (n : ℝ)⁻¹ * ∑ i, iotaF u ν v a (y i) + remS u ν v a y := by
    have hj : ∀ j, ∫ t, 2 * ⟪F j 0 t, F' j 0 t⟫ ∂ν
        = (n : ℝ)⁻¹ * ∑ i, -(2 * a * ⟪u j, v (y i)⟫) * (∫ t, I1 j i t ∂ν) + ∫ t, Q j t ∂ν := by
      intro j
      rw [integral_congr_ae (ae_of_all _ (hsplit j)), integral_add (hLi j) (hQi j)]
      congr 1
      simp only [hL]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hI1i j i).const_mul _)]
      simp only [integral_const_mul]
    simp only [hj]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (M : ℝ)), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [iotaF, hI1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hval] at hsum
  exact hsum

/-! ## The product remainder -/

lemma real_mean_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f : Ω → ℝ) (hf : MemLp f 2 μ) (h0 : ∫ x, f x ∂μ = 0) :
    ∫ X : Fin n → Ω, (∑ i, f (X i)) ^ 2 ∂(Measure.pi fun _ => μ) = n * ∫ x, f x ^ 2 ∂μ := by
  have hp : ∀ i : Fin n, MeasurePreserving (fun X : Fin n → Ω => X i) (Measure.pi fun _ => μ) μ :=
    fun i => measurePreserving_eval (fun _ : Fin n => μ) i
  have hfi : ∀ i : Fin n, MemLp (fun X : Fin n → Ω => f (X i)) 2 (Measure.pi fun _ => μ) :=
    fun i => hf.comp_measurePreserving (hp i)
  have hs : MemLp (fun X : Fin n → Ω => ∑ i, f (X i)) 2 (Measure.pi fun _ => μ) :=
    memLp_finsetSum _ fun i _ => hfi i
  have hm : ∫ X : Fin n → Ω, ∑ i, f (X i) ∂(Measure.pi fun _ => μ) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hfi i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∫ X : Fin n → Ω, f (X i) ∂(Measure.pi fun _ => μ) = ∫ x, f x ∂μ := by
      have h := integral_map (hp i).measurable.aemeasurable
        (f := f) (by rw [(hp i).map_eq]; exact hf.aestronglyMeasurable)
      rw [(hp i).map_eq] at h; exact h.symm
    rw [this, h0]
  have hv := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf)
  have e : (∑ i : Fin n, fun ω : Fin n → Ω => f (ω i)) = fun X => ∑ i, f (X i) := by
    funext X; rw [Finset.sum_apply]
  rw [e, variance_of_integral_eq_zero hs.aestronglyMeasurable.aemeasurable hm,
    variance_of_integral_eq_zero hf.aestronglyMeasurable.aemeasurable h0] at hv
  rw [hv]; simp

lemma complex_mean_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f : Ω → ℂ) (hf : MemLp f 2 μ) (h0 : ∫ x, f x ∂μ = 0) :
    ∫ X : Fin n → Ω, ‖(n : ℂ)⁻¹ * ∑ i, f (X i)‖ ^ 2 ∂(Measure.pi fun _ => μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hfi := hf.integrable one_le_two
  have hre : MemLp (fun x => (f x).re) 2 μ := hf.re
  have him : MemLp (fun x => (f x).im) 2 μ := hf.im
  have hre0 : ∫ x, (f x).re ∂μ = 0 := by
    have := integral_re hfi; simp only [RCLike.re_to_complex] at this; rw [this, h0]; simp
  have him0 : ∫ x, (f x).im ∂μ = 0 := by
    have := integral_im hfi; simp only [RCLike.im_to_complex] at this; rw [this, h0]; simp
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e : ∀ X : Fin n → Ω, ‖(n : ℂ)⁻¹ * ∑ i, f (X i)‖ ^ 2
      = (n : ℝ)⁻¹ ^ 2 * ((∑ i, (f (X i)).re) ^ 2 + (∑ i, (f (X i)).im) ^ 2) := by
    intro X
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, hsq, Complex.re_sum, Complex.im_sum]
  have hp : ∀ i : Fin n, MeasurePreserving (fun X : Fin n → Ω => X i) (Measure.pi fun _ => μ) μ :=
    fun i => measurePreserving_eval (fun _ : Fin n => μ) i
  have i1 : Integrable (fun X : Fin n → Ω => (∑ i, (f (X i)).re) ^ 2) (Measure.pi fun _ => μ) :=
    (memLp_finsetSum _ fun i _ => hre.comp_measurePreserving (hp i)).integrable_sq
  have i2 : Integrable (fun X : Fin n → Ω => (∑ i, (f (X i)).im) ^ 2) (Measure.pi fun _ => μ) :=
    (memLp_finsetSum _ fun i _ => him.comp_measurePreserving (hp i)).integrable_sq
  have hs : ∫ x, ‖f x‖ ^ 2 ∂μ = (∫ x, (f x).re ^ 2 ∂μ) + ∫ x, (f x).im ^ 2 ∂μ := by
    rw [← integral_add hre.integrable_sq him.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun x => hsq _)
  simp only [e]
  rw [integral_const_mul, integral_add i1 i2, real_mean_sq μ _ hre hre0, real_mean_sq μ _ him him0, hs]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **Product of two centred means**: for i.i.d. data and centred square integrable factors, the first absolute
moment of the product of the two empirical means is at most `‖f‖₂ ‖g‖₂ / n`. -/
theorem product_remainder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (f g : Ω → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf0 : ∫ x, f x ∂μ = 0) (hg0 : ∫ x, g x ∂μ = 0) :
    ∫ X : Fin n → Ω, ‖(n : ℂ)⁻¹ * ∑ i, f (X i)‖ * ‖(n : ℂ)⁻¹ * ∑ i, g (X i)‖ ∂(Measure.pi fun _ => μ)
      ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) / n := by
  have hp : ∀ i : Fin n, MeasurePreserving (fun X : Fin n → Ω => X i) (Measure.pi fun _ => μ) μ :=
    fun i => measurePreserving_eval (fun _ : Fin n => μ) i
  have hm : ∀ (h : Ω → ℂ), MemLp h 2 μ →
      MemLp (fun X : Fin n → Ω => ‖(n : ℂ)⁻¹ * ∑ i, h (X i)‖) 2 (Measure.pi fun _ => μ) := fun h hh =>
    ((memLp_finsetSum _ fun i _ => hh.comp_measurePreserving (hp i)).const_mul _).norm
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Measure.pi fun _ : Fin n => μ) hpq
    (ae_of_all _ fun X => norm_nonneg _) (ae_of_all _ fun X => norm_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hm f hf) (by rw [ENNReal.ofReal_ofNat]; exact hm g hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq ?_
  rw [complex_mean_sq μ f hf hf0, complex_mean_sq μ g hg hg0,
    Real.sqrt_div' _ (Nat.cast_nonneg n), Real.sqrt_div' _ (Nat.cast_nonneg n), div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

lemma integral_exp_dir (u : Lat N) (hu : ‖u‖ = 1) (c : ℝ) :
    ∫ x, Complex.exp (((c * ⟪u, x⟫ : ℝ) : ℂ) * Complex.I) ∂(gam N) = (gch c : ℂ) := by
  have h := charFun_stdGaussian (c • u)
  rw [charFun_apply] at h
  have e : ∀ x : Lat N, ⟪x, c • u⟫ = c * ⟪u, x⟫ := fun x => by rw [real_inner_smul_right, real_inner_comm]
  simp only [e] at h
  rw [h, gch, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have : (-(((|c| : ℝ) : ℂ)) ^ 2 / 2) = ((-c ^ 2 / 2 : ℝ) : ℂ) := by
    rw [show -(((|c| : ℝ) : ℂ)) ^ 2 / 2 = ((-|c| ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, sq_abs]
  rw [this, Complex.ofReal_exp]

/-- The population mean of the derivative of the exponential vanishes. -/
lemma integral_inner_exp {v : Lat N → Lat N} (hv : GammaField v) (ξ : Lat N) :
    ∫ x, ((⟪ξ, v x⟫ : ℝ) : ℂ) * Complex.I * Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) ∂(gam N) = 0 := by
  have hvc : Continuous v := hv.smooth.continuous
  have hd : ∀ x : Lat N, HasFDerivAt (fun x : Lat N => ⟪ξ, x⟫) (innerSL ℝ ξ) x := fun x =>
    (innerSL ℝ ξ).hasFDerivAt
  have hstein : ∀ (f f' : ℝ → ℝ), (∀ s, HasDerivAt f (f' s) s) → ContDiff ℝ 1 f → Continuous f' →
      (∀ s, |f s| ≤ 1) → (∀ s, |f' s| ≤ 1) → ∫ x, f' ⟪ξ, x⟫ * ⟪ξ, v x⟫ ∂(gam N) = 0 := by
    intro f f' hf hfc _ hb hb'
    have hfd : ∀ x : Lat N, HasFDerivAt (fun x : Lat N => f ⟪ξ, x⟫) (f' ⟪ξ, x⟫ • innerSL ℝ ξ) x :=
      fun x => (hf _).comp_hasFDerivAt x (hd x)
    have h := stein_gamma hv (fun x => f ⟪ξ, x⟫) (hfc.comp (innerSL ℝ ξ).contDiff)
      (PolyBd.mk' 1 0 (fun x => by simpa using hb _)) (PolyBd.mk' ‖ξ‖ 0 (fun x => by
        rw [(hfd x).fderiv, norm_smul, innerSL_apply_norm, pow_zero, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hb' _)))
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = fderiv ℝ (fun x : Lat N => f ⟪ξ, x⟫) x (v x)
    rw [(hfd x).fderiv]; simp
  have h1 := hstein Real.sin Real.cos Real.hasDerivAt_sin Real.contDiff_sin Real.continuous_cos
    Real.abs_sin_le_one Real.abs_cos_le_one
  have h2 := hstein Real.cos (fun s => -Real.sin s) Real.hasDerivAt_cos Real.contDiff_cos
    Real.continuous_sin.neg Real.abs_cos_le_one (fun s => by rw [abs_neg]; exact Real.abs_sin_le_one s)
  have hi : Integrable (fun x => ⟪ξ, v x⟫) (gam N) :=
    ((PolyBd.const ξ).inner hv.bd).integrable (by fun_prop : Continuous _).aestronglyMeasurable
  have hic : Integrable (fun x => Real.cos ⟪ξ, x⟫ * ⟪ξ, v x⟫) (gam N) :=
    hi.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using Real.abs_cos_le_one _)
  have his : Integrable (fun x => -Real.sin ⟪ξ, x⟫ * ⟪ξ, v x⟫) (gam N) :=
    hi.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using Real.abs_sin_le_one _)
  have e : (fun x => ((⟪ξ, v x⟫ : ℝ) : ℂ) * Complex.I * Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I))
      = fun x => ((-Real.sin ⟪ξ, x⟫ * ⟪ξ, v x⟫ : ℝ) : ℂ)
          + ((Real.cos ⟪ξ, x⟫ * ⟪ξ, v x⟫ : ℝ) : ℂ) * Complex.I := by
    funext x
    rw [Complex.exp_mul_I]
    push_cast
    linear_combination (((⟪ξ, v x⟫ : ℝ) : ℂ) * Complex.sin ((⟪ξ, x⟫ : ℝ) : ℂ)) * Complex.I_sq
  have c1 : Integrable (fun x => ((-Real.sin ⟪ξ, x⟫ * ⟪ξ, v x⟫ : ℝ) : ℂ)) (gam N) := his.ofReal
  have c2 : Integrable (fun x => ((Real.cos ⟪ξ, x⟫ * ⟪ξ, v x⟫ : ℝ) : ℂ) * Complex.I) (gam N) :=
    hic.ofReal.mul_const _
  rw [e, integral_add c1 c2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, h1, h2]
  simp

lemma PolyField.memLp_norm {v : Lat N → Lat N} (hv : PolyField v) : MemLp (fun x => ‖v x‖) 2 (gam N) :=
  (hv.bd.of_le 1 zero_le_one (fun x => by simp)).memLp_two hv.smooth.continuous.norm.aestronglyMeasurable

/-- The mean squared field. -/
def vsq (v : Lat N → Lat N) : ℝ := ∫ x, ‖v x‖ ^ 2 ∂(gam N)

/-- The product term for one direction and one frequency. -/
lemma integral_AB_le {v : Lat N → Lat N} (hv : GammaField v) (u : Lat N) (hu : ‖u‖ = 1) (a t : ℝ) {n : ℕ} :
    ∫ y : Fin n → Lat N, ‖Aemp u a y t‖ * ‖Bemp u v a y t‖ ∂(Measure.pi fun _ => gam N)
      ≤ |t| * (2 * |a| * √(vsq v)) / n := by
  have hvc : Continuous v := hv.smooth.continuous
  set f : Lat N → ℂ := fun x =>
    Complex.exp (((t * a * ⟪u, x⟫ : ℝ) : ℂ) * Complex.I) - (gch (a * t) : ℂ) with hf
  set g : Lat N → ℂ := fun x => ((t * a * ⟪u, v x⟫ : ℝ) : ℂ) * Complex.I
    * Complex.exp (((t * a * ⟪u, x⟫ : ℝ) : ℂ) * Complex.I) with hg
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hfb : ∀ x, ‖f x‖ ≤ 2 := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]
    linarith [norm_gch_le (a * t)]
  have hgb : ∀ x, ‖g x‖ ≤ |t| * |a| * ‖v x‖ := fun x => norm_Bterm_le u _ _ hu a t
  have hf2 : MemLp f 2 (gam N) := MemLp.of_bound hfc.aestronglyMeasurable 2 (ae_of_all _ hfb)
  have hg2 : MemLp g 2 (gam N) :=
    (hv.memLp_norm.const_mul (|t| * |a|)).mono' hgc.aestronglyMeasurable (ae_of_all _ hgb)
  have hf0 : ∫ x, f x ∂(gam N) = 0 := by
    have i1 : Integrable (fun x : Lat N => Complex.exp (((t * a * ⟪u, x⟫ : ℝ) : ℂ) * Complex.I)) (gam N) :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    simp only [hf]
    rw [integral_sub i1 (integrable_const _), integral_exp_dir u hu, integral_const, mul_comm t a]
    simp
  have hg0 : ∫ x, g x ∂(gam N) = 0 := by
    have h := integral_inner_exp hv ((t * a) • u)
    simp only [real_inner_smul_left] at h
    exact h
  have h := product_remainder (gam N) (n := n) f g hf2 hg2 hf0 hg0
  have hsf : √(∫ x, ‖f x‖ ^ 2 ∂(gam N)) ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    refine (integral_mono (hf2.integrable_norm_pow two_ne_zero) (integrable_const (2 ^ 2 : ℝ))
      fun x => pow_le_pow_left₀ (norm_nonneg _) (hfb x) 2).trans_eq ?_
    simp
  have hsg : √(∫ x, ‖g x‖ ^ 2 ∂(gam N)) ≤ |t| * |a| * √(vsq v) := by
    have h2 : ∫ x, ‖g x‖ ^ 2 ∂(gam N) ≤ (|t| * |a|) ^ 2 * vsq v := by
      rw [vsq, ← integral_const_mul]
      refine integral_mono (hg2.integrable_norm_pow two_ne_zero) (hv.memLp_norm.integrable_sq.const_mul _)
        fun x => ?_
      show ‖g x‖ ^ 2 ≤ (|t| * |a|) ^ 2 * ‖v x‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgb x) 2
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  refine (mul_le_mul hsf hsg (Real.sqrt_nonneg _) zero_le_two).trans_eq ?_
  ring

lemma measurable_remS {M n : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [SFinite ν] {v : Lat N → Lat N}
    (hv : Continuous v) (a : ℝ) : StronglyMeasurable (fun y : Fin n → Lat N => remS u ν v a y) := by
  refine StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_) _
  refine StronglyMeasurable.integral_prod_right (f := fun (y : Fin n → Lat N) t =>
    2 * ((starRingEnd ℂ) (Aemp (u j) a y t) * Bemp (u j) v a y t).re) ?_
  refine Continuous.stronglyMeasurable ?_
  unfold Function.uncurry Aemp Bemp gch
  fun_prop

/-- The penalty remainder has first absolute moment at most `C / n`. -/
theorem integral_abs_remS_le {M n : ℕ} (u : Fin M → Lat N) (hu : ∀ j, ‖u j‖ = 1) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : GammaField v) (a : ℝ) :
    Integrable (fun y : Fin n → Lat N => remS u ν v a y) (Measure.pi fun _ => gam N) ∧
    ∫ y : Fin n → Lat N, |remS u ν v a y| ∂(Measure.pi fun _ => gam N)
      ≤ (4 * |a| * √(vsq v) * ∫ t, |t| ∂ν) / n := by
  have hvc : Continuous v := hv.smooth.continuous
  have habs := integrable_abs_of_sq hν
  set P : Measure (Fin n → Lat N) := Measure.pi fun _ => gam N with hP
  set h : Fin M → (Fin n → Lat N) → ℝ → ℝ := fun j y t => ‖Aemp (u j) a y t‖ * ‖Bemp (u j) v a y t‖ with hh
  have hmean : Integrable (fun y : Fin n → Lat N => (n : ℝ)⁻¹ * ∑ i, ‖v (y i)‖) P := by
    refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
    exact integrable_comp_eval (μ := fun _ : Fin n => gam N) (i := i) (hv.memLp_norm.integrable one_le_two)
  have hprod : ∀ j, Integrable (Function.uncurry (h j)) (P.prod ν) := by
    intro j
    have hdom := (hmean.const_mul (2 * |a|)).mul_prod habs
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry
      simp only [hh, Aemp, Bemp, gch]
      fun_prop
    · have h1 := norm_Aemp_le (u j) a p.1 p.2
      have h2 := norm_Bemp_le (u j) (hu j) v a p.1 p.2
      simp only [Function.uncurry, hh]
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul h1 h2 (norm_nonneg _) zero_le_two).trans_eq ?_
      ring
  set H : (Fin n → Lat N) → ℝ := fun y => (1 / (M : ℝ)) * ∑ j, ∫ t, 2 * h j y t ∂ν with hH
  have hint : ∀ j, Integrable (fun y => ∫ t, 2 * h j y t ∂ν) P := fun j => by
    simp only [integral_const_mul]
    exact (hprod j).integral_prod_left.const_mul 2
  have hHi : Integrable H P := (integrable_finsetSum _ fun j _ => hint j).const_mul _
  have hle : ∀ᵐ y ∂P, |remS u ν v a y| ≤ H y := by
    have hae : ∀ᵐ y ∂P, ∀ j, Integrable (fun t => h j y t) ν :=
      ae_all_iff.mpr fun j => (hprod j).prod_right_ae
    filter_upwards [hae] with y hy
    rw [remS, hH, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hy j).const_mul 2) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_two, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) zero_le_two
    rw [norm_mul, RCLike.norm_conj]
  have hmeas : AEStronglyMeasurable (fun y : Fin n → Lat N => remS u ν v a y) P :=
    (measurable_remS u ν hvc a).aestronglyMeasurable
  have hri : Integrable (fun y : Fin n → Lat N => remS u ν v a y) P :=
    hHi.mono' hmeas (hle.mono fun y hy => by rwa [Real.norm_eq_abs])
  refine ⟨hri, ?_⟩
  set K := 4 * |a| * √(vsq v) * ∫ t, |t| ∂ν with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∫ t, |t| ∂ν := integral_nonneg fun t => abs_nonneg t
    positivity
  have hj : ∀ j, ∫ y, ∫ t, 2 * h j y t ∂ν ∂P ≤ K / n := by
    intro j
    simp only [integral_const_mul]
    rw [integral_integral_swap (hprod j)]
    have : ∫ t, ∫ y, h j y t ∂P ∂ν ≤ ∫ t, |t| * (2 * |a| * √(vsq v)) / n ∂ν :=
      integral_mono (hprod j).integral_prod_right ((habs.mul_const _).div_const _)
        fun t => integral_AB_le hv (u j) (hu j) a t
    rw [integral_div, integral_mul_const] at this
    refine (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq ?_
    rw [hK]; ring
  refine (integral_mono_ae hri.abs hHi hle).trans ?_
  rw [hH, integral_const_mul, integral_finsetSum _ fun j _ => hint j]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp only [Nat.cast_zero, zero_mul, mul_zero]; exact div_nonneg hK0 (Nat.cast_nonneg n)
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [← mul_assoc, one_div, inv_mul_cancel₀ this, one_mul]

/-! ## The residual, the gradient expansion and the variance -/

/-- The residual `r(y) = 2a²(1 - ρ) ⟪y, v y⟫ + (λ/2) ι(y)`. -/
def rres {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (v : Lat N → Lat N) (a ρ lam : ℝ) (y : Lat N) : ℝ :=
  2 * a ^ 2 * (1 - ρ) * ⟪y, v y⟫ + lam / 2 * iotaF u ν v a y

/-- The two-view residual `R_λ = r(x) + r(x')`. -/
def Rres {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (v : Lat N → Lat N) (a ρ lam : ℝ)
    (p : Lat N × Lat N) : ℝ := rres u ν v a ρ lam p.1 + rres u ν v a ρ lam p.2

/-- `ζ = a² g + R_λ`. -/
def zeta {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (v : Lat N → Lat N) (a ρ lam : ℝ)
    (p : Lat N × Lat N) : ℝ := a ^ 2 * gfun v ρ p + Rres u ν v a ρ lam p

/-- The penalized empirical loss of an encoder `h`. -/
def empLoss {M n : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) (lam : ℝ) (X : Fin n → Lat N × Lat N)
    (h : Lat N → Lat N) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ‖h (X i).1 - h (X i).2‖ ^ 2
    + lam * ((Sn u ν (fun i => h (X i).1) + Sn u ν (fun i => h (X i).2)) / 2)

/-- **Law invariance**: every deformation `a T_θ` of a standard Gaussian view has the law of `a z`, so the population
penalty does not depend on `θ`, and the expectation of the residual is constant in `θ`. -/
theorem law_invariant {v T} (hT : IsFlow (N := N) v T) (hv : GammaField v) (a : ℝ) (θ : ℝ) :
    (gam N).map (fun x => a • T θ x) = (gam N).map (fun x => a • x) ∧
    (∀ {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ),
      Spop u ν ((gam N).map (fun x => a • T θ x)) = Spop u ν ((gam N).map (fun x => a • T 0 x))) ∧
    (∀ (ρ : ℝ), ρ ^ 2 ≤ 1 → ∀ r : Lat N → ℝ, Integrable r (gam N) →
      ∫ p, (r (T θ p.1) + r (T θ p.2)) ∂(pairLaw N ρ) = ∫ p, (r p.1 + r p.2) ∂(pairLaw N ρ)) := by
  have hc : Continuous (T θ) := (hT.contDiff_right θ).continuous
  have hmp : MeasurePreserving (T θ) (gam N) (gam N) := ⟨hc.measurable, flow_map_eq hT hv θ⟩
  have h1 : (gam N).map (fun x => a • T θ x) = (gam N).map (fun x => a • x) := by
    conv_rhs => rw [← hmp.map_eq]
    rw [Measure.map_map (by fun_prop) hmp.measurable]; rfl
  refine ⟨h1, fun u ν => ?_, fun ρ hρ r hr => ?_⟩
  · have h0 : (fun x => a • T 0 x) = fun x => a • x := by funext x; rw [hT.zero]
    rw [h1, h0]
  · have key : ∀ (P : Lat N × Lat N → Lat N), MeasurePreserving P (pairLaw N ρ) (gam N) →
        Integrable (fun p => r (T θ (P p))) (pairLaw N ρ) ∧ Integrable (fun p => r (P p)) (pairLaw N ρ) ∧
        ∫ p, r (T θ (P p)) ∂(pairLaw N ρ) = ∫ p, r (P p) ∂(pairLaw N ρ) := by
      intro P hP
      have hTP := hmp.comp hP
      have e : ∀ (Q : Lat N × Lat N → Lat N), MeasurePreserving Q (pairLaw N ρ) (gam N) →
          ∫ p, r (Q p) ∂(pairLaw N ρ) = ∫ x, r x ∂(gam N) := by
        intro Q hQ
        have h := integral_map hQ.measurable.aemeasurable (f := r)
          (by rw [hQ.map_eq]; exact hr.aestronglyMeasurable)
        rw [hQ.map_eq] at h; exact h.symm
      exact ⟨hTP.integrable_comp_of_integrable hr, hP.integrable_comp_of_integrable hr,
        (e _ hTP).trans (e _ hP).symm⟩
    obtain ⟨a1, a2, a3⟩ := key _ (pairLaw_fst ρ)
    obtain ⟨b1, b2, b3⟩ := key _ (pairLaw_snd ρ hρ)
    rw [integral_add a1 b1, integral_add a2 b2, a3, b3]

/-- **Gradient expansion**: the derivative in `θ` of the penalized empirical loss of `a T_θ` at `0` is the empirical
mean of `ζ` plus `λ (rem(x) + rem(x'))/2`, and the first absolute moment of this remainder is at most `C/n`, with `C`
independent of `n`. -/
theorem grad_expansion {M : ℕ} (u : Fin M → Lat N) (hu : ∀ j, ‖u j‖ = 1) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v T} (hT : IsFlow (N := N) v T) (hv : GammaField v) (a ρ lam : ℝ)
    (hρ : ρ ^ 2 ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∀ X : Fin n → Lat N × Lat N,
        HasDerivAt (fun θ => empLoss u ν lam X (fun x => a • T θ x))
          ((n : ℝ)⁻¹ * ∑ i, zeta u ν v a ρ lam (X i)
            + lam * ((remS u ν v a (fun i => (X i).1) + remS u ν v a (fun i => (X i).2)) / 2)) 0) ∧
      Integrable (fun X : Fin n → Lat N × Lat N =>
          lam * ((remS u ν v a (fun i => (X i).1) + remS u ν v a (fun i => (X i).2)) / 2))
        (Measure.pi fun _ => pairLaw N ρ) ∧
      ∫ X : Fin n → Lat N × Lat N,
          |lam * ((remS u ν v a (fun i => (X i).1) + remS u ν v a (fun i => (X i).2)) / 2)|
          ∂(Measure.pi fun _ => pairLaw N ρ) ≤ C / n := by
  have hvc : Continuous v := hv.smooth.continuous
  refine ⟨|lam| * (4 * |a| * √(vsq v) * ∫ t, |t| ∂ν), fun n => ⟨fun X => ?_, ?_⟩⟩
  · have h1 := (iota_formula u hu ν hν hT hvc a (fun i => (X i).1)).2
    have h2 := (iota_formula u hu ν hν hT hvc a (fun i => (X i).2)).2
    have hL : HasDerivAt (fun θ => (n : ℝ)⁻¹ * ∑ i, ‖a • T θ (X i).1 - a • T θ (X i).2‖ ^ 2)
        ((n : ℝ)⁻¹ * ∑ i, a ^ 2 * (2 * ⟪(X i).1 - (X i).2, v (X i).1 - v (X i).2⟫)) 0 := by
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)
      have h := (((hT.deriv (X i).1).const_smul a).sub ((hT.deriv (X i).2).const_smul a)).norm_sq
      simp only [Pi.sub_apply, Pi.smul_apply, hT.zero] at h
      rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right] at h
      have e : 2 * (a * (a * ⟪(X i).1 - (X i).2, v (X i).1 - v (X i).2⟫))
          = a ^ 2 * (2 * ⟪(X i).1 - (X i).2, v (X i).1 - v (X i).2⟫) := by ring
      rw [e] at h
      exact h
    have h := hL.add (((h1.add h2).div_const 2).const_mul lam)
    refine h.congr_deriv ?_
    have hz : ∀ i, zeta u ν v a ρ lam (X i)
        = a ^ 2 * (2 * ⟪(X i).1 - (X i).2, v (X i).1 - v (X i).2⟫)
          + lam / 2 * (iotaF u ν v a (X i).1 + iotaF u ν v a (X i).2) := by
      intro i
      simp only [zeta, gfun, lossDeriv, Rres, rres]
      ring
    simp only [hz, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · set P : Measure (Fin n → Lat N × Lat N) := Measure.pi fun _ => pairLaw N ρ with hP
    have hbase := integral_abs_remS_le (n := n) u hu ν hν hv a
    have key : ∀ (π₀ : Lat N × Lat N → Lat N), MeasurePreserving π₀ (pairLaw N ρ) (gam N) →
        Integrable (fun X : Fin n → Lat N × Lat N => remS u ν v a (fun i => π₀ (X i))) P ∧
        ∫ X : Fin n → Lat N × Lat N, |remS u ν v a (fun i => π₀ (X i))| ∂P
          ≤ (4 * |a| * √(vsq v) * ∫ t, |t| ∂ν) / n := by
      intro π₀ hπ
      have hmp : MeasurePreserving (fun (X : Fin n → Lat N × Lat N) i => π₀ (X i)) P
          (Measure.pi fun _ => gam N) :=
        measurePreserving_pi (fun _ : Fin n => pairLaw N ρ) (fun _ => gam N) (fun _ => hπ)
      refine ⟨hmp.integrable_comp_of_integrable hbase.1, le_of_eq_of_le ?_ hbase.2⟩
      have h := integral_map (μ := P) hmp.measurable.aemeasurable
        (f := fun y : Fin n → Lat N => |remS u ν v a y|)
        (by rw [hmp.map_eq]; exact hbase.1.abs.aestronglyMeasurable)
      rw [hmp.map_eq] at h
      exact h.symm
    obtain ⟨i1, b1⟩ := key _ (pairLaw_fst ρ)
    obtain ⟨i2, b2⟩ := key _ (pairLaw_snd ρ hρ)
    have hi := ((i1.add i2).div_const 2).const_mul lam
    refine ⟨hi, ?_⟩
    refine (integral_mono hi.abs (((i1.abs.add i2.abs).div_const 2).const_mul |lam|) fun X => ?_).trans ?_
    · show |lam * ((_ + _) / 2)| ≤ |lam| * ((|_| + |_|) / 2)
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two)
        (abs_nonneg _)
    · have i1' := i1.abs
      have i2' := i2.abs
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_div, integral_add i1' i2', mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith

lemma measurable_iota_integral (u : Lat N) (ν : Measure ℝ) [SFinite ν] (a : ℝ) :
    StronglyMeasurable (fun y : Lat N => ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u, y⟫) ∂ν) := by
  refine StronglyMeasurable.integral_prod_right (f := fun (y : Lat N) t =>
    (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u, y⟫)) ?_
  refine Continuous.stronglyMeasurable ?_
  unfold Function.uncurry gch
  fun_prop

lemma abs_iota_integral_le (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (fun t => t ^ 2) ν) (a s : ℝ) :
    ‖∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * s) ∂ν‖ ≤ ∫ t, 2 * |t| ∂ν := by
  refine norm_integral_le_of_norm_le ((integrable_abs_of_sq hν).const_mul 2) (ae_of_all _ fun t => ?_)
  have h1 : |gch (a * t) - gch t| ≤ 2 := by
    have h2 := norm_gch_le (a * t)
    have h3 := norm_gch_le t
    rw [Complex.norm_real, Real.norm_eq_abs] at h2 h3
    exact (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc _ ≤ 2 * |t| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by positivity)
    _ = 2 * |t| := mul_one _

lemma memLp_iota {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : PolyField v) (a : ℝ) :
    MemLp (iotaF u ν v a) 2 (gam N) := by
  have hvc : Continuous v := hv.smooth.continuous
  have hj : ∀ j : Fin M, MemLp (fun y : Lat N => ⟪u j, v y⟫
      * ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν) 2 (gam N) := by
    intro j
    have h1 : MemLp (fun y => ⟪u j, v y⟫) 2 (gam N) :=
      ((PolyBd.const (u j)).inner hv.bd).memLp_two (by fun_prop : Continuous _).aestronglyMeasurable
    have h2 : MemLp (fun y : Lat N => ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν) ∞ (gam N) :=
      memLp_top_of_bound (measurable_iota_integral (u j) ν a).aestronglyMeasurable _
        (ae_of_all _ fun y => abs_iota_integral_le ν hν a _)
    exact h1.mul' h2
  have hs := memLp_finsetSum (μ := gam N) (p := 2) Finset.univ fun j _ => hj j
  exact hs.const_mul (-(2 * a / M))

lemma memLp_rres {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : PolyField v) (a ρ lam : ℝ) :
    MemLp (rres u ν v a ρ lam) 2 (gam N) := by
  have hvc : Continuous v := hv.smooth.continuous
  have hq : MemLp (fun x => ⟪x, v x⟫) 2 (gam N) :=
    (PolyBd.id'.inner hv.bd).memLp_two (by fun_prop : Continuous _).aestronglyMeasurable
  exact (hq.const_mul _).add ((memLp_iota u ν hν hv a).const_mul _)

/-- The residual has mean zero under `γ`. -/
theorem integral_rres {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : GammaField v) (a ρ lam : ℝ) :
    ∫ y, rres u ν v a ρ lam y ∂(gam N) = 0 := by
  have hvc : Continuous v := hv.smooth.continuous
  have hq : ∫ x, ⟪x, v x⟫ ∂(gam N) = 0 := by
    have h := gauss_div hv.toPolyField
    have hv1 := hv.dvg_eq
    have hd : ∀ x : Lat N, HasFDerivAt (fun x : Lat N => ‖x‖ ^ 2 / 2) (innerSL ℝ x) x := by
      intro x
      have := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (2 : ℝ)⁻¹
      simp only [div_eq_mul_inv]
      refine this.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun z => ?_
      simp
    have hs := stein_gamma hv (fun x => ‖x‖ ^ 2 / 2) ((contDiff_norm_sq ℝ).div_const 2)
      (PolyBd.mk' 1 2 (fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [norm_nonneg x]))
      (PolyBd.mk' 1 1 (fun x => by
        rw [(hd x).fderiv, innerSL_apply_norm]; linarith [norm_nonneg x]))
    rw [← hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = fderiv ℝ (fun x : Lat N => ‖x‖ ^ 2 / 2) x (v x)
    rw [(hd x).fderiv]; rfl
  have hodd : ∀ (w : Lat N) (c : ℝ), ∫ y, ⟪w, v y⟫ * Real.sin (c * ⟪w, y⟫) ∂(gam N) = 0 := by
    intro w c
    rcases eq_or_ne c 0 with hc | hc
    · simp [hc]
    have h := integral_inner_exp hv (c • w)
    simp only [real_inner_smul_left] at h
    have hi : Integrable (fun x => ((c * ⟪w, v x⟫ : ℝ) : ℂ) * Complex.I
        * Complex.exp (((c * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I)) (gam N) := by
      have hb : Integrable (fun x => ‖c * ⟪w, v x⟫‖) (gam N) :=
        (((PolyBd.const w).inner hv.bd).const_mul c |>.integrable
          (by fun_prop : Continuous _).aestronglyMeasurable).norm
      refine hb.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, mul_one, mul_one]
    have h2 := integral_re hi
    rw [h] at h2
    have e : (fun x => RCLike.re (((c * ⟪w, v x⟫ : ℝ) : ℂ) * Complex.I
        * Complex.exp (((c * ⟪w, x⟫ : ℝ) : ℂ) * Complex.I)))
        = fun x => -c * (⟪w, v x⟫ * Real.sin (c * ⟪w, x⟫)) := by
      funext x
      rw [RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    rw [e, integral_const_mul] at h2
    simp only [map_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hc)
  have habs := integrable_abs_of_sq hν
  have hj : ∀ j, Integrable (fun y => ⟪u j, v y⟫ *
      ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν) (gam N) ∧
      ∫ y, ⟪u j, v y⟫ * (∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν) ∂(gam N) = 0 := by
    intro j
    have h1 : Integrable (fun y => ⟪u j, v y⟫) (gam N) :=
      ((PolyBd.const (u j)).inner hv.bd).integrable (by fun_prop : Continuous _).aestronglyMeasurable
    refine ⟨h1.mul_bdd (measurable_iota_integral (u j) ν a).aestronglyMeasurable
      (ae_of_all _ fun y => abs_iota_integral_le ν hν a _), ?_⟩
    set F : Lat N → ℝ → ℝ := fun y t => ⟪u j, v y⟫ * ((gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫))
      with hF
    have hprod : Integrable (Function.uncurry F) ((gam N).prod ν) := by
      refine (h1.norm.mul_prod (habs.const_mul 2)).mono' ?_ (ae_of_all _ fun p => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        unfold Function.uncurry
        simp only [hF, gch]
        fun_prop
      · have h2 : |gch (a * p.2) - gch p.2| ≤ 2 := by
          have h2 := norm_gch_le (a * p.2)
          have h3 := norm_gch_le p.2
          rw [Complex.norm_real, Real.norm_eq_abs] at h2 h3
          exact (abs_sub _ _).trans (by linarith)
        simp only [Function.uncurry, hF]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc _ ≤ 2 * |p.2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * |p.2| := mul_one _
    have e : (fun y => ⟪u j, v y⟫ * ∫ t, (gch (a * t) - gch t) * t * Real.sin (t * a * ⟪u j, y⟫) ∂ν)
        = fun y => ∫ t, F y t ∂ν := by
      funext y; rw [← integral_const_mul]
    rw [e, integral_integral_swap hprod]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    have : (fun y => F y t) = fun y => ((gch (a * t) - gch t) * t) * (⟪u j, v y⟫ * Real.sin ((t * a) * ⟪u j, y⟫)) := by
      funext y; simp only [hF]; ring
    show ∫ y, F y t ∂(gam N) = 0
    rw [this, integral_const_mul, hodd, mul_zero]
  have hqi : Integrable (fun x => ⟪x, v x⟫) (gam N) :=
    (PolyBd.id'.inner hv.bd).integrable (by fun_prop : Continuous _).aestronglyMeasurable
  have hii : Integrable (iotaF u ν v a) (gam N) := (memLp_iota u ν hν hv.toPolyField a).integrable one_le_two
  unfold rres
  rw [integral_add (hqi.const_mul _) (hii.const_mul _), integral_const_mul, integral_const_mul, hq]
  unfold iotaF
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hj j).1]
  simp [(hj _).2]

/-- **Variance of `ζ`**: `ζ` has mean zero and `Var ζ = a⁴ c² I + Var R_λ`, with `c = 2(1 - ρ²)/ρ`, `I = ∫ s²`;
`R_λ` has mean zero. -/
theorem var_zeta {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : GammaField v) (a ρ lam : ℝ)
    (h0 : ρ ≠ 0) (h1 : ρ ^ 2 < 1) :
    ∫ p, Rres u ν v a ρ lam p ∂(pairLaw N ρ) = 0 ∧
    ∫ p, zeta u ν v a ρ lam p ∂(pairLaw N ρ) = 0 ∧
    ∫ p, zeta u ν v a ρ lam p ^ 2 ∂(pairLaw N ρ)
      = a ^ 4 * (2 * (1 - ρ ^ 2) / ρ) ^ 2 * (∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ))
        + ∫ p, Rres u ν v a ρ lam p ^ 2 ∂(pairLaw N ρ) := by
  have hr := memLp_rres u ν hν hv.toPolyField a ρ lam
  have hr1 := hr.comp_measurePreserving (pairLaw_fst (N := N) ρ)
  have hr2 := hr.comp_measurePreserving (pairLaw_snd (N := N) ρ h1.le)
  have hR : MemLp (Rres u ν v a ρ lam) 2 (pairLaw N ρ) := hr1.add hr2
  have hg := memLp_gfun hv ρ h1.le
  have hc := cov_zero hv ρ h0 h1.le _ hr
  have hR0 : ∫ p, Rres u ν v a ρ lam p ∂(pairLaw N ρ) = 0 := by
    have e : ∀ (Q : Lat N × Lat N → Lat N), MeasurePreserving Q (pairLaw N ρ) (gam N) →
        ∫ p, rres u ν v a ρ lam (Q p) ∂(pairLaw N ρ) = 0 := by
      intro Q hQ
      have h := integral_map hQ.measurable.aemeasurable (f := rres u ν v a ρ lam)
        (by rw [hQ.map_eq]; exact hr.aestronglyMeasurable)
      rw [hQ.map_eq] at h
      rw [← h, integral_rres u ν hν hv]
    have i1 : Integrable (fun p : Lat N × Lat N => rres u ν v a ρ lam p.1) (pairLaw N ρ) :=
      hr1.integrable one_le_two
    have i2 : Integrable (fun p : Lat N × Lat N => rres u ν v a ρ lam p.2) (pairLaw N ρ) :=
      hr2.integrable one_le_two
    unfold Rres
    rw [integral_add i1 i2, e _ (pairLaw_fst ρ), e _ (pairLaw_snd ρ h1.le), add_zero]
  have hgi : Integrable (gfun v ρ) (pairLaw N ρ) := hg.integrable one_le_two
  have hRi : Integrable (Rres u ν v a ρ lam) (pairLaw N ρ) := hR.integrable one_le_two
  refine ⟨hR0, ?_, ?_⟩
  · unfold zeta
    rw [integral_add (hgi.const_mul _) hRi, integral_const_mul, hc.2.2, hR0, mul_zero, add_zero]
  · have hgR : Integrable (fun p => gfun v ρ p * Rres u ν v a ρ lam p) (pairLaw N ρ) := hg.integrable_mul hR
    have hgg : Integrable (fun p => gfun v ρ p ^ 2) (pairLaw N ρ) := hg.integrable_sq
    have hRR : Integrable (fun p => Rres u ν v a ρ lam p ^ 2) (pairLaw N ρ) := hR.integrable_sq
    have hs : ∫ p, gfun v ρ p ^ 2 ∂(pairLaw N ρ)
        = (2 * (1 - ρ ^ 2) / ρ) ^ 2 * ∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show gfun v ρ p ^ 2 = (2 * (1 - ρ ^ 2) / ρ) ^ 2 * sfun v ρ p ^ 2
      rw [gfun, sfun, lossDeriv_eq_score ρ h0 (by linarith : (0 : ℝ) < 1 - ρ ^ 2).ne', mul_pow]
    have e : (fun p => zeta u ν v a ρ lam p ^ 2) = fun p => a ^ 4 * gfun v ρ p ^ 2
        + (2 * a ^ 2 * (gfun v ρ p * Rres u ν v a ρ lam p) + Rres u ν v a ρ lam p ^ 2) := by
      funext p; unfold zeta; ring
    have i2 : Integrable (fun p => 2 * a ^ 2 * (gfun v ρ p * Rres u ν v a ρ lam p)
        + Rres u ν v a ρ lam p ^ 2) (pairLaw N ρ) := (hgR.const_mul _).add hRR
    have hcross : ∫ p, gfun v ρ p * Rres u ν v a ρ lam p ∂(pairLaw N ρ) = 0 := hc.1
    rw [e, integral_add (hgg.const_mul _) i2, integral_add (hgR.const_mul _) hRR, integral_const_mul,
      integral_const_mul, hcross, hs]
    ring

/-- `R_λ` vanishes almost surely under the pair law only if `r` vanishes almost everywhere. -/
theorem Rres_ae_zero_iff (r : Lat N → ℝ) (hr : AEStronglyMeasurable r (gam N)) (ρ : ℝ) (h1 : ρ ^ 2 < 1) :
    (fun p : Lat N × Lat N => r p.1 + r p.2) =ᵐ[pairLaw N ρ] 0 ↔ r =ᵐ[gam N] 0 := by
  constructor
  swap
  · intro h
    have a1 := (pairLaw_fst (N := N) ρ).quasiMeasurePreserving.ae_eq_comp h
    have a2 := (pairLaw_snd (N := N) ρ h1.le).quasiMeasurePreserving.ae_eq_comp h
    filter_upwards [a1, a2] with p hp1 hp2
    simp only [Function.comp_apply, Pi.zero_apply] at hp1 hp2
    simp [hp1, hp2]
  intro h
  set r' := hr.mk r with hr'
  have hm : Measurable r' := hr.stronglyMeasurable_mk.measurable
  have hrr : r =ᵐ[gam N] r' := hr.ae_eq_mk
  have h' : ∀ᵐ p ∂(pairLaw N ρ), r' p.1 + r' p.2 = 0 := by
    have a1 := (pairLaw_fst (N := N) ρ).quasiMeasurePreserving.ae_eq_comp hrr
    have a2 := (pairLaw_snd (N := N) ρ h1.le).quasiMeasurePreserving.ae_eq_comp hrr
    filter_upwards [a1, a2, h] with p hp1 hp2 hp
    simp only [Function.comp_apply] at hp1 hp2
    rw [← hp1, ← hp2]; exact hp
  set s := √(1 - ρ ^ 2) with hs
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hvg : (volume : Measure (Lat N)) ≪ gam N := by
    rw [gam_eq]
    refine withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)).aemeasurable
      (ae_of_all _ fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (mul_pos kap_pos (Real.exp_pos _))).ne'
  have hgv : gam N ≪ (volume : Measure (Lat N)) := by
    rw [gam_eq]; exact withDensity_absolutelyContinuous _ _
  have hset : MeasurableSet {p : Lat N × Lat N | r' p.1 + r' p.2 = 0} :=
    measurableSet_eq_fun ((hm.comp measurable_fst).add (hm.comp measurable_snd)) measurable_const
  rw [pairLaw, ae_map_iff (measurable_pairMap ρ).aemeasurable hset] at h'
  have h'' := Measure.ae_ae_of_ae_prod h'
  have hprod : ∀ᵐ x ∂(gam N), ∀ᵐ x' ∂(gam N), r' x + r' x' = 0 := by
    filter_upwards [h''] with x hx
    have hB : MeasurableSet {x' : Lat N | r' x + r' x' = 0} :=
      measurableSet_eq_fun (measurable_const.add hm) measurable_const
    rw [ae_iff]
    refine hgv ?_
    set B := {x' : Lat N | ¬ r' x + r' x' = 0} with hBdef
    have h0 : (volume : Measure (Lat N)) ((fun w => view ρ x w) ⁻¹' B) = 0 := by
      refine hvg ?_
      exact ae_iff.mp hx
    have e : (fun w => view ρ x w) ⁻¹' B = (fun w : Lat N => s • w) ⁻¹' ((fun z => ρ • x + z) ⁻¹' B) := rfl
    rw [e, Measure.addHaar_preimage_smul volume hs0, measure_preimage_add] at h0
    refine (mul_eq_zero.mp h0).resolve_left ?_
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hs0)))).ne'
  obtain ⟨x0, hx0⟩ := hprod.exists
  have hc : ∀ᵐ x' ∂(gam N), r' x' = -r' x0 := hx0.mono fun x' hx' => by linarith
  obtain ⟨x1, hx1, hx1'⟩ := (hprod.and hc).exists
  have hc' : ∀ᵐ x' ∂(gam N), r' x' = r' x0 := hx1.mono fun x' hx' => by linarith
  have h00 : r' x0 = 0 := by
    obtain ⟨y, hy, hy'⟩ := (hc.and hc').exists
    linarith
  filter_upwards [hrr, hc'] with x h1x h2x
  rw [h1x, h2x, h00]; rfl

/-- **The variance identity of the penalized estimator.** For an estimator that is asymptotically linear with
influence `-ζ/(a² c I)` (the classical expansion of a Z-estimator), the asymptotic variance is
`1/I + Var R_λ/(a⁴ c² I²) ≥ 1/I`, with equality iff the residual `r` vanishes almost everywhere. -/
theorem penalized_variance {M : ℕ} (u : Fin M → Lat N) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable (fun t => t ^ 2) ν) {v : Lat N → Lat N} (hv : GammaField v) (a ρ lam : ℝ) (ha : a ≠ 0)
    (h0 : ρ ≠ 0) (h1 : ρ ^ 2 < 1) (hI : 0 < ∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ)) (V : ℝ)
    (hV : AsymptoticVariance (pairLaw N ρ) V (fun p => -(zeta u ν v a ρ lam p)
      / (a ^ 2 * (2 * (1 - ρ ^ 2) / ρ) * ∫ q, sfun v ρ q ^ 2 ∂(pairLaw N ρ)))) :
    V = 1 / (∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ))
        + (∫ p, Rres u ν v a ρ lam p ^ 2 ∂(pairLaw N ρ))
          / (a ^ 4 * (2 * (1 - ρ ^ 2) / ρ) ^ 2 * (∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ)) ^ 2) ∧
    1 / (∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ)) ≤ V ∧
    (V = 1 / (∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ)) ↔ rres u ν v a ρ lam =ᵐ[gam N] 0) := by
  have h1' : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
  have hc : 2 * (1 - ρ ^ 2) / ρ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero h1'.ne') h0
  have hr := memLp_rres u ν hν hv.toPolyField a ρ lam
  have hR : MemLp (Rres u ν v a ρ lam) 2 (pairLaw N ρ) :=
    (hr.comp_measurePreserving (pairLaw_fst (N := N) ρ)).add
      (hr.comp_measurePreserving (pairLaw_snd (N := N) ρ h1.le))
  have hs : MemLp (sfun v ρ) 2 (pairLaw N ρ) := by
    refine ((memLp_gfun hv ρ h1.le).const_mul (2 * (1 - ρ ^ 2) / ρ)⁻¹).ae_eq (ae_of_all _ fun p => ?_)
    show (2 * (1 - ρ ^ 2) / ρ)⁻¹ * gfun v ρ p = sfun v ρ p
    rw [gfun, lossDeriv_eq_score ρ h0 h1'.ne', inv_mul_cancel_left₀ hc, sfun]
  have horth : ∫ p, sfun v ρ p * Rres u ν v a ρ lam p ∂(pairLaw N ρ) = 0 :=
    (cov_zero hv ρ h0 h1.le _ hr).2.1
  have hV' : AsymptoticVariance (pairLaw N ρ) V (fun p =>
      -(a ^ 2 * (2 * (1 - ρ ^ 2) / ρ) * sfun v ρ p + Rres u ν v a ρ lam p)
        / (a ^ 2 * (2 * (1 - ρ ^ 2) / ρ) * ∫ q, sfun v ρ q ^ 2 ∂(pairLaw N ρ))) := by
    have e : ∀ p, zeta u ν v a ρ lam p
        = a ^ 2 * (2 * (1 - ρ ^ 2) / ρ) * sfun v ρ p + Rres u ν v a ρ lam p := by
      intro p
      rw [zeta, gfun, sfun, lossDeriv_eq_score ρ h0 h1'.ne']; ring
    simpa only [e] using hV
  refine ⟨penalized_avar _ _ _ hs hR horth a _ ha hc hI V hV',
    penalized_avar_ge _ _ _ hs hR horth a _ ha hc hI V hV', ?_⟩
  rw [penalized_avar_eq_iff _ _ _ hs hR horth a _ ha hc hI V hV']
  exact Rres_ae_zero_iff _ hr.aestronglyMeasurable ρ h1

/-! ## Non-vacuity -/

/-- The Fisher information is positive as soon as the score of a continuous field is nonzero at one point. -/
theorem fisher_pos {v : Lat N → Lat N} (hv : GammaField v) (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : ρ ^ 2 < 1)
    (z w : Lat N) (hzw : sfun v ρ (z, view ρ z w) ≠ 0) : 0 < ∫ p, sfun v ρ p ^ 2 ∂(pairLaw N ρ) := by
  have hvc : Continuous v := hv.smooth.continuous
  have hs : MemLp (sfun v ρ) 2 (pairLaw N ρ) := by
    have h1' : (1 - ρ ^ 2 : ℝ) ≠ 0 := by linarith
    have hc : 2 * (1 - ρ ^ 2) / ρ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero h1') h0
    refine ((memLp_gfun hv ρ h1.le).const_mul (2 * (1 - ρ ^ 2) / ρ)⁻¹).ae_eq (ae_of_all _ fun p => ?_)
    show (2 * (1 - ρ ^ 2) / ρ)⁻¹ * gfun v ρ p = sfun v ρ p
    rw [gfun, lossDeriv_eq_score ρ h0 h1', inv_mul_cancel_left₀ hc, sfun]
  have hsc : Continuous (sfun v ρ) := by
    unfold sfun score; fun_prop
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h => hzw ?_
  have h2 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (sfun v ρ p)) hs.integrable_sq).mp h.symm
  rw [pairLaw] at h2
  have h3 := ae_of_ae_map (measurable_pairMap ρ).aemeasurable h2
  have hvg : (volume : Measure (Lat N)) ≪ gam N := by
    rw [gam_eq]
    refine withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)).aemeasurable
      (ae_of_all _ fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (mul_pos kap_pos (Real.exp_pos _))).ne'
  have h4 := (hvg.prod hvg).ae_le h3
  have hc : Continuous (fun q : Lat N × Lat N => sfun v ρ (q.1, view ρ q.1 q.2) ^ 2) :=
    (hsc.comp (by unfold view; fun_prop)).pow 2
  have h5 := (Continuous.ae_eq_iff_eq ((volume : Measure (Lat N)).prod volume) hc continuous_const).mp h4
  exact pow_eq_zero_iff two_ne_zero |>.mp (congrFun h5 (z, w))

/-- The quarter turn of the plane. -/
def Jrot : Lat 2 →L[ℝ] Lat 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[-x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

lemma Jrot_apply (x : Lat 2) : Jrot x = !₂[-x 1, x 0] := rfl

lemma norm_sq_two (x : Lat 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm_Jrot (x : Lat 2) : ‖Jrot x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_two, norm_sq_two, Jrot_apply]
  simp; ring

/-- The field `(|x|² - 4) J x`. -/
def urot (x : Lat 2) : Lat 2 := (‖x‖ ^ 2 - 4) • Jrot x

/-- Its flow: the rotation of angle `θ (|x|² - 4)`. -/
def Trot (θ : ℝ) (x : Lat 2) : Lat 2 :=
  !₂[cos (θ * (‖x‖ ^ 2 - 4)) * x 0 - sin (θ * (‖x‖ ^ 2 - 4)) * x 1,
    sin (θ * (‖x‖ ^ 2 - 4)) * x 0 + cos (θ * (‖x‖ ^ 2 - 4)) * x 1]

lemma norm_Trot (θ : ℝ) (x : Lat 2) : ‖Trot θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_two, norm_sq_two x, Trot]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * sin_sq_add_cos_sq (θ * (‖x‖ ^ 2 - 4))

lemma urot_gammaField : GammaField urot := by
  have hd : ∀ x : Lat 2, HasFDerivAt urot
      ((‖x‖ ^ 2 - 4) • Jrot + ((2 : ℝ) • innerSL ℝ x).smulRight (Jrot x)) x := by
    intro x
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 4).smul (Jrot.hasFDerivAt (x := x))
    refine h.congr_fderiv ?_
    rw [two_smul, two_smul]
  have habs : ∀ x : Lat 2, |‖x‖ ^ 2 - 4| ≤ 4 * (1 + ‖x‖) ^ 2 := fun x => by
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg x]
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · exact ((contDiff_norm_sq ℝ).sub contDiff_const).smul Jrot.contDiff
  · refine ⟨4, 3, fun x => ?_⟩
    rw [urot, norm_smul, norm_Jrot, Real.norm_eq_abs]
    refine (mul_le_mul (habs x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · refine ⟨6, 2, fun x => ?_⟩
    rw [(hd x).fderiv]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(‖x‖ ^ 2 - 4) • Jrot‖ ≤ 4 * (1 + ‖x‖) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hJ : ‖Jrot‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun y => by rw [norm_Jrot, one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hJ).trans (habs x)
    have h2 : ‖((2 : ℝ) • innerSL ℝ x).smulRight (Jrot x)‖ ≤ 2 * (1 + ‖x‖) ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_two, innerSL_apply_norm, norm_Jrot]
      nlinarith [norm_nonneg x]
    linarith
  · have h0 : ⟪x, urot x⟫ = 0 := by
      rw [urot, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, Jrot_apply]
      simp
      exact Or.inr (by ring)
    rw [h0, dvg, Fin.sum_univ_two, (hd x).fderiv]
    simp [Jrot_apply, EuclideanSpace.inner_single_right]
    ring

lemma Trot_isFlow : IsFlow urot Trot := by
  refine ⟨fun x => ?_, fun s t x => ?_, ?_, fun x => ?_⟩
  · ext i; fin_cases i <;> simp [Trot]
  · have hn := norm_Trot t x
    ext i
    fin_cases i <;>
    · simp only [Trot] at hn ⊢
      rw [hn]
      simp [add_mul, cos_add, sin_add]
      ring
  · have hn : ContDiff ℝ 2 (fun p : ℝ × Lat 2 => p.1 * (‖p.2‖ ^ 2 - 4)) :=
      contDiff_fst.mul ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
    have hc : ∀ i : Fin 2, ContDiff ℝ 2 (fun p : ℝ × Lat 2 => p.2 i) := fun i =>
      (contDiff_piLp_apply (p := 2) (𝕜 := ℝ)).comp contDiff_snd
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact ((hn.cos).mul (hc 0)).sub ((hn.sin).mul (hc 1))
    · exact ((hn.sin).mul (hc 0)).add ((hn.cos).mul (hc 1))
  · have ha : HasDerivAt (fun θ : ℝ => θ * (‖x‖ ^ 2 - 4)) (‖x‖ ^ 2 - 4) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖x‖ ^ 2 - 4)
    have h0 : HasDerivAt (fun θ => cos (θ * (‖x‖ ^ 2 - 4)) * x 0 - sin (θ * (‖x‖ ^ 2 - 4)) * x 1)
        ((‖x‖ ^ 2 - 4) * -x 1) 0 := by
      refine ((ha.cos.mul_const (x 0)).sub (ha.sin.mul_const (x 1))).congr_deriv ?_
      simp
    have h1 : HasDerivAt (fun θ => sin (θ * (‖x‖ ^ 2 - 4)) * x 0 + cos (θ * (‖x‖ ^ 2 - 4)) * x 1)
        ((‖x‖ ^ 2 - 4) * x 0) 0 := by
      refine ((ha.sin.mul_const (x 0)).add (ha.cos.mul_const (x 1))).congr_deriv ?_
      simp
    have h := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have e : (fun θ => Trot θ x) = fun θ =>
        (cos (θ * (‖x‖ ^ 2 - 4)) * x 0 - sin (θ * (‖x‖ ^ 2 - 4)) * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        + (sin (θ * (‖x‖ ^ 2 - 4)) * x 0 + cos (θ * (‖x‖ ^ 2 - 4)) * x 1)
          • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext θ; ext i; fin_cases i <;> simp [Trot]
    rw [e]
    refine h.congr_deriv ?_
    ext i; fin_cases i <;> simp [urot, Jrot_apply]

/-- The degree two field `(x₀ x₁, 1 - x₀²)`. -/
def vtwo (x : Lat 2) : Lat 2 :=
  (x 0 * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    + (1 - x 0 ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

lemma vtwo_gammaField : GammaField vtwo := by
  set P : Fin 2 → Lat 2 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hP
  have hd : ∀ x : Lat 2, HasFDerivAt vtwo
      ((x 0 • P 1 + x 1 • P 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        + (-((2 * x 0) • P 0)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
    intro x
    have h0 : HasFDerivAt (fun y : Lat 2 => y 0) (P 0) x := (P 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Lat 2 => y 1) (P 1) x := (P 1).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Lat 2 => 1 - y 0 ^ 2) (-((2 * x 0) • P 0)) x := by
      refine ((h0.pow 2).const_sub 1).congr_fderiv ?_
      simp
    exact ((h0.mul h1).smul_const _).add (h2.smul_const _)
  have hx : ∀ (x : Lat 2) (i : Fin 2), |x i| ≤ ‖x‖ := fun x i => PiLp.norm_apply_le x i
  have hPn : ∀ i, ‖P i‖ ≤ 1 := fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun y => by rw [one_mul]; exact PiLp.norm_apply_le y i
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · have hc : ∀ i : Fin 2, ContDiff ℝ 1 (fun x : Lat 2 => x i) := fun i => contDiff_piLp_apply (p := 2)
    exact (((hc 0).mul (hc 1)).smul contDiff_const).add
      ((contDiff_const.sub ((hc 0).pow 2)).smul contDiff_const)
  · refine ⟨3, 2, fun x => ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 := mul_le_mul (hx x 0) (hx x 1) (abs_nonneg _) (norm_nonneg _)
    have h2 : |1 - x 0 ^ 2| ≤ 1 + ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hx x 0) 2
      rw [sq_abs] at this
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0)]
    nlinarith [norm_nonneg x]
  · refine ⟨4, 1, fun x => ?_⟩
    rw [(hd x).fderiv, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one, norm_neg, norm_smul]
    have h1 : ‖x 0 • P 1 + x 1 • P 0‖ ≤ ‖x‖ + ‖x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hPn 1)).trans (hx x 0)
      · rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hPn 0)).trans (hx x 1)
    have h2 : ‖2 * x 0‖ * ‖P 0‖ ≤ 2 * ‖x‖ := by
      refine (mul_le_of_le_one_right (norm_nonneg _) (hPn 0)).trans ?_
      rw [norm_mul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left (hx x 0) zero_le_two
    linarith [norm_nonneg x]
  · have h0 : ⟪x, vtwo x⟫ = x 1 := by
      rw [vtwo, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp; ring
    rw [h0, dvg, Fin.sum_univ_two, (hd x).fderiv]
    simp [hP]

/-- The flow hypotheses hold for a nontrivial deformation, the loss derivative does not vanish along it, and the
Fisher information is positive: `law_invariant`, `iota_formula` and `grad_expansion` are not about the identity. -/
theorem flow_nonvacuous :
    IsFlow urot Trot ∧ GammaField urot ∧ (∃ x, urot x ≠ 0) ∧
      0 < ∫ p, sfun urot (1 / 2) p ^ 2 ∂(pairLaw 2 (1 / 2)) := by
  have hρ : ((1 : ℝ) / 2) ^ 2 < 1 := by norm_num
  have h1 : urot (EuclideanSpace.single (0 : Fin 2) 1) = (-3 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    have : Jrot (EuclideanSpace.single (0 : Fin 2) 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [Jrot_apply]
    rw [urot, this, PiLp.norm_single, norm_one]; norm_num
  refine ⟨Trot_isFlow, urot_gammaField, ⟨EuclideanSpace.single 0 1, ?_⟩, ?_⟩
  · rw [h1]
    intro h
    have := congrArg (fun y : Lat 2 => y 1) h
    simp at this
  · -- first view `e₀`, second view `e₁`
    set e0 : Lat 2 := EuclideanSpace.single (0 : Fin 2) 1 with he0
    set e1 : Lat 2 := EuclideanSpace.single (1 : Fin 2) 1 with he1
    set s := √(1 - ((1 : ℝ) / 2) ^ 2) with hs
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hview : view (1 / 2) e0 (s⁻¹ • ((2 : ℝ) • e1 - (1 / 2 : ℝ) • e0)) = (2 : ℝ) • e1 := by
      rw [view, ← hs, smul_inv_smul₀ hs0]; abel
    refine fisher_pos urot_gammaField (1 / 2) (by norm_num) hρ e0
      (s⁻¹ • ((2 : ℝ) • e1 - (1 / 2 : ℝ) • e0)) ?_
    have h2 : urot ((2 : ℝ) • e1) = 0 := by
      rw [urot, norm_smul, he1, PiLp.norm_single, norm_one]; norm_num
    rw [hview, sfun, score]
    simp only [h1, h2]
    have h3 : ⟪(2 : ℝ) • e1, (-3 : ℝ) • e1⟫ = -6 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he1, PiLp.norm_single, norm_one]
      norm_num
    have h4 : ⟪e0, (-3 : ℝ) • e1⟫ = 0 := by
      rw [real_inner_smul_right, he0, he1, EuclideanSpace.inner_single_right]; simp
    rw [h3, h4, inner_zero_right, inner_zero_right]
    norm_num

/-- A concrete instance of `penalized_variance` with an active penalty (`λ = 1`, one direction, `W dt` a point
mass at `1`, `a = ρ = 1/2`, field `(x₀x₁, 1 - x₀²)`): all hypotheses hold and the variance is strictly above `1/I`.
-/
theorem penalized_variance_nonvacuous :
    let u : Fin 1 → Lat 2 := fun _ => EuclideanSpace.single 1 1
    let ν : Measure ℝ := Measure.dirac 1
    let I := ∫ p, sfun vtwo (1 / 2) p ^ 2 ∂(pairLaw 2 (1 / 2))
    let V := ∫ p, (-(zeta u ν vtwo (1 / 2) (1 / 2) 1 p)
      / ((1 / 2) ^ 2 * (2 * (1 - (1 / 2) ^ 2) / (1 / 2)) * I)) ^ 2 ∂(pairLaw 2 (1 / 2))
    (∀ j, ‖u j‖ = 1) ∧ Integrable (fun t => t ^ 2) ν ∧ 0 < I ∧ 1 / I < V := by
  intro u ν I V
  have hρ : ((1 : ℝ) / 2) ^ 2 < 1 := by norm_num
  have hu : ∀ j, ‖u j‖ = 1 := fun j => by simp [u]
  have hν : Integrable (fun t : ℝ => t ^ 2) ν := integrable_dirac (by simp)
  have hv := vtwo_gammaField
  set e1 : Lat 2 := EuclideanSpace.single (1 : Fin 2) 1 with he1
  have hI : 0 < I := by
    set s := √(1 - ((1 : ℝ) / 2) ^ 2) with hs
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine fisher_pos hv (1 / 2) (by norm_num) hρ 0 (s⁻¹ • e1) ?_
    have hview : view (1 / 2) (0 : Lat 2) (s⁻¹ • e1) = e1 := by
      rw [view, ← hs, smul_inv_smul₀ hs0, smul_zero, zero_add]
    have h0 : vtwo 0 = e1 := by simp [vtwo, he1]
    have h1 : vtwo e1 = e1 := by simp [vtwo, he1]
    rw [hview, sfun, score]
    simp only [h0, h1]
    simp [he1, EuclideanSpace.inner_single_right]
    norm_num
  have h := penalized_variance u ν hν hv (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) hρ hI V rfl
  refine ⟨hu, hν, hI, lt_of_le_of_ne h.2.1 fun heq => ?_⟩
  have hr0 := h.2.2.mp heq.symm
  have hrc : Continuous (rres u ν vtwo (1 / 2) (1 / 2) 1) := by
    have hvc : Continuous vtwo := hv.smooth.continuous
    unfold rres iotaF
    simp only [ν, integral_dirac]
    unfold gch
    fun_prop
  have hvg : (volume : Measure (Lat 2)) ≪ gam 2 := by
    rw [gam_eq]
    refine withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((continuous_wgt.const_mul _).measurable)).aemeasurable
      (ae_of_all _ fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (mul_pos kap_pos (Real.exp_pos _))).ne'
  have h5 := (Continuous.ae_eq_iff_eq (volume : Measure (Lat 2)) hrc continuous_zero).mp (hvg.ae_le hr0)
  have h6 := congrFun h5 e1
  have h1 : vtwo e1 = e1 := by simp [vtwo, he1]
  have hin : ⟪e1, e1⟫ = 1 := by simp [he1]
  have hval : rres u ν vtwo (1 / 2) (1 / 2) 1 e1
      = 1 / 4 - (gch (1 / 2) - gch 1) * Real.sin (1 / 2) / 2 := by
    have hu1 : ∀ j, u j = e1 := fun _ => rfl
    simp only [rres, iotaF, ν, integral_dirac, h1, hu1, hin, Fin.sum_univ_one, Nat.cast_one]
    norm_num
    ring
  rw [hval, Pi.zero_apply] at h6
  have hΔ : gch (1 / 2) - gch 1 < 1 := by
    have h2 : gch (1 / 2) ≤ 1 := by
      rw [gch, Real.exp_le_one_iff]; norm_num
    have h3 : 0 < gch 1 := Real.exp_pos _
    linarith
  have hΔ0 : 0 ≤ gch (1 / 2) - gch 1 := by
    have : gch 1 ≤ gch (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hsin : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hsin0 : 0 ≤ Real.sin (1 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have := mul_le_mul hΔ.le hsin hsin0 zero_le_one
  have h7 : (gch (1 / 2) - gch 1) * Real.sin (1 / 2) < 1 / 2 := by
    calc _ ≤ (gch (1 / 2) - gch 1) * (1 / 2) := mul_le_mul_of_nonneg_left hsin hΔ0
      _ < 1 * (1 / 2) := by exact mul_lt_mul_of_pos_right hΔ (by norm_num)
      _ = 1 / 2 := one_mul _
  linarith

end

end FinIdent
