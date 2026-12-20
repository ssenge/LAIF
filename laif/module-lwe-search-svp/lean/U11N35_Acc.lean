import Mathlib
import U11N35_Key

/-!
# Acceptance probabilities of the experiment and of the pure noise

The acceptance probability `F(μ, l)` of the experiment `expE u0` equals the acceptance probability
of the density law `expLaw` on the unit square, and the acceptance probability of the pure noise
law is `1/2 + 1/2 q(s)^{10}`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

/-! ## Normalizations on the true side -/

lemma w1E_nonneg (u0 : VS 16) (μ l : ℝ) (p : VS 16 × RN 2) : 0 ≤ w1E u0 μ l p :=
  (Real.exp_pos _).le

lemma wtLam_eq (u0 : VS 16) (μ l : ℝ) (y : Fin (expE u0).m → VS 16 × RN 2) :
    U11N18.wtLam (expE u0) μ l y = ∏ i, w1E u0 μ l (y i) := by
  unfold U11N18.wtLam w1E
  rw [Finset.mul_sum, Real.exp_sum]

/-- The normalization of one sample. -/
def Z1 (u0 : VS 16) (μ l : ℝ) : ℝ := ∫ p, w1E u0 μ l p ∂(ν1 bScaled 2)

lemma FdenLam_eq (u0 : VS 16) (μ l : ℝ) : U11N18.FdenLam (expE u0) μ l = Z1 u0 μ l ^ 5 := by
  haveI : SigmaFinite (ν1 bScaled 2) := sigmaFinite_ν1 bScaled_li
  unfold U11N18.FdenLam
  have h := integral_fintype_prod_eq_pow (ι := Fin (expE u0).m) (w1E u0 μ l)
    (μ := ν1 bScaled 2)
  simp only [Fintype.card_fin] at h
  simp_rw [wtLam_eq]
  exact h

lemma Z1_pos (u0 : VS 16) (μ l : ℝ) : 0 < Z1 u0 μ l := by
  have h := U11N18.FdenLam_pos (expE u0) μ l
  rw [FdenLam_eq] at h
  by_contra hc
  push_neg at hc
  have : Z1 u0 μ l ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hc
  linarith

lemma w1E_integrable (u0 : VS 16) (μ l : ℝ) : Integrable (w1E u0 μ l) (ν1 bScaled 2) := by
  by_contra h
  have := Z1_pos u0 μ l
  unfold Z1 at this
  rw [integral_undef h] at this
  exact lt_irrefl _ this

lemma lintegral_w1E (u0 : VS 16) (μ l : ℝ) :
    ∫⁻ p, ENNReal.ofReal (w1E u0 μ l p) ∂(ν1 bScaled 2) = ENNReal.ofReal (Z1 u0 μ l) :=
  (ofReal_integral_eq_lintegral_ofReal (w1E_integrable u0 μ l)
    (Filter.Eventually.of_forall (w1E_nonneg u0 μ l))).symm

/-- The numerator of the acceptance of one sample. -/
def Ghat (u0 : VS 16) (μ l : ℝ) : ℝ :=
  ∫ p, Gf (Xmap u0 p) * w1E u0 μ l p ∂(ν1 bScaled 2)

lemma Ghat_integrable (u0 : VS 16) (μ l : ℝ) :
    Integrable (fun p => Gf (Xmap u0 p) * w1E u0 μ l p) (ν1 bScaled 2) := by
  refine (w1E_integrable u0 μ l).mono'
    (((continuous_Gf.comp (Xmap_cont u0)).measurable.mul (measurable_w1E u0 μ l)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Gf_nonneg _) (w1E_nonneg u0 μ l p))]
  nlinarith [Gf_le_one (Xmap u0 p), w1E_nonneg u0 μ l p, Gf_nonneg (Xmap u0 p)]

lemma Ghat_nonneg (u0 : VS 16) (μ l : ℝ) : 0 ≤ Ghat u0 μ l :=
  integral_nonneg fun p => mul_nonneg (Gf_nonneg _) (w1E_nonneg u0 μ l p)

lemma Ghat_le (u0 : VS 16) (μ l : ℝ) : Ghat u0 μ l ≤ Z1 u0 μ l :=
  integral_mono (Ghat_integrable u0 μ l) (w1E_integrable u0 μ l) fun p => by
    nlinarith [Gf_le_one (Xmap u0 p), w1E_nonneg u0 μ l p, Gf_nonneg (Xmap u0 p)]

lemma lintegral_Ghat (u0 : VS 16) (μ l : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Gf (tauE u0 p)) * ENNReal.ofReal (w1E u0 μ l p) ∂(ν1 bScaled 2) =
      ENNReal.ofReal (Ghat u0 μ l) := by
  have e : ∀ p : VS 16 × RN 2, ENNReal.ofReal (Gf (tauE u0 p)) * ENNReal.ofReal (w1E u0 μ l p) =
      ENNReal.ofReal (Gf (Xmap u0 p) * w1E u0 μ l p) := by
    intro p
    rw [tauE, Gf_wrap, ← ENNReal.ofReal_mul (Gf_nonneg _)]
  simp_rw [e]
  exact (ofReal_integral_eq_lintegral_ofReal (Ghat_integrable u0 μ l)
    (Filter.Eventually.of_forall fun p =>
      mul_nonneg (Gf_nonneg _) (w1E_nonneg u0 μ l p))).symm

lemma cancel_cc (a X : ℝ≥0∞) (h : a = ENNReal.ofReal ((cc ^ 2)⁻¹) * X) :
    X = ENNReal.ofReal (cc ^ 2) * a := by
  have hc : 0 < cc ^ 2 := by have := cc_pos; positivity
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
    one_mul]

/-! ## The density law on the unit square -/

/-- The density of the experiment on the unit square. -/
def expDensF (u0 : VS 16) (μ l : ℝ) (β : R2) : ℝ≥0∞ :=
  expDens (slotDataE u0 μ) (Real.exp l * 6) (chiF μ) bEx 0 β

lemma measurable_expDensF (u0 : VS 16) (μ l : ℝ) : Measurable (expDensF u0 μ l) := by
  have h2 : Measurable (fun β : R2 => ((0 : VS 16), β)) := measurable_const.prodMk measurable_id
  have h := (measurable_expDens (slotDataE u0 μ) (Real.exp l * 6) (chiF μ) bEx).comp h2
  unfold expDensF
  exact h

/-- The total mass of the density of the experiment on the unit square. -/
def Dtot (u0 : VS 16) (μ l : ℝ) : ℝ≥0∞ := ∫⁻ β in S0, expDensF u0 μ l β

lemma Dtot_eq (u0 : VS 16) (μ l : ℝ) :
    Dtot u0 μ l = ENNReal.ofReal (cc ^ 2) * ENNReal.ofReal (Z1 u0 μ l) := by
  have h := key u0 μ l (fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [lintegral_w1E] at h
  exact cancel_cc _ _ h

lemma Dtot_ne_zero (u0 : VS 16) (μ l : ℝ) : Dtot u0 μ l ≠ 0 := by
  rw [Dtot_eq]
  have hc : 0 < cc ^ 2 := by have := cc_pos; positivity
  exact mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' (ENNReal.ofReal_pos.2 (Z1_pos u0 μ l)).ne'

lemma Dtot_ne_top (u0 : VS 16) (μ l : ℝ) : Dtot u0 μ l ≠ ⊤ := by
  rw [Dtot_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The law of one sample of the experiment on the unit square. -/
def Pexp (u0 : VS 16) (μ l : ℝ) : Measure R2 :=
  (volume.restrict S0).withDensity (fun β => (Dtot u0 μ l)⁻¹ * expDensF u0 μ l β)

instance (u0 : VS 16) (μ l : ℝ) : IsProbabilityMeasure (Pexp u0 μ l) := by
  constructor
  unfold Pexp
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ (measurable_expDensF u0 μ l)]
  exact ENNReal.inv_mul_cancel (Dtot_ne_zero u0 μ l) (Dtot_ne_top u0 μ l)

lemma integral_Gf_withDensity (ν : Measure R2) (f : R2 → ℝ≥0∞) (hf : Measurable f) :
    ∫ x, Gf x ∂(ν.withDensity f) = (∫⁻ x, f x * ENNReal.ofReal (Gf x) ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall Gf_nonneg)
    continuous_Gf.measurable.aestronglyMeasurable]
  congr 1
  have hg : Measurable (fun a : R2 => ENNReal.ofReal (Gf a)) :=
    ENNReal.measurable_ofReal.comp continuous_Gf.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  rfl

lemma integral_Gf_Pexp (u0 : VS 16) (μ l : ℝ) :
    ∫ x, Gf x ∂(Pexp u0 μ l) = Ghat u0 μ l / Z1 u0 μ l := by
  have hZ := Z1_pos u0 μ l
  have hc : 0 < cc ^ 2 := by have := cc_pos; positivity
  unfold Pexp
  rw [integral_Gf_withDensity _ _ ((measurable_expDensF u0 μ l).const_mul _)]
  have hI := key u0 μ l (fun x => ENNReal.ofReal (Gf x))
    (ENNReal.measurable_ofReal.comp continuous_Gf.measurable)
  beta_reduce at hI
  rw [lintegral_Ghat] at hI
  have hI2 := cancel_cc _ _ hI
  have e : ∀ x : R2, (Dtot u0 μ l)⁻¹ * expDensF u0 μ l x * ENNReal.ofReal (Gf x) =
      (Dtot u0 μ l)⁻¹ * (ENNReal.ofReal (Gf x) * expDensF u0 μ l x) := fun x => by ring
  simp_rw [e]
  have hm : Measurable (fun x : R2 => ENNReal.ofReal (Gf x) * expDensF u0 μ l x) :=
    (ENNReal.measurable_ofReal.comp continuous_Gf.measurable).mul (measurable_expDensF u0 μ l)
  rw [lintegral_const_mul _ hm]
  have hI3 : ∫⁻ x in S0, ENNReal.ofReal (Gf x) * expDensF u0 μ l x =
      ENNReal.ofReal (cc ^ 2 * Ghat u0 μ l) := by
    rw [ENNReal.ofReal_mul hc.le]; exact hI2
  have hpos : 0 < cc ^ 2 * Z1 u0 μ l := mul_pos hc hZ
  have hD : (Dtot u0 μ l)⁻¹ = ENNReal.ofReal ((cc ^ 2 * Z1 u0 μ l)⁻¹) := by
    rw [Dtot_eq, ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_inv_of_pos hpos]
  have hnn : 0 ≤ (cc ^ 2 * Z1 u0 μ l)⁻¹ := inv_nonneg.2 hpos.le
  have hcne := hc.ne'
  have hZne := hZ.ne'
  have hcc : cc ≠ 0 := cc_pos.ne'
  rw [hI3, hD, ← ENNReal.ofReal_mul hnn, ENNReal.toReal_ofReal]
  · field_simp
  · exact mul_nonneg hnn (mul_nonneg hc.le (Ghat_nonneg u0 μ l))

/-! ## Acceptance of the test -/

/-- The test on five samples. -/
def phiTest (x : Fin 5 → R2) : ℝ := 1 / 2 + 1 / 2 * ∏ i, Gf (x i)

lemma measurable_phiTest : Measurable phiTest := by
  unfold phiTest
  have : Continuous fun x : Fin 5 → R2 => 1 / 2 + 1 / 2 * ∏ i, Gf (x i) :=
    continuous_const.add (continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_Gf.comp (continuous_apply i)))
  exact this.measurable

lemma accProb_phiTest (P : Measure R2) [IsProbabilityMeasure P] :
    accProb (m := 5) P phiTest = 1 / 2 + 1 / 2 * (∫ x, Gf x ∂P) ^ 5 := by
  have hint : Integrable Gf P :=
    Integrable.of_bound continuous_Gf.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Gf_nonneg x)]; exact Gf_le_one x)
  have hprod : Integrable (fun x : Fin 5 → R2 => ∏ i, Gf (x i)) (Measure.pi fun _ => P) :=
    Integrable.fintype_prod (f := fun _ : Fin 5 => Gf) (fun _ => hint)
  unfold accProb phiTest
  rw [integral_add (integrable_const _) (hprod.const_mul _), integral_const_mul,
    integral_fintype_prod_eq_pow]
  simp

lemma FLam_eq (u0 : VS 16) (μ l : ℝ) :
    U11N18.FLam (expE u0) μ l = 1 / 2 + 1 / 2 * (Ghat u0 μ l / Z1 u0 μ l) ^ 5 := by
  haveI : SigmaFinite (ν1 bScaled 2) := sigmaFinite_ν1 bScaled_li
  have hZ := Z1_pos u0 μ l
  have hint1 : Integrable (fun y : Fin 5 → VS 16 × RN 2 => ∏ i, w1E u0 μ l (y i))
      (Measure.pi fun _ => ν1 bScaled 2) :=
    Integrable.fintype_prod (f := fun _ : Fin 5 => w1E u0 μ l) (fun _ => w1E_integrable u0 μ l)
  have hint2 : Integrable (fun y : Fin 5 → VS 16 × RN 2 =>
      ∏ i, (Gf (Xmap u0 (y i)) * w1E u0 μ l (y i))) (Measure.pi fun _ => ν1 bScaled 2) :=
    Integrable.fintype_prod (f := fun _ : Fin 5 => fun p => Gf (Xmap u0 p) * w1E u0 μ l p)
      (fun _ => Ghat_integrable u0 μ l)
  have hnum : U11N18.FnumLam (expE u0) μ l = 1 / 2 * Z1 u0 μ l ^ 5 + 1 / 2 * Ghat u0 μ l ^ 5 := by
    unfold U11N18.FnumLam
    have e : ∀ y : Fin (expE u0).m → VS 16 × RN 2,
        (expE u0).Φ0 y * U11N18.wtLam (expE u0) μ l y =
        1 / 2 * ∏ i, w1E u0 μ l (y i) +
          1 / 2 * ∏ i, (Gf (Xmap u0 (y i)) * w1E u0 μ l (y i)) := by
      intro y
      rw [wtLam_eq, Finset.prod_mul_distrib]
      show (1 / 2 + 1 / 2 * ∏ i, Gf (Xmap u0 (y i))) * ∏ i, w1E u0 μ l (y i) = _
      ring
    simp_rw [e]
    have h1 := integral_fintype_prod_eq_pow (ι := Fin 5) (w1E u0 μ l) (μ := ν1 bScaled 2)
    have h2 := integral_fintype_prod_eq_pow (ι := Fin 5)
      (fun p => Gf (Xmap u0 p) * w1E u0 μ l p) (μ := ν1 bScaled 2)
    simp only [Fintype.card_fin] at h1 h2
    change ∫ y : Fin 5 → VS 16 × RN 2, (1 / 2 * ∏ i, w1E u0 μ l (y i) +
      1 / 2 * ∏ i, (Gf (Xmap u0 (y i)) * w1E u0 μ l (y i)))
      ∂(Measure.pi fun _ : Fin 5 => ν1 bScaled 2) = _
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, h1, h2] <;> rfl
  unfold U11N18.FLam
  rw [hnum, FdenLam_eq]
  have : Z1 u0 μ l ^ 5 ≠ 0 := pow_ne_zero _ hZ.ne'
  field_simp

/-! ## The pure noise law -/

/-- The common slot rate. -/
def srate (u0 : VS 16) (μ : ℝ) : ℝ := cc * Real.exp μ * Real.sqrt (1 + ‖ubF u0 μ‖ ^ 2)

lemma srate_pos (u0 : VS 16) (μ : ℝ) : 0 < srate u0 μ := by
  unfold srate; have := cc_pos; positivity

lemma rate_eq (u0 : VS 16) (μ : ℝ) (j : Fin 2) :
    (slotDataE u0 μ).rate (chiF μ) j = srate u0 μ := rfl

lemma Gf_add_kv (x : R2) (k : Fin 2 → ℤ) : Gf (x + kv k) = Gf x := by
  have h : ∀ (t : ℝ) (n : ℤ), Real.cos (π * (t + n)) ^ 2 = Real.cos (π * t) ^ 2 := by
    intro t n
    rw [Real.cos_sq, Real.cos_sq (π * t)]
    have : 2 * (π * (t + n)) = 2 * (π * t) + n * (2 * π) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  simp only [Gf, add_kv_apply]
  rw [h, h]

/-- The unnormalized noise density on the unit square against a periodic weight. -/
lemma noise_lintegral (u0 : VS 16) (μ : ℝ) (g : R2 → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hgm : Measurable g) (hper : ∀ x k, g (x + kv k) = g x) :
    ∫⁻ β in S0, ENNReal.ofReal (g β) * noiseDens (slotDataE u0 μ) (chiF μ) β =
      ∫⁻ x : R2, ENNReal.ofReal (g x * Real.exp (-π * ∑ j, (x j / srate u0 μ) ^ 2)) := by
  have hFm : Measurable fun x : R2 =>
      ENNReal.ofReal (g x * Real.exp (-π * ∑ j, (x j / srate u0 μ) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (hgm.mul ?_)
    refine Real.continuous_exp.measurable.comp ?_
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun j _ => ((measurable_coord j).div_const _).pow_const 2
  rw [lintegral_unfold _ hFm]
  have hpt : ∀ β : R2, ENNReal.ofReal (g β) * noiseDens (slotDataE u0 μ) (chiF μ) β =
      ∑' k : Fin 2 → ℤ, ENNReal.ofReal (g (β + kv k) *
        Real.exp (-π * ∑ j, ((β + kv k) j / srate u0 μ) ^ 2)) := by
    intro β
    unfold noiseDens
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.ofReal_mul (hg0 _), hper]
    congr 3
  simp_rw [hpt]
  rw [lintegral_tsum]
  intro k
  refine Measurable.aemeasurable ?_
  refine ENNReal.measurable_ofReal.comp ((hgm.comp (measurable_id.add_const _)).mul ?_)
  refine Real.continuous_exp.measurable.comp ?_
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_coord j).comp (measurable_id.add_const _)).div_const _).pow_const 2

/-- The total mass of the pure noise density on the unit square. -/
def Ntot (u0 : VS 16) (μ : ℝ) : ℝ≥0∞ := ∫⁻ β in S0, noiseDens (slotDataE u0 μ) (chiF μ) β

lemma Ntot_eq (u0 : VS 16) (μ : ℝ) : Ntot u0 μ = ENNReal.ofReal (srate u0 μ ^ 2) := by
  have h := noise_lintegral u0 μ (fun _ => 1) (fun _ => zero_le_one) measurable_const
    (fun _ _ => rfl)
  simp only [ENNReal.ofReal_one, one_mul, one_mul] at h
  unfold Ntot
  rw [h]
  have := gauss2 (srate u0 μ) (srate_pos u0 μ)
  exact this

lemma Ntot_ne_zero (u0 : VS 16) (μ : ℝ) : Ntot u0 μ ≠ 0 := by
  rw [Ntot_eq]; exact (ENNReal.ofReal_pos.2 (by have := srate_pos u0 μ; positivity)).ne'

lemma Ntot_ne_top (u0 : VS 16) (μ : ℝ) : Ntot u0 μ ≠ ⊤ := by
  rw [Ntot_eq]; exact ENNReal.ofReal_ne_top

lemma measurable_noiseDensF (u0 : VS 16) (μ : ℝ) :
    Measurable fun β : R2 => noiseDens (slotDataE u0 μ) (chiF μ) β :=
  measurable_noiseDens _ _

/-- The pure noise law on the unit square. -/
def Qnoise (u0 : VS 16) (μ : ℝ) : Measure R2 :=
  (volume.restrict S0).withDensity (fun β => (Ntot u0 μ)⁻¹ *
    noiseDens (slotDataE u0 μ) (chiF μ) β)

instance (u0 : VS 16) (μ : ℝ) : IsProbabilityMeasure (Qnoise u0 μ) := by
  constructor
  unfold Qnoise
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ (measurable_noiseDensF u0 μ)]
  exact ENNReal.inv_mul_cancel (Ntot_ne_zero u0 μ) (Ntot_ne_top u0 μ)

lemma integral_Gf_Qnoise (u0 : VS 16) (μ : ℝ) :
    ∫ x, Gf x ∂(Qnoise u0 μ) = qf (srate u0 μ) ^ 2 := by
  have hs := srate_pos u0 μ
  unfold Qnoise
  rw [integral_Gf_withDensity _ _ ((measurable_noiseDensF u0 μ).const_mul _)]
  have e : ∀ x : R2, (Ntot u0 μ)⁻¹ * noiseDens (slotDataE u0 μ) (chiF μ) x *
      ENNReal.ofReal (Gf x) =
      (Ntot u0 μ)⁻¹ * (ENNReal.ofReal (Gf x) * noiseDens (slotDataE u0 μ) (chiF μ) x) :=
    fun x => by ring
  simp_rw [e]
  have hm : Measurable (fun x : R2 => ENNReal.ofReal (Gf x) *
      noiseDens (slotDataE u0 μ) (chiF μ) x) :=
    (ENNReal.measurable_ofReal.comp continuous_Gf.measurable).mul (measurable_noiseDensF u0 μ)
  rw [lintegral_const_mul _ hm]
  have hs2 : 0 < srate u0 μ ^ 2 := by positivity
  have hsne : srate u0 μ ≠ 0 := hs.ne'
  have hD : (Ntot u0 μ)⁻¹ = ENNReal.ofReal ((srate u0 μ ^ 2)⁻¹) := by
    rw [Ntot_eq, ENNReal.ofReal_inv_of_pos hs2]
  have hnn : 0 ≤ (srate u0 μ ^ 2)⁻¹ := inv_nonneg.2 hs2.le
  rw [noise_lintegral u0 μ Gf Gf_nonneg continuous_Gf.measurable (fun x k => Gf_add_kv x k),
    cosgauss2 _ hs, hD, ← ENNReal.ofReal_mul hnn, ENNReal.toReal_ofReal]
  · unfold qf; field_simp
  · positivity

lemma accProb_noise (u0 : VS 16) (μ : ℝ) :
    accProb (m := 5) (Qnoise u0 μ) phiTest = 1 / 2 + 1 / 2 * qf (srate u0 μ) ^ 10 := by
  rw [accProb_phiTest, integral_Gf_Qnoise]
  ring

end U11N35

end
