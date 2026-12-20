import Mathlib
import U11N38_K1

/-!
# Acceptance probabilities of the experiment with lattice scale `K + 6`

The acceptance probability `F(μ, l)` of `expEK K u0` equals the acceptance probability of the
density law on the unit square.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

lemma w1E_nonnegK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (p : VS 16 × RN 2) : 0 ≤ (w1EK K) u0 μ l p :=
  (Real.exp_pos _).le

lemma wtLam_eqK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (y : Fin ((expEK K) u0).m → VS 16 × RN 2) :
    U11N18.wtLam ((expEK K) u0) μ l y = ∏ i, (w1EK K) u0 μ l (y i) := by
  unfold U11N18.wtLam w1EK
  rw [Finset.mul_sum, Real.exp_sum]

/-- The normalization of one sample. -/
def Z1K (K : ℕ) (u0 : VS 16) (μ l : ℝ) : ℝ := ∫ p, (w1EK K) u0 μ l p ∂(ν1 (bScaledK K) 2)

lemma FdenLam_eqK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : U11N18.FdenLam ((expEK K) u0) μ l = (Z1K K) u0 μ l ^ 5 := by
  haveI : SigmaFinite (ν1 (bScaledK K) 2) := sigmaFinite_ν1 (bScaled_liK K)
  unfold U11N18.FdenLam
  have h := integral_fintype_prod_eq_pow (ι := Fin ((expEK K) u0).m) ((w1EK K) u0 μ l)
    (μ := ν1 (bScaledK K) 2)
  simp only [Fintype.card_fin] at h
  simp_rw [(wtLam_eqK K)]
  exact h

lemma Z1_posK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : 0 < (Z1K K) u0 μ l := by
  have h := U11N18.FdenLam_pos ((expEK K) u0) μ l
  rw [(FdenLam_eqK K)] at h
  by_contra hc
  push_neg at hc
  have : (Z1K K) u0 μ l ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hc
  linarith

lemma w1E_integrableK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : Integrable ((w1EK K) u0 μ l) (ν1 (bScaledK K) 2) := by
  by_contra h
  have := (Z1_posK K) u0 μ l
  unfold Z1K at this
  rw [integral_undef h] at this
  exact lt_irrefl _ this

lemma lintegral_w1EK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    ∫⁻ p, ENNReal.ofReal ((w1EK K) u0 μ l p) ∂(ν1 (bScaledK K) 2) = ENNReal.ofReal ((Z1K K) u0 μ l) :=
  (ofReal_integral_eq_lintegral_ofReal ((w1E_integrableK K) u0 μ l)
    (Filter.Eventually.of_forall ((w1E_nonnegK K) u0 μ l))).symm

/-- The numerator of the acceptance of one sample. -/
def GhatK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : ℝ :=
  ∫ p, Gf (Xmap u0 p) * (w1EK K) u0 μ l p ∂(ν1 (bScaledK K) 2)

lemma Ghat_integrableK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    Integrable (fun p => Gf (Xmap u0 p) * (w1EK K) u0 μ l p) (ν1 (bScaledK K) 2) := by
  refine ((w1E_integrableK K) u0 μ l).mono'
    (((continuous_Gf.comp (Xmap_cont u0)).measurable.mul ((measurable_w1EK K) u0 μ l)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Gf_nonneg _) ((w1E_nonnegK K) u0 μ l p))]
  nlinarith [Gf_le_one (Xmap u0 p), (w1E_nonnegK K) u0 μ l p, Gf_nonneg (Xmap u0 p)]

lemma Ghat_nonnegK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : 0 ≤ (GhatK K) u0 μ l :=
  integral_nonneg fun p => mul_nonneg (Gf_nonneg _) ((w1E_nonnegK K) u0 μ l p)

lemma Ghat_leK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : (GhatK K) u0 μ l ≤ (Z1K K) u0 μ l :=
  integral_mono ((Ghat_integrableK K) u0 μ l) ((w1E_integrableK K) u0 μ l) fun p => by
    nlinarith [Gf_le_one (Xmap u0 p), (w1E_nonnegK K) u0 μ l p, Gf_nonneg (Xmap u0 p)]

lemma lintegral_GhatK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Gf (tauE u0 p)) * ENNReal.ofReal ((w1EK K) u0 μ l p) ∂(ν1 (bScaledK K) 2) =
      ENNReal.ofReal ((GhatK K) u0 μ l) := by
  have e : ∀ p : VS 16 × RN 2, ENNReal.ofReal (Gf (tauE u0 p)) * ENNReal.ofReal ((w1EK K) u0 μ l p) =
      ENNReal.ofReal (Gf (Xmap u0 p) * (w1EK K) u0 μ l p) := by
    intro p
    rw [tauE, Gf_wrap, ← ENNReal.ofReal_mul (Gf_nonneg _)]
  simp_rw [e]
  exact (ofReal_integral_eq_lintegral_ofReal ((Ghat_integrableK K) u0 μ l)
    (Filter.Eventually.of_forall fun p =>
      mul_nonneg (Gf_nonneg _) ((w1E_nonnegK K) u0 μ l p))).symm

/-- The density of the experiment on the unit square. -/
def expDensFK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (β : R2) : ℝ≥0∞ :=
  expDens (slotDataE u0 μ) (Real.exp l * sK K) (chiF μ) bEx 0 β

lemma measurable_expDensFK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : Measurable ((expDensFK K) u0 μ l) := by
  have h2 : Measurable (fun β : R2 => ((0 : VS 16), β)) := measurable_const.prodMk measurable_id
  have h := (measurable_expDens (slotDataE u0 μ) (Real.exp l * sK K) (chiF μ) bEx).comp h2
  unfold expDensFK
  exact h

/-- The total mass of the density of the experiment on the unit square. -/
def DtotK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : ℝ≥0∞ := ∫⁻ β in S0, (expDensFK K) u0 μ l β

lemma Dtot_eqK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    (DtotK K) u0 μ l = ENNReal.ofReal (cc ^ 2) * ENNReal.ofReal ((Z1K K) u0 μ l) := by
  have h := (keyK K) u0 μ l (fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [(lintegral_w1EK K)] at h
  exact cancel_cc _ _ h

lemma Dtot_ne_zeroK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : (DtotK K) u0 μ l ≠ 0 := by
  rw [(Dtot_eqK K)]
  have hc : 0 < cc ^ 2 := by have := cc_pos; positivity
  exact mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' (ENNReal.ofReal_pos.2 ((Z1_posK K) u0 μ l)).ne'

lemma Dtot_ne_topK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : (DtotK K) u0 μ l ≠ ⊤ := by
  rw [(Dtot_eqK K)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The law of one sample of the experiment on the unit square. -/
def PexpK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : Measure R2 :=
  (volume.restrict S0).withDensity (fun β => ((DtotK K) u0 μ l)⁻¹ * (expDensFK K) u0 μ l β)

instance (K : ℕ) (u0 : VS 16) (μ l : ℝ) : IsProbabilityMeasure ((PexpK K) u0 μ l) := by
  constructor
  unfold PexpK
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ ((measurable_expDensFK K) u0 μ l)]
  exact ENNReal.inv_mul_cancel ((Dtot_ne_zeroK K) u0 μ l) ((Dtot_ne_topK K) u0 μ l)

lemma integral_Gf_PexpK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    ∫ x, Gf x ∂((PexpK K) u0 μ l) = (GhatK K) u0 μ l / (Z1K K) u0 μ l := by
  have hZ := (Z1_posK K) u0 μ l
  have hc : 0 < cc ^ 2 := by have := cc_pos; positivity
  unfold PexpK
  rw [integral_Gf_withDensity _ _ (((measurable_expDensFK K) u0 μ l).const_mul _)]
  have hI := (keyK K) u0 μ l (fun x => ENNReal.ofReal (Gf x))
    (ENNReal.measurable_ofReal.comp continuous_Gf.measurable)
  beta_reduce at hI
  rw [(lintegral_GhatK K)] at hI
  have hI2 := cancel_cc _ _ hI
  have e : ∀ x : R2, ((DtotK K) u0 μ l)⁻¹ * (expDensFK K) u0 μ l x * ENNReal.ofReal (Gf x) =
      ((DtotK K) u0 μ l)⁻¹ * (ENNReal.ofReal (Gf x) * (expDensFK K) u0 μ l x) := fun x => by ring
  simp_rw [e]
  have hm : Measurable (fun x : R2 => ENNReal.ofReal (Gf x) * (expDensFK K) u0 μ l x) :=
    (ENNReal.measurable_ofReal.comp continuous_Gf.measurable).mul ((measurable_expDensFK K) u0 μ l)
  rw [lintegral_const_mul _ hm]
  have hI3 : ∫⁻ x in S0, ENNReal.ofReal (Gf x) * (expDensFK K) u0 μ l x =
      ENNReal.ofReal (cc ^ 2 * (GhatK K) u0 μ l) := by
    rw [ENNReal.ofReal_mul hc.le]; exact hI2
  have hpos : 0 < cc ^ 2 * (Z1K K) u0 μ l := mul_pos hc hZ
  have hD : ((DtotK K) u0 μ l)⁻¹ = ENNReal.ofReal ((cc ^ 2 * (Z1K K) u0 μ l)⁻¹) := by
    rw [(Dtot_eqK K), ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_inv_of_pos hpos]
  have hnn : 0 ≤ (cc ^ 2 * (Z1K K) u0 μ l)⁻¹ := inv_nonneg.2 hpos.le
  have hcne := hc.ne'
  have hZne := hZ.ne'
  have hcc : cc ≠ 0 := cc_pos.ne'
  rw [hI3, hD, ← ENNReal.ofReal_mul hnn, ENNReal.toReal_ofReal]
  · field_simp
  · exact mul_nonneg hnn (mul_nonneg hc.le ((Ghat_nonnegK K) u0 μ l))

lemma FLam_eqK (K : ℕ) (u0 : VS 16) (μ l : ℝ) :
    U11N18.FLam ((expEK K) u0) μ l = 1 / 2 + 1 / 2 * ((GhatK K) u0 μ l / (Z1K K) u0 μ l) ^ 5 := by
  haveI : SigmaFinite (ν1 (bScaledK K) 2) := sigmaFinite_ν1 (bScaled_liK K)
  have hZ := (Z1_posK K) u0 μ l
  have hint1 : Integrable (fun y : Fin 5 → VS 16 × RN 2 => ∏ i, (w1EK K) u0 μ l (y i))
      (Measure.pi fun _ => ν1 (bScaledK K) 2) :=
    Integrable.fintype_prod (f := fun _ : Fin 5 => (w1EK K) u0 μ l) (fun _ => (w1E_integrableK K) u0 μ l)
  have hint2 : Integrable (fun y : Fin 5 → VS 16 × RN 2 =>
      ∏ i, (Gf (Xmap u0 (y i)) * (w1EK K) u0 μ l (y i))) (Measure.pi fun _ => ν1 (bScaledK K) 2) :=
    Integrable.fintype_prod (f := fun _ : Fin 5 => fun p => Gf (Xmap u0 p) * (w1EK K) u0 μ l p)
      (fun _ => (Ghat_integrableK K) u0 μ l)
  have hnum : U11N18.FnumLam ((expEK K) u0) μ l = 1 / 2 * (Z1K K) u0 μ l ^ 5 + 1 / 2 * (GhatK K) u0 μ l ^ 5 := by
    unfold U11N18.FnumLam
    have e : ∀ y : Fin ((expEK K) u0).m → VS 16 × RN 2,
        ((expEK K) u0).Φ0 y * U11N18.wtLam ((expEK K) u0) μ l y =
        1 / 2 * ∏ i, (w1EK K) u0 μ l (y i) +
          1 / 2 * ∏ i, (Gf (Xmap u0 (y i)) * (w1EK K) u0 μ l (y i)) := by
      intro y
      rw [(wtLam_eqK K), Finset.prod_mul_distrib]
      show (1 / 2 + 1 / 2 * ∏ i, Gf (Xmap u0 (y i))) * ∏ i, (w1EK K) u0 μ l (y i) = _
      ring
    simp_rw [e]
    have h1 := integral_fintype_prod_eq_pow (ι := Fin 5) ((w1EK K) u0 μ l) (μ := ν1 (bScaledK K) 2)
    have h2 := integral_fintype_prod_eq_pow (ι := Fin 5)
      (fun p => Gf (Xmap u0 p) * (w1EK K) u0 μ l p) (μ := ν1 (bScaledK K) 2)
    simp only [Fintype.card_fin] at h1 h2
    change ∫ y : Fin 5 → VS 16 × RN 2, (1 / 2 * ∏ i, (w1EK K) u0 μ l (y i) +
      1 / 2 * ∏ i, (Gf (Xmap u0 (y i)) * (w1EK K) u0 μ l (y i)))
      ∂(Measure.pi fun _ : Fin 5 => ν1 (bScaledK K) 2) = _
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, h1, h2] <;> rfl
  unfold U11N18.FLam
  rw [hnum, (FdenLam_eqK K)]
  have : (Z1K K) u0 μ l ^ 5 ≠ 0 := pow_ne_zero _ hZ.ne'
  field_simp


end U11N35

end
