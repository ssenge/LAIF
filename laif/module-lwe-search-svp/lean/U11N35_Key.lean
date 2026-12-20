import Mathlib
import U11N35_Def

/-!
# Pushforward of the Gaussian weight onto the unit square

For the experiment `expE u0` the weight of one sample, summed over the sample lattice and folded
onto the unit square by `x ↦ x mod ℤ²`, is the density `U11H3.expDens` of the slot data of the
experiment, up to the constant `c^{-2}`. The pure noise density has the same unfolding.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

lemma Amap_smul_left (c : ℝ) (u w : VS 16) : Amap (c • u) w = c • Amap u w := by
  ext j; fin_cases j <;> simp [Amap, real_inner_smul_right, map_smul]

lemma inner_rot_self (u : VS 16) : inner ℝ (rotK 16 hk16 u) u = 0 := by
  have h := rotK16_inner_left u u
  have h2 := real_inner_comm u (rotK 16 hk16 u)
  linarith

/-- The slot data of the experiment at the path point `μ`. -/
def slotDataE (u0 : VS 16) (μ : ℝ) : SlotData 16 2 where
  ip := Amap (ubF u0 μ)
  T :=
    { toFun := fun t => t 0 • ubF u0 μ + t 1 • rotK 16 hk16 (ubF u0 μ)
      map_add' := fun t t' => by
        simp only [PiLp.add_apply]; module
      map_smul' := fun c t => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  m := fun _ => ‖ubF u0 μ‖ ^ 2
  hadj := fun p t => by
    show inner ℝ (Amap (ubF u0 μ) p) t =
      inner ℝ p (t 0 • ubF u0 μ + t 1 • rotK 16 hk16 (ubF u0 μ))
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_two, Amap_apply0, Amap_apply1]
    simp only [RCLike.inner_apply, conj_trivial]
  hslot := fun t i => by
    show (Amap (ubF u0 μ) (t 0 • ubF u0 μ + t 1 • rotK 16 hk16 (ubF u0 μ))) i =
      ‖ubF u0 μ‖ ^ 2 * t i
    fin_cases i
    · show (Amap (ubF u0 μ) (t 0 • ubF u0 μ + t 1 • rotK 16 hk16 (ubF u0 μ))) 0 = _
      rw [Amap_apply0, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_rot_self, real_inner_self_eq_norm_sq]
      show _ = ‖ubF u0 μ‖ ^ 2 * t 0
      ring
    · show (Amap (ubF u0 μ) (t 0 • ubF u0 μ + t 1 • rotK 16 hk16 (ubF u0 μ))) 1 = _
      rw [Amap_apply1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        rotK_inner, real_inner_self_eq_norm_sq, real_inner_comm, inner_rot_self]
      show _ = ‖ubF u0 μ‖ ^ 2 * t 1
      ring
  hm := fun _ => sq_nonneg _

/-- The slot widths `χ_μ`. -/
def chiF (μ : ℝ) : Fin 2 → ℝ := fun _ => cc * Real.exp μ

/-- The image of a sample on the unit square. -/
def tauE (u0 : VS 16) (p : VS 16 × RN 2) : R2 := wrap (Xmap u0 p)

/-- The Gaussian weight of one sample along the scaling path. -/
def w1E (u0 : VS 16) (μ l : ℝ) (p : VS 16 × RN 2) : ℝ :=
  Real.exp (-π * ‖U11N18.Mcomb (expE u0) μ l (toES 16 2 p)‖ ^ 2)

/-- The weight of a lattice vector `v` at the point `x` of the plane. -/
def Wfun (u0 : VS 16) (μ l : ℝ) (v : VS 16) (x : R2) : ℝ :=
  Real.exp (-π * (Real.exp (-2 * l) * ‖v‖ ^ 2 +
    ‖Real.exp (-μ) • (cc⁻¹ • x - Real.exp (-l) • Amap u0 v)‖ ^ 2))

lemma measurable_wrap : Measurable wrap := by
  have h : Measurable (fun x : R2 => (fun j : Fin 2 => Int.fract (x j))) :=
    measurable_pi_iff.2 fun j => measurable_fract.comp (measurable_coord j)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp h

lemma continuous_toES : Continuous (toES 16 2) := by
  have : toES 16 2 = ⇑(toESL 16 2) := rfl
  rw [this]; exact (toESL 16 2).continuous

lemma measurable_tauE (u0 : VS 16) : Measurable (tauE u0) :=
  measurable_wrap.comp (Xmap_cont u0).measurable

lemma measurable_w1E (u0 : VS 16) (μ l : ℝ) : Measurable (w1E u0 μ l) := by
  unfold w1E
  have h : Continuous fun p : VS 16 × RN 2 =>
      ‖U11N18.Mcomb (expE u0) μ l (toES 16 2 p)‖ := by
    exact ((U11N18.Mcomb (expE u0) μ l).continuous.comp continuous_toES).norm
  exact (Real.continuous_exp.comp (continuous_const.mul (h.pow 2))).measurable

lemma measurable_Wfun (u0 : VS 16) (μ l : ℝ) (v : VS 16) : Measurable (Wfun u0 μ l v) := by
  unfold Wfun
  have h : Continuous fun x : R2 =>
      ‖Real.exp (-μ) • (cc⁻¹ • x - Real.exp (-l) • Amap u0 v)‖ := by fun_prop
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add (h.pow 2)))).measurable

/-- Integral over the noise plane for one lattice vector. -/
lemma inner_unfold (u0 : VS 16) (μ l : ℝ) (H : R2 → ℝ≥0∞) (hH : Measurable H) (v : VS 16) :
    ∫⁻ r : RN 2, H (tauE u0 (v, r)) * ENNReal.ofReal (w1E u0 μ l (v, r)) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) *
        ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, H β * ENNReal.ofReal (Wfun u0 μ l v (β + kv k)) := by
  set a : RN 2 := Amap u0 v with ha
  set f : RN 2 → ℝ≥0∞ := fun r => H (tauE u0 (v, r)) * ENNReal.ofReal (w1E u0 μ l (v, r))
    with hf
  have hfm : Measurable f := by
    refine (hH.comp ((measurable_tauE u0).comp (measurable_const.prodMk measurable_id))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_w1E u0 μ l).comp (measurable_const.prodMk measurable_id))
  set Φ : R2 → ℝ≥0∞ := fun x => f (cc⁻¹ • x - a) with hΦ
  have hΦm : Measurable Φ := by
    refine hfm.comp ?_
    exact (measurable_const_smul _).sub measurable_const
  have h1 : ∫⁻ r, f r = ENNReal.ofReal ((cc ^ 2)⁻¹) * ∫⁻ x, Φ x := by
    have hs := lintegral_smul_R2 cc_pos Φ hΦm
    have e : ∀ y : R2, Φ (cc • y) = f (y - a) := by
      intro y
      simp only [hΦ]
      rw [smul_smul, inv_mul_cancel₀ cc_pos.ne', one_smul]
    simp_rw [e] at hs
    rw [lintegral_sub_right_eq_self f a] at hs
    exact hs
  have h2 : ∀ x : R2, Φ x = H (wrap x) * ENNReal.ofReal (Wfun u0 μ l v x) := by
    intro x
    simp only [hΦ, hf, tauE, w1E]
    have hX : Xmap u0 (v, cc⁻¹ • x - a) = x := by
      simp only [Xmap, ha]
      rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ cc_pos.ne', one_smul]
    rw [hX]
    congr 2
    unfold Wfun
    rw [norm_Mcomb_sq]
    have e : cc⁻¹ • x - a + (1 - Real.exp (-l)) • Amap u0 v =
        cc⁻¹ • x - Real.exp (-l) • Amap u0 v := by
      rw [ha]; module
    rw [e]
  have h3 : ∫⁻ x, Φ x = ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, H β *
      ENNReal.ofReal (Wfun u0 μ l v (β + kv k)) := by
    rw [lintegral_unfold Φ hΦm]
    refine tsum_congr fun k => ?_
    refine setLIntegral_congr_fun measurableSet_S0 fun β hβ => ?_
    show Φ (β + kv k) = _
    rw [h2, wrap_of_mem β k hβ]
  rw [h1, h3]

lemma exp_eq_Wfun (u0 : VS 16) (μ l : ℝ) (z : Fin 16 → ℤ) (β : R2) (k : Fin 2 → ℤ) :
    Real.exp (-π * ‖(slotDataE u0 μ).J (0 + (Real.exp l * 6)⁻¹ • latPt bEx z) +
        yvec 16 (noiseVec (chiF μ) (liftVec β k))‖ ^ 2) =
      Wfun u0 μ l (latPt bScaled z) (β + kv k) := by
  rw [norm_sq_J_add_yvec]
  unfold Wfun
  have hp : (0 : VS 16) + (Real.exp l * 6)⁻¹ • latPt bEx z = Real.exp (-l) • latPt bScaled z := by
    rw [zero_add, latPt_bScaled, smul_smul, mul_inv, Real.exp_neg]
  have hip : (slotDataE u0 μ).ip (Real.exp (-l) • latPt bScaled z) =
      Real.exp (-μ) • Real.exp (-l) • Amap u0 (latPt bScaled z) := by
    show Amap (ubF u0 μ) (Real.exp (-l) • latPt bScaled z) = _
    rw [ubF_eq, Amap_smul_left, map_smul]
  have hy0 : noiseVec (chiF μ) (liftVec β k) = Real.exp (-μ) • cc⁻¹ • (β + kv k) := by
    ext j
    simp only [noiseVec, liftVec, chiF, kv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [Real.exp_neg]
    have := cc_pos.ne'
    field_simp
  have hy : noiseVec (chiF μ) (liftVec β k) - (slotDataE u0 μ).ip (Real.exp (-l) • latPt bScaled z)
      = Real.exp (-μ) • (cc⁻¹ • (β + kv k) - Real.exp (-l) • Amap u0 (latPt bScaled z)) := by
    rw [hip, hy0]; module
  rw [hp, hy]
  congr 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  push_cast; ring_nf

/-- The unfolding identity: one sample, summed over the lattice, folded onto the unit square. -/
theorem key (u0 : VS 16) (μ l : ℝ) (H : R2 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ p, H (tauE u0 p) * ENNReal.ofReal (w1E u0 μ l p) ∂(ν1 bScaled 2) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) * ∫⁻ β in S0, H β *
        expDens (slotDataE u0 μ) (Real.exp l * 6) (chiF μ) bEx 0 β := by
  have hF : Measurable (fun p : VS 16 × RN 2 =>
      H (tauE u0 p) * ENNReal.ofReal (w1E u0 μ l p)) :=
    (hH.comp (measurable_tauE u0)).mul (ENNReal.measurable_ofReal.comp (measurable_w1E u0 μ l))
  rw [ν1, lintegral_prod _ hF.aemeasurable, νY, lintegral_sum_measure]
  simp_rw [lintegral_dirac]
  have hz : ∀ z : Fin 16 → ℤ,
      (∫⁻ r : RN 2, H (tauE u0 (latPt bScaled z, r)) *
        ENNReal.ofReal (w1E u0 μ l (latPt bScaled z, r))) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) * ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, H β *
        ENNReal.ofReal (Wfun u0 μ l (latPt bScaled z) (β + kv k)) :=
    fun z => inner_unfold u0 μ l H hH (latPt bScaled z)
  rw [tsum_congr hz, ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  have hk : ∀ k : Fin 2 → ℤ, ∑' z : Fin 16 → ℤ, ∫⁻ β in S0, H β *
      ENNReal.ofReal (Wfun u0 μ l (latPt bScaled z) (β + kv k)) =
      ∫⁻ β in S0, ∑' z : Fin 16 → ℤ, H β *
        ENNReal.ofReal (Wfun u0 μ l (latPt bScaled z) (β + kv k)) := by
    intro k
    rw [lintegral_tsum]
    intro z
    refine (hH.mul (ENNReal.measurable_ofReal.comp ?_)).aemeasurable
    exact (measurable_Wfun u0 μ l _).comp (measurable_id.add_const _)
  simp_rw [hk]
  rw [← lintegral_tsum]
  · refine lintegral_congr fun β => ?_
    unfold expDens
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold fiberMass
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [exp_eq_Wfun]
  · intro k
    refine Measurable.aemeasurable ?_
    refine Measurable.ennreal_tsum fun z => ?_
    refine hH.mul (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_Wfun u0 μ l _).comp (measurable_id.add_const _)

end U11N35

end
