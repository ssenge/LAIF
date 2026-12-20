import Mathlib
import U11N35_Main

/-!
# The slot experiment with lattice scale `K + 6`

For `K : ℕ` and `s = K + 6` the experiment `expEK K u0` has the sample lattice `(1/s) ℤ^16` and the
width `σ0 = s`; the acceptance function and the offset are those of `U11N35.expE`. Here the scaling
path, the Gaussian weight of one sample and the unfolding identity onto the unit square are stated
for every `K`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

/-- The lattice scale `s = K + 6`. -/
def sK (K : ℕ) : ℝ := (K : ℝ) + 6

lemma sK_pos (K : ℕ) : 0 < sK K := by unfold sK; positivity

/-- The scaled standard basis `(1/s) e_i`. -/
def bScaledK (K : ℕ) : Fin 16 → VS 16 := fun i => (sK K)⁻¹ • bEx i

lemma bScaled_liK (K : ℕ) : LinearIndependent ℝ (bScaledK K) := by
  have h := bEx_li.units_smul (fun _ => Units.mk0 ((sK K)⁻¹) (inv_ne_zero (sK_pos K).ne'))
  convert h using 1
  funext i
  simp [bScaledK, Units.smul_def]

lemma latPt_bScaledK (K : ℕ) (z : Fin 16 → ℤ) : latPt (bScaledK K) z = (sK K)⁻¹ • latPt bEx z := by
  simp only [latPt, bScaledK, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The experiment with offset `u0`. -/
def expEK (K : ℕ) (u0 : VS 16) : Exp 16 2 where
  m := 5
  b := (bScaledK K)
  hb := (bScaled_liK K)
  Φ0 := Phi0Fn u0
  Φ0_meas := (Phi0Fn_cont u0).measurable
  Φ0_bd := Phi0Fn_bd u0
  Λ0 := ⊥
  Λ0_lat := exExp.Λ0_lat
  Λ0_le := fun x hx => by
    rw [(Submodule.mem_bot ℤ).1 hx]
    exact ⟨0, 0, by simp [latPt, toES]; rfl⟩
  Φ0_per := fun y l hl => by
    have heq : (fun i => ofES 16 2 (toES 16 2 (y i) + l i)) = y := by
      funext i
      have hli : l i = 0 := (Submodule.mem_bot ℤ).1 (hl i)
      rw [hli, add_zero]
      rfl
    rw [heq]
  Ei := exExp.Ei
  Pi := exExp.Pi
  e := exExp.e
  u0 := u0
  spanX := ⊥
  Smooth := True
  lnF0 := fun μ => Real.log ((1 + aT (rateF u0 μ)) / 2)
  Ei_sa := exExp.Ei_sa
  Ei_idem := exExp.Ei_idem
  Ei_tr := exExp.Ei_tr
  Pi_sa := exExp.Pi_sa
  Pi_idem := exExp.Pi_idem
  Ei_e := exExp.Ei_e
  e_norm := exExp.e_norm
  Ei_noise := exExp.Ei_noise
  R := exExp.R
  hR := exExp.hR
  hRN := exExp.hRN
  P := exExp.P
  j := exExp.j
  hj := exExp.hj
  hP := exExp.hP
  hEi := exExp.hEi
  hRY := ⟨rhoEquiv, fun z => by
    show Rex (toES 16 2 (latPt (bScaledK K) z, 0)) = _
    rw [Rex_toES, (latPt_bScaledK K), (latPt_bScaledK K), map_smul, rotK_latPt, map_zero]
    rfl⟩
  Φ0_rot := Filter.Eventually.of_forall fun y => Phi0Fn_rot u0 y
  ipm := ipmDef
  σ0 := sK K
  hσ0 := sK_pos K
  X := ⊥
  hX := fun _ hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact Submodule.zero_mem _
  hΛ := fun μ v hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact ⟨0, Submodule.zero_mem _, by simp⟩

lemma expE_ubarK (K : ℕ) (u0 : VS 16) (μ : ℝ) : ((expEK K) u0).ubar μ = Real.exp (-μ) • u0 := by
  rw [← ubF_eq]; rfl

lemma expE_ipmK (K : ℕ) (u0 : VS 16) (μ : ℝ) (v : VS 16) :
    ((expEK K) u0).ipm (((expEK K) u0).ubar μ) v = Real.exp (-μ) • Amap u0 v := by
  rw [(expE_ubarK K)]
  show ipmDef (Real.exp (-μ) • u0) v = _
  rw [map_smul]
  rfl

/-- The scaling path applied to a sample. -/
lemma Mcomb_toESK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (v : VS 16) (r : RN 2) :
    U11N18.Mcomb ((expEK K) u0) μ l (toES 16 2 (v, r)) =
      toES 16 2 (Real.exp (-l) • v,
        Real.exp (-μ) • r - (Real.exp (-l) - 1) • (((expEK K) u0).ipm (((expEK K) u0).ubar μ) v)) := by
  have hE : ((expEK K) u0).Ei (toES 16 2 (v, r)) = toES 16 2 (0, r) := projE_toES v r
  have hJ : ((expEK K) u0).Jμ μ v =
      toES 16 2 (v, -(((expEK K) u0).ipm (((expEK K) u0).ubar μ) v)) := rfl
  unfold U11N18.Mcomb
  rw [ContinuousLinearMap.comp_apply, U11M6.Mμ_apply, U11N18.Llam_apply, U11N18.PJ_apply, hE]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · simp [toES, U11M6.ofES, hJ, hE]
    module
  · simp [toES, U11M6.ofES, hJ, hE]
    module

lemma norm_Mcomb_sqK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (v : VS 16) (r : RN 2) :
    ‖U11N18.Mcomb ((expEK K) u0) μ l (toES 16 2 (v, r))‖ ^ 2 =
      Real.exp (-2 * l) * ‖v‖ ^ 2 +
        ‖Real.exp (-μ) • (r + (1 - Real.exp (-l)) • Amap u0 v)‖ ^ 2 := by
  rw [(Mcomb_toESK K), norm_toES_sq, (expE_ipmK K)]
  have h1 : ‖Real.exp (-l) • v‖ ^ 2 = Real.exp (-2 * l) * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have h2 : Real.exp (-μ) • r - (Real.exp (-l) - 1) • (Real.exp (-μ) • Amap u0 v) =
      Real.exp (-μ) • (r + (1 - Real.exp (-l)) • Amap u0 v) := by
    module
  show ‖Real.exp (-l) • v‖ ^ 2 + ‖Real.exp (-μ) • r - (Real.exp (-l) - 1) •
    (Real.exp (-μ) • Amap u0 v)‖ ^ 2 = _
  rw [h2, h1]


/-- The Gaussian weight of one sample along the scaling path. -/
def w1EK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (p : VS 16 × RN 2) : ℝ :=
  Real.exp (-π * ‖U11N18.Mcomb ((expEK K) u0) μ l (toES 16 2 p)‖ ^ 2)

lemma measurable_w1EK (K : ℕ) (u0 : VS 16) (μ l : ℝ) : Measurable ((w1EK K) u0 μ l) := by
  unfold w1EK
  have h : Continuous fun p : VS 16 × RN 2 =>
      ‖U11N18.Mcomb ((expEK K) u0) μ l (toES 16 2 p)‖ := by
    exact ((U11N18.Mcomb ((expEK K) u0) μ l).continuous.comp continuous_toES).norm
  exact (Real.continuous_exp.comp (continuous_const.mul (h.pow 2))).measurable

/-- Integral over the noise plane for one lattice vector. -/
lemma inner_unfoldK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (H : R2 → ℝ≥0∞) (hH : Measurable H) (v : VS 16) :
    ∫⁻ r : RN 2, H (tauE u0 (v, r)) * ENNReal.ofReal ((w1EK K) u0 μ l (v, r)) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) *
        ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, H β * ENNReal.ofReal (Wfun u0 μ l v (β + kv k)) := by
  set a : RN 2 := Amap u0 v with ha
  set f : RN 2 → ℝ≥0∞ := fun r => H (tauE u0 (v, r)) * ENNReal.ofReal ((w1EK K) u0 μ l (v, r))
    with hf
  have hfm : Measurable f := by
    refine (hH.comp ((measurable_tauE u0).comp (measurable_const.prodMk measurable_id))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      (((measurable_w1EK K) u0 μ l).comp (measurable_const.prodMk measurable_id))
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
    simp only [hΦ, hf, tauE, w1EK]
    have hX : Xmap u0 (v, cc⁻¹ • x - a) = x := by
      simp only [Xmap, ha]
      rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ cc_pos.ne', one_smul]
    rw [hX]
    congr 2
    unfold Wfun
    rw [(norm_Mcomb_sqK K)]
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

lemma exp_eq_WfunK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (z : Fin 16 → ℤ) (β : R2) (k : Fin 2 → ℤ) :
    Real.exp (-π * ‖(slotDataE u0 μ).J (0 + (Real.exp l * sK K)⁻¹ • latPt bEx z) +
        yvec 16 (noiseVec (chiF μ) (liftVec β k))‖ ^ 2) =
      Wfun u0 μ l (latPt (bScaledK K) z) (β + kv k) := by
  rw [norm_sq_J_add_yvec]
  unfold Wfun
  have hp : (0 : VS 16) + (Real.exp l * sK K)⁻¹ • latPt bEx z = Real.exp (-l) • latPt (bScaledK K) z := by
    rw [zero_add, (latPt_bScaledK K), smul_smul, mul_inv, Real.exp_neg]
  have hip : (slotDataE u0 μ).ip (Real.exp (-l) • latPt (bScaledK K) z) =
      Real.exp (-μ) • Real.exp (-l) • Amap u0 (latPt (bScaledK K) z) := by
    show Amap (ubF u0 μ) (Real.exp (-l) • latPt (bScaledK K) z) = _
    rw [ubF_eq, Amap_smul_left, map_smul]
  have hy0 : noiseVec (chiF μ) (liftVec β k) = Real.exp (-μ) • cc⁻¹ • (β + kv k) := by
    ext j
    simp only [noiseVec, liftVec, chiF, kv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [Real.exp_neg]
    have := cc_pos.ne'
    field_simp
  have hy : noiseVec (chiF μ) (liftVec β k) - (slotDataE u0 μ).ip (Real.exp (-l) • latPt (bScaledK K) z)
      = Real.exp (-μ) • (cc⁻¹ • (β + kv k) - Real.exp (-l) • Amap u0 (latPt (bScaledK K) z)) := by
    rw [hip, hy0]; module
  rw [hp, hy]
  congr 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  push_cast; ring_nf

/-- The unfolding identity: one sample, summed over the lattice, folded onto the unit square. -/
theorem keyK (K : ℕ) (u0 : VS 16) (μ l : ℝ) (H : R2 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ p, H (tauE u0 p) * ENNReal.ofReal ((w1EK K) u0 μ l p) ∂(ν1 (bScaledK K) 2) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) * ∫⁻ β in S0, H β *
        expDens (slotDataE u0 μ) (Real.exp l * sK K) (chiF μ) bEx 0 β := by
  have hF : Measurable (fun p : VS 16 × RN 2 =>
      H (tauE u0 p) * ENNReal.ofReal ((w1EK K) u0 μ l p)) :=
    (hH.comp (measurable_tauE u0)).mul (ENNReal.measurable_ofReal.comp ((measurable_w1EK K) u0 μ l))
  rw [ν1, lintegral_prod _ hF.aemeasurable, νY, lintegral_sum_measure]
  simp_rw [lintegral_dirac]
  have hz : ∀ z : Fin 16 → ℤ,
      (∫⁻ r : RN 2, H (tauE u0 (latPt (bScaledK K) z, r)) *
        ENNReal.ofReal ((w1EK K) u0 μ l (latPt (bScaledK K) z, r))) =
      ENNReal.ofReal ((cc ^ 2)⁻¹) * ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, H β *
        ENNReal.ofReal (Wfun u0 μ l (latPt (bScaledK K) z) (β + kv k)) :=
    fun z => (inner_unfoldK K) u0 μ l H hH (latPt (bScaledK K) z)
  rw [tsum_congr hz, ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  have hk : ∀ k : Fin 2 → ℤ, ∑' z : Fin 16 → ℤ, ∫⁻ β in S0, H β *
      ENNReal.ofReal (Wfun u0 μ l (latPt (bScaledK K) z) (β + kv k)) =
      ∫⁻ β in S0, ∑' z : Fin 16 → ℤ, H β *
        ENNReal.ofReal (Wfun u0 μ l (latPt (bScaledK K) z) (β + kv k)) := by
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
    rw [(exp_eq_WfunK K)]
  · intro k
    refine Measurable.aemeasurable ?_
    refine Measurable.ennreal_tsum fun z => ?_
    refine hH.mul (ENNReal.measurable_ofReal.comp ?_)
    exact (measurable_Wfun u0 μ l _).comp (measurable_id.add_const _)


end U11N35

end
