import Mathlib
import U11N22_Ext
import U11N35_Torus

/-!
# A slot experiment with nonzero offset and non-constant acceptance

For `n = 16`, `N = 2` the experiment `expE u0` has the acceptance function
`Φ0 y = 1/2 + 1/2 ∏_i G(c (r_i + A_{u0} v_i))` with the periodic test `G = cos²(π x₀) cos²(π x₁)`,
the slot offset `u0`, `P_i = id`, the module inner product `ipm u w = (⟨w, u⟩, ⟨w, R u⟩)` and the
sample lattice `(1/6) ℤ^16`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

/-! ## Constants -/

/-- The noise rate `α = 1 / √(2 π)`. -/
def alp : ℝ := 1 / Real.sqrt (2 * π)

lemma alp_pos : 0 < alp := by unfold alp; positivity

lemma alp_sq : alp ^ 2 = 1 / (2 * π) := by
  unfold alp
  rw [div_pow, Real.sq_sqrt (by positivity)]
  simp

lemma pi_mul_alp_sq : π * alp ^ 2 = 1 / 2 := by
  rw [alp_sq]; field_simp

lemma alp_lt_one : alp < 1 := by
  have h : alp ^ 2 < 1 := by
    rw [alp_sq, div_lt_one (by positivity)]
    linarith [Real.pi_gt_three]
  by_contra hc
  push_neg at hc
  nlinarith [alp_pos]

/-- The width `c = α / √2` of the noise at `μ = 0`. -/
def cc : ℝ := alp / Real.sqrt 2

lemma cc_pos : 0 < cc := by unfold cc; have := alp_pos; positivity

/-! ## The module inner product and the test function -/

lemma rot2_apply0 (x : RN 2) : (rotK 2 hk2 x) 0 = - x 1 := by
  have h0 : pairσ 2 hk2 0 = 1 := by first | decide | simp [pairσ]
  have h1 : pairSign (0 : Fin 2) = -1 := by simp [pairSign]
  simp [rotK, rotLin_apply, h0, h1]

lemma rot2_apply1 (x : RN 2) : (rotK 2 hk2 x) 1 = x 0 := by
  have h0 : pairσ 2 hk2 1 = 0 := by first | decide | simp [pairσ]
  have h1 : pairSign (1 : Fin 2) = 1 := by simp [pairSign]
  simp [rotK, rotLin_apply, h0, h1]

lemma rotK16_inner_left (v w : VS 16) :
    inner ℝ (rotK 16 hk16 v) w = - inner ℝ v (rotK 16 hk16 w) := by
  rw [← rotK_inner 16 hk16 (rotK 16 hk16 v) w, rotK_sq, inner_neg_left]

/-- `w ↦ (⟨w, u⟩, ⟨w, R u⟩)`. -/
def Amap (u : VS 16) : VS 16 →ₗ[ℝ] RN 2 where
  toFun w := WithLp.toLp 2 ![inner ℝ w u, inner ℝ w (rotK 16 hk16 u)]
  map_add' w w' := by
    ext j; fin_cases j <;> simp [inner_add_left]
  map_smul' c w := by
    ext j; fin_cases j <;> simp [real_inner_smul_left]

lemma Amap_apply0 (u w : VS 16) : (Amap u w) 0 = inner ℝ w u := rfl

lemma Amap_apply1 (u w : VS 16) : (Amap u w) 1 = inner ℝ w (rotK 16 hk16 u) := rfl

lemma Amap_rot (u w : VS 16) : Amap u (rotK 16 hk16 w) = rotK 2 hk2 (Amap u w) := by
  ext j
  fin_cases j
  · show (Amap u (rotK 16 hk16 w)) 0 = (rotK 2 hk2 (Amap u w)) 0
    rw [rot2_apply0, Amap_apply0, Amap_apply1, rotK16_inner_left]
  · show (Amap u (rotK 16 hk16 w)) 1 = (rotK 2 hk2 (Amap u w)) 1
    rw [rot2_apply1, Amap_apply0, Amap_apply1, rotK_inner]

/-- The module inner product, linear in the offset. -/
def ipmDef : VS 16 →ₗ[ℝ] (VS 16 →L[ℝ] RN 2) where
  toFun u := LinearMap.toContinuousLinearMap (Amap u)
  map_add' u u' := by
    ext w j
    fin_cases j <;> simp [Amap, inner_add_right, map_add]
  map_smul' c u := by
    ext w j
    fin_cases j <;> simp [Amap, real_inner_smul_right, map_smul]

lemma ipmDef_apply (u w : VS 16) : ipmDef u w = Amap u w := rfl

/-- The coordinates `c (r + A v)` of a sample before the reduction modulo `ℤ²`. -/
def Xmap (u0 : VS 16) (p : VS 16 × RN 2) : RN 2 := cc • (p.2 + Amap u0 p.1)

lemma Xmap_cont (u0 : VS 16) : Continuous (Xmap u0) := by
  have h := (Amap u0).continuous_of_finiteDimensional
  unfold Xmap
  exact (continuous_snd.add (h.comp continuous_fst)).const_smul cc

lemma Xmap_rot (u0 v : VS 16) (r : RN 2) :
    Xmap u0 (rotK 16 hk16 v, rotK 2 hk2 r) = rotK 2 hk2 (Xmap u0 (v, r)) := by
  simp [Xmap, Amap_rot, map_add, map_smul]

lemma continuous_Gf : Continuous Gf := by unfold Gf; fun_prop

lemma Gf_nonneg (x : R2) : 0 ≤ Gf x := by unfold Gf; positivity

lemma Gf_le_one (x : R2) : Gf x ≤ 1 := by
  unfold Gf
  have h0 := Real.cos_sq_le_one (π * x 0)
  have h1 := Real.cos_sq_le_one (π * x 1)
  nlinarith [sq_nonneg (Real.cos (π * x 0)), sq_nonneg (Real.cos (π * x 1))]

lemma Gf_rot (x : R2) : Gf (rotK 2 hk2 x) = Gf x := by
  simp only [Gf, rot2_apply0, rot2_apply1, mul_neg, Real.cos_neg]
  ring

/-- The reduction of a point of `ℝ²` onto the unit square. -/
def wrap (x : R2) : R2 := WithLp.toLp 2 (fun j => Int.fract (x j))

lemma cos_sq_fract (t : ℝ) : Real.cos (π * Int.fract t) ^ 2 = Real.cos (π * t) ^ 2 := by
  rw [Real.cos_sq (π * Int.fract t), Real.cos_sq (π * t)]
  have h : 2 * (π * t) = 2 * (π * Int.fract t) + (⌊t⌋ : ℤ) * (2 * π) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

lemma Gf_wrap (x : R2) : Gf (wrap x) = Gf x := by
  simp [Gf, wrap, cos_sq_fract]

lemma wrap_of_mem (β : R2) (k : Fin 2 → ℤ) (hβ : β ∈ S0) : wrap (β + kv k) = β := by
  ext j
  simp only [wrap, add_kv_apply]
  show Int.fract (β j + (k j : ℝ)) = β j
  rw [Int.fract_add_intCast]
  exact Int.fract_eq_self.2 ⟨(hβ j).1, (hβ j).2⟩

/-- The acceptance function of the experiment on five samples. -/
def Phi0Fn (u0 : VS 16) (y : Fin 5 → VS 16 × RN 2) : ℝ :=
  1 / 2 + 1 / 2 * ∏ i, Gf (Xmap u0 (y i))

lemma Phi0Fn_cont (u0 : VS 16) : Continuous (Phi0Fn u0) := by
  unfold Phi0Fn
  refine continuous_const.add (continuous_const.mul (continuous_finsetProd _ fun i _ => ?_))
  exact continuous_Gf.comp ((Xmap_cont u0).comp (continuous_apply i))

lemma Phi0Fn_bd (u0 : VS 16) (y : Fin 5 → VS 16 × RN 2) :
    1 / 2 ≤ Phi0Fn u0 y ∧ Phi0Fn u0 y ≤ 1 := by
  have h0 : 0 ≤ ∏ i, Gf (Xmap u0 (y i)) := Finset.prod_nonneg fun i _ => Gf_nonneg _
  have h1 : ∏ i, Gf (Xmap u0 (y i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => Gf_nonneg _) (fun i _ => Gf_le_one _)
  unfold Phi0Fn
  constructor <;> linarith

lemma Phi0Fn_rot (u0 : VS 16) (y : Fin 5 → VS 16 × RN 2) :
    Phi0Fn u0 (fun i => ofES 16 2 (Rex (toES 16 2 (y i)))) = Phi0Fn u0 y := by
  unfold Phi0Fn
  have key : ∀ p : VS 16 × RN 2,
      Gf (Xmap u0 (ofES 16 2 (Rex (toES 16 2 p)))) = Gf (Xmap u0 p) := by
    rintro ⟨v, r⟩
    show Gf (Xmap u0 (rotK 16 hk16 v, rotK 2 hk2 r)) = Gf (Xmap u0 (v, r))
    rw [Xmap_rot, Gf_rot]
  congr 2
  exact Finset.prod_congr rfl fun i _ => key (y i)

/-! ## The acceptance of the pure noise -/

/-- `q(s) = (1 + e^{-π s²}) / 2`. -/
def qf (s : ℝ) : ℝ := (1 + Real.exp (-(π * s ^ 2))) / 2

/-- The advantage `δ`. -/
def δ0 : ℝ := qf alp ^ 10 / 0.9

/-- The pure-noise acceptance. -/
def aT (r : Fin 2 → ℝ) : ℝ :=
  if r 0 = r 1 then qf (r 0) ^ 10
  else if (∀ j, alp / Real.sqrt 2 ≤ r j ∧ r j ≤ alp) then 0.9 * δ0 else 0

/-- The offset along the path, `ū_μ = u0 - (1 - e^{-μ}) u0`. -/
def ubF (u0 : VS 16) (μ : ℝ) : VS 16 := u0 - (1 - Real.exp (-μ)) • u0

lemma ubF_eq (u0 : VS 16) (μ : ℝ) : ubF u0 μ = Real.exp (-μ) • u0 := by
  unfold ubF; rw [sub_smul, one_smul]; abel

/-- The slot rates along the path. -/
def rateF (u0 : VS 16) (μ : ℝ) : Fin 2 → ℝ :=
  fun _ => cc * Real.exp μ * Real.sqrt (1 + ‖ubF u0 μ‖ ^ 2)

/-! ## The experiment -/

/-- The scaled standard basis `(1/6) e_i`. -/
def bScaled : Fin 16 → VS 16 := fun i => (6 : ℝ)⁻¹ • bEx i

lemma bScaled_li : LinearIndependent ℝ bScaled := by
  have h := bEx_li.units_smul (fun _ => Units.mk0 ((6 : ℝ)⁻¹) (by norm_num))
  convert h using 1
  funext i
  simp [bScaled, Units.smul_def]

lemma latPt_bScaled (z : Fin 16 → ℤ) : latPt bScaled z = (6 : ℝ)⁻¹ • latPt bEx z := by
  simp only [latPt, bScaled, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The experiment with offset `u0`. -/
def expE (u0 : VS 16) : Exp 16 2 where
  m := 5
  b := bScaled
  hb := bScaled_li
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
    show Rex (toES 16 2 (latPt bScaled z, 0)) = _
    rw [Rex_toES, latPt_bScaled, latPt_bScaled, map_smul, rotK_latPt, map_zero]
    rfl⟩
  Φ0_rot := Filter.Eventually.of_forall fun y => Phi0Fn_rot u0 y
  ipm := ipmDef
  σ0 := 6
  hσ0 := by norm_num
  X := ⊥
  hX := fun _ hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact Submodule.zero_mem _
  hΛ := fun μ v hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact ⟨0, Submodule.zero_mem _, by simp⟩

lemma expE_ubar (u0 : VS 16) (μ : ℝ) : (expE u0).ubar μ = Real.exp (-μ) • u0 := by
  rw [← ubF_eq]; rfl

lemma expE_ipm (u0 : VS 16) (μ : ℝ) (v : VS 16) :
    (expE u0).ipm ((expE u0).ubar μ) v = Real.exp (-μ) • Amap u0 v := by
  rw [expE_ubar]
  show ipmDef (Real.exp (-μ) • u0) v = _
  rw [map_smul]
  rfl

lemma projE_toES (v : VS 16) (r : RN 2) : projE (toES 16 2 (v, r)) = toES 16 2 (0, r) := by
  have h : toES 16 2 (v, r) = toES 16 2 (v, 0) + toES 16 2 (0, r) := by
    rw [toES, toES, toES, ← WithLp.toLp_add]; simp
  rw [h, map_add, projE_noise_V, zero_add]
  exact Submodule.starProjection_eq_self_iff.2 ((mem_plane_iff _).2 rfl)

/-- The scaling path applied to a sample. -/
lemma Mcomb_toES (u0 : VS 16) (μ l : ℝ) (v : VS 16) (r : RN 2) :
    U11N18.Mcomb (expE u0) μ l (toES 16 2 (v, r)) =
      toES 16 2 (Real.exp (-l) • v,
        Real.exp (-μ) • r - (Real.exp (-l) - 1) • ((expE u0).ipm ((expE u0).ubar μ) v)) := by
  have hE : (expE u0).Ei (toES 16 2 (v, r)) = toES 16 2 (0, r) := projE_toES v r
  have hJ : (expE u0).Jμ μ v =
      toES 16 2 (v, -((expE u0).ipm ((expE u0).ubar μ) v)) := rfl
  unfold U11N18.Mcomb
  rw [ContinuousLinearMap.comp_apply, U11M6.Mμ_apply, U11N18.Llam_apply, U11N18.PJ_apply, hE]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · simp [toES, U11M6.ofES, hJ, hE]
    module
  · simp [toES, U11M6.ofES, hJ, hE]
    module

lemma norm_Mcomb_sq (u0 : VS 16) (μ l : ℝ) (v : VS 16) (r : RN 2) :
    ‖U11N18.Mcomb (expE u0) μ l (toES 16 2 (v, r))‖ ^ 2 =
      Real.exp (-2 * l) * ‖v‖ ^ 2 +
        ‖Real.exp (-μ) • (r + (1 - Real.exp (-l)) • Amap u0 v)‖ ^ 2 := by
  rw [Mcomb_toES, norm_toES_sq, expE_ipm]
  have h1 : ‖Real.exp (-l) • v‖ ^ 2 = Real.exp (-2 * l) * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have h2 : Real.exp (-μ) • r - (Real.exp (-l) - 1) • (Real.exp (-μ) • Amap u0 v) =
      Real.exp (-μ) • (r + (1 - Real.exp (-l)) • Amap u0 v) := by
    module
  show ‖Real.exp (-l) • v‖ ^ 2 + ‖Real.exp (-μ) • r - (Real.exp (-l) - 1) •
    (Real.exp (-μ) • Amap u0 v)‖ ^ 2 = _
  rw [h2, h1]

end U11N35

end
