import Mathlib
import U11N17_Slot

/-!
# Concrete instances and counterexamples for the slot experiment interfaces

Provides concrete `Exp 16 2` witnesses showing that `I_DerivF_all`, `I_EGE_all`, `I_KG_all`, and
`slotModel_of_exp` are non-vacuous with strictly positive slot trace and nonzero offset term,
together with two counterexamples:

* `exExpBadIp : Exp 16 2`: satisfies every field of `Exp 16 2`, violates `IpSlotCompat`, and
  violates `U11N11.I_KG` at `0` (`not_I_KG_all`).
* `asymOp : ES 16 2 →L[ℝ] ES 16 2`: a rank-one self-adjoint operator on `ES 16 2` that fails to
  commute with `Rex` and fails the scalar compression identity `E_i Γ E_i = (1 / 2) tr(E_i Γ) E_i`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11M6
open scoped RealInnerProductSpace

namespace U11N17

/-! ### Non-vacuity instances -/

/-- Non-vacuity of `I_DerivF_all`: on `exExpNonConst`, the derivative identity holds and the
derivative of `Fμ` at `0` is strictly positive. -/
theorem I_DerivF_all_nonvac :
    ∃ E : Exp 16 2,
      U11N11.I_DerivF E ∧ 0 < E.Fμ 0 * Eτ E 0 - EΦτ E 0 := by
  refine ⟨exExpNonConst, I_DerivF_all exExpNonConst, ?_⟩
  have hF : 0 < exExpNonConst.Fμ 0 :=
    lt_of_lt_of_le (by norm_num) (exExpNonConst.Fμ_ge_half 0)
  have hprod : 0 < exExpNonConst.Fμ 0 * trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0) :=
    mul_pos hF tr_Ei_gamma_exExpNonConst_pos
  rw [tr_Ei_Gamma exExpNonConst 0, mul_sub, mul_div_cancel₀ _ hF.ne'] at hprod
  exact hprod

/-- Non-vacuity of `I_EGE_all`: on `exExpNonConst`, the scalar compression identity holds with
strictly positive slot trace and nonzero second-moment operator at `0`. -/
theorem I_EGE_all_nonvac :
    ∃ E : Exp 16 2,
      U11N11.I_EGE E ∧
        0 < trE (E.Ei ∘L gammaOp E 0) ∧
        gammaOp E 0 ≠ 0 :=
  ⟨exExpNonConst, I_EGE_all exExpNonConst,
    tr_Ei_gamma_exExpNonConst_pos, gammaOp_exExpNonConst_ne_zero⟩

/-- The concrete constant-acceptance experiment `exExp` satisfies `IpSlotCompat`. -/
theorem exExp_IpSlotCompat : IpSlotCompat exExp := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have h0 : exExp.ipm (exExp.Pi exExp.u0) w = 0 := rfl
    rw [h0]
    change projE 0 = 0
    exact map_zero projE
  · have h0 : exExp.ipm (exExp.Pi exExp.u0) w = 0 := rfl
    have hu : exExp.Pi exExp.u0 = 0 := rfl
    rw [h0, hu, inner_zero_left, inner_zero_right]

/-- The concrete experiment `exExp` satisfies `U11N11.I_KG`. -/
theorem exExp_I_KG : U11N11.I_KG exExp :=
  I_KG_all exExp exExp_IpSlotCompat

/-- Linear family of rank-one offset inner products `u ↦ (w ↦ ⟪u, w⟫ • eEx)` on
`VS 16 →L[ℝ] RN 2`. -/
def ipmEx : VS 16 →ₗ[ℝ] (VS 16 →L[ℝ] RN 2) where
  toFun u := (innerSL ℝ u).smulRight eEx
  map_add' u₁ u₂ := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, add_apply,
      inner_add_left, add_smul]
  map_smul' c u := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply,
      real_inner_smul_left, smul_smul, RingHom.id_apply]

private lemma inner_ipmEx_eEx (u w : VS 16) : inner ℝ (ipmEx u w) eEx = inner ℝ w u := by
  change inner ℝ (⟪u, w⟫ • eEx) eEx = ⟪w, u⟫
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm u w]
  have hn : ‖eEx‖ = 1 := by simp [eEx]
  rw [hn]
  ring

/-- Non-constant concrete experiment on `V = R^16`, `R^2` with nonzero slot offset `u0 = bEx 0`
and slot-compatible inner-product map `ipmEx`. -/
def exExpKG : Exp 16 2 :=
  { exExpNonConst with
    u0 := bEx 0
    ipm := ipmEx
    hΛ := fun μ v hv => by
      rw [(Submodule.mem_bot ℤ).1 hv]
      exact ⟨0, Submodule.zero_mem _, by simp⟩ }

private lemma gammaOp_exExpKG_eq (μ : ℝ) : gammaOp exExpKG μ = gammaOp exExpNonConst μ := by
  apply ContinuousLinearMap.ext
  intro w
  refine ext_inner_left ℝ fun y => ?_
  rw [inner_gammaOp, inner_gammaOp]
  rfl

/-- The non-constant experiment `exExpKG` satisfies `IpSlotCompat`. -/
theorem exExpKG_IpSlotCompat : IpSlotCompat exExpKG := by
  refine ⟨fun w => ?_, fun w => inner_ipmEx_eEx (exExpKG.Pi exExpKG.u0) w⟩
  change projE (toES 16 2 (0, ipmEx (exExpKG.Pi exExpKG.u0) w)) =
    toES 16 2 (0, ipmEx (exExpKG.Pi exExpKG.u0) w)
  exact Submodule.starProjection_eq_self_iff.2 ((mem_plane_iff _).2 rfl)

/-- Non-vacuity of `I_KG_all`: on `exExpKG`, `IpSlotCompat` and `U11N11.I_KG` hold with strictly
positive slot trace and nonzero offset term `((1 / 2) tr(E_i Γ_0) e^{-0}) • P_i u_0`. -/
theorem I_KG_all_nonvac :
    ∃ E : Exp 16 2,
      IpSlotCompat E ∧
        U11N11.I_KG E ∧
        0 < trE (E.Ei ∘L gammaOp E 0) ∧
        ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E 0) * Real.exp (-(0 : ℝ))) • E.Pi E.u0 ≠ 0 := by
  refine ⟨exExpKG, exExpKG_IpSlotCompat, I_KG_all exExpKG exExpKG_IpSlotCompat, ?_, ?_⟩
  · rw [gammaOp_exExpKG_eq 0]
    exact tr_Ei_gamma_exExpNonConst_pos
  · have htr : 0 < trE (exExpKG.Ei ∘L gammaOp exExpKG 0) := by
      rw [gammaOp_exExpKG_eq 0]
      exact tr_Ei_gamma_exExpNonConst_pos
    have hc : (1 / 2 : ℝ) * trE (exExpKG.Ei ∘L gammaOp exExpKG 0) * Real.exp (-(0 : ℝ)) ≠ 0 := by
      simp only [neg_zero, Real.exp_zero, mul_one]
      linarith
    have hu : exExpKG.Pi exExpKG.u0 ≠ 0 := bEx_li.ne_zero 0
    exact smul_ne_zero hc hu

/-- Non-vacuity of `slotModel_of_exp`: on `exExpKG`, the assembled `SlotModel 16 2` has strictly
positive slot trace `t 0`. -/
theorem slotModel_of_exp_nonvac :
    ∃ (E : Exp 16 2) (hIp : IpSlotCompat E), 0 < (slotModel_of_exp E hIp).t 0 := by
  refine ⟨exExpKG, exExpKG_IpSlotCompat, ?_⟩
  change 0 < trE (exExpKG.Ei ∘L gammaOp exExpKG 0)
  rw [gammaOp_exExpKG_eq 0]
  exact tr_Ei_gamma_exExpNonConst_pos

/-! ### Failing cases -/

/-- Concrete experiment on `V = R^16`, `R^2` with nonzero slot offset `u0 = bEx 0` and zero
inner-product map `ipm = 0`: every field of `Exp 16 2` holds, `IpSlotCompat` fails, and
`U11N11.I_KG` fails at `0`. -/
def exExpBadIp : Exp 16 2 :=
  { exExpNonConst with
    u0 := bEx 0
    hΛ := fun μ v hv => by
      rw [(Submodule.mem_bot ℤ).1 hv]
      exact ⟨0, Submodule.zero_mem _, by simp⟩ }

private lemma gammaOp_exExpBadIp_eq (μ : ℝ) : gammaOp exExpBadIp μ = gammaOp exExpNonConst μ := by
  apply ContinuousLinearMap.ext
  intro w
  refine ext_inner_left ℝ fun y => ?_
  rw [inner_gammaOp, inner_gammaOp]
  rfl

/-- The experiment `exExpBadIp` violates `IpSlotCompat`. -/
theorem exExpBadIp_not_IpSlotCompat : ¬ IpSlotCompat exExpBadIp := by
  intro h
  have h0 := h.2 (bEx 0)
  have hL : inner ℝ (exExpBadIp.ipm (exExpBadIp.Pi exExpBadIp.u0) (bEx 0)) exExpBadIp.e = 0 := by
    have hip : exExpBadIp.ipm (exExpBadIp.Pi exExpBadIp.u0) (bEx 0) = 0 := rfl
    rw [hip, inner_zero_left]
  have hR : inner ℝ (bEx 0) (exExpBadIp.Pi exExpBadIp.u0) = ‖bEx 0‖ ^ 2 := by
    change inner ℝ (bEx 0) (bEx 0) = ‖bEx 0‖ ^ 2
    exact real_inner_self_eq_norm_sq (bEx 0)
  rw [hL, hR] at h0
  have hpos : 0 < ‖bEx 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (bEx_li.ne_zero 0))
  linarith

/-- The experiment `exExpBadIp` violates `U11N11.I_KG` at `0`. -/
theorem exExpBadIp_not_I_KG : ¬ U11N11.I_KG exExpBadIp := by
  intro hKG
  have h0 : (0 : ℝ) ∈ Icc 0 (hh 2) := ⟨le_rfl, by linarith [hh2_ge]⟩
  have hEq := hKG 0 h0
  have hKJ : exExpBadIp.Kmap = exExpBadIp.Jμ 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hip1 : exExpBadIp.ipm (exExpBadIp.u0 - exExpBadIp.Pi exExpBadIp.u0) w = 0 := rfl
    have hip2 : exExpBadIp.ipm (ubarOf exExpBadIp.Pi exExpBadIp.u0 0) w = 0 := rfl
    simp only [Exp.Kmap, Exp.Jμ, Kof, Jof, ContinuousLinearMap.comp_apply, toESL_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, neg_apply, hip1, hip2]
  rw [hKJ] at hEq
  have hzero :
      ((1 / 2 : ℝ) * trE (exExpBadIp.Ei ∘L gammaOp exExpBadIp 0) * Real.exp (-(0 : ℝ))) •
        exExpBadIp.Pi exExpBadIp.u0 = 0 := by
    have hsub := congrArg
      (fun z : VS 16 =>
        z - ContinuousLinearMap.adjoint (exExpBadIp.Jμ 0)
          (gammaOp exExpBadIp 0 (WithLp.toLp 2 ((0 : VS 16), exExpBadIp.e)))) hEq
    simpa using hsub.symm
  have htr : 0 < trE (exExpBadIp.Ei ∘L gammaOp exExpBadIp 0) := by
    rw [gammaOp_exExpBadIp_eq 0]
    exact tr_Ei_gamma_exExpNonConst_pos
  have hc : (1 / 2 : ℝ) * trE (exExpBadIp.Ei ∘L gammaOp exExpBadIp 0) * Real.exp (-(0 : ℝ)) ≠ 0 := by
    simp only [neg_zero, Real.exp_zero, mul_one]
    linarith
  have hu : exExpBadIp.Pi exExpBadIp.u0 ≠ 0 := bEx_li.ne_zero 0
  exact smul_ne_zero hc hu hzero

/-- Without `IpSlotCompat`, the adjoint identity `U11N11.I_KG` does not hold for all
experiments `E : Exp n N`. -/
theorem not_I_KG_all : ¬ ∀ (n N : ℕ) (E : Exp n N), U11N11.I_KG E :=
  fun h => exExpBadIp_not_I_KG (h 16 2 exExpBadIp)

private def e0Ex : ES 16 2 := toES 16 2 (0, eEx)

private lemma e0Ex_inner_self : inner ℝ e0Ex e0Ex = 1 := by
  rw [real_inner_self_eq_norm_sq, e0Ex, norm_toES_sq]
  simp [eEx]

/-- Rank-one self-adjoint operator on `ES 16 2` projecting onto the line spanned by `(0, eEx)`. -/
def asymOp : ES 16 2 →L[ℝ] ES 16 2 :=
  (innerSL ℝ e0Ex).smulRight e0Ex

/-- The rank-one operator `asymOp` is self-adjoint. -/
theorem asymOp_sa : IsSelfAdjoint asymOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, asymOp, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x e0Ex]
  ring

private lemma inner_e0Ex_Rex : inner ℝ e0Ex (Rex e0Ex) = 0 := by
  have h1 : inner ℝ e0Ex (Rex e0Ex) = inner ℝ (Rex e0Ex) (Rex (Rex e0Ex)) :=
    (Rex_inner e0Ex (Rex e0Ex)).symm
  rw [Rex_sq, inner_neg_right, real_inner_comm e0Ex (Rex e0Ex)] at h1
  linarith

/-- The rank-one operator `asymOp` does not commute with the rotation `Rex`. -/
theorem asymOp_not_comm_Rex : ¬ Commute asymOp.toLinearMap Rex := by
  intro hc
  have h := LinearMap.congr_fun hc e0Ex
  simp only [Module.End.mul_apply, ContinuousLinearMap.coe_coe] at h
  have hL : asymOp (Rex e0Ex) = 0 := by
    simp only [asymOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_e0Ex_Rex, zero_smul]
  have hR : Rex (asymOp e0Ex) = Rex e0Ex := by
    simp only [asymOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      e0Ex_inner_self, one_smul]
  rw [hL, hR] at h
  have hnorm : ‖Rex e0Ex‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Rex_inner, e0Ex_inner_self]
  rw [← h, norm_zero] at hnorm
  norm_num at hnorm

/-- Dropping rotation commutation (`Commute Γ Rex`) breaks the scalar compression identity:
`asymOp` is self-adjoint on `ES 16 2` and fails both `Commute asymOp.toLinearMap Rex` and
`projE ∘L asymOp ∘L projE = ((1 / 2) * trE (projE ∘L asymOp)) • projE`. -/
theorem asymOp_EGE_fails :
    IsSelfAdjoint asymOp ∧
      ¬ Commute asymOp.toLinearMap Rex ∧
      projE ∘L asymOp ∘L projE ≠ ((1 / 2 : ℝ) * trE (projE ∘L asymOp)) • projE := by
  refine ⟨asymOp_sa, asymOp_not_comm_Rex, ?_⟩
  intro hEq
  have htr : trE (projE ∘L asymOp) = 1 := by
    let b := stdOrthonormalBasis ℝ (ES 16 2)
    unfold trE
    rw [LinearMap.trace_eq_sum_inner (projE ∘L asymOp).toLinearMap b]
    have hterm : ∀ k, ⟪b k, (projE ∘L asymOp).toLinearMap (b k)⟫ =
        ⟪e0Ex, b k⟫ * ⟪b k, e0Ex⟫ := fun k => by
      have hpe : projE e0Ex = e0Ex := projE_e0
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, asymOp,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, hpe,
        real_inner_smul_right]
    simp_rw [hterm]
    rw [b.sum_inner_mul_inner e0Ex e0Ex, e0Ex_inner_self]
  have h1 := congrArg (fun T : ES 16 2 →L[ℝ] ES 16 2 => ⟪e0Ex, T e0Ex⟫) hEq
  rw [htr] at h1
  have hpe : projE e0Ex = e0Ex := projE_e0
  have hae : asymOp e0Ex = e0Ex := by
    simp only [asymOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      e0Ex_inner_self, one_smul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hpe, hae,
    real_inner_smul_right, e0Ex_inner_self] at h1
  linarith

end U11N17

end
