import U11N11_Iface

/-!
# Logarithmic derivative of the acceptance probability

Given the derivative identity `I_DerivF E` for the acceptance probability `E.Fμ` of a slot
experiment `E`, the logarithmic derivative of `E.lnF = Real.log ∘ E.Fμ` equals
`trE (E.Ei ∘L gammaOp E μ)` everywhere, and in particular on the slot segment `[0, h]`.

For the constant-acceptance experiment `exExp`, both `E.lnF` and `trE (E.Ei ∘L gammaOp E μ)` vanish
identically. For the non-constant experiment `exExpNonConst`, an explicit evaluation of `Fμ` shows
that the sign-flipped derivative `-trE (E.Ei ∘L gammaOp E μ)` fails at `μ = 0`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace

namespace U11N11

variable {n N : ℕ}

/-- Pointwise logarithmic derivative of the acceptance probability:
`d/dμ ln F(μ) = tr(E_i Γ_μ)`. -/
theorem hasDerivAt_lnF (E : Exp n N) (hD : I_DerivF E) (μ : ℝ) :
    HasDerivAt E.lnF (trE (E.Ei ∘L gammaOp E μ)) μ := by
  have hFpos : 0 < E.Fμ μ := by linarith [E.Fμ_ge_half μ]
  have hFne : E.Fμ μ ≠ 0 := hFpos.ne'
  have hlog : HasDerivAt E.lnF ((E.Fμ μ * Eτ E μ - EΦτ E μ) / E.Fμ μ) μ :=
    (hD μ).log hFne
  refine hlog.congr_deriv ?_
  rw [tr_Ei_Gamma, sub_div, mul_div_cancel_left₀ _ hFne]

/-- Logarithmic derivative of `E.lnF` on the slot segment `[0, h]`:
`HasDerivWithinAt E.lnF (trE (E.Ei ∘L gammaOp E μ)) (Icc 0 (hh N)) μ` for all `μ ∈ [0, h]`. -/
theorem lnF_deriv (E : Exp n N) (hD : I_DerivF E) :
    ∀ μ ∈ Icc 0 (hh N), HasDerivWithinAt E.lnF (trE (E.Ei ∘L gammaOp E μ)) (Icc 0 (hh N)) μ :=
  fun μ _ => (hasDerivAt_lnF E hD μ).hasDerivWithinAt

/-! ### Constant-acceptance instance (`exExp`) -/

/-- For the constant-acceptance experiment `exExp`, the acceptance probability is identically `1`. -/
theorem exExp_Fμ_eq_one (μ : ℝ) : exExp.Fμ μ = 1 := by
  unfold Exp.Fμ
  have hnum : exExp.Fnum μ = exExp.Fden μ := by
    unfold Exp.Fnum Exp.Fden
    simp [exExp]
  rw [hnum, div_self (exExp.Fden_pos μ).ne']

/-- For `exExp`, `exExp.lnF` vanishes identically. -/
theorem exExp_lnF_eq_zero (μ : ℝ) : exExp.lnF μ = 0 := by
  unfold Exp.lnF
  rw [exExp_Fμ_eq_one, Real.log_one]

/-- For `exExp`, the slot trace `trE (exExp.Ei ∘L gammaOp exExp μ)` vanishes identically. -/
theorem exExp_tr_eq_zero (μ : ℝ) : trE (exExp.Ei ∘L gammaOp exExp μ) = 0 :=
  gamma_const_tr_zero exExp μ 1 (fun _ => rfl)

/-- For `exExp`, the derivative hypothesis `I_DerivF exExp` holds with both sides equal to `0`. -/
theorem exExp_DerivF : I_DerivF exExp := by
  intro μ
  have hF : exExp.Fμ = fun _ => (1 : ℝ) := funext exExp_Fμ_eq_one
  have hE : exExp.Fμ μ * Eτ exExp μ - EΦτ exExp μ = 0 := by
    rw [exExp_Fμ_eq_one, one_mul]
    unfold Eτ EΦτ
    simp [exExp]
  rw [hE, hF]
  exact hasDerivAt_const μ (1 : ℝ)

/-- Non-vacuity of `lnF_deriv`: on the concrete experiment `exExp`, `I_DerivF` holds, `lnF_deriv`
applies on `[0, h]`, and both `lnF` and its derivative `tr(E_i Γ_μ)` vanish identically. -/
theorem lnF_deriv_nonvac :
    ∃ E : Exp 16 2,
      I_DerivF E ∧
      (∀ μ ∈ Icc 0 (hh 2),
        HasDerivWithinAt E.lnF (trE (E.Ei ∘L gammaOp E μ)) (Icc 0 (hh 2)) μ) ∧
      (∀ μ, E.lnF μ = 0) ∧
      (∀ μ, trE (E.Ei ∘L gammaOp E μ) = 0) :=
  ⟨exExp, exExp_DerivF, lnF_deriv exExp exExp_DerivF, exExp_lnF_eq_zero, exExp_tr_eq_zero⟩

/-! ### Sign-flipped derivative fails on `exExpNonConst` -/

private lemma projE_toES_eq (v : VS 16) (r : RN 2) :
    projE (toES 16 2 (v, r)) = toES 16 2 (0, r) := by
  have hsplit : toES 16 2 (v, r) = toES 16 2 (v, 0) + toES 16 2 (0, r) := by
    change toESL 16 2 (v, r) = toESL 16 2 (v, 0) + toESL 16 2 (0, r)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hm : toES 16 2 (0, r) ∈ plane 16 2 := (mem_plane_iff _).2 rfl
  rw [hsplit, map_add, projE_noise_V v, zero_add]
  exact Submodule.starProjection_eq_self_iff.2 hm

private lemma wt_exExpNonConst_eq (μ : ℝ) (y : Fin 1 → VS 16 × RN 2) :
    wt exExpNonConst.Ei μ y =
      Real.exp (-π * ‖(y 0).1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2) := by
  unfold wt
  rw [Fin.sum_univ_one]
  change Real.exp (-π * ‖Mμ projE μ (toES 16 2 ((y 0).1, (y 0).2))‖ ^ 2) = _
  rw [norm_Mμ_sq projE_sa projE_idem μ (toES 16 2 ((y 0).1, (y 0).2)), projE_toES_eq]
  have hsub :
      toES 16 2 ((y 0).1, (y 0).2) - toES 16 2 (0, (y 0).2) = toES 16 2 ((y 0).1, 0) := by
    change toESL 16 2 ((y 0).1, (y 0).2) - toESL 16 2 (0, (y 0).2) = toESL 16 2 ((y 0).1, 0)
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  rw [hsub]
  simp only [norm_toES_sq, norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma integral_νm_one_eq (g : VS 16 × RN 2 → ℝ) :
    ∫ y : Fin 1 → VS 16 × RN 2, g (y 0) ∂(νm bEx 2 1) =
      ∫ p : VS 16 × RN 2, g p ∂(ν1 bEx 2) := by
  have : SigmaFinite (ν1 bEx 2) := sigmaFinite_ν1 bEx_li
  simpa [νm] using integral_fintype_prod_eq_pow (ι := Fin 1) g (μ := ν1 bEx 2)

/-- Closed-form evaluation of the acceptance probability of `exExpNonConst`:
`exExpNonConst.Fμ μ = 1 - 1 / (2 * (exp (2 * μ) + 1))`. -/
theorem exExpNonConst_Fμ_eq (μ : ℝ) :
    exExpNonConst.Fμ μ = 1 - 1 / (2 * (Real.exp (2 * μ) + 1)) := by
  have : SigmaFinite (νY bEx) := sigmaFinite_νY bEx_li
  set IY : ℝ := ∫ v : VS 16, Real.exp (-π * ‖v‖ ^ 2) ∂(νY bEx)
  have hIY_pos : 0 < IY :=
    lt_of_lt_of_le zero_lt_one (integral_gauss_νY_ge_one bEx_li Real.pi_pos)
  have hFden : exExpNonConst.Fden μ = IY * Real.exp (2 * μ) := by
    unfold Exp.Fden
    change ∫ y : Fin 1 → VS 16 × RN 2, wt exExpNonConst.Ei μ y ∂(νm bEx 2 1) = _
    simp_rw [wt_exExpNonConst_eq μ]
    rw [integral_νm_one_eq (fun p : VS 16 × RN 2 =>
      Real.exp (-π * ‖p.1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖p.2‖ ^ 2))]
    rw [ν1, integral_prod_mul (fun v : VS 16 => Real.exp (-π * ‖v‖ ^ 2))
      (fun r : RN 2 => Real.exp (-(π * Real.exp (-2 * μ)) * ‖r‖ ^ 2))]
    rw [integral_gauss_RN (N := 2) (π * Real.exp (-2 * μ))]
    have hdiv : π / (π * Real.exp (-2 * μ)) = Real.exp (2 * μ) := by
      rw [div_mul_eq_div_div, div_self Real.pi_pos.ne', one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [hdiv, Real.sq_sqrt (Real.exp_pos _).le]
  have hFnum :
      exExpNonConst.Fnum μ =
        IY * (Real.exp (2 * μ) - (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * μ)))) := by
    unfold Exp.Fnum
    change ∫ y : Fin 1 → VS 16 × RN 2,
      phiNonConst y * wt exExpNonConst.Ei μ y ∂(νm bEx 2 1) = _
    have hpt : ∀ y : Fin 1 → VS 16 × RN 2,
        phiNonConst y * wt exExpNonConst.Ei μ y =
          Real.exp (-π * ‖(y 0).1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2) -
            (1 / 2 : ℝ) * (Real.exp (-π * ‖(y 0).1‖ ^ 2) *
              Real.exp (-(π * (1 + Real.exp (-2 * μ))) * ‖(y 0).2‖ ^ 2)) := by
      intro y
      rw [phiNonConst, wt_exExpNonConst_eq μ y]
      have hexp :
          Real.exp (-π * ‖(y 0).2‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2) =
            Real.exp (-(π * (1 + Real.exp (-2 * μ))) * ‖(y 0).2‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 - (1 / 2 : ℝ) * Real.exp (-π * ‖(y 0).2‖ ^ 2)) *
              (Real.exp (-π * ‖(y 0).1‖ ^ 2) *
                Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2))
          = Real.exp (-π * ‖(y 0).1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2) -
              (1 / 2 : ℝ) * (Real.exp (-π * ‖(y 0).1‖ ^ 2) *
                (Real.exp (-π * ‖(y 0).2‖ ^ 2) *
                  Real.exp (-(π * Real.exp (-2 * μ)) * ‖(y 0).2‖ ^ 2))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpt]
    rw [integral_νm_one_eq (fun p : VS 16 × RN 2 =>
      Real.exp (-π * ‖p.1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖p.2‖ ^ 2) -
        (1 / 2 : ℝ) * (Real.exp (-π * ‖p.1‖ ^ 2) *
          Real.exp (-(π * (1 + Real.exp (-2 * μ))) * ‖p.2‖ ^ 2)))]
    have h1_int : Integrable (fun p : VS 16 × RN 2 =>
        Real.exp (-π * ‖p.1‖ ^ 2) * Real.exp (-(π * Real.exp (-2 * μ)) * ‖p.2‖ ^ 2))
        (ν1 bEx 2) :=
      (integrable_gauss_νY bEx_li Real.pi_pos).mul_prod
        (integrable_gauss_RN (N := 2) (by positivity))
    have h2_int : Integrable (fun p : VS 16 × RN 2 =>
        (1 / 2 : ℝ) * (Real.exp (-π * ‖p.1‖ ^ 2) *
          Real.exp (-(π * (1 + Real.exp (-2 * μ))) * ‖p.2‖ ^ 2))) (ν1 bEx 2) :=
      ((integrable_gauss_νY bEx_li Real.pi_pos).mul_prod
        (integrable_gauss_RN (N := 2) (by positivity))).const_mul (1 / 2 : ℝ)
    rw [integral_sub h1_int h2_int, integral_const_mul]
    rw [ν1, integral_prod_mul (fun v : VS 16 => Real.exp (-π * ‖v‖ ^ 2))
        (fun r : RN 2 => Real.exp (-(π * Real.exp (-2 * μ)) * ‖r‖ ^ 2)),
      integral_prod_mul (fun v : VS 16 => Real.exp (-π * ‖v‖ ^ 2))
        (fun r : RN 2 => Real.exp (-(π * (1 + Real.exp (-2 * μ))) * ‖r‖ ^ 2))]
    rw [integral_gauss_RN (N := 2) (π * Real.exp (-2 * μ)),
      integral_gauss_RN (N := 2) (π * (1 + Real.exp (-2 * μ)))]
    have hdiv1 : π / (π * Real.exp (-2 * μ)) = Real.exp (2 * μ) := by
      rw [div_mul_eq_div_div, div_self Real.pi_pos.ne', one_div, ← Real.exp_neg]
      congr 1
      ring
    have hdiv2 : π / (π * (1 + Real.exp (-2 * μ))) = 1 / (1 + Real.exp (-2 * μ)) := by
      rw [div_mul_eq_div_div, div_self Real.pi_pos.ne']
    rw [hdiv1, hdiv2, Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (by positivity)]
    ring
  rw [Exp.Fμ, hFnum, hFden]
  have hprod : Real.exp (2 * μ) * (1 + Real.exp (-2 * μ)) = Real.exp (2 * μ) + 1 := by
    rw [mul_add, mul_one, ← Real.exp_add]
    simp
  have hpos1 : (0 : ℝ) < Real.exp (2 * μ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < 1 + Real.exp (-2 * μ) := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp (2 * μ) := Real.exp_pos _
  rw [← hprod]
  field_simp [hIY_pos.ne', hexp_pos.ne', hpos2.ne']

/-- The derivative of `exExpNonConst.lnF` at `μ = 0` equals `1 / 3`. -/
theorem exExpNonConst_hasDerivAt_lnF_zero :
    HasDerivAt exExpNonConst.lnF (1 / 3 : ℝ) 0 := by
  have hfn : exExpNonConst.lnF = fun μ => Real.log (1 - 1 / (2 * (Real.exp (2 * μ) + 1))) :=
    funext fun μ => by unfold Exp.lnF; rw [exExpNonConst_Fμ_eq]
  rw [hfn]
  have h1 : HasDerivAt (fun μ : ℝ => 2 * μ) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun μ : ℝ => Real.exp (2 * μ) + 1) (Real.exp (2 * 0) * 2) 0 :=
    (h1.exp).add_const 1
  have h3 : HasDerivAt (fun μ : ℝ => 2 * (Real.exp (2 * μ) + 1)) (2 * (Real.exp (2 * 0) * 2)) 0 :=
    h2.const_mul 2
  have h4 : HasDerivAt (fun μ : ℝ => 1 / (2 * (Real.exp (2 * μ) + 1))) (-(1 / 4 : ℝ)) 0 := by
    have hdiv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h3 (by positivity)
    exact hdiv.congr_deriv (by simp only [mul_zero, Real.exp_zero]; norm_num)
  have h5 : HasDerivAt (fun μ : ℝ => 1 - 1 / (2 * (Real.exp (2 * μ) + 1))) (1 / 4 : ℝ) 0 := by
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h4
    exact hsub.congr_deriv (by norm_num)
  have h6 := h5.log (by simp only [mul_zero, Real.exp_zero]; norm_num)
  exact h6.congr_deriv (by simp only [mul_zero, Real.exp_zero]; norm_num)

/-- The sign-flipped derivative statement fails at `μ = 0` for `exExpNonConst`:
`exExpNonConst.lnF` has derivative `1 / 3 > 0` at `0`, while `-tr(E_i Γ_0) < 0`. -/
theorem lnF_deriv_sign_flip_fails_at_zero :
    ¬ HasDerivWithinAt exExpNonConst.lnF
        (-trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0)) (Icc 0 (hh 2)) 0 := by
  intro hneg
  have hpos_h : 0 < hh 2 := by linarith [U11G.hh2_ge]
  have hu : UniqueDiffWithinAt ℝ (Icc 0 (hh 2)) 0 :=
    uniqueDiffOn_Icc hpos_h 0 (left_mem_Icc.2 hpos_h.le)
  have htrue : HasDerivWithinAt exExpNonConst.lnF (1 / 3 : ℝ) (Icc 0 (hh 2)) 0 :=
    exExpNonConst_hasDerivAt_lnF_zero.hasDerivWithinAt
  have heq : -trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0) = 1 / 3 :=
    hu.eq_deriv (Icc 0 (hh 2)) hneg htrue
  linarith [tr_Ei_gamma_exExpNonConst_pos]

/-- The sign-flipped version of `lnF_deriv` is false on `[0, h]` for `exExpNonConst`. -/
theorem lnF_deriv_sign_flip_fails :
    ¬ ∀ μ ∈ Icc 0 (hh 2),
        HasDerivWithinAt exExpNonConst.lnF
          (-trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst μ)) (Icc 0 (hh 2)) μ := by
  intro hall
  have hpos_h : 0 < hh 2 := by linarith [U11G.hh2_ge]
  exact lnF_deriv_sign_flip_fails_at_zero (hall 0 (left_mem_Icc.2 hpos_h.le))

end U11N11

end
