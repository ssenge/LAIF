import U11M6d_Gamma

/-!
# The operator `Gamma`: symmetry, continuity, trace identity, and constant-acceptance case

Main results for the second-moment difference operator `gammaOp E μ : ES n N →L[ℝ] ES n N` of a
slot experiment `E : Exp n N`:

* Self-adjointness: `gamma_sa : IsSelfAdjoint (gammaOp E μ)`.
* Norm continuity in `μ`: `gammaOp_continuous : Continuous (gammaOp E)` and
  `gamma_cont : ContinuousOn (gammaOp E) (Set.Icc 0 (hh N))`.
* Trace identity: `tr_Ei_Gamma : trE (E.Ei ∘L gammaOp E μ) = Eτ E μ - EΦτ E μ / E.Fμ μ`, where
  `tau` carries the factor `-2π`.
* Constant acceptance: if `E.Φ0` is constant then `gammaOp E μ = 0` (`gamma_const`) and
  `trE (E.Ei ∘L gammaOp E μ) = 0` (`gamma_const_tr_zero`).

Concrete instances for every main statement are given using a non-constant experiment
`exExpNonConst : Exp 16 2` (for which `0 < trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0)` and
`gammaOp exExpNonConst 0 ≠ 0`) and the constant experiment `exExp : Exp 16 2`. The non-constant
experiment also shows that the constancy hypothesis of `gamma_const` cannot be dropped.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace ENNReal

namespace U11M6

variable {n N : ℕ}

/-! ### Self-adjointness -/

/-- The second-moment difference operator `gammaOp E μ` is self-adjoint. -/
theorem gamma_sa (E : Exp n N) (μ : ℝ) : IsSelfAdjoint (gammaOp E μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro w y
  simp only [ContinuousLinearMap.coe_coe]
  rw [← real_inner_comm (gammaOp E μ w) y, inner_gammaOp, inner_gammaOp]
  exact Bform_symm E μ w y

/-! ### Continuity in `μ` -/

private lemma clm_eq_sum_basis (T : ES n N →L[ℝ] ES n N) :
    T = ∑ j, ∑ k,
      ⟪stdOrthonormalBasis ℝ (ES n N) k, T (stdOrthonormalBasis ℝ (ES n N) j)⟫ •
        (innerSL ℝ (stdOrthonormalBasis ℝ (ES n N) j)).smulRight
          (stdOrthonormalBasis ℝ (ES n N) k) := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  ext w
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ∀ j, ∑ k, ⟪b k, T (b j)⟫ • ⟪b j, w⟫ • b k = ⟪b j, w⟫ • T (b j) := fun j => by
    calc ∑ k, ⟪b k, T (b j)⟫ • ⟪b j, w⟫ • b k
        = ∑ k, ⟪b j, w⟫ • (⟪b k, T (b j)⟫ • b k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul, smul_smul, mul_comm]
      _ = ⟪b j, w⟫ • ∑ k, ⟪b k, T (b j)⟫ • b k := by rw [← Finset.smul_sum]
      _ = ⟪b j, w⟫ • T (b j) := by rw [b.sum_repr' (T (b j))]
  calc T w = T (∑ j, ⟪b j, w⟫ • b j) := by rw [b.sum_repr' w]
    _ = ∑ j, ⟪b j, w⟫ • T (b j) := by simp only [map_sum, map_smul]
    _ = ∑ j, ∑ k, ⟪b k, T (b j)⟫ • ⟪b j, w⟫ • b k :=
        Finset.sum_congr rfl fun j _ => (h1 j).symm

/-- The map `μ ↦ gammaOp E μ` is norm continuous on `ℝ`. -/
theorem gammaOp_continuous (E : Exp n N) : Continuous (gammaOp E) := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  have heq : gammaOp E = fun μ =>
      ∑ j, ∑ k, Bform E μ (b j) (b k) • (innerSL ℝ (b j)).smulRight (b k) := by
    funext μ
    rw [clm_eq_sum_basis (gammaOp E μ)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [inner_gammaOp]
  rw [heq]
  exact continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ =>
      (continuous_Bform E (b j) (b k)).smul continuous_const

/-- Continuity of `gammaOp E` on the segment `[0, hh N]`. -/
theorem gamma_cont (E : Exp n N) : ContinuousOn (gammaOp E) (Set.Icc 0 (hh N)) :=
  (gammaOp_continuous E).continuousOn

/-! ### Trace identity -/

/-- Trace identity relating `trE (E.Ei ∘L gammaOp E μ)` to the expectations `Eτ E μ` and
`EΦτ E μ`: since `tau` carries the factor `-2π`,
`trE (E.Ei ∘L gammaOp E μ) = Eτ E μ - EΦτ E μ / E.Fμ μ`. -/
theorem tr_Ei_Gamma (E : Exp n N) (μ : ℝ) :
    trE (E.Ei ∘L gammaOp E μ) = Eτ E μ - EΦτ E μ / E.Fμ μ := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  have hsym : LinearMap.IsSymmetric E.Ei.toLinearMap :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp E.Ei_sa
  have hparseval : ∀ x : ES n N, ∑ k, ⟪x, b k⟫ * ⟪x, E.Ei (b k)⟫ = ⟪x, E.Ei x⟫ := by
    intro x
    have hk : ∀ k, ⟪x, E.Ei (b k)⟫ = ⟪b k, E.Ei x⟫ := fun k => by
      rw [← real_inner_comm (b k) (E.Ei x)]
      simpa using (hsym x (b k)).symm
    simp_rw [hk]
    exact b.sum_inner_mul_inner x (E.Ei x)
  have htr : trE (E.Ei ∘L gammaOp E μ) = ∑ k, Bform E μ (b k) (E.Ei (b k)) := by
    unfold trE
    rw [LinearMap.trace_eq_sum_inner (E.Ei ∘L gammaOp E μ).toLinearMap b]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    have h1 : ⟪b k, E.Ei (gammaOp E μ (b k))⟫ = ⟪E.Ei (b k), gammaOp E μ (b k)⟫ := by
      simpa using (hsym (b k) (gammaOp E μ (b k))).symm
    rw [h1, inner_gammaOp]
  set S₁ : ℝ := ∑ k, ∫ u, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
      ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u ∂(νm E.b N E.m)
  set S₂ : ℝ := ∑ k, ∫ u, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
      ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u ∂(νm E.b N E.m)
  have htrS : trE (E.Ei ∘L gammaOp E μ) = 2 * π * (S₁ / E.Fnum μ - S₂ / E.Fden μ) := by
    rw [htr]
    simp only [Bform, S₁, S₂]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hS₁ : ∫ u, E.Φ0 u * tau E.Ei μ u * wt E.Ei μ u ∂(νm E.b N E.m) = (-2 * π) * S₁ := by
    have hsum : S₁ = ∫ u, ∑ k, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u ∂(νm E.b N E.m) :=
      (integral_finsetSum Finset.univ fun k _ =>
        integrable_quad_Φ0 E μ (b k) (E.Ei (b k))).symm
    rw [hsum, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hpt : ∑ k, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u =
        E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (Mμ E.Ei μ (toES n N (u i)))⟫) *
          wt E.Ei μ u := by
      calc ∑ k, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u
          = (∑ k, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫)) * wt E.Ei μ u := by
                rw [Finset.sum_mul]
        _ = (E.Φ0 u * ∑ k, ∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u := by
                rw [← Finset.mul_sum]
        _ = (E.Φ0 u * ∑ i, ∑ k, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u := by
                rw [Finset.sum_comm]
        _ = E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (Mμ E.Ei μ (toES n N (u i)))⟫) *
              wt E.Ei μ u := by
                simp_rw [hparseval]
    dsimp only
    rw [hpt, tau]
    ring
  have hS₂ : ∫ u, tau E.Ei μ u * wt E.Ei μ u ∂(νm E.b N E.m) = (-2 * π) * S₂ := by
    have hsum : S₂ = ∫ u, ∑ k, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u ∂(νm E.b N E.m) :=
      (integral_finsetSum Finset.univ fun k _ =>
        integrable_quad E μ (b k) (E.Ei (b k))).symm
    rw [hsum, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hpt : ∑ k, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u =
        (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (Mμ E.Ei μ (toES n N (u i)))⟫) *
          wt E.Ei μ u := by
      calc ∑ k, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u
          = (∑ k, ∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u := by
                rw [Finset.sum_mul]
        _ = (∑ i, ∑ k, ⟪Mμ E.Ei μ (toES n N (u i)), b k⟫ *
              ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (b k)⟫) * wt E.Ei μ u := by
                rw [Finset.sum_comm]
        _ = (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), E.Ei (Mμ E.Ei μ (toES n N (u i)))⟫) *
              wt E.Ei μ u := by
                simp_rw [hparseval]
    dsimp only
    rw [hpt, tau]
    ring
  rw [htrS, Eτ, EΦτ, Exp.Fμ, hS₁, hS₂]
  have hden : E.Fden μ ≠ 0 := (E.Fden_pos μ).ne'
  have hnum : E.Fnum μ ≠ 0 := (E.Fnum_pos μ).ne'
  field_simp
  ring

/-! ### Constant acceptance function -/

/-- If the acceptance function `E.Φ0` is constant, then the second-moment difference operator
`gammaOp E μ` vanishes identically. -/
theorem gamma_const (E : Exp n N) (μ : ℝ) (c : ℝ) (hΦ : ∀ y, E.Φ0 y = c) :
    gammaOp E μ = 0 := by
  have hc_pos : 0 < c := by
    have h0 := (E.Φ0_bd 0).1
    rw [hΦ 0] at h0
    linarith
  have hden_pos : 0 < E.Fden μ := E.Fden_pos μ
  have hFnum : E.Fnum μ = c * E.Fden μ := by
    unfold Exp.Fnum Exp.Fden
    simp_rw [hΦ]
    exact integral_const_mul c (wt E.Ei μ)
  ext w
  refine ext_inner_left ℝ fun y => ?_
  rw [zero_apply, inner_zero_right, inner_gammaOp]
  unfold Bform
  have hnum : (∫ u, E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m)) =
      c * ∫ u, (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
        ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u ∂(νm E.b N E.m) := by
    have heq : (fun u : Fin E.m → VS n × RN N =>
        E.Φ0 u * (∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u) =
        fun u => c * ((∑ i, ⟪Mμ E.Ei μ (toES n N (u i)), w⟫ *
          ⟪Mμ E.Ei μ (toES n N (u i)), y⟫) * wt E.Ei μ u) := by
      funext u
      rw [hΦ u]
      ring
    rw [heq]
    exact integral_const_mul c _
  rw [hnum, hFnum]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hden_ne : E.Fden μ ≠ 0 := hden_pos.ne'
  field_simp
  ring

/-- Constant acceptance yields zero slot trace `trE (E.Ei ∘L gammaOp E μ) = 0`. -/
theorem gamma_const_tr_zero (E : Exp n N) (μ : ℝ) (c : ℝ) (hΦ : ∀ y, E.Φ0 y = c) :
    trE (E.Ei ∘L gammaOp E μ) = 0 := by
  rw [gamma_const E μ c hΦ, ContinuousLinearMap.comp_zero]
  unfold trE
  simp

/-! ### Non-constant concrete experiment and strict positivity of `tr(E_i Γ_0)` -/

/-- A smooth radial non-constant acceptance function `1 - (1/2) exp (-π ‖e‖²)` taking values in
`[1/2, 1]`. -/
def phiNonConst (y : Fin 1 → VS 16 × RN 2) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.exp (-π * ‖(y 0).2‖ ^ 2)

private lemma continuous_phiNonConst : Continuous phiNonConst := by
  unfold phiNonConst
  exact continuous_const.sub
    (continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (((continuous_snd.comp (continuous_apply 0)).norm).pow 2))))

/-- Concrete experiment on `V = R^16`, `R^2` with the non-constant radial acceptance function
`phiNonConst`. -/
def exExpNonConst : Exp 16 2 where
  m := 1
  b := bEx
  hb := bEx_li
  Φ0 := phiNonConst
  Φ0_meas := continuous_phiNonConst.measurable
  Φ0_bd := fun y => by
    unfold phiNonConst
    have hpos : 0 < Real.exp (-π * ‖(y 0).2‖ ^ 2) := Real.exp_pos _
    have hle1 : Real.exp (-π * ‖(y 0).2‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg ‖(y 0).2‖])
    constructor <;> linarith
  Λ0 := exExp.Λ0
  Λ0_lat := exExp.Λ0_lat
  Λ0_le := exExp.Λ0_le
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
  u0 := exExp.u0
  spanX := exExp.spanX
  Smooth := exExp.Smooth
  lnF0 := exExp.lnF0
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
  hRY := exExp.hRY
  Φ0_rot := Filter.Eventually.of_forall fun y => by
    unfold phiNonConst
    change 1 - (1 / 2 : ℝ) * Real.exp (-π * ‖rotK 2 hk2 (y 0).2‖ ^ 2) =
      1 - (1 / 2 : ℝ) * Real.exp (-π * ‖(y 0).2‖ ^ 2)
    rw [rotK_norm 2 hk2 (y 0).2]
  ipm := exExp.ipm
  σ0 := exExp.σ0
  hσ0 := exExp.hσ0
  X := exExp.X
  hX := exExp.hX
  hΛ := exExp.hΛ

private lemma νY_bEx_zero : νY bEx {(0 : VS 16)} = 1 := by
  rw [νY, Measure.sum_apply _ (measurableSet_singleton _)]
  have hinj := latPt_injective bEx_li
  have hlat0 : latPt bEx 0 = 0 := by simp [latPt]
  have hterm : ∀ z : Fin 16 → ℤ,
      Measure.dirac (latPt bEx z) {(0 : VS 16)} = if z = 0 then (1 : ℝ≥0∞) else 0 := by
    intro z
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hz : z = 0
    · subst hz; simp [hlat0]
    · have hne : latPt bEx z ≠ 0 := fun h => hz (hinj (h.trans hlat0.symm))
      simp [hz, hne]
  simp [hterm]

private lemma integral_pos_of_continuous_nonneg {f : (Fin 1 → VS 16 × RN 2) → ℝ}
    (hcont : Continuous f) (hnn : ∀ y, 0 ≤ f y) (hint : Integrable f (νm bEx 2 1))
    (r₀ : RN 2) (hpos : 0 < f (fun _ => (0, r₀))) :
    0 < ∫ y, f y ∂(νm bEx 2 1) := by
  have : SigmaFinite (νY bEx) := sigmaFinite_νY bEx_li
  have : SigmaFinite (ν1 bEx 2) := sigmaFinite_ν1 bEx_li
  let g : RN 2 → ℝ := fun r => f (fun _ => (0, r))
  have hg_cont : Continuous g :=
    hcont.comp (continuous_pi fun _ => continuous_const.prodMk continuous_id)
  have hopen : IsOpen {r : RN 2 | g r₀ / 2 < g r} :=
    isOpen_lt continuous_const hg_cont
  have hmem : r₀ ∈ {r : RN 2 | g r₀ / 2 < g r} := by
    show g r₀ / 2 < g r₀
    linarith
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen r₀ hmem
  let S : Set (Fin 1 → VS 16 × RN 2) :=
    Set.univ.pi fun _ => ({(0 : VS 16)} : Set (VS 16)) ×ˢ Metric.ball r₀ δ
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ => (measurableSet_singleton (0 : VS 16)).prod measurableSet_ball
  have hS_vol : νm bEx 2 1 S = volume (Metric.ball r₀ δ) := by
    rw [νm, Measure.pi_pi, Fin.prod_univ_one, ν1, Measure.prod_prod, νY_bEx_zero, one_mul]
  have hS_pos : 0 < νm bEx 2 1 S := by
    rw [hS_vol]
    exact Metric.measure_ball_pos (volume : Measure (RN 2)) r₀ hδ
  have hS_lt_top : νm bEx 2 1 S < ⊤ := by
    rw [hS_vol]
    exact MeasureTheory.measure_ball_lt_top
  have hind_int : Integrable (S.indicator fun _ => g r₀ / 2) (νm bEx 2 1) := by
    rw [integrable_indicator_iff hS_meas]
    exact integrableOn_const hS_lt_top.ne
  have hle : ∀ y, S.indicator (fun _ => g r₀ / 2) y ≤ f y := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hy0 : y 0 ∈ ({(0 : VS 16)} : Set (VS 16)) ×ˢ Metric.ball r₀ δ := hy 0 (Set.mem_univ 0)
      have hv : (y 0).1 = 0 := Set.mem_singleton_iff.1 hy0.1
      have hr : (y 0).2 ∈ Metric.ball r₀ δ := hy0.2
      have hyeq : y = fun _ => (0, (y 0).2) := by
        funext i
        rw [Fin.eq_zero i]
        exact Prod.ext hv rfl
      rw [hyeq]
      exact (hsub hr).le
    · rw [Set.indicator_of_notMem hy]
      exact hnn y
  have hmono := integral_mono hind_int hint hle
  rw [integral_indicator_const (g r₀ / 2) hS_meas, smul_eq_mul, measureReal_def] at hmono
  have hreal_pos : 0 < (νm bEx 2 1 S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne
  have hprod_pos : 0 < (νm bEx 2 1 S).toReal * (g r₀ / 2) := mul_pos hreal_pos (half_pos hpos)
  exact lt_of_lt_of_le hprod_pos hmono

private lemma projE_toES (v : VS 16) (r : RN 2) :
    projE (toES 16 2 (v, r)) = toES 16 2 (0, r) := by
  have hsplit : toES 16 2 (v, r) = toES 16 2 (v, 0) + toES 16 2 (0, r) := by
    change toESL 16 2 (v, r) = toESL 16 2 (v, 0) + toESL 16 2 (0, r)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hm : toES 16 2 (0, r) ∈ plane 16 2 := (mem_plane_iff _).2 rfl
  rw [hsplit, map_add, projE_noise_V v, zero_add]
  exact Submodule.starProjection_eq_self_iff.2 hm

private lemma tau_exExpNonConst_zero (y : Fin 1 → VS 16 × RN 2) :
    tau exExpNonConst.Ei 0 y = (-2 * π) * ‖(y 0).2‖ ^ 2 := by
  unfold tau
  rw [Fin.sum_univ_one, Mμ_zero, one_apply_eq_self]
  change -2 * π * ⟪toES 16 2 ((y 0).1, (y 0).2), projE (toES 16 2 ((y 0).1, (y 0).2))⟫ =
    (-2 * π) * ‖(y 0).2‖ ^ 2
  rw [projE_toES, inner_toES, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]

/-- For the non-constant experiment `exExpNonConst`, the slot trace `trE (E_i ∘L Γ_0)` is strictly
positive. -/
theorem tr_Ei_gamma_exExpNonConst_pos :
    0 < trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0) := by
  let q : (Fin 1 → VS 16 × RN 2) → ℝ := fun y => ‖(y 0).2‖ ^ 2
  have hq_cont : Continuous q := ((continuous_snd.comp (continuous_apply 0)).norm).pow 2
  have hwt_cont : Continuous (wt exExpNonConst.Ei 0 : (Fin 1 → VS 16 × RN 2) → ℝ) := by
    unfold wt
    simp_rw [← toESL_apply]
    exact Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_finsetSum _ fun i _ =>
          ((((Mμ exExpNonConst.Ei 0).continuous.comp (toESL 16 2).continuous).comp
            (continuous_apply i)).norm).pow 2))
  have h2pi_ne : (-2 * π : ℝ) ≠ 0 := by linarith [Real.pi_pos]
  have hq_int : Integrable (fun y => q y * wt exExpNonConst.Ei 0 y) (νm bEx 2 1) := by
    have h1 : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
        (-2 * π)⁻¹ * (tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y)) (νm bEx 2 1) :=
      (integrable_tau_wt exExpNonConst 0).const_mul (-2 * π)⁻¹
    refine h1.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [tau_exExpNonConst_zero]
    simp only [q]
    calc (-2 * π)⁻¹ * ((-2 * π) * ‖(y 0).2‖ ^ 2 * wt exExpNonConst.Ei 0 y)
        = ((-2 * π)⁻¹ * (-2 * π)) * (‖(y 0).2‖ ^ 2 * wt exExpNonConst.Ei 0 y) := by ring
      _ = ‖(y 0).2‖ ^ 2 * wt exExpNonConst.Ei 0 y := by rw [inv_mul_cancel₀ h2pi_ne, one_mul]
  have hΦq_int :
      Integrable (fun y => phiNonConst y * q y * wt exExpNonConst.Ei 0 y) (νm bEx 2 1) := by
    have h1 : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
        (-2 * π)⁻¹ * (phiNonConst y * tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y))
        (νm bEx 2 1) :=
      (integrable_Φ0_tau_wt exExpNonConst 0).const_mul (-2 * π)⁻¹
    refine h1.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [tau_exExpNonConst_zero]
    simp only [q]
    calc (-2 * π)⁻¹ * (phiNonConst y * ((-2 * π) * ‖(y 0).2‖ ^ 2) * wt exExpNonConst.Ei 0 y)
        = ((-2 * π)⁻¹ * (-2 * π)) *
            (phiNonConst y * ‖(y 0).2‖ ^ 2 * wt exExpNonConst.Ei 0 y) := by ring
      _ = phiNonConst y * ‖(y 0).2‖ ^ 2 * wt exExpNonConst.Ei 0 y := by
          rw [inv_mul_cancel₀ h2pi_ne, one_mul]
  have hq_int_pos : 0 < ∫ y, q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) := by
    refine integral_pos_of_continuous_nonneg (hq_cont.mul hwt_cont)
      (fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hq_int eEx ?_
    have he : ‖eEx‖ = 1 := by simp [eEx]
    have hq1 : q (fun _ => (0, eEx)) = 1 := by simp [q, he]
    rw [hq1, one_mul]
    exact Real.exp_pos _
  have hden_pos : 0 < exExpNonConst.Fden 0 := exExpNonConst.Fden_pos 0
  have hnum_pos : 0 < exExpNonConst.Fnum 0 := exExpNonConst.Fnum_pos 0
  set a : ℝ := (∫ y, q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1)) / exExpNonConst.Fden 0
  have ha_pos : 0 < a := div_pos hq_int_pos hden_pos
  set ca : ℝ := 1 - (1 / 2 : ℝ) * Real.exp (-π * a)
  let h : (Fin 1 → VS 16 × RN 2) → ℝ :=
    fun y => (phiNonConst y - ca) * (q y - a) * wt exExpNonConst.Ei 0 y
  have hh_cont : Continuous h :=
    ((continuous_phiNonConst.sub continuous_const).mul
      (hq_cont.sub continuous_const)).mul hwt_cont
  have hh_nn : ∀ y, 0 ≤ h y := by
    intro y
    have hdiff : phiNonConst y - ca =
        (1 / 2 : ℝ) * (Real.exp (-π * a) - Real.exp (-π * q y)) := by
      change (1 - (1 / 2 : ℝ) * Real.exp (-π * q y)) - (1 - (1 / 2 : ℝ) * Real.exp (-π * a)) = _
      ring
    have hrew : h y = (1 / 2 : ℝ) * ((Real.exp (-π * a) - Real.exp (-π * q y)) * (q y - a)) *
        wt exExpNonConst.Ei 0 y := by
      simp only [h, hdiff]
      ring
    rw [hrew]
    have hprod : 0 ≤ (Real.exp (-π * a) - Real.exp (-π * q y)) * (q y - a) := by
      rcases le_total (q y) a with hle | hle
      · have hexp : Real.exp (-π * a) ≤ Real.exp (-π * q y) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hexp) (sub_nonpos.2 hle)
      · have hexp : Real.exp (-π * q y) ≤ Real.exp (-π * a) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        exact mul_nonneg (sub_nonneg.2 hexp) (sub_nonneg.2 hle)
    exact mul_nonneg (mul_nonneg (by norm_num) hprod) (Real.exp_pos _).le
  have hh_expand : h = fun y =>
      ((phiNonConst y * q y * wt exExpNonConst.Ei 0 y -
        a * (phiNonConst y * wt exExpNonConst.Ei 0 y)) -
        ca * (q y * wt exExpNonConst.Ei 0 y)) +
        (ca * a) * wt exExpNonConst.Ei 0 y := by
    funext y
    simp only [h]
    ring
  have h1_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      phiNonConst y * q y * wt exExpNonConst.Ei 0 y) (νm bEx 2 1) := hΦq_int
  have h2_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      a * (phiNonConst y * wt exExpNonConst.Ei 0 y)) (νm bEx 2 1) :=
    (exExpNonConst.integrable_wt 0).const_mul a
  have h3_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      ca * (q y * wt exExpNonConst.Ei 0 y)) (νm bEx 2 1) :=
    hq_int.const_mul ca
  have h4_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      (ca * a) * wt exExpNonConst.Ei 0 y) (νm bEx 2 1) :=
    (exExpNonConst.integrable_wt_only 0).const_mul (ca * a)
  have h12_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      phiNonConst y * q y * wt exExpNonConst.Ei 0 y -
      a * (phiNonConst y * wt exExpNonConst.Ei 0 y)) (νm bEx 2 1) :=
    h1_int.sub h2_int
  have h123_int : Integrable (fun y : Fin 1 → VS 16 × RN 2 =>
      (phiNonConst y * q y * wt exExpNonConst.Ei 0 y -
       a * (phiNonConst y * wt exExpNonConst.Ei 0 y)) -
      ca * (q y * wt exExpNonConst.Ei 0 y)) (νm bEx 2 1) :=
    h12_int.sub h3_int
  have hh_int : Integrable h (νm bEx 2 1) := by
    rw [hh_expand]
    exact h123_int.add h4_int
  have hh_pos_0 : 0 < h (fun _ => (0, 0)) := by
    have hq0 : q (fun _ => (0, 0)) = 0 := by simp [q]
    have hdiff : phiNonConst (fun _ => (0, 0)) - ca =
        (1 / 2 : ℝ) * (Real.exp (-π * a) - 1) := by
      change (1 - (1 / 2 : ℝ) * Real.exp (-π * ‖(0 : RN 2)‖ ^ 2)) -
        (1 - (1 / 2 : ℝ) * Real.exp (-π * a)) = _
      simp
      ring
    have hexp_lt : Real.exp (-π * a) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, ha_pos])
    have h1 : (phiNonConst (fun _ => (0, 0)) - ca) * (q (fun _ => (0, 0)) - a) > 0 := by
      rw [hdiff, hq0]
      nlinarith
    exact mul_pos h1 (Real.exp_pos _)
  have hh_int_pos : 0 < ∫ y, h y ∂(νm bEx 2 1) :=
    integral_pos_of_continuous_nonneg hh_cont hh_nn hh_int 0 hh_pos_0
  have hh_eval : ∫ y, h y ∂(νm bEx 2 1) =
      (∫ y, phiNonConst y * q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1)) -
        a * exExpNonConst.Fnum 0 := by
    have hsplit : ∫ y, h y ∂(νm bEx 2 1) =
        ∫ y, (((phiNonConst y * q y * wt exExpNonConst.Ei 0 y -
          a * (phiNonConst y * wt exExpNonConst.Ei 0 y)) -
          ca * (q y * wt exExpNonConst.Ei 0 y)) +
          (ca * a) * wt exExpNonConst.Ei 0 y) ∂(νm bEx 2 1) := by
      rw [hh_expand]
    rw [hsplit, integral_add h123_int h4_int, integral_sub h12_int h3_int,
      integral_sub h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hFnum_eq : ∫ y, phiNonConst y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) =
        exExpNonConst.Fnum 0 := rfl
    have hFden_eq : ∫ y, wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) =
        exExpNonConst.Fden 0 := rfl
    have ha_mul : a * exExpNonConst.Fden 0 =
        ∫ y, q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) :=
      div_mul_cancel₀ _ hden_pos.ne'
    rw [hFnum_eq, hFden_eq, ← ha_mul]
    ring
  have htr_eq : trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0) =
      (2 * π / exExpNonConst.Fnum 0) * ∫ y, h y ∂(νm bEx 2 1) := by
    rw [tr_Ei_Gamma, Eτ, EΦτ, Exp.Fμ, hh_eval]
    have hI2 : ∫ y, tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y
          ∂(νm exExpNonConst.b 2 exExpNonConst.m) =
        (-2 * π) * ∫ y, q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) := by
      change ∫ y, tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) = _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [tau_exExpNonConst_zero]
      simp only [q]
      ring
    have hI1 : ∫ y, exExpNonConst.Φ0 y * tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y
          ∂(νm exExpNonConst.b 2 exExpNonConst.m) =
        (-2 * π) * ∫ y, phiNonConst y * q y * wt exExpNonConst.Ei 0 y ∂(νm bEx 2 1) := by
      change ∫ y, phiNonConst y * tau exExpNonConst.Ei 0 y * wt exExpNonConst.Ei 0 y
          ∂(νm bEx 2 1) = _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [tau_exExpNonConst_zero]
      simp only [q]
      ring
    rw [hI1, hI2]
    have hden_ne : exExpNonConst.Fden 0 ≠ 0 := hden_pos.ne'
    have hnum_ne : exExpNonConst.Fnum 0 ≠ 0 := hnum_pos.ne'
    simp only [a]
    field_simp
    ring
  rw [htr_eq]
  exact mul_pos (div_pos (by positivity) hnum_pos) hh_int_pos

/-- For the non-constant experiment `exExpNonConst`, the operator `gammaOp exExpNonConst 0` is
nonzero. -/
theorem gammaOp_exExpNonConst_ne_zero : gammaOp exExpNonConst 0 ≠ 0 := by
  intro h0
  have htr : trE (exExpNonConst.Ei ∘L gammaOp exExpNonConst 0) = 0 := by
    rw [h0, ContinuousLinearMap.comp_zero]
    unfold trE
    simp
  linarith [tr_Ei_gamma_exExpNonConst_pos]

/-! ### Concrete instances and counterexample -/

/-- Concrete instance for `Bform_symm`: the non-constant experiment `exExpNonConst` at `μ = 0`
has `gammaOp exExpNonConst 0 ≠ 0` and symmetric bilinear form `Bform`. -/
theorem ex_Bform_symm :
    ∃ (E : Exp 16 2) (μ : ℝ) (w y : ES 16 2),
      gammaOp E μ ≠ 0 ∧ Bform E μ w y = Bform E μ y w :=
  ⟨exExpNonConst, 0, toES 16 2 (0, eEx), toES 16 2 (0, rotK 2 hk2 eEx),
    gammaOp_exExpNonConst_ne_zero, Bform_symm exExpNonConst 0 _ _⟩

/-- Concrete instance for `gamma_sa`: `gammaOp exExpNonConst 0` is nonzero and self-adjoint. -/
theorem ex_gamma_sa :
    ∃ (E : Exp 16 2) (μ : ℝ), gammaOp E μ ≠ 0 ∧ IsSelfAdjoint (gammaOp E μ) :=
  ⟨exExpNonConst, 0, gammaOp_exExpNonConst_ne_zero, gamma_sa exExpNonConst 0⟩

/-- Concrete instance for `gamma_cont`: `gammaOp exExpNonConst` is continuous on `[0, hh 2]`
and nonzero at `μ = 0`. -/
theorem ex_gamma_cont :
    ∃ E : Exp 16 2, gammaOp E 0 ≠ 0 ∧ ContinuousOn (gammaOp E) (Set.Icc 0 (hh 2)) :=
  ⟨exExpNonConst, gammaOp_exExpNonConst_ne_zero, gamma_cont exExpNonConst⟩

/-- Concrete instance for `tr_Ei_Gamma`: for `exExpNonConst` at `μ = 0`, both sides of the
trace identity agree and are strictly positive. -/
theorem ex_tr_Ei_Gamma :
    ∃ (E : Exp 16 2) (μ : ℝ),
      0 < trE (E.Ei ∘L gammaOp E μ) ∧
      trE (E.Ei ∘L gammaOp E μ) = Eτ E μ - EΦτ E μ / E.Fμ μ :=
  ⟨exExpNonConst, 0, tr_Ei_gamma_exExpNonConst_pos, tr_Ei_Gamma exExpNonConst 0⟩

/-- Concrete instance for `gamma_const`: the constant experiment `exExp` with `Φ0 ≡ 1` has
`gammaOp exExp 0 = 0` and zero slot trace. -/
theorem ex_gamma_const :
    ∃ (E : Exp 16 2) (μ c : ℝ),
      (∀ y, E.Φ0 y = c) ∧ gammaOp E μ = 0 ∧ trE (E.Ei ∘L gammaOp E μ) = 0 :=
  ⟨exExp, 0, 1, fun _ => rfl, gamma_const exExp 0 1 (fun _ => rfl),
    gamma_const_tr_zero exExp 0 1 (fun _ => rfl)⟩

/-- Dropping the hypothesis that `E.Φ0` is constant allows `gammaOp E μ ≠ 0`, witnessed by
`exExpNonConst` at `μ = 0`. -/
theorem not_gamma_zero_of_nonconst :
    ∃ (E : Exp 16 2) (μ : ℝ),
      (¬ ∃ c : ℝ, ∀ y, E.Φ0 y = c) ∧ gammaOp E μ ≠ 0 :=
  ⟨exExpNonConst, 0,
    fun ⟨c, hc⟩ => gammaOp_exExpNonConst_ne_zero (gamma_const exExpNonConst 0 c hc),
    gammaOp_exExpNonConst_ne_zero⟩

end U11M6

end
