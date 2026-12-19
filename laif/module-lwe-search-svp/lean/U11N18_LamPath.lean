import Mathlib
import U11N11_Main
import U11N4_Model

/-!
# Scaling path `L_λ` from a slot experiment and Proposition 20.9(a, b) for step 2

Given a slot experiment `E : U11M6.Exp n N` and a fixed slot parameter `μ`, this module constructs
the scaling path of linear operators

  `L_λ = 1 + (e^{-λ} - 1) J_μ K_0^T`

on `E = V ⊕ ℝ^N`, where `K_0 w = (w, 0)` and `J_μ = E.Jμ μ`. Along the combined path
`M_{μ,λ} = L_λ ∘ M_μ`:

* `L_0 = 1`, so at `λ = 0` the acceptance probability equals `E.Fμ μ` and its logarithm equals
  `E.lnF μ`;
* `L_λ` is invertible with inverse `L_{-λ}` and scales `J_μ v` by `e^{-λ}`, so
  `(e^λ E.σ0)⁻¹ J_μ X ⊆ M_{μ,λ} Λ_0`;
* `gammaLam E μ l` is the self-adjoint second-moment difference operator at `(μ, l)`, continuous in
  `l`;
* `hasDerivAt_lnFLam` proves `d/dλ ln F(μ, λ) = tr(J_μ K_0^T Γ_{μ,λ}) = tr(matLam E μ λ)` by
  differentiation under the integral sign;
* `GmOfExp E σplus b = ∫_0^{h_λ} matLam E (μ_b) λ dλ` and `lnFendOfExp E σplus b = lnFLam E (μ_b) h_λ`
  satisfy `U11N4.I_Prop209a` unconditionally (`prop209a_of_exp`);
* `modelOfExpLam` and `tripleOfExpLam` bridge the `λ`-path to `U11H2.Model` and `U11H2.Triple`
  with width `e^λ E.σ0`, deriving `U11N4.I_Prop209b` from `U11H2.prop209b_lambda`
  (`prop209b_lambda_of_exp`).
-/

noncomputable section

open Real MeasureTheory Set Filter Topology U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N18

variable {n N : ℕ}

/-! ## Inclusion `K0CLM`, idempotent `PJ`, and path `Llam` -/

/-- Canonical inclusion `w ↦ (w, 0)` from `VS n` into `ES n N = V ⊕ ℝ^N`. -/
def K0CLM (n N : ℕ) : VS n →L[ℝ] ES n N :=
  (toESL n N) ∘L ((ContinuousLinearMap.id ℝ (VS n)).prod (0 : VS n →L[ℝ] RN N))

lemma K0CLM_apply (w : VS n) : K0CLM n N w = toES n N (w, (0 : RN N)) := rfl

lemma adjoint_K0CLM_apply (x : ES n N) :
    ContinuousLinearMap.adjoint (K0CLM n N) x = (ofES n N x).1 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, K0CLM_apply, toES, WithLp.prod_inner_apply]
  simp [ofES]

lemma norm_adjoint_K0CLM_le (x : ES n N) :
    ‖ContinuousLinearMap.adjoint (K0CLM n N) x‖ ≤ ‖x‖ := by
  rw [adjoint_K0CLM_apply]
  have hsq : ‖(ofES n N x).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := norm_toES_sq (ofES n N x)
    have hx : toES n N (ofES n N x) = x := rfl
    rw [hx] at h
    nlinarith [sq_nonneg ‖(ofES n N x).2‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

lemma adjoint_K0CLM_Jμ (E : Exp n N) (μ : ℝ) (w : VS n) :
    ContinuousLinearMap.adjoint (K0CLM n N) (E.Jμ μ w) = w := by
  rw [adjoint_K0CLM_apply]
  rfl

/-- Idempotent projection `J_μ K_0^T : ES n N →L[ℝ] ES n N` along the scaling direction. -/
def PJ (E : Exp n N) (μ : ℝ) : ES n N →L[ℝ] ES n N :=
  E.Jμ μ ∘L ContinuousLinearMap.adjoint (K0CLM n N)

lemma PJ_apply (E : Exp n N) (μ : ℝ) (x : ES n N) :
    PJ E μ x = E.Jμ μ (ofES n N x).1 := by
  simp only [PJ, ContinuousLinearMap.comp_apply, adjoint_K0CLM_apply]

lemma PJ_Jμ (E : Exp n N) (μ : ℝ) (w : VS n) :
    PJ E μ (E.Jμ μ w) = E.Jμ μ w := by
  simp only [PJ, ContinuousLinearMap.comp_apply, adjoint_K0CLM_Jμ]

lemma PJ_idem (E : Exp n N) (μ : ℝ) : PJ E μ ∘L PJ E μ = PJ E μ := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, PJ, adjoint_K0CLM_Jμ]

lemma PJ_PJ_apply (E : Exp n N) (μ : ℝ) (x : ES n N) : PJ E μ (PJ E μ x) = PJ E μ x := by
  simpa using DFunLike.congr_fun (PJ_idem E μ) x

/-- Scaling-path linear operator `L_l = 1 + (e^{-l} - 1) J_μ K_0^T`. -/
def Llam (E : Exp n N) (μ l : ℝ) : ES n N →L[ℝ] ES n N :=
  1 + (Real.exp (-l) - 1) • PJ E μ

lemma Llam_apply (E : Exp n N) (μ l : ℝ) (x : ES n N) :
    Llam E μ l x = x + (Real.exp (-l) - 1) • PJ E μ x := by
  simp [Llam]

lemma Llam_zero (E : Exp n N) (μ : ℝ) : Llam E μ 0 = 1 := by
  ext x
  simp [Llam]

lemma Llam_invertible (E : Exp n N) (μ l : ℝ) :
    Llam E μ l ∘L Llam E μ (-l) = 1 ∧ Llam E μ (-l) ∘L Llam E μ l = 1 := by
  have h1 : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  constructor
  · ext x
    simp only [Llam_apply, neg_neg, ContinuousLinearMap.comp_apply, map_add, map_smul,
      PJ_PJ_apply, ContinuousLinearMap.one_apply]
    simp only [smul_add, smul_smul, ← add_smul, add_assoc]
    rw [show Real.exp (-l) - 1 + (Real.exp l - 1 + (Real.exp l - 1) * (Real.exp (-l) - 1)) = 0 by
      nlinarith [h1], zero_smul, add_zero]
  · ext x
    simp only [Llam_apply, neg_neg, ContinuousLinearMap.comp_apply, map_add, map_smul,
      PJ_PJ_apply, ContinuousLinearMap.one_apply]
    simp only [smul_add, smul_smul, ← add_smul, add_assoc]
    rw [show Real.exp l - 1 + (Real.exp (-l) - 1 + (Real.exp (-l) - 1) * (Real.exp l - 1)) = 0 by
      nlinarith [h1], zero_smul, add_zero]

lemma Llam_Jμ (E : Exp n N) (μ l : ℝ) (w : VS n) :
    Llam E μ l (E.Jμ μ w) = Real.exp (-l) • E.Jμ μ w := by
  rw [Llam_apply, PJ_Jμ, sub_smul, one_smul]
  abel

lemma PJ_Llam (E : Exp n N) (μ l : ℝ) (x : ES n N) :
    PJ E μ (Llam E μ l x) = Real.exp (-l) • PJ E μ x := by
  rw [Llam_apply, map_add, map_smul, PJ_PJ_apply, sub_smul, one_smul]
  abel

/-- Continuous linear equivalence induced by `Llam E μ l` with inverse `Llam E μ (-l)`. -/
def LlamEquiv (E : Exp n N) (μ l : ℝ) : ES n N ≃L[ℝ] ES n N where
  toLinearEquiv :=
    { toFun := Llam E μ l
      invFun := Llam E μ (-l)
      map_add' := map_add (Llam E μ l)
      map_smul' := map_smul (Llam E μ l)
      left_inv := fun x => by
        have h := DFunLike.congr_fun (Llam_invertible E μ l).2 x
        simpa using h
      right_inv := fun x => by
        have h := DFunLike.congr_fun (Llam_invertible E μ l).1 x
        simpa using h }
  continuous_toFun := (Llam E μ l).continuous
  continuous_invFun := (Llam E μ (-l)).continuous

/-- Combined linear map `Mcomb E μ l = L_l ∘ M_μ` along the step-2 scaling path. -/
def Mcomb (E : Exp n N) (μ l : ℝ) : ES n N →L[ℝ] ES n N :=
  Llam E μ l ∘L Mμ E.Ei μ

/-- Inverse of `Mcomb E μ l`. -/
def McombInv (E : Exp n N) (μ l : ℝ) : ES n N →L[ℝ] ES n N :=
  Mμ E.Ei (-μ) ∘L Llam E μ (-l)

lemma Mcomb_zero (E : Exp n N) (μ : ℝ) : Mcomb E μ 0 = Mμ E.Ei μ := by
  ext x
  simp [Mcomb, Llam_zero]

lemma Mcomb_invertible (E : Exp n N) (μ l : ℝ) :
    Mcomb E μ l ∘L McombInv E μ l = 1 ∧ McombInv E μ l ∘L Mcomb E μ l = 1 := by
  constructor
  · ext x
    simp only [Mcomb, McombInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
    have h1 := DFunLike.congr_fun (Mμ_invertible E.Ei_idem μ).1 (Llam E μ (-l) x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h1
    rw [h1]
    have h2 := DFunLike.congr_fun (Llam_invertible E μ l).1 x
    simpa using h2
  · ext x
    simp only [Mcomb, McombInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
    have h1 := DFunLike.congr_fun (Llam_invertible E μ l).2 (Mμ E.Ei μ x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h1
    rw [h1]
    have h2 := DFunLike.congr_fun (Mμ_invertible E.Ei_idem μ).2 x
    simpa using h2

/-! ## Norm bounds and derivative of `Mcomb` -/

/-- Upper norm constant for `Mcomb E μ l` when `|l| ≤ B`. -/
def cupLam (E : Exp n N) (μ B : ℝ) : ℝ :=
  (1 + (Real.exp B + 1) * ‖PJ E μ‖) * Real.exp |μ|

lemma cupLam_pos (E : Exp n N) (μ B : ℝ) : 0 < cupLam E μ B := by
  unfold cupLam
  have h1 : 0 ≤ (Real.exp B + 1) * ‖PJ E μ‖ := by positivity
  have h2 : 0 < 1 + (Real.exp B + 1) * ‖PJ E μ‖ := by linarith
  exact mul_pos h2 (Real.exp_pos _)

/-- Lower norm constant for `Mcomb E μ l` when `|l| ≤ B`. -/
def cloLam (E : Exp n N) (μ B : ℝ) : ℝ := (cupLam E μ B)⁻¹

lemma cloLam_pos (E : Exp n N) (μ B : ℝ) : 0 < cloLam E μ B :=
  inv_pos.2 (cupLam_pos E μ B)

lemma norm_Llam_le (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B) (x : ES n N) :
    ‖Llam E μ l x‖ ≤ (1 + (Real.exp B + 1) * ‖PJ E μ‖) * ‖x‖ := by
  have hexp : |Real.exp (-l) - 1| ≤ Real.exp B + 1 := by
    have h1 : |Real.exp (-l) - 1| ≤ |Real.exp (-l)| + |(-1 : ℝ)| := by
      simpa [sub_eq_add_neg] using abs_add_le (Real.exp (-l)) (-1)
    have h2 : Real.exp (-l) ≤ Real.exp B :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le l])
    rw [abs_of_pos (Real.exp_pos _), abs_neg, abs_one] at h1
    linarith
  calc ‖Llam E μ l x‖ = ‖x + (Real.exp (-l) - 1) • PJ E μ x‖ := by rw [Llam_apply]
    _ ≤ ‖x‖ + ‖(Real.exp (-l) - 1) • PJ E μ x‖ := norm_add_le _ _
    _ = ‖x‖ + |Real.exp (-l) - 1| * ‖PJ E μ x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x‖ + (Real.exp B + 1) * (‖PJ E μ‖ * ‖x‖) := by
        gcongr
        exact (PJ E μ).le_opNorm x
    _ = (1 + (Real.exp B + 1) * ‖PJ E μ‖) * ‖x‖ := by ring

lemma norm_Mcomb_le (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B) (x : ES n N) :
    ‖Mcomb E μ l x‖ ≤ cupLam E μ B * ‖x‖ := by
  calc ‖Mcomb E μ l x‖ = ‖Llam E μ l (Mμ E.Ei μ x)‖ := rfl
    _ ≤ (1 + (Real.exp B + 1) * ‖PJ E μ‖) * ‖Mμ E.Ei μ x‖ := norm_Llam_le E μ hl _
    _ ≤ (1 + (Real.exp B + 1) * ‖PJ E μ‖) * (Real.exp |μ| * ‖x‖) := by
        gcongr
        exact norm_Mμ_le E.Ei_sa E.Ei_idem μ x
    _ = cupLam E μ B * ‖x‖ := by unfold cupLam; ring

lemma norm_Mcomb_ge (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B) (x : ES n N) :
    cloLam E μ B * ‖x‖ ≤ ‖Mcomb E μ l x‖ := by
  have hinv : McombInv E μ l (Mcomb E μ l x) = x := by
    have h := DFunLike.congr_fun (Mcomb_invertible E μ l).2 x
    simpa using h
  have hnl : |-l| ≤ B := by rwa [abs_neg]
  have hstep : ‖x‖ ≤ cupLam E μ B * ‖Mcomb E μ l x‖ := by
    calc ‖x‖ = ‖Mμ E.Ei (-μ) (Llam E μ (-l) (Mcomb E μ l x))‖ :=
          congrArg norm hinv.symm
      _ ≤ Real.exp |-μ| * ‖Llam E μ (-l) (Mcomb E μ l x)‖ :=
          norm_Mμ_le E.Ei_sa E.Ei_idem (-μ) _
      _ ≤ Real.exp |μ| * ((1 + (Real.exp B + 1) * ‖PJ E μ‖) * ‖Mcomb E μ l x‖) := by
          rw [abs_neg]
          exact mul_le_mul_of_nonneg_left (norm_Llam_le E μ hnl _) (Real.exp_pos _).le
      _ = cupLam E μ B * ‖Mcomb E μ l x‖ := by unfold cupLam; ring
  unfold cloLam
  rw [inv_mul_le_iff₀ (cupLam_pos E μ B)]
  exact hstep

lemma hasDerivAt_Mcomb (E : Exp n N) (μ l : ℝ) (x : ES n N) :
    HasDerivAt (fun t : ℝ => Mcomb E μ t x) (- PJ E μ (Mcomb E μ l x)) l := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1) (-Real.exp (-l)) l := by
    have := (((hasDerivAt_id l).neg).exp).sub_const 1
    convert this using 1 <;> simp
  have heq : (fun t : ℝ => Mcomb E μ t x) =
      fun t : ℝ => Mμ E.Ei μ x + (Real.exp (-t) - 1) • PJ E μ (Mμ E.Ei μ x) := by
    funext t
    simp only [Mcomb, ContinuousLinearMap.comp_apply, Llam_apply]
  rw [heq]
  have hd := (h.smul_const (PJ E μ (Mμ E.Ei μ x))).const_add (Mμ E.Ei μ x)
  convert hd using 1
  change - PJ E μ (Llam E μ l (Mμ E.Ei μ x)) = (-Real.exp (-l)) • PJ E μ (Mμ E.Ei μ x)
  rw [PJ_Llam, neg_smul]

/-! ## Gaussian weights, acceptance probability, and second-moment operator along `λ` -/

/-- Gaussian weight along the scaling path `M_{μ,l}`. -/
def wtLam (E : Exp n N) (μ l : ℝ) (y : Fin E.m → VS n × RN N) : ℝ :=
  Real.exp (-π * ∑ i, ‖Mcomb E μ l (toES n N (y i))‖ ^ 2)

lemma wtLam_zero (E : Exp n N) (μ : ℝ) (y : Fin E.m → VS n × RN N) :
    wtLam E μ 0 y = wt E.Ei μ y := by
  simp [wtLam, wt, Mcomb_zero]

/-- Exponent derivative `τ_λ(y) = -2π ∑_i ⟨g_i, PJ g_i⟩` along the scaling path. -/
def tauLam (E : Exp n N) (μ l : ℝ) (y : Fin E.m → VS n × RN N) : ℝ :=
  -2 * π * ∑ i, ⟪Mcomb E μ l (toES n N (y i)), PJ E μ (Mcomb E μ l (toES n N (y i)))⟫

lemma hasDerivAt_wtLam (E : Exp n N) (μ l : ℝ) (y : Fin E.m → VS n × RN N) :
    HasDerivAt (fun t => wtLam E μ t y) (-(tauLam E μ l y) * wtLam E μ l y) l := by
  have hterm : ∀ i : Fin E.m,
      HasDerivAt (fun t => ‖Mcomb E μ t (toES n N (y i))‖ ^ 2)
        (2 * ⟪Mcomb E μ l (toES n N (y i)), - PJ E μ (Mcomb E μ l (toES n N (y i)))⟫) l :=
    fun i => (hasDerivAt_Mcomb E μ l (toES n N (y i))).norm_sq
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have h2 := (hsum.const_mul (-π)).exp
  change HasDerivAt (fun t => Real.exp (-π * ∑ i, ‖Mcomb E μ t (toES n N (y i))‖ ^ 2)) _ l
  convert h2 using 1
  simp only [inner_neg_right, tauLam, wtLam, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Numerator `∫ Φ0 · wtLam` along the scaling path. -/
def FnumLam (E : Exp n N) (μ l : ℝ) : ℝ :=
  ∫ y, E.Φ0 y * wtLam E μ l y ∂(νm E.b N E.m)

/-- Denominator `∫ wtLam` along the scaling path. -/
def FdenLam (E : Exp n N) (μ l : ℝ) : ℝ :=
  ∫ y, wtLam E μ l y ∂(νm E.b N E.m)

/-- Acceptance probability `F(μ, l) = FnumLam / FdenLam` along the scaling path. -/
def FLam (E : Exp n N) (μ l : ℝ) : ℝ :=
  FnumLam E μ l / FdenLam E μ l

/-- Logarithm of the acceptance probability along the scaling path. -/
def lnFLam (E : Exp n N) (μ l : ℝ) : ℝ :=
  Real.log (FLam E μ l)

lemma FnumLam_zero (E : Exp n N) (μ : ℝ) : FnumLam E μ 0 = E.Fnum μ := by
  unfold FnumLam Exp.Fnum
  simp_rw [wtLam_zero]

lemma FdenLam_zero (E : Exp n N) (μ : ℝ) : FdenLam E μ 0 = E.Fden μ := by
  unfold FdenLam Exp.Fden
  simp_rw [wtLam_zero]

lemma FLam_zero (E : Exp n N) (μ : ℝ) : FLam E μ 0 = E.Fμ μ := by
  rw [FLam, FnumLam_zero, FdenLam_zero, Exp.Fμ]

lemma lnFLam_zero (E : Exp n N) (μ : ℝ) : lnFLam E μ 0 = E.lnF μ := by
  rw [lnFLam, FLam_zero, Exp.lnF]

/-- Second-moment difference bilinear form along the scaling path `M_{μ,l}`. -/
def BformLam (E : Exp n N) (μ l : ℝ) (w y : ES n N) : ℝ :=
  2 * π *
    ((∫ u, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m)) / FnumLam E μ l -
     (∫ u, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m)) / FdenLam E μ l)

/-! ## Local uniform domination, integrability, and positivity along `λ` -/

private lemma abs_le_of_mem_ball {l₀ l : ℝ} (hl : l ∈ Metric.ball l₀ 1) :
    |l| ≤ |l₀| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq] at hl
  calc |l| = |(l - l₀) + l₀| := by rw [sub_add_cancel]
    _ ≤ |l - l₀| + |l₀| := abs_add_le _ _
    _ ≤ |l₀| + 1 := by linarith

lemma dom_wtLam (E : Exp n N) (μ l₀ : ℝ) :
    ∃ c > 0, ∀ l ∈ Metric.ball l₀ 1, ∀ y : Fin E.m → VS n × RN N,
      wtLam E μ l y ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) := by
  set B : ℝ := |l₀| + 1
  set c : ℝ := π * cloLam E μ B ^ 2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos (cloLam_pos E μ B))
  refine ⟨c, hc, fun l hl y => ?_⟩
  have hB : |l| ≤ B := abs_le_of_mem_ball hl
  rw [wtLam, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hge := norm_Mcomb_ge E μ hB (toES n N (y i))
  have hsq : cloLam E μ B ^ 2 * ‖toES n N (y i)‖ ^ 2 ≤ ‖Mcomb E μ l (toES n N (y i))‖ ^ 2 := by
    calc cloLam E μ B ^ 2 * ‖toES n N (y i)‖ ^ 2
        = (cloLam E μ B * ‖toES n N (y i)‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ‖Mcomb E μ l (toES n N (y i))‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (cloLam_pos E μ B).le (norm_nonneg _)) hge 2
  have hnorm : ‖y i‖ ^ 2 ≤ ‖toES n N (y i)‖ ^ 2 := by
    rw [norm_toES_sq]
    exact prod_norm_sq_le (y i)
  have hstep : c * ‖y i‖ ^ 2 ≤ π * ‖Mcomb E μ l (toES n N (y i))‖ ^ 2 := by
    calc c * ‖y i‖ ^ 2
        = π * (cloLam E μ B ^ 2 * ‖y i‖ ^ 2) := by simp only [c]; ring
      _ ≤ π * (cloLam E μ B ^ 2 * ‖toES n N (y i)‖ ^ 2) := by gcongr
      _ ≤ π * ‖Mcomb E μ l (toES n N (y i))‖ ^ 2 := by gcongr
  linarith

private lemma continuous_Mcomb_param (E : Exp n N) (μ : ℝ) (x : ES n N) :
    Continuous fun l : ℝ => Mcomb E μ l x := by
  have heq : (fun l : ℝ => Mcomb E μ l x) =
      fun l : ℝ => Mμ E.Ei μ x + (Real.exp (-l) - 1) • PJ E μ (Mμ E.Ei μ x) := by
    funext l
    simp only [Mcomb, ContinuousLinearMap.comp_apply, Llam_apply]
  rw [heq]
  exact continuous_const.add
    (((Real.continuous_exp.comp continuous_neg).sub continuous_const).smul continuous_const)

private lemma continuous_wtLam_sample (E : Exp n N) (μ l : ℝ) :
    Continuous (wtLam E μ l : (Fin E.m → VS n × RN N) → ℝ) := by
  unfold wtLam
  simp_rw [← toESL_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((((Mcomb E μ l).continuous.comp (toESL n N).continuous).comp
          (continuous_apply i)).norm).pow 2))

private lemma continuous_wtLam_param (E : Exp n N) (μ : ℝ) (u : Fin E.m → VS n × RN N) :
    Continuous fun l : ℝ => wtLam E μ l u := by
  unfold wtLam
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        ((continuous_Mcomb_param E μ (toES n N (u i))).norm).pow 2))

private lemma continuous_tauLam_sample (E : Exp n N) (μ l : ℝ) :
    Continuous (tauLam E μ l : (Fin E.m → VS n × RN N) → ℝ) := by
  unfold tauLam
  simp_rw [← toESL_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h1 : Continuous fun u : Fin E.m → VS n × RN N => Mcomb E μ l (toESL n N (u i)) :=
    ((Mcomb E μ l).continuous.comp (toESL n N).continuous).comp (continuous_apply i)
  exact h1.inner ((PJ E μ).continuous.comp h1)

private lemma continuous_quadLam_sample (E : Exp n N) (μ l : ℝ) (w y : ES n N) :
    Continuous fun u : Fin E.m → VS n × RN N =>
      ∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫ := by
  simp_rw [← toESL_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((((Mcomb E μ l).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).inner
      continuous_const).mul
    ((((Mcomb E μ l).continuous.comp (toESL n N).continuous).comp (continuous_apply i)).inner
      continuous_const)

private lemma continuous_quadLam_param (E : Exp n N) (μ : ℝ) (u : Fin E.m → VS n × RN N)
    (w y : ES n N) :
    Continuous fun l : ℝ =>
      ∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫ :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_Mcomb_param E μ (toES n N (u i))).inner continuous_const).mul
      ((continuous_Mcomb_param E μ (toES n N (u i))).inner continuous_const)

private lemma abs_Φ0_le_one (E : Exp n N) (u : Fin E.m → VS n × RN N) : |E.Φ0 u| ≤ 1 := by
  rw [abs_le]
  have hu := E.Φ0_bd u
  constructor <;> linarith

lemma integrable_wtLam_weighted (E : Exp n N) (μ l : ℝ)
    {g : (Fin E.m → VS n × RN N) → ℝ} (hg : Measurable g) (hgb : ∀ u, |g u| ≤ 1) :
    Integrable (fun u => g u * wtLam E μ l u) (νm E.b N E.m) := by
  obtain ⟨c, hc, hdom⟩ := dom_wtLam E μ l
  have hdom0 : Integrable (fun u : Fin E.m → VS n × RN N => ∏ i, Real.exp (-c * ‖u i‖ ^ 2))
      (νm E.b N E.m) := by
    simpa only [pow_zero, one_mul] using integrable_dom (N := N) (m := E.m) E.hb 0 hc
  have hmeas : AEStronglyMeasurable (fun u => g u * wtLam E μ l u) (νm E.b N E.m) :=
    (hg.mul (continuous_wtLam_sample E μ l).measurable).aestronglyMeasurable
  refine hdom0.mono' hmeas (ae_of_all _ fun u => ?_)
  have hw : 0 < wtLam E μ l u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  calc |g u| * wtLam E μ l u
      ≤ 1 * wtLam E μ l u := mul_le_mul_of_nonneg_right (hgb u) hw.le
    _ = wtLam E μ l u := one_mul _
    _ ≤ ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := hdom l (Metric.mem_ball_self zero_lt_one) u

lemma integrable_wtLam (E : Exp n N) (μ l : ℝ) :
    Integrable (wtLam E μ l : (Fin E.m → VS n × RN N) → ℝ) (νm E.b N E.m) := by
  simpa only [one_mul] using
    integrable_wtLam_weighted E μ l (g := fun _ => (1 : ℝ)) measurable_const (fun _ => by norm_num)

/-- Single-sample Gaussian weight along `M_{μ,l}`. -/
def w1Lam (E : Exp n N) (μ l : ℝ) (p : VS n × RN N) : ℝ :=
  Real.exp (-π * ‖Mcomb E μ l (toES n N p)‖ ^ 2)

private lemma continuous_w1Lam (E : Exp n N) (μ l : ℝ) : Continuous (w1Lam E μ l) := by
  unfold w1Lam
  simp_rw [← toESL_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul ((((Mcomb E μ l).continuous.comp (toESL n N).continuous).norm).pow 2))

private lemma wtLam_eq_prod_w1Lam (E : Exp n N) (μ l : ℝ) (u : Fin E.m → VS n × RN N) :
    wtLam E μ l u = ∏ i : Fin E.m, w1Lam E μ l (u i) := by
  unfold wtLam w1Lam
  rw [← Real.exp_sum, Finset.mul_sum]

lemma integrable_w1Lam (E : Exp n N) (μ l : ℝ) : Integrable (w1Lam E μ l) (ν1 E.b N) := by
  set c : ℝ := π * cloLam E μ |l| ^ 2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos (cloLam_pos E μ |l|))
  have hdom : Integrable
      (fun p : VS n × RN N => Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) (ν1 E.b N) := by
    simpa only [pow_zero, one_mul] using integrable_polygauss (N := N) E.hb hc 0
  refine hdom.mono' (continuous_w1Lam E μ l).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  unfold w1Lam
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.2
  have hge := norm_Mcomb_ge E μ (le_refl |l|) (toES n N p)
  have hsq : cloLam E μ |l| ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ ‖Mcomb E μ l (toES n N p)‖ ^ 2 := by
    rw [← norm_toES_sq]
    calc cloLam E μ |l| ^ 2 * ‖toES n N p‖ ^ 2
        = (cloLam E μ |l| * ‖toES n N p‖) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ‖Mcomb E μ l (toES n N p)‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (cloLam_pos E μ |l|).le (norm_nonneg _)) hge 2
  have hmul : c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ π * ‖Mcomb E μ l (toES n N p)‖ ^ 2 := by
    simp only [c, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  linarith

/-- Single-sample normalization integral along `M_{μ,l}`. -/
def Z1Lam (E : Exp n N) (μ l : ℝ) : ℝ := ∫ p, w1Lam E μ l p ∂(ν1 E.b N)

lemma Z1Lam_pos (E : Exp n N) (μ l : ℝ) : 0 < Z1Lam E μ l := by
  have : SigmaFinite (νY E.b) := sigmaFinite_νY E.hb
  set d : ℝ := π * cupLam E μ |l| ^ 2
  have hd : 0 < d := mul_pos Real.pi_pos (sq_pos_of_pos (cupLam_pos E μ |l|))
  have hlow_int : Integrable
      (fun p : VS n × RN N => Real.exp (-d * ‖p.1‖ ^ 2) * Real.exp (-d * ‖p.2‖ ^ 2)) (ν1 E.b N) :=
    (integrable_gauss_νY E.hb hd).mul_prod (integrable_gauss_RN hd)
  have hlow_le : ∀ p : VS n × RN N,
      Real.exp (-d * ‖p.1‖ ^ 2) * Real.exp (-d * ‖p.2‖ ^ 2) ≤ w1Lam E μ l p := fun p => by
    rw [← Real.exp_add, w1Lam]
    apply Real.exp_le_exp.2
    have hle := norm_Mcomb_le E μ (le_refl |l|) (toES n N p)
    have hsq : ‖Mcomb E μ l (toES n N p)‖ ^ 2 ≤ cupLam E μ |l| ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      rw [← norm_toES_sq]
      calc ‖Mcomb E μ l (toES n N p)‖ ^ 2
          ≤ (cupLam E μ |l| * ‖toES n N p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = cupLam E μ |l| ^ 2 * ‖toES n N p‖ ^ 2 := mul_pow _ _ _
    have hmul : π * ‖Mcomb E μ l (toES n N p)‖ ^ 2 ≤ d * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      simp only [d, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    linarith
  have hmono :
      ∫ p : VS n × RN N, Real.exp (-d * ‖p.1‖ ^ 2) * Real.exp (-d * ‖p.2‖ ^ 2) ∂(ν1 E.b N) ≤
        Z1Lam E μ l :=
    integral_mono hlow_int (integrable_w1Lam E μ l) hlow_le
  rw [ν1, integral_prod_mul (fun v : VS n => Real.exp (-d * ‖v‖ ^ 2))
    (fun r : RN N => Real.exp (-d * ‖r‖ ^ 2))] at hmono
  have hposY : 0 < ∫ v : VS n, Real.exp (-d * ‖v‖ ^ 2) ∂(νY E.b) :=
    lt_of_lt_of_le zero_lt_one (integral_gauss_νY_ge_one E.hb hd)
  have hposR : 0 < ∫ r : RN N, Real.exp (-d * ‖r‖ ^ 2) ∂volume := by
    rw [integral_gauss_RN d]
    exact pow_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos hd)) N
  exact lt_of_lt_of_le (mul_pos hposY hposR) hmono

lemma FdenLam_eq_Z1Lam_pow (E : Exp n N) (μ l : ℝ) : FdenLam E μ l = (Z1Lam E μ l) ^ E.m := by
  have : SigmaFinite (ν1 E.b N) := sigmaFinite_ν1 E.hb
  unfold FdenLam Z1Lam
  simp_rw [wtLam_eq_prod_w1Lam E μ l]
  rw [νm, integral_fintype_prod_eq_pow, Fintype.card_fin]

lemma FdenLam_pos (E : Exp n N) (μ l : ℝ) : 0 < FdenLam E μ l := by
  rw [FdenLam_eq_Z1Lam_pow]
  exact pow_pos (Z1Lam_pos E μ l) E.m

lemma FLam_ge_half (E : Exp n N) (μ l : ℝ) : 1 / 2 ≤ FLam E μ l := by
  have hden : 0 < FdenLam E μ l := FdenLam_pos E μ l
  rw [FLam, le_div_iff₀ hden]
  have hleft : (1 / 2 : ℝ) * FdenLam E μ l = ∫ y, (1 / 2 : ℝ) * wtLam E μ l y ∂(νm E.b N E.m) := by
    rw [FdenLam, integral_const_mul]
  rw [hleft, FnumLam]
  refine integral_mono ((integrable_wtLam E μ l).const_mul (1 / 2 : ℝ))
    (integrable_wtLam_weighted E μ l E.Φ0_meas (abs_Φ0_le_one E)) fun y => ?_
  exact mul_le_mul_of_nonneg_right (E.Φ0_bd y).1 (Real.exp_pos _).le

lemma FnumLam_pos (E : Exp n N) (μ l : ℝ) : 0 < FnumLam E μ l := by
  have hden := FdenLam_pos E μ l
  have hhalf := FLam_ge_half E μ l
  rw [FLam, le_div_iff₀ hden] at hhalf
  linarith

/-! ## Quadratic and `tauLam` bounds, `gammaLam`, and continuity -/

private lemma norm_Mcomb_toES_sq_le (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B)
    (g : VS n × RN N) :
    ‖Mcomb E μ l (toES n N g)‖ ^ 2 ≤ 2 * cupLam E μ B ^ 2 * ‖g‖ ^ 2 := by
  have hle := norm_Mcomb_le E μ hl (toES n N g)
  have hsq : ‖Mcomb E μ l (toES n N g)‖ ^ 2 ≤ cupLam E μ B ^ 2 * ‖toES n N g‖ ^ 2 := by
    calc ‖Mcomb E μ l (toES n N g)‖ ^ 2
        ≤ (cupLam E μ B * ‖toES n N g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = cupLam E μ B ^ 2 * ‖toES n N g‖ ^ 2 := mul_pow _ _ _
  have hnorm : ‖toES n N g‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
    rw [norm_toES_sq]
    exact sum_sq_le_two_prod_norm_sq g
  calc ‖Mcomb E μ l (toES n N g)‖ ^ 2
      ≤ cupLam E μ B ^ 2 * ‖toES n N g‖ ^ 2 := hsq
    _ ≤ cupLam E μ B ^ 2 * (2 * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = 2 * cupLam E μ B ^ 2 * ‖g‖ ^ 2 := by ring

private lemma abs_sum_inner_mul_lam_le (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B)
    (u : Fin E.m → VS n × RN N) (w y : ES n N) :
    |∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫| ≤
      2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
  have h1 := Finset.abs_sum_le_sum_abs
    (fun i : Fin E.m => ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫)
    Finset.univ
  have h2 : ∑ i, |⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫| ≤
      ∑ i, 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have hw := abs_real_inner_le_norm (Mcomb E μ l (toES n N (u i))) w
    have hy := abs_real_inner_le_norm (Mcomb E μ l (toES n N (u i))) y
    have hnorm := norm_Mcomb_toES_sq_le E μ hl (u i)
    calc |⟪Mcomb E μ l (toES n N (u i)), w⟫| * |⟪Mcomb E μ l (toES n N (u i)), y⟫|
        ≤ (‖Mcomb E μ l (toES n N (u i))‖ * ‖w‖) * (‖Mcomb E μ l (toES n N (u i))‖ * ‖y‖) :=
          mul_le_mul hw hy (abs_nonneg _) (by positivity)
      _ = ‖w‖ * ‖y‖ * ‖Mcomb E μ l (toES n N (u i))‖ ^ 2 := by ring
      _ ≤ ‖w‖ * ‖y‖ * (2 * cupLam E μ B ^ 2 * ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := by ring
  have hC : 0 ≤ 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ := by positivity
  calc |∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫|
      ≤ ∑ i, 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * ‖u i‖ ^ 2 := h1.trans h2
    _ = 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * ∑ i, ‖u i‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖ * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC

private lemma abs_tauLam_le (E : Exp n N) (μ : ℝ) {l B : ℝ} (hl : |l| ≤ B)
    (u : Fin E.m → VS n × RN N) :
    |tauLam E μ l u| ≤
      (4 * π * ‖PJ E μ‖ * cupLam E μ B ^ 2) * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
  unfold tauLam
  have hterm : ∀ i : Fin E.m,
      |⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫| ≤
        2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ‖u i‖ ^ 2 := by
    intro i
    calc |⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫|
        ≤ ‖Mcomb E μ l (toES n N (u i))‖ * ‖PJ E μ (Mcomb E μ l (toES n N (u i)))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖Mcomb E μ l (toES n N (u i))‖ * (‖PJ E μ‖ * ‖Mcomb E μ l (toES n N (u i))‖) :=
          mul_le_mul_of_nonneg_left ((PJ E μ).le_opNorm _) (norm_nonneg _)
      _ = ‖PJ E μ‖ * ‖Mcomb E μ l (toES n N (u i))‖ ^ 2 := by ring
      _ ≤ ‖PJ E μ‖ * (2 * cupLam E μ B ^ 2 * ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_Mcomb_toES_sq_le E μ hl (u i)) (norm_nonneg _)
      _ = 2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ‖u i‖ ^ 2 := by ring
  have hs : |∑ i, ⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫| ≤
      2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
    calc |∑ i, ⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫|
        ≤ ∑ i, |⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ‖u i‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ∑ i, ‖u i‖ ^ 2 := by rw [← Finset.mul_sum]
  rw [abs_mul, show |(-2 * π : ℝ)| = 2 * π by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring]
  have hS : 0 ≤ ∑ i : Fin E.m, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ 4 * π * ‖PJ E μ‖ * cupLam E μ B ^ 2 := by positivity
  calc 2 * π * |∑ i, ⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫|
      ≤ 2 * π * (2 * ‖PJ E μ‖ * cupLam E μ B ^ 2 * ∑ i, ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (4 * π * ‖PJ E μ‖ * cupLam E μ B ^ 2) * ∑ i, ‖u i‖ ^ 2 := by ring
    _ ≤ (4 * π * ‖PJ E μ‖ * cupLam E μ B ^ 2) * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1 := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC

lemma integrable_quadLam_weighted (E : Exp n N) (μ l : ℝ)
    {Φ : (Fin E.m → VS n × RN N) → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1)
    (w y : ES n N) :
    Integrable (fun u =>
      Φ u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
        wtLam E μ l u) (νm E.b N E.m) := by
  obtain ⟨c, hc, hdom⟩ := dom_wtLam E μ l
  have hdom1 := integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set C : ℝ := 2 * cupLam E μ |l| ^ 2 * ‖w‖ * ‖y‖
  have hmeas : AEStronglyMeasurable (fun u =>
      Φ u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
        wtLam E μ l u) (νm E.b N E.m) :=
    ((hΦm.mul (continuous_quadLam_sample E μ l w y).measurable).mul
      (continuous_wtLam_sample E μ l).measurable).aestronglyMeasurable
  refine (hdom1.const_mul C).mono' hmeas (ae_of_all _ fun u => ?_)
  have hw : 0 < wtLam E μ l u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw]
  have hq := abs_sum_inner_mul_lam_le E μ (le_refl |l|) u w y
  have hwt := hdom l (Metric.mem_ball_self zero_lt_one) u
  have hC : 0 ≤ C := by positivity
  calc |Φ u| * |∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫| *
          wtLam E μ l u
      ≤ 1 * (C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hΦb u) hq (abs_nonneg _) zero_le_one) hwt hw.le ?_
        positivity
    _ = C * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring

lemma integrable_quadLam_Φ0 (E : Exp n N) (μ l : ℝ) (w y : ES n N) :
    Integrable (fun u =>
      E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
        wtLam E μ l u) (νm E.b N E.m) :=
  integrable_quadLam_weighted E μ l E.Φ0_meas (abs_Φ0_le_one E) w y

lemma integrable_quadLam (E : Exp n N) (μ l : ℝ) (w y : ES n N) :
    Integrable (fun u =>
      (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
        wtLam E μ l u) (νm E.b N E.m) := by
  simpa only [one_mul] using
    integrable_quadLam_weighted E μ l (Φ := fun _ => (1 : ℝ)) measurable_const
      (fun _ => by norm_num) w y

lemma BformLam_symm (E : Exp n N) (μ l : ℝ) (w y : ES n N) :
    BformLam E μ l w y = BformLam E μ l y w := by
  unfold BformLam
  have hsum : ∀ u : Fin E.m → VS n × RN N,
      (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) =
      (∑ i, ⟪Mcomb E μ l (toES n N (u i)), y⟫ * ⟪Mcomb E μ l (toES n N (u i)), w⟫) := fun u =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hsum]

lemma BformLam_add_right (E : Exp n N) (μ l : ℝ) (w y₁ y₂ : ES n N) :
    BformLam E μ l w (y₁ + y₂) = BformLam E μ l w y₁ + BformLam E μ l w y₂ := by
  unfold BformLam
  have h1 : (fun u : Fin E.m → VS n × RN N =>
      E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y₁ + y₂⟫) * wtLam E μ l u) =
      fun u =>
        (E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y₁⟫) * wtLam E μ l u) +
        (E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y₂⟫) * wtLam E μ l u) := by
    funext u; simp_rw [inner_add_right, mul_add, Finset.sum_add_distrib]; ring
  have h2 : (fun u : Fin E.m → VS n × RN N =>
      (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y₁ + y₂⟫) * wtLam E μ l u) =
      fun u =>
        ((∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y₁⟫) * wtLam E μ l u) +
        ((∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y₂⟫) * wtLam E μ l u) := by
    funext u; simp_rw [inner_add_right, mul_add, Finset.sum_add_distrib]; ring
  rw [h1, h2, integral_add (integrable_quadLam_Φ0 E μ l w y₁) (integrable_quadLam_Φ0 E μ l w y₂),
    integral_add (integrable_quadLam E μ l w y₁) (integrable_quadLam E μ l w y₂)]
  ring

lemma BformLam_smul_right (E : Exp n N) (μ l : ℝ) (w : ES n N) (c : ℝ) (y : ES n N) :
    BformLam E μ l w (c • y) = c * BformLam E μ l w y := by
  unfold BformLam
  have h1 : (fun u : Fin E.m → VS n × RN N =>
      E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), c • y⟫) * wtLam E μ l u) =
      fun u => c * (E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u) := by
    funext u
    have hs : (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), c • y⟫) =
        c * ∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [real_inner_smul_right]; ring
    rw [hs]; ring
  have h2 : (fun u : Fin E.m → VS n × RN N =>
      (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), c • y⟫) * wtLam E μ l u) =
      fun u => c * ((∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u) := by
    funext u
    have hs : (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), c • y⟫) =
        c * ∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [real_inner_smul_right]; ring
    rw [hs]; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]
  ring

private def BformLamRightLin (E : Exp n N) (μ l : ℝ) (w : ES n N) : ES n N →ₗ[ℝ] ℝ where
  toFun y := BformLam E μ l w y
  map_add' y₁ y₂ := BformLam_add_right E μ l w y₁ y₂
  map_smul' c y := by simp only [RingHom.id_apply, smul_eq_mul]; exact BformLam_smul_right E μ l w c y

private def gammaLamLin (E : Exp n N) (μ l : ℝ) : ES n N →ₗ[ℝ] ES n N where
  toFun w := (InnerProductSpace.toDual ℝ (ES n N)).symm
    (LinearMap.toContinuousLinearMap (BformLamRightLin E μ l w))
  map_add' w₁ w₂ := by
    refine ext_inner_right ℝ fun y => ?_
    rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    show BformLam E μ l (w₁ + w₂) y = BformLam E μ l w₁ y + BformLam E μ l w₂ y
    rw [BformLam_symm E μ l (w₁ + w₂) y, BformLam_add_right,
      BformLam_symm E μ l y w₁, BformLam_symm E μ l y w₂]
  map_smul' c w := by
    refine ext_inner_right ℝ fun y => ?_
    rw [RingHom.id_apply, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    show BformLam E μ l (c • w) y = c * BformLam E μ l w y
    rw [BformLam_symm E μ l (c • w) y, BformLam_smul_right, BformLam_symm E μ l y w]

/-- Second-moment difference operator `Γ_{μ,l} : ES n N →L[ℝ] ES n N` along the scaling path. -/
def gammaLam (E : Exp n N) (μ l : ℝ) : ES n N →L[ℝ] ES n N :=
  LinearMap.toContinuousLinearMap (gammaLamLin E μ l)

theorem inner_gammaLam (E : Exp n N) (μ l : ℝ) (w y : ES n N) :
    ⟪y, gammaLam E μ l w⟫ = BformLam E μ l w y := by
  rw [real_inner_comm]
  change ⟪(InnerProductSpace.toDual ℝ (ES n N)).symm
    (LinearMap.toContinuousLinearMap (BformLamRightLin E μ l w)), y⟫ = BformLam E μ l w y
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem gammaLam_sa (E : Exp n N) (μ l : ℝ) : IsSelfAdjoint (gammaLam E μ l) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro w y
  simp only [ContinuousLinearMap.coe_coe]
  rw [← real_inner_comm (gammaLam E μ l w) y, inner_gammaLam, inner_gammaLam]
  exact BformLam_symm E μ l w y

theorem gammaLam_zero (E : Exp n N) (μ : ℝ) : gammaLam E μ 0 = gammaOp E μ := by
  ext w
  refine ext_inner_left ℝ fun y => ?_
  rw [inner_gammaLam, inner_gammaOp]
  unfold BformLam Bform
  simp_rw [Mcomb_zero, wtLam_zero, FnumLam_zero, FdenLam_zero]

theorem gammaLam_const (E : Exp n N) (μ l c : ℝ) (hΦ : ∀ y, E.Φ0 y = c) :
    gammaLam E μ l = 0 := by
  have hc_pos : 0 < c := by have h0 := (E.Φ0_bd 0).1; rw [hΦ 0] at h0; linarith
  have hden_pos := FdenLam_pos E μ l
  have hFnum : FnumLam E μ l = c * FdenLam E μ l := by
    unfold FnumLam FdenLam; simp_rw [hΦ]; exact integral_const_mul c _
  ext w
  refine ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.zero_apply, inner_zero_right, inner_gammaLam]
  unfold BformLam
  have hnum : (∫ u, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m)) =
      c * ∫ u, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m) := by
    have heq : (fun u : Fin E.m → VS n × RN N =>
        E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u) =
        fun u => c * ((∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u) := by
      funext u; rw [hΦ u]; ring
    rw [heq]; exact integral_const_mul c _
  rw [hnum, hFnum]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hden_ne : FdenLam E μ l ≠ 0 := hden_pos.ne'
  field_simp
  ring

theorem lnFLam_const (E : Exp n N) (μ l : ℝ) (hΦ : ∀ y, E.Φ0 y = 1) :
    lnFLam E μ l = 0 := by
  have hnum : FnumLam E μ l = FdenLam E μ l := by
    unfold FnumLam FdenLam; simp_rw [hΦ, one_mul]
  rw [lnFLam, FLam, hnum, div_self (FdenLam_pos E μ l).ne', Real.log_one]

private lemma continuous_weighted_wtLam (E : Exp n N) (μ : ℝ)
    {Φ : (Fin E.m → VS n × RN N) → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1) :
    Continuous fun l : ℝ => ∫ u, Φ u * wtLam E μ l u ∂(νm E.b N E.m) := by
  rw [continuous_iff_continuousAt]
  intro l₀
  obtain ⟨c, hc, hdom⟩ := dom_wtLam E μ l₀
  have hdom0 : Integrable (fun u : Fin E.m → VS n × RN N => ∏ i, Real.exp (-c * ‖u i‖ ^ 2))
      (νm E.b N E.m) := by
    simpa only [pow_zero, one_mul] using integrable_dom (N := N) (m := E.m) E.hb 0 hc
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun a =>
      (hΦm.mul (continuous_wtLam_sample E μ a).measurable).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds l₀ zero_lt_one) fun a ha =>
      ae_of_all _ fun u => ?_)
    hdom0
    (ae_of_all _ fun u => (continuous_const.mul (continuous_wtLam_param E μ u)).continuousAt)
  have hw : 0 < wtLam E μ a u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
  calc |Φ u| * wtLam E μ a u
      ≤ 1 * wtLam E μ a u := mul_le_mul_of_nonneg_right (hΦb u) hw.le
    _ = wtLam E μ a u := one_mul _
    _ ≤ ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := hdom a ha u

private lemma continuous_FnumLam (E : Exp n N) (μ : ℝ) : Continuous (FnumLam E μ) :=
  continuous_weighted_wtLam E μ E.Φ0_meas (abs_Φ0_le_one E)

private lemma continuous_FdenLam (E : Exp n N) (μ : ℝ) : Continuous (FdenLam E μ) := by
  have heq : FdenLam E μ = fun l => ∫ u, (1 : ℝ) * wtLam E μ l u ∂(νm E.b N E.m) := by
    funext l; simp [FdenLam]
  rw [heq]
  exact continuous_weighted_wtLam E μ (Φ := fun _ => (1 : ℝ)) measurable_const
    (fun _ => by norm_num)

private lemma continuous_weighted_quadLam (E : Exp n N) (μ : ℝ)
    {Φ : (Fin E.m → VS n × RN N) → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ u, |Φ u| ≤ 1)
    (w y : ES n N) :
    Continuous fun l : ℝ =>
      ∫ u, Φ u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m) := by
  rw [continuous_iff_continuousAt]
  intro l₀
  obtain ⟨c, hc, hdom⟩ := dom_wtLam E μ l₀
  have hdom1 := integrable_dom (N := N) (m := E.m) E.hb 1 hc
  set B : ℝ := |l₀| + 1
  set C : ℝ := 2 * cupLam E μ B ^ 2 * ‖w‖ * ‖y‖
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun a =>
      ((hΦm.mul (continuous_quadLam_sample E μ a w y).measurable).mul
        (continuous_wtLam_sample E μ a).measurable).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds l₀ zero_lt_one) fun a ha =>
      ae_of_all _ fun u => ?_)
    (hdom1.const_mul C)
    (ae_of_all _ fun u =>
      ((continuous_const.mul (continuous_quadLam_param E μ u w y)).mul
        (continuous_wtLam_param E μ u)).continuousAt)
  have hw : 0 < wtLam E μ a u := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw]
  have hq := abs_sum_inner_mul_lam_le E μ (abs_le_of_mem_ball ha) u w y
  have hwt := hdom a ha u
  have hC : 0 ≤ C := by positivity
  calc |Φ u| * |∑ i, ⟪Mcomb E μ a (toES n N (u i)), w⟫ * ⟪Mcomb E μ a (toES n N (u i)), y⟫| *
          wtLam E μ a u
      ≤ 1 * (C * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul (hΦb u) hq (abs_nonneg _) zero_le_one) hwt hw.le ?_
        positivity
    _ = C * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring

theorem continuous_BformLam (E : Exp n N) (μ : ℝ) (w y : ES n N) :
    Continuous fun l : ℝ => BformLam E μ l w y := by
  have h1 := continuous_weighted_quadLam E μ E.Φ0_meas (abs_Φ0_le_one E) w y
  have h2 : Continuous fun l : ℝ =>
      ∫ u, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), y⟫) * wtLam E μ l u ∂(νm E.b N E.m) := by
    have heq := continuous_weighted_quadLam E μ (Φ := fun _ => (1 : ℝ)) measurable_const
      (fun _ => by norm_num) w y
    simpa only [one_mul] using heq
  unfold BformLam
  exact continuous_const.mul
    ((h1.div (continuous_FnumLam E μ) fun l => (FnumLam_pos E μ l).ne').sub
      (h2.div (continuous_FdenLam E μ) fun l => (FdenLam_pos E μ l).ne'))

theorem continuous_gammaLam_apply (E : Exp n N) (μ : ℝ) (w : ES n N) :
    Continuous fun l : ℝ => gammaLam E μ l w := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  have heq : (fun l : ℝ => gammaLam E μ l w) =
      fun l => ∑ k, BformLam E μ l w (b k) • b k := by
    funext l
    rw [← b.sum_repr' (gammaLam E μ l w)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_gammaLam]
  rw [heq]
  exact continuous_finsetSum _ fun k _ => (continuous_BformLam E μ w (b k)).smul continuous_const

/-! ## Derivative of `lnFLam` and trace identity (`I_Prop209a`) -/

private lemma hasDerivAt_integral_wtLam (E : Exp n N) (μ : ℝ)
    {g : (Fin E.m → VS n × RN N) → ℝ} (hg : Measurable g) (hgb : ∀ u, |g u| ≤ 1) (l₀ : ℝ) :
    HasDerivAt (fun l => ∫ u, g u * wtLam E μ l u ∂(νm E.b N E.m))
      (∫ u, (-(tauLam E μ l₀ u)) * g u * wtLam E μ l₀ u ∂(νm E.b N E.m)) l₀ := by
  obtain ⟨c, hc, hdom⟩ := dom_wtLam E μ l₀
  set B : ℝ := |l₀| + 1
  set K : ℝ := 4 * π * ‖PJ E μ‖ * cupLam E μ B ^ 2
  have hbound_int : Integrable (fun u : Fin E.m → VS n × RN N =>
      K * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2))) (νm E.b N E.m) :=
    (integrable_dom (N := N) (m := E.m) E.hb 1 hc).const_mul K
  have hmeasF : ∀ l, AEStronglyMeasurable (fun u => g u * wtLam E μ l u) (νm E.b N E.m) :=
    fun l => (hg.mul (continuous_wtLam_sample E μ l).measurable).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun u => (-(tauLam E μ l₀ u)) * g u * wtLam E μ l₀ u) (νm E.b N E.m) :=
    (((continuous_tauLam_sample E μ l₀).measurable.neg.mul hg).mul
      (continuous_wtLam_sample E μ l₀).measurable).aestronglyMeasurable
  have hbd : ∀ u : Fin E.m → VS n × RN N, ∀ l ∈ Metric.ball l₀ 1,
      ‖(-(tauLam E μ l u)) * g u * wtLam E μ l u‖ ≤
        K * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by
    intro u l hl
    have hw : 0 < wtLam E μ l u := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hw]
    have ht := abs_tauLam_le E μ (abs_le_of_mem_ball hl) u
    have hwt := hdom l hl u
    have hK : 0 ≤ K := by positivity
    calc |tauLam E μ l u| * |g u| * wtLam E μ l u
        ≤ (K * (1 + ∑ i, ‖u i‖ ^ 2) ^ 1) * 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2) := by
          refine mul_le_mul (mul_le_mul ht (hgb u) (abs_nonneg _) (by positivity)) hwt hw.le ?_
          positivity
      _ = K * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)) := by ring
  have hdiff : ∀ u : Fin E.m → VS n × RN N, ∀ l : ℝ,
      HasDerivAt (fun t => g u * wtLam E μ t u)
        ((-(tauLam E μ l u)) * g u * wtLam E μ l u) l := by
    intro u l
    have := (hasDerivAt_wtLam E μ l u).const_mul (g u)
    convert this using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := νm E.b N E.m)
    (F := fun l u => g u * wtLam E μ l u)
    (F' := fun l u => (-(tauLam E μ l u)) * g u * wtLam E μ l u)
    (x₀ := l₀) (bound := fun u : Fin E.m → VS n × RN N =>
      K * ((1 + ∑ i, ‖u i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖u i‖ ^ 2)))
    (s := Metric.ball l₀ 1) (Metric.ball_mem_nhds l₀ one_pos) (Eventually.of_forall hmeasF)
    (integrable_wtLam_weighted E μ l₀ hg hgb) hmeasF'
    (Eventually.of_forall hbd) hbound_int (Eventually.of_forall fun u l _ => hdiff u l)).2

/-- Trace identity `tr(PJ ∘L gammaLam) = E[tauLam] - E_Φ[tauLam] / FLam`. -/
theorem tr_PJ_gammaLam (E : Exp n N) (μ l : ℝ) :
    trE (PJ E μ ∘L gammaLam E μ l) =
      (∫ u, tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m)) / FdenLam E μ l -
      ((∫ u, E.Φ0 u * tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m)) / FdenLam E μ l) /
        FLam E μ l := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  have hparseval : ∀ x : ES n N,
      ∑ k, ⟪x, b k⟫ * ⟪x, ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫ = ⟪x, PJ E μ x⟫ := by
    intro x
    have hk : ∀ k, ⟪x, ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫ = ⟪b k, PJ E μ x⟫ := fun k => by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp_rw [hk]
    exact b.sum_inner_mul_inner x (PJ E μ x)
  have htr : trE (PJ E μ ∘L gammaLam E μ l) =
      ∑ k, BformLam E μ l (b k) (ContinuousLinearMap.adjoint (PJ E μ) (b k)) := by
    unfold trE
    rw [LinearMap.trace_eq_sum_inner (PJ E μ ∘L gammaLam E μ l).toLinearMap b]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_gammaLam]
  set S₁ : ℝ := ∑ k, ∫ u, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
      ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
      wtLam E μ l u ∂(νm E.b N E.m)
  set S₂ : ℝ := ∑ k, ∫ u, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
      ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
      wtLam E μ l u ∂(νm E.b N E.m)
  have htrS : trE (PJ E μ ∘L gammaLam E μ l) =
      2 * π * (S₁ / FnumLam E μ l - S₂ / FdenLam E μ l) := by
    rw [htr]
    simp only [BformLam, S₁, S₂]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hS₁ : ∫ u, E.Φ0 u * tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m) = (-2 * π) * S₁ := by
    have hsum : S₁ = ∫ u, ∑ k, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
        wtLam E μ l u ∂(νm E.b N E.m) :=
      (integral_finsetSum Finset.univ fun k _ =>
        integrable_quadLam_Φ0 E μ l (b k) (ContinuousLinearMap.adjoint (PJ E μ) (b k))).symm
    rw [hsum, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hpt : ∑ k, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
          wtLam E μ l u =
        E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫) *
          wtLam E μ l u := by
      calc _ = (∑ k, E.Φ0 u * (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
              ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫)) *
              wtLam E μ l u := by rw [Finset.sum_mul]
        _ = (E.Φ0 u * ∑ k, ∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
              ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
              wtLam E μ l u := by rw [← Finset.mul_sum]
        _ = (E.Φ0 u * ∑ i, ∑ k, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
              ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
              wtLam E μ l u := by rw [Finset.sum_comm]
        _ = _ := by simp_rw [hparseval]
    dsimp only
    rw [hpt, tauLam]
    ring
  have hS₂ : ∫ u, tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m) = (-2 * π) * S₂ := by
    have hsum : S₂ = ∫ u, ∑ k, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
        ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
        wtLam E μ l u ∂(νm E.b N E.m) :=
      (integral_finsetSum Finset.univ fun k _ =>
        integrable_quadLam E μ l (b k) (ContinuousLinearMap.adjoint (PJ E μ) (b k))).symm
    rw [hsum, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hpt : ∑ k, (∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
          ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
          wtLam E μ l u =
        (∑ i, ⟪Mcomb E μ l (toES n N (u i)), PJ E μ (Mcomb E μ l (toES n N (u i)))⟫) *
          wtLam E μ l u := by
      calc _ = (∑ k, ∑ i, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
              ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
              wtLam E μ l u := by rw [Finset.sum_mul]
        _ = (∑ i, ∑ k, ⟪Mcomb E μ l (toES n N (u i)), b k⟫ *
              ⟪Mcomb E μ l (toES n N (u i)), ContinuousLinearMap.adjoint (PJ E μ) (b k)⟫) *
              wtLam E μ l u := by rw [Finset.sum_comm]
        _ = _ := by simp_rw [hparseval]
    dsimp only
    rw [hpt, tauLam]
    ring
  rw [htrS, FLam, hS₁, hS₂]
  have hden : FdenLam E μ l ≠ 0 := (FdenLam_pos E μ l).ne'
  have hnum : FnumLam E μ l ≠ 0 := (FnumLam_pos E μ l).ne'
  field_simp
  ring

/-- Logarithmic derivative along the scaling path: `d/dl lnFLam E μ l = trE (PJ E μ ∘L gammaLam E μ l)`. -/
theorem hasDerivAt_lnFLam (E : Exp n N) (μ l : ℝ) :
    HasDerivAt (lnFLam E μ) (trE (PJ E μ ∘L gammaLam E μ l)) l := by
  have hnum : HasDerivAt (FnumLam E μ)
      (-(∫ u, E.Φ0 u * tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m))) l := by
    have h := hasDerivAt_integral_wtLam E μ E.Φ0_meas (abs_Φ0_le_one E) l
    refine h.congr_deriv ?_
    rw [← integral_neg]
    congr 1; funext u; ring
  have hden : HasDerivAt (FdenLam E μ)
      (-(∫ u, tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m))) l := by
    have h := hasDerivAt_integral_wtLam E μ (g := fun _ => (1 : ℝ)) measurable_const
      (fun _ => by norm_num) l
    have heq : FdenLam E μ = fun t => ∫ u, (1 : ℝ) * wtLam E μ t u ∂(νm E.b N E.m) := by
      funext t; simp [FdenLam]
    rw [heq]
    refine h.congr_deriv ?_
    rw [← integral_neg]
    congr 1; funext u; ring
  have hFpos : 0 < FLam E μ l := lt_of_lt_of_le (by norm_num) (FLam_ge_half E μ l)
  have hDpos : 0 < FdenLam E μ l := FdenLam_pos E μ l
  have hquot : HasDerivAt (FLam E μ)
      ((-(∫ u, E.Φ0 u * tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m)) * FdenLam E μ l -
        FnumLam E μ l * (-(∫ u, tauLam E μ l u * wtLam E μ l u ∂(νm E.b N E.m)))) /
        FdenLam E μ l ^ 2) l :=
    hnum.div hden hDpos.ne'
  have hlog := hquot.log hFpos.ne'
  refine hlog.congr_deriv ?_
  rw [tr_PJ_gammaLam E μ l]
  have hDne : FdenLam E μ l ≠ 0 := hDpos.ne'
  have hFne : FLam E μ l ≠ 0 := hFpos.ne'
  have hNne : FnumLam E μ l ≠ 0 := (FnumLam_pos E μ l).ne'
  unfold FLam at hFne ⊢
  field_simp
  ring

/-! ## Step-2 matrix `matLam`, integrated mean `GmOfExp`, and `prop209a_of_exp` -/

/-- Matrix of `J_μ^T Γ_{μ,l} K_0` in the standard orthonormal basis of `VS n`. -/
def matLam (E : Exp n N) (μ l : ℝ) : U11N4.Mat n :=
  Matrix.of fun i k =>
    ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,
      ContinuousLinearMap.adjoint (E.Jμ μ)
        (gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫

lemma matLam_apply (E : Exp n N) (μ l : ℝ) (i k : Fin n) :
    matLam E μ l i k =
      ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,
        ContinuousLinearMap.adjoint (E.Jμ μ)
          (gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫ := rfl

lemma continuous_matLam_entry (E : Exp n N) (μ : ℝ) (i k : Fin n) :
    Continuous fun l : ℝ => matLam E μ l i k := by
  have heq : (fun l : ℝ => matLam E μ l i k) =
      fun l => BformLam E μ l
        (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))
        (E.Jμ μ ((EuclideanSpace.basisFun (Fin n) ℝ) i)) := by
    funext l
    rw [matLam_apply, ContinuousLinearMap.adjoint_inner_right, inner_gammaLam]
  rw [heq]
  exact continuous_BformLam E μ _ _

lemma trace_matLam (E : Exp n N) (μ l : ℝ) :
    Matrix.trace (matLam E μ l) = trE (PJ E μ ∘L gammaLam E μ l) := by
  have hcomm : trE (PJ E μ ∘L gammaLam E μ l) = trE (gammaLam E μ l ∘L PJ E μ) := by
    unfold trE
    exact LinearMap.trace_mul_comm ℝ (PJ E μ).toLinearMap (gammaLam E μ l).toLinearMap
  rw [hcomm]
  unfold trE
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).prod (EuclideanSpace.basisFun (Fin N) ℝ)
  rw [LinearMap.trace_eq_sum_inner (gammaLam E μ l ∘L PJ E μ).toLinearMap b,
    Fintype.sum_sum_type]
  have hright : ∑ j : Fin N,
      ⟪b (Sum.inr j), (gammaLam E μ l ∘L PJ E μ).toLinearMap (b (Sum.inr j))⟫ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hP0 : PJ E μ (b (Sum.inr j)) = 0 := by
      rw [PJ_apply]
      have h1 : (ofES n N (b (Sum.inr j))).1 = 0 := by
        simp [b, OrthonormalBasis.prod_apply, ofES]
      rw [h1, map_zero]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hP0, map_zero,
      inner_zero_right]
  rw [hright, add_zero]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbL : b (Sum.inl i) = K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
    simp [b, OrthonormalBasis.prod_apply, K0CLM_apply, toES]
  have hPL : PJ E μ (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) i)) =
      E.Jμ μ ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
    rw [PJ_apply]
    rfl
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hbL, hPL, matLam_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (gammaLam_sa E μ l)
  have h1 := hsym (E.Jμ μ ((EuclideanSpace.basisFun (Fin n) ℝ) i))
    (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) i))
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [← h1, real_inner_comm]

/-- Scaling-path length `h_λ = max 0 (ln(σplus / E.σ0))`. -/
def hLam (E : Exp n N) (σplus : ℝ) : ℝ := max 0 (Real.log (σplus / E.σ0))

lemma hLam_nonneg (E : Exp n N) (σplus : ℝ) : 0 ≤ hLam E σplus := le_max_left _ _

/-- Step-2 mean matrix `G_b = ∫_0^{h_λ} J_{μ_b}^T Γ_{μ_b,l} K_0 dl` constructed from `E`. -/
def GmOfExp (E : Exp n N) (σplus : ℝ) (b : Bool) : U11N4.Mat n :=
  Matrix.of fun i k =>
    ∫ l in (0 : ℝ)..hLam E σplus, matLam E (U11N4.NearOrthModel.mu (N := N) b) l i k

/-- Step-2 endpoint log-acceptance `ln F(μ_b, h_λ)` constructed from `E`. -/
def lnFendOfExp (E : Exp n N) (σplus : ℝ) (b : Bool) : ℝ :=
  lnFLam E (U11N4.NearOrthModel.mu (N := N) b) (hLam E σplus)

lemma GmOfExp_const (E : Exp n N) (σplus c : ℝ) (hΦ : ∀ y, E.Φ0 y = c) (b : Bool) :
    GmOfExp E σplus b = 0 := by
  ext i k
  change ∫ l in (0 : ℝ)..hLam E σplus, matLam E (U11N4.NearOrthModel.mu (N := N) b) l i k = 0
  have h0 : ∀ l, matLam E (U11N4.NearOrthModel.mu (N := N) b) l i k = 0 := fun l => by
    rw [matLam_apply, gammaLam_const E _ l c hΦ]
    simp
  simp [h0]

lemma lnFendOfExp_const (E : Exp n N) (σplus : ℝ) (hΦ : ∀ y, E.Φ0 y = 1) (b : Bool) :
    lnFendOfExp E σplus b = 0 :=
  lnFLam_const E _ _ hΦ

/-- Unconditional proof of `U11N4.I_Prop209a` for the step-2 mean matrix `GmOfExp E σplus` and
endpoint log-acceptance `lnFendOfExp E σplus` constructed from any slot experiment `E`. -/
theorem prop209a_of_exp (E : Exp n N) (σplus : ℝ) (wok : Prop) :
    U11N4.I_Prop209a wok (GmOfExp E σplus) (lnFendOfExp E σplus)
      (fun b => E.lnF (U11N4.NearOrthModel.mu (N := N) b)) := by
  intro _ b
  set μ : ℝ := U11N4.NearOrthModel.mu (N := N) b
  set H : ℝ := hLam E σplus
  have hint_entry : ∀ i : Fin n,
      IntervalIntegrable (fun l => matLam E μ l i i) volume 0 H :=
    fun i => (continuous_matLam_entry E μ i i).intervalIntegrable 0 H
  have htr_int : Matrix.trace (GmOfExp E σplus b) =
      ∫ l in (0 : ℝ)..H, Matrix.trace (matLam E μ l) := by
    unfold Matrix.trace Matrix.diag GmOfExp
    simp only [Matrix.of_apply]
    exact (intervalIntegral.integral_finsetSum fun i _ => hint_entry i).symm
  rw [htr_int]
  have heq_fn : (fun l => Matrix.trace (matLam E μ l)) =
      fun l => trE (PJ E μ ∘L gammaLam E μ l) :=
    funext fun l => trace_matLam E μ l
  rw [heq_fn]
  have hint_tr : IntervalIntegrable (fun l => trE (PJ E μ ∘L gammaLam E μ l)) volume 0 H := by
    rw [← heq_fn]
    exact (continuous_finsetSum Finset.univ fun i _ =>
      continuous_matLam_entry E μ i i).intervalIntegrable 0 H
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun l _ => hasDerivAt_lnFLam E μ l) hint_tr
  rw [hftc, lnFLam_zero]
  rfl

/-! ## Bridge to `U11H2.Model` and `U11H2.Triple` along `λ` and `prop209b_lambda_of_exp` -/

/-- Closed subgroup `L_l (G_0)` of `ES n N` supporting the `λ`-path Gaussian law. -/
def GsubLam (E : Exp n N) (μ l : ℝ) : AddSubgroup (ES n N) :=
  (U11N11.G0Sub E.b N).map (Llam E μ l).toLinearMap.toAddMonoidHom

lemma isClosed_GsubLam (E : Exp n N) (μ l : ℝ) :
    IsClosed (GsubLam E μ l : Set (ES n N)) := by
  have hset : (GsubLam E μ l : Set (ES n N)) =
      (LlamEquiv E μ l) '' (U11N11.G0Sub E.b N : Set (ES n N)) := by
    ext x
    simp [GsubLam, LlamEquiv]
  rw [hset, (LlamEquiv E μ l).isClosed_image]
  exact U11N11.isClosed_G0Sub E.hb

private lemma ofES_fst_Mμ_local (E : Exp n N) (a : ℝ) (x : ES n N) :
    (ofES n N (Mμ E.Ei a x)).1 = (ofES n N x).1 := by
  let v : VS n := (ofES n N x).1
  let r : RN N := (ofES n N x).2
  have hsplit : x = toES n N (v, 0) + toES n N (0, r) := by
    change toESL n N (v, r) = toESL n N (v, 0) + toESL n N (0, r)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hEi : E.Ei x = E.Ei (toES n N (0, r)) := by
    rw [hsplit, map_add, (E.Ei_noise v).1, zero_add]
  have hfst0 : (ofES n N (E.Ei x)).1 = 0 := by
    rw [hEi]; exact (E.Ei_noise v).2 r
  rw [Mμ_apply]
  change (ofES n N x).1 + (Real.exp (-a) - 1) • (ofES n N (E.Ei x)).1 = (ofES n N x).1
  rw [hfst0, smul_zero, add_zero]

private lemma Mμ_mem_G0Sub_local (E : Exp n N) (a : ℝ) {x : ES n N}
    (hx : x ∈ U11N11.G0Sub E.b N) :
    Mμ E.Ei a x ∈ U11N11.G0Sub E.b N := by
  obtain ⟨z, r, rfl⟩ := hx
  set y : ES n N := Mμ E.Ei a (toES n N (latPt E.b z, r))
  refine ⟨z, (ofES n N y).2, ?_⟩
  have hfst : (ofES n N y).1 = latPt E.b z := by
    change (ofES n N (Mμ E.Ei a (toES n N (latPt E.b z, r)))).1 = latPt E.b z
    rw [ofES_fst_Mμ_local]; rfl
  rw [← hfst]; rfl

private lemma mem_GsubLam_iff (E : Exp n N) (μ l : ℝ) {x : ES n N} :
    x ∈ GsubLam E μ l ↔
      ∃ z : Fin n → ℤ, ∃ r : RN N, x = Mcomb E μ l (toES n N (latPt E.b z, r)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : Mμ E.Ei (-μ) y ∈ U11N11.G0Sub E.b N := Mμ_mem_G0Sub_local E (-μ) hy
    obtain ⟨z, r, hzr⟩ := hy'
    refine ⟨z, r, ?_⟩
    have hinv := DFunLike.congr_fun (Mμ_invertible E.Ei_idem μ).1 y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hinv
    change Llam E μ l y = Llam E μ l (Mμ E.Ei μ (toES n N (latPt E.b z, r)))
    rw [← hzr, hinv]
  · rintro ⟨z, r, rfl⟩
    exact ⟨Mμ E.Ei μ (toES n N (latPt E.b z, r)),
      Mμ_mem_G0Sub_local E μ ⟨z, r, rfl⟩, rfl⟩

private def coordZLam (E : Exp n N) (μ l : ℝ) (g : ↥(GsubLam E μ l)) : Fin n → ℤ :=
  Classical.choose ((mem_GsubLam_iff E μ l).1 g.2)

private lemma latPt_coordZLam (E : Exp n N) (μ l : ℝ) (g : ↥(GsubLam E μ l)) :
    latPt E.b (coordZLam E μ l g) = (ofES n N (McombInv E μ l g.1)).1 := by
  obtain ⟨r, hr⟩ := Classical.choose_spec ((mem_GsubLam_iff E μ l).1 g.2)
  have hinv := DFunLike.congr_fun (Mcomb_invertible E μ l).2
    (toES n N (latPt E.b (coordZLam E μ l g), r))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hinv
  have h1 : McombInv E μ l g.1 = toES n N (latPt E.b (coordZLam E μ l g), r) := by
    rw [hr]; exact hinv
  rw [h1]; rfl

private lemma latPt_add_local (b : Fin n → VS n) (z₁ z₂ : Fin n → ℤ) :
    latPt b (z₁ + z₂) = latPt b z₁ + latPt b z₂ := by
  simp [latPt, add_smul, Finset.sum_add_distrib]

private lemma latPt_sub_local (b : Fin n → VS n) (z₁ z₂ : Fin n → ℤ) :
    latPt b (z₁ - z₂) = latPt b z₁ - latPt b z₂ := by
  simp [latPt, sub_smul, Finset.sum_sub_distrib]

private lemma latPt_sep_local {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z₁ z₂ : Fin n → ℤ, z₁ ≠ z₂ → δ ≤ ‖latPt b z₁ - latPt b z₂‖ := by
  obtain ⟨α, hα, hcoerc⟩ := exists_pos_le_norm_latPt_sq hb
  refine ⟨Real.sqrt α, Real.sqrt_pos.2 hα, fun z₁ z₂ hne => ?_⟩
  have hdiff : ∃ i : Fin n, z₁ i - z₂ i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext fun i => sub_eq_zero.1 (h i))
  obtain ⟨i₀, hi₀⟩ := hdiff
  have h1 : (1 : ℝ) ≤ ((z₁ i₀ - z₂ i₀ : ℤ) : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |z₁ i₀ - z₂ i₀| := Int.one_le_abs hi₀
    have habsR : (1 : ℝ) ≤ |(z₁ i₀ - z₂ i₀ : ℝ)| := by exact_mod_cast habs
    simpa [sq_abs] using pow_le_pow_left₀ zero_le_one habsR 2
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, ((z₁ - z₂) i : ℝ) ^ 2 := by
    calc (1 : ℝ) ≤ (((z₁ - z₂) i₀ : ℤ) : ℝ) ^ 2 := by simpa [Pi.sub_apply] using h1
      _ ≤ ∑ i : Fin n, ((z₁ - z₂) i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n => (((z₁ - z₂) i : ℤ) : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
  have hnorm_sq : α ≤ ‖latPt b z₁ - latPt b z₂‖ ^ 2 := by
    rw [← latPt_sub_local]
    calc α = α * 1 := (mul_one α).symm
      _ ≤ α * ∑ i : Fin n, ((z₁ - z₂) i : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum hα.le
      _ ≤ ‖latPt b (z₁ - z₂)‖ ^ 2 := hcoerc (z₁ - z₂)
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt hα.le]; exact hnorm_sq) (norm_nonneg _)

private def psiLamEquiv (E : Exp n N) (μ l : ℝ) :
    (Fin n → ℤ) × RN N ≃+ ↥(GsubLam E μ l) where
  toFun p := ⟨Mcomb E μ l (toES n N (latPt E.b p.1, p.2)),
    (mem_GsubLam_iff E μ l).2 ⟨p.1, p.2, rfl⟩⟩
  invFun g := (coordZLam E μ l g, (ofES n N (McombInv E μ l g.1)).2)
  left_inv p := by
    have hinv := DFunLike.congr_fun (Mcomb_invertible E μ l).2
      (toES n N (latPt E.b p.1, p.2))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hinv
    refine Prod.ext ?_ ?_
    · apply latPt_injective E.hb
      rw [latPt_coordZLam]
      change (ofES n N (McombInv E μ l (Mcomb E μ l (toES n N (latPt E.b p.1, p.2))))).1 =
        latPt E.b p.1
      rw [hinv]; rfl
    · change (ofES n N (McombInv E μ l (Mcomb E μ l (toES n N (latPt E.b p.1, p.2))))).2 = p.2
      rw [hinv]; rfl
  right_inv g := by
    apply Subtype.ext
    have hfst : latPt E.b (coordZLam E μ l g) = (ofES n N (McombInv E μ l g.1)).1 :=
      latPt_coordZLam E μ l g
    have heq : toES n N (latPt E.b (coordZLam E μ l g), (ofES n N (McombInv E μ l g.1)).2) =
        McombInv E μ l g.1 := by
      rw [hfst]; rfl
    change Mcomb E μ l (toES n N (latPt E.b (coordZLam E μ l g),
      (ofES n N (McombInv E μ l g.1)).2)) = g.1
    rw [heq]
    have hinv := DFunLike.congr_fun (Mcomb_invertible E μ l).1 g.1
    simpa using hinv
  map_add' p q := by
    apply Subtype.ext
    change Mcomb E μ l (toESL n N (latPt E.b (p.1 + q.1), p.2 + q.2)) =
      Mcomb E μ l (toESL n N (latPt E.b p.1, p.2)) + Mcomb E μ l (toESL n N (latPt E.b q.1, q.2))
    rw [latPt_add_local, ← Prod.mk_add_mk, map_add, map_add]

private lemma continuous_psiLamEquiv (E : Exp n N) (μ l : ℝ) :
    Continuous (psiLamEquiv E μ l) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun p : (Fin n → ℤ) × RN N =>
    Mcomb E μ l (toESL n N (latPt E.b p.1, p.2))
  exact (Mcomb E μ l).continuous.comp
    ((toESL n N).continuous.comp
      (((continuous_of_discreteTopology (f := latPt E.b)).comp continuous_fst).prodMk
        continuous_snd))

private lemma continuous_psiLamEquiv_symm (E : Exp n N) (μ l : ℝ) :
    Continuous (psiLamEquiv E μ l).symm := by
  change Continuous fun g : ↥(GsubLam E μ l) =>
    (coordZLam E μ l g, (ofES n N (McombInv E μ l g.1)).2)
  refine Continuous.prodMk ?_ ?_
  · obtain ⟨δ, hδ, hsep⟩ := latPt_sep_local E.hb
    set M : ℝ := ‖McombInv E μ l‖ + 1
    have hM : 0 < M := by positivity
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, nhds_discrete (Fin n → ℤ), Filter.tendsto_pure]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds g₀ (div_pos hδ hM)) fun g hg => ?_
    by_contra hne
    have hge := hsep (coordZLam E μ l g) (coordZLam E μ l g₀) hne
    have hlt : dist g.1 g₀.1 < δ / M := by
      simpa [Subtype.dist_eq] using Metric.mem_ball.1 hg
    have hle1 : ‖latPt E.b (coordZLam E μ l g) - latPt E.b (coordZLam E μ l g₀)‖ ≤
        ‖McombInv E μ l (g.1 - g₀.1)‖ := by
      rw [latPt_coordZLam, latPt_coordZLam, ← adjoint_K0CLM_apply, ← adjoint_K0CLM_apply,
        ← map_sub, ← map_sub]
      exact norm_adjoint_K0CLM_le _
    have hle2 : ‖McombInv E μ l (g.1 - g₀.1)‖ ≤ M * dist g.1 g₀.1 := by
      rw [dist_eq_norm]
      calc ‖McombInv E μ l (g.1 - g₀.1)‖
          ≤ ‖McombInv E μ l‖ * ‖g.1 - g₀.1‖ := (McombInv E μ l).le_opNorm _
        _ ≤ M * ‖g.1 - g₀.1‖ := mul_le_mul_of_nonneg_right (by simp only [M]; linarith) (norm_nonneg _)
    have hlt' : M * dist g.1 g₀.1 < δ := by
      have := (lt_div_iff₀ hM).1 hlt
      linarith
    linarith
  · exact continuous_snd.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).continuous.comp
        ((McombInv E μ l).continuous.comp continuous_subtype_val))

private lemma isAddHaarMeasure_count_fin_int (n : ℕ) :
    Measure.IsAddHaarMeasure (Measure.count : Measure (Fin n → ℤ)) where
  lt_top_of_isCompact K hK := (Measure.count_apply_lt_top (s := K)).2 hK.finite_of_discrete
  map_add_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply (measurable_const_add g) hs,
      ← Measure.count_injective_image (add_right_injective g),
      Set.image_preimage_eq s (add_left_surjective g)]
  open_pos U _ hne := Measure.count_ne_zero hne

private def φ1LamEquiv (E : Exp n N) (μ l : ℝ) : (VS n × RN N) ≃L[ℝ] ES n N where
  toFun p := Mcomb E μ l (toES n N p)
  map_add' p q := by
    change Mcomb E μ l (toESL n N (p + q)) = Mcomb E μ l (toESL n N p) + Mcomb E μ l (toESL n N q)
    rw [map_add, map_add]
  map_smul' c p := by
    change Mcomb E μ l (toESL n N (c • p)) = c • Mcomb E μ l (toESL n N p)
    rw [map_smul, map_smul]
  invFun x := ofES n N (McombInv E μ l x)
  left_inv p := by
    have h := DFunLike.congr_fun (Mcomb_invertible E μ l).2 (toES n N p)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h
    exact congrArg (ofES n N) h
  right_inv x := by
    change Mcomb E μ l (McombInv E μ l x) = x
    have h := DFunLike.congr_fun (Mcomb_invertible E μ l).1 x
    simpa using h
  continuous_toFun := (Mcomb E μ l).continuous.comp (toESL n N).continuous
  continuous_invFun := (WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).continuous.comp
    (McombInv E μ l).continuous

private def φ1LamMeasEquiv (E : Exp n N) (μ l : ℝ) : (VS n × RN N) ≃ᵐ ES n N :=
  (φ1LamEquiv E μ l).toHomeomorph.toMeasurableEquiv

private def φmLamMeasEquiv (E : Exp n N) (μ l : ℝ) :
    (Fin E.m → VS n × RN N) ≃ᵐ (Fin E.m → ES n N) :=
  MeasurableEquiv.piCongrRight fun _ => φ1LamMeasEquiv E μ l

/-- Single-sample Gaussian probability law on `ES n N` supported on `GsubLam E μ l`. -/
def expLaw1Lam (E : Exp n N) (μ l : ℝ) : Measure (ES n N) :=
  (ENNReal.ofReal (Z1Lam E μ l))⁻¹ •
    ((ν1 E.b N).withDensity (fun p => ENNReal.ofReal (w1Lam E μ l p))).map
      (φ1LamMeasEquiv E μ l)

private lemma isProbabilityMeasure_expLaw1Lam (E : Exp n N) (μ l : ℝ) :
    IsProbabilityMeasure (expLaw1Lam E μ l) := by
  refine ⟨?_⟩
  unfold expLaw1Lam
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (φ1LamMeasEquiv E μ l).measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_w1Lam E μ l)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  change (ENNReal.ofReal (Z1Lam E μ l))⁻¹ * ENNReal.ofReal (Z1Lam E μ l) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (Z1Lam_pos E μ l)).ne' ENNReal.ofReal_ne_top

private lemma νY_eq_map_count_local (b : Fin n → VS n) :
    νY b = Measure.count.map (latPt b) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count, Measure.sum_apply _
      (hs.preimage (measurable_of_countable _)), νY, Measure.sum_apply _ hs]
  refine tsum_congr fun z => ?_
  rw [Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _)), Measure.dirac_apply' _ hs]
  by_cases h : latPt b z ∈ s <;> simp [h]

private lemma ν1_eq_map_prod_local (b : Fin n → VS n) (N : ℕ) :
    ν1 b N = (Measure.count.prod (volume : Measure (RN N))).map (Prod.map (latPt b) id) := by
  rw [ν1, νY_eq_map_count_local b]
  calc (Measure.count.map (latPt b)).prod (volume : Measure (RN N))
      = (Measure.count.map (latPt b)).prod ((volume : Measure (RN N)).map id) := by
          rw [Measure.map_id]
    _ = (Measure.count.prod (volume : Measure (RN N))).map (Prod.map (latPt b) id) :=
          Measure.map_prod_map Measure.count volume (measurable_of_countable _) measurable_id

theorem isDG_expLaw1Lam (E : Exp n N) (μ l : ℝ) :
    U11H2.IsDG (GsubLam E μ l) (expLaw1Lam E μ l) := by
  let ν0 : Measure ((Fin n → ℤ) × RN N) := Measure.count.prod volume
  have : Measure.IsAddHaarMeasure (Measure.count : Measure (Fin n → ℤ)) :=
    isAddHaarMeasure_count_fin_int n
  have : Measure.IsAddHaarMeasure ν0 := Measure.prod.instIsAddHaarMeasure _ _
  have hhaar : Measure.IsAddHaarMeasure (ν0.map (psiLamEquiv E μ l)) :=
    AddEquiv.isAddHaarMeasure_map ν0 (psiLamEquiv E μ l) (continuous_psiLamEquiv E μ l)
      (continuous_psiLamEquiv_symm E μ l)
  refine ⟨ν0.map (psiLamEquiv E μ l), (ENNReal.ofReal (Z1Lam E μ l))⁻¹, hhaar, ?_⟩
  unfold expLaw1Lam
  congr 1
  ext s hs
  have hψm : Measurable (psiLamEquiv E μ l) := (continuous_psiLamEquiv E μ l).measurable
  have hφm : Measurable (φ1LamMeasEquiv E μ l) := (φ1LamMeasEquiv E μ l).measurable
  have hembm : Measurable (Prod.map (latPt E.b) (id : RN N → RN N)) :=
    (measurable_of_countable _).prodMap measurable_id
  have hgw : Measurable (fun g : ↥(GsubLam E μ l) => U11H2.gaussW (g : ES n N)) := by
    unfold U11H2.gaussW
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.norm.pow 2))).measurable.ennreal_ofReal
  have hw1m : Measurable (fun p : VS n × RN N => ENNReal.ofReal (w1Lam E μ l p)) :=
    (continuous_w1Lam E μ l).measurable.ennreal_ofReal
  rw [Measure.map_apply hφm hs, withDensity_apply _ (hs.preimage hφm),
    ← lintegral_indicator (hs.preimage hφm), ν1_eq_map_prod_local E.b N,
    lintegral_map (hw1m.indicator (hs.preimage hφm)) hembm]
  rw [Measure.map_apply measurable_subtype_coe hs,
    withDensity_apply _ (hs.preimage measurable_subtype_coe),
    ← lintegral_indicator (hs.preimage measurable_subtype_coe),
    lintegral_map (hgw.indicator (hs.preimage measurable_subtype_coe)) hψm]
  refine lintegral_congr fun q => ?_
  have hpt : (φ1LamMeasEquiv E μ l) (Prod.map (latPt E.b) id q) =
      ((psiLamEquiv E μ l q : ↥(GsubLam E μ l)) : ES n N) := rfl
  by_cases hmem : (φ1LamMeasEquiv E μ l) (Prod.map (latPt E.b) id q) ∈ s
  · have h1 : Prod.map (latPt E.b) id q ∈ φ1LamMeasEquiv E μ l ⁻¹' s := hmem
    have h2 : psiLamEquiv E μ l q ∈ Subtype.val ⁻¹' s := by
      rw [Set.mem_preimage, ← hpt]; exact hmem
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; rfl
  · have h1 : Prod.map (latPt E.b) id q ∉ φ1LamMeasEquiv E μ l ⁻¹' s := hmem
    have h2 : psiLamEquiv E μ l q ∉ Subtype.val ⁻¹' s := by
      rw [Set.mem_preimage, ← hpt]; exact hmem
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma pi_expLaw1Lam_eq (E : Exp n N) (μ l : ℝ) :
    Measure.pi (fun _ : Fin E.m => expLaw1Lam E μ l) =
      (ENNReal.ofReal (FdenLam E μ l))⁻¹ •
        ((νm E.b N E.m).withDensity (fun u => ENNReal.ofReal (wtLam E μ l u))).map
          (φmLamMeasEquiv E μ l) := by
  have : IsProbabilityMeasure (expLaw1Lam E μ l) := isProbabilityMeasure_expLaw1Lam E μ l
  have : SigmaFinite (ν1 E.b N) := sigmaFinite_ν1 E.hb
  refine Measure.pi_eq fun s hs => ?_
  let t : Fin E.m → Set (VS n × RN N) := fun i => φ1LamMeasEquiv E μ l ⁻¹' s i
  have ht : ∀ i, MeasurableSet (t i) := fun i => (hs i).preimage (φ1LamMeasEquiv E μ l).measurable
  have hpre : φmLamMeasEquiv E μ l ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    rfl
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (φmLamMeasEquiv E μ l).measurable (MeasurableSet.univ_pi hs),
    hpre, withDensity_apply _ (MeasurableSet.univ_pi ht),
    ← lintegral_indicator (MeasurableSet.univ_pi ht)]
  let g : Fin E.m → VS n × RN N → ℝ := fun i => (t i).indicator (w1Lam E μ l)
  have hg_int : ∀ i, Integrable (g i) (ν1 E.b N) := fun i =>
    (integrable_w1Lam E μ l).indicator (ht i)
  have hg_nn : ∀ i p, 0 ≤ g i p := fun i p =>
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) p
  have hprod_int : Integrable (fun u : Fin E.m → VS n × RN N => ∏ i, g i (u i)) (νm E.b N E.m) :=
    Integrable.fintype_prod hg_int
  have hprod_nn : ∀ u : Fin E.m → VS n × RN N, 0 ≤ ∏ i, g i (u i) := fun u =>
    Finset.prod_nonneg fun i _ => hg_nn i (u i)
  have hind_eq :
      (Set.univ.pi t).indicator (fun u => ENNReal.ofReal (wtLam E μ l u)) =
        fun u => ENNReal.ofReal (∏ i, g i (u i)) := by
    funext u
    by_cases hu : u ∈ Set.univ.pi t
    · rw [Set.indicator_of_mem hu, wtLam_eq_prod_w1Lam E μ l u]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hu]
      have hnot : ∃ i : Fin E.m, u i ∉ t i := by
        by_contra h; push Not at h; exact hu fun i _ => h i
      obtain ⟨i₀, hi₀⟩ := hnot
      have h0 : ∏ i, g i (u i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [h0, ENNReal.ofReal_zero]
  rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nn),
    νm, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun p => hg_nn i p)]
  have hfactor : ∀ i : Fin E.m,
      ENNReal.ofReal (∫ p, g i p ∂(ν1 E.b N)) =
        (((ν1 E.b N).withDensity (fun p => ENNReal.ofReal (w1Lam E μ l p))).map
          (φ1LamMeasEquiv E μ l)) (s i) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ (hg_nn i)),
      Measure.map_apply (φ1LamMeasEquiv E μ l).measurable (hs i), withDensity_apply _ (ht i),
      ← lintegral_indicator (ht i)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ t i <;> simp [g, hp]
  simp_rw [hfactor]
  have hc_pow : (ENNReal.ofReal (FdenLam E μ l))⁻¹ =
      ∏ _ : Fin E.m, (ENNReal.ofReal (Z1Lam E μ l))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_inv_of_pos (FdenLam_pos E μ l),
      ← ENNReal.ofReal_inv_of_pos (Z1Lam_pos E μ l),
      ← ENNReal.ofReal_pow (inv_nonneg.2 (Z1Lam_pos E μ l).le),
      FdenLam_eq_Z1Lam_pow E μ l, inv_pow]
  rw [hc_pow, ← Finset.prod_mul_distrib]
  simp only [expLaw1Lam, Measure.smul_apply, smul_eq_mul]

private lemma integral_pi_expLaw1Lam (E : Exp n N) (μ l : ℝ) (F : (Fin E.m → ES n N) → ℝ) :
    ∫ g, F g ∂(Measure.pi fun _ : Fin E.m => expLaw1Lam E μ l) =
      (FdenLam E μ l)⁻¹ * ∫ u, F (φmLamMeasEquiv E μ l u) * wtLam E μ l u ∂(νm E.b N E.m) := by
  rw [pi_expLaw1Lam_eq E μ l, integral_smul_measure, integral_map_equiv (φmLamMeasEquiv E μ l) F,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_wtLam_sample E μ l).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← ENNReal.ofReal_inv_of_pos (FdenLam_pos E μ l),
    ENNReal.toReal_ofReal (inv_nonneg.2 (FdenLam_pos E μ l).le), smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have hwt : 0 ≤ wtLam E μ l u := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal hwt, smul_eq_mul, mul_comm]

private lemma imgSub_Mcomb_isLat (E : Exp n N) (μ l : ℝ) :
    U11H2.IsLat (U11H2.imgSub (Mcomb E μ l) E.Λ0) := by
  obtain ⟨r, hr, hmin⟩ := E.Λ0_lat
  refine ⟨cloLam E μ |l| * r, mul_pos (cloLam_pos E μ |l|) hr, fun y hy hy0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := U11H2.mem_imgSub.1 hy
  have hx0 : x ≠ 0 := fun h => hy0 (by simp [h])
  calc cloLam E μ |l| * r
      ≤ cloLam E μ |l| * ‖x‖ := mul_le_mul_of_nonneg_left (hmin x hx hx0) (cloLam_pos E μ |l|).le
    _ ≤ ‖Mcomb E μ l x‖ := norm_Mcomb_ge E μ (le_refl |l|) x

/-- The `U11H2.Model` associated with `E` along the scaling path at `(μ, l)`. -/
def modelOfExpLam (E : Exp n N) (μ l : ℝ) : U11H2.Model (ES n N) where
  m := E.m
  G := GsubLam E μ l
  hG := isClosed_GsubLam E μ l
  Λ := U11H2.imgSub (Mcomb E μ l) E.Λ0
  hΛ := imgSub_Mcomb_isLat E μ l
  hΛG := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := U11H2.mem_imgSub.1 hx
    exact ⟨Mμ E.Ei μ y, Mμ_mem_G0Sub_local E μ (E.Λ0_le y hy), rfl⟩
  μ := expLaw1Lam E μ l
  hprob := isProbabilityMeasure_expLaw1Lam E μ l
  hμ := isDG_expLaw1Lam E μ l
  Φ := fun g => E.Φ0 (fun i => ofES n N (McombInv E μ l (g i)))
  hΦm := E.Φ0_meas.comp
    (Measurable.of_eval fun i =>
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (VS n) (RN N)).continuous.comp
        (McombInv E μ l).continuous).measurable.comp (measurable_pi_apply i))
  hΦ01 := fun g =>
    ⟨le_trans (by norm_num) (E.Φ0_bd (fun i => ofES n N (McombInv E μ l (g i)))).1,
     (E.Φ0_bd (fun i => ofES n N (McombInv E μ l (g i)))).2⟩
  hΦinv := fun g _ v hv => by
    have hchoose : ∀ i : Fin E.m, ∃ v0 : ES n N, v0 ∈ E.Λ0 ∧ Mcomb E μ l v0 = v i := fun i =>
      U11H2.mem_imgSub.1 (hv i)
    choose v0 hv0 hMv0 using hchoose
    have hshift :
        (fun i => ofES n N (McombInv E μ l ((g + v) i))) =
          fun i => ofES n N (toES n N (ofES n N (McombInv E μ l (g i))) + v0 i) := by
      funext i
      rw [Pi.add_apply, map_add, ← hMv0 i]
      have hinv := DFunLike.congr_fun (Mcomb_invertible E μ l).2 (v0 i)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hinv
      rw [hinv]; rfl
    rw [hshift]
    exact E.Φ0_per (fun i => ofES n N (McombInv E μ l (g i))) v0 hv0
  Γ := (gammaLam E μ l).toLinearMap
  hΓ := fun w y => by
    change ⟪y, gammaLam E μ l w⟫ = _
    rw [inner_gammaLam, BformLam]
    have hΦ_comp : ∀ u : Fin E.m → VS n × RN N,
        E.Φ0 (fun i => ofES n N (McombInv E μ l (φmLamMeasEquiv E μ l u i))) = E.Φ0 u := fun u => by
      congr 1; funext i; exact (φ1LamEquiv E μ l).left_inv (u i)
    have hF :
        ∫ g, E.Φ0 (fun i => ofES n N (McombInv E μ l (g i)))
          ∂(Measure.pi fun _ : Fin E.m => expLaw1Lam E μ l) =
          (FdenLam E μ l)⁻¹ * FnumLam E μ l := by
      rw [integral_pi_expLaw1Lam E μ l]; simp_rw [hΦ_comp]; rfl
    have hQΦ :
        ∫ g, E.Φ0 (fun i => ofES n N (McombInv E μ l (g i))) *
            ∑ i, ⟪g i, w⟫ * ⟪g i, y⟫
          ∂(Measure.pi fun _ : Fin E.m => expLaw1Lam E μ l) =
          (FdenLam E μ l)⁻¹ * ∫ u, E.Φ0 u *
            (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
            wtLam E μ l u ∂(νm E.b N E.m) := by
      rw [integral_pi_expLaw1Lam E μ l]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; rw [hΦ_comp u]; rfl
    have hQ :
        ∫ g, ∑ i, ⟪g i, w⟫ * ⟪g i, y⟫
          ∂(Measure.pi fun _ : Fin E.m => expLaw1Lam E μ l) =
          (FdenLam E μ l)⁻¹ * ∫ u,
            (∑ i, ⟪Mcomb E μ l (toES n N (u i)), w⟫ * ⟪Mcomb E μ l (toES n N (u i)), y⟫) *
            wtLam E μ l u ∂(νm E.b N E.m) := by
      rw [integral_pi_expLaw1Lam E μ l]; rfl
    rw [hF, hQΦ, hQ]
    have hden_ne : FdenLam E μ l ≠ 0 := (FdenLam_pos E μ l).ne'
    rw [mul_div_mul_left _ _ (inv_ne_zero hden_ne), inv_mul_eq_div]

/-- The `U11H2.Triple` associated with `E` along the scaling path at `(μ, l)`, with width
`e^l E.σ0` and embedding `E.Jμ μ`. -/
def tripleOfExpLam (E : Exp n N) (μ l : ℝ) : U11H2.Triple (VS n) (ES n N) where
  D := modelOfExpLam E μ l
  σ := Real.exp l * E.σ0
  hσ := mul_pos (Real.exp_pos l) E.hσ0
  cbar := ‖E.Jμ μ‖
  J := E.Jμ μ
  hJup := le_rfl
  hJlow := fun w => U11H2.slotJ_low (E.ipm (ubarOf E.Pi E.u0 μ)) w
  X := E.X
  hX := U11N11.isLat_expX E
  hΛ := fun v hv => by
    obtain ⟨y, hyΛ, hMy⟩ := E.hΛ μ v hv
    refine U11H2.mem_imgSub.2 ⟨y, hyΛ, ?_⟩
    change Llam E μ l (Mμ E.Ei μ y) = (Real.exp l * E.σ0)⁻¹ • E.Jμ μ v
    dsimp only at hMy
    change Mμ E.Ei μ y = E.σ0⁻¹ • E.Jμ μ v at hMy
    rw [hMy, map_smul, Llam_Jμ, smul_smul, Real.exp_neg, mul_inv_rev]
  hΦ := fun g => (E.Φ0_bd (fun i => ofES n N (McombInv E μ l (g i)))).1

/-- Any sublattice of `VS n` has rank at most `n`. -/
lemma rk_le_dim (X' : Submodule ℤ (VS n)) : U11H2.rk X' ≤ n := by
  unfold U11H2.rk
  calc Module.finrank ℝ (Submodule.span ℝ (X' : Set (VS n)))
      ≤ Module.finrank ℝ (VS n) := Submodule.finrank_le _
    _ = n := finrank_euclideanSpace_fin

/-- Vector identity for the row product `vecM (GmOfExp E σplus b) w` as an interval integral. -/
lemma vecM_GmOfExp_eq (E : Exp n N) (σplus : ℝ) (b : Bool) (w : VS n) :
    U11N4.vecM (GmOfExp E σplus b) w =
      ∫ l in (0 : ℝ)..hLam E σplus,
        ContinuousLinearMap.adjoint (K0CLM n N)
          (gammaLam E (U11N4.NearOrthModel.mu (N := N) b) l
            (E.Jμ (U11N4.NearOrthModel.mu (N := N) b) w)) := by
  set μ : ℝ := U11N4.NearOrthModel.mu (N := N) b
  set H : ℝ := hLam E σplus
  let f : ℝ → VS n := fun l =>
    ContinuousLinearMap.adjoint (K0CLM n N) (gammaLam E μ l (E.Jμ μ w))
  have hf_cont : Continuous f :=
    (ContinuousLinearMap.adjoint (K0CLM n N)).continuous.comp
      (continuous_gammaLam_apply E μ (E.Jμ μ w))
  have hf_int : IntervalIntegrable f volume 0 H := hf_cont.intervalIntegrable 0 H
  ext k
  have hk_eval : (∫ l in (0 : ℝ)..H, f l) k =
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) k) (∫ l in (0 : ℝ)..H, f l) := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  rw [hk_eval]
  have hcomm := (innerSL ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) k)).intervalIntegral_comp_comm hf_int
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  change ∑ i : Fin n, w i * ∫ l in (0 : ℝ)..H, matLam E μ l i k =
    ∫ l in (0 : ℝ)..H, ⟪(EuclideanSpace.basisFun (Fin n) ℝ) k, f l⟫
  have hsum : ∑ i : Fin n, w i * ∫ l in (0 : ℝ)..H, matLam E μ l i k =
      ∫ l in (0 : ℝ)..H, ∑ i : Fin n, w i * matLam E μ l i k := by
    simp_rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_matLam_entry E μ i k).intervalIntegrable 0 H |>.const_mul (w i)).symm
  rw [hsum]
  refine intervalIntegral.integral_congr fun l _ => ?_
  have hw_repr : ∑ i : Fin n, w i • (EuclideanSpace.basisFun (Fin n) ℝ) i = w := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' w
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  have hpt : ∑ i : Fin n, w i * matLam E μ l i k =
      ⟪E.Jμ μ w, gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))⟫ := by
    calc ∑ i : Fin n, w i * matLam E μ l i k
        = ∑ i : Fin n, ⟪w i • (EuclideanSpace.basisFun (Fin n) ℝ) i,
            ContinuousLinearMap.adjoint (E.Jμ μ)
              (gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_left, matLam_apply]
      _ = ⟪∑ i : Fin n, w i • (EuclideanSpace.basisFun (Fin n) ℝ) i,
            ContinuousLinearMap.adjoint (E.Jμ μ)
              (gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫ := by
          rw [sum_inner]
      _ = ⟪w, ContinuousLinearMap.adjoint (E.Jμ μ)
            (gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫ := by
          rw [hw_repr]
      _ = ⟪E.Jμ μ w, gammaLam E μ l (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))⟫ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [hpt]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (gammaLam_sa E μ l)
  have h1 := hsym (E.Jμ μ w) (K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [← h1]
  simp only [f]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Derivation of `U11N4.I_Prop209b` for `GmOfExp E σplus` from `U11H2.prop209b_lambda`. -/
theorem prop209b_lambda_of_exp
    (hLI : U11H2.LinearImages (VS n) (ES n N))
    (hC : U11H2.Cor54a (ES n N))
    (hL : U11H2.Lemma205 (ES n N))
    (E : Exp n N) (σplus : ℝ) (wok : Prop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hε' : U11H2.epsP ε n ≤ 1 / 2)
    (hcbar : ∀ b : Bool, ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ≤ Real.sqrt 2)
    (X' : Submodule ℤ (VS n)) (hX'X : X' ≤ E.X)
    (hspan : E.spanX = Submodule.span ℝ (X' : Set (VS n)))
    (hsm : U11H2.SmoothAt ε (E.σ0 / 2) X') :
    U11N4.I_Prop209b wok E.spanX (E.m : ℝ) (U11H2.epsP ε n) (GmOfExp E σplus) := by
  intro _ b w hw
  set μ : ℝ := U11N4.NearOrthModel.mu (N := N) b
  set H : ℝ := hLam E σplus
  have hH : 0 ≤ H := hLam_nonneg E σplus
  have hlam := U11H2.prop209b_lambda hLI hC hL (tripleOfExpLam E μ)
    hε0 hε1 hε' E.hσ0 (fun _ _ => rfl) (fun _ _ => le_rfl)
    (fun _ _ => hcbar b) X' (fun _ _ => hX'X) (rk_le_dim X') hsm w (hspan ▸ hw)
  rw [vecM_GmOfExp_eq E σplus b w]
  have hnorm1 :
      ‖∫ l in (0 : ℝ)..H, ContinuousLinearMap.adjoint (K0CLM n N) (gammaLam E μ l (E.Jμ μ w))‖ ≤
        ∫ l in (0 : ℝ)..H, ‖ContinuousLinearMap.adjoint (K0CLM n N) (gammaLam E μ l (E.Jμ μ w))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hH
  have hcont_l : Continuous (fun l =>
      ‖ContinuousLinearMap.adjoint (K0CLM n N) (gammaLam E μ l (E.Jμ μ w))‖) :=
    ((ContinuousLinearMap.adjoint (K0CLM n N)).continuous.comp
      (continuous_gammaLam_apply E μ (E.Jμ μ w))).norm
  have hcont_r : Continuous (fun l => ‖gammaLam E μ l (E.Jμ μ w)‖) :=
    (continuous_gammaLam_apply E μ (E.Jμ μ w)).norm
  have hnorm2 :
      ∫ l in (0 : ℝ)..H, ‖ContinuousLinearMap.adjoint (K0CLM n N) (gammaLam E μ l (E.Jμ μ w))‖ ≤
        ∫ l in (0 : ℝ)..H, ‖gammaLam E μ l (E.Jμ μ w)‖ :=
    intervalIntegral.integral_mono_on hH (hcont_l.intervalIntegrable 0 H)
      (hcont_r.intervalIntegrable 0 H) fun l _ => norm_adjoint_K0CLM_le _
  have hbound : ∫ l in (0 : ℝ)..H, ‖gammaLam E μ l (E.Jμ μ w)‖ ≤
      30 * (E.m : ℝ) * U11H2.epsP ε n * ‖w‖ := by
    rw [intervalIntegral.integral_of_le hH]
    have hint_Ioc : IntegrableOn (fun l => ‖gammaLam E μ l (E.Jμ μ w)‖) (Set.Ioc 0 H) volume :=
      (hcont_r.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hof : ENNReal.ofReal (∫ l in Set.Ioc 0 H, ‖gammaLam E μ l (E.Jμ μ w)‖) =
        ∫⁻ l in Set.Ioc 0 H, ENNReal.ofReal ‖gammaLam E μ l (E.Jμ μ w)‖ :=
      ofReal_integral_eq_lintegral_ofReal hint_Ioc (ae_of_all _ fun _ => norm_nonneg _)
    have hle_Ici :
        ∫⁻ l in Set.Ioc 0 H, ENNReal.ofReal ‖gammaLam E μ l (E.Jμ μ w)‖ ≤
          ∫⁻ l in Set.Ici (0 : ℝ), ENNReal.ofReal ‖gammaLam E μ l (E.Jμ μ w)‖ :=
      lintegral_mono_set (fun _ hx => hx.1.le)
    have hof_le :
        ENNReal.ofReal (∫ l in Set.Ioc 0 H, ‖gammaLam E μ l (E.Jμ μ w)‖) ≤
          ENNReal.ofReal (30 * (E.m : ℝ) * U11H2.epsP ε n * ‖w‖) :=
      hof.le.trans (hle_Ici.trans hlam)
    have hrhs_nn : 0 ≤ 30 * (E.m : ℝ) * U11H2.epsP ε n * ‖w‖ := by
      have hεP0 : 0 ≤ U11H2.epsP ε n := by
        unfold U11H2.epsP
        have : (1 : ℝ) ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
        linarith
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hof_le
  exact (hnorm1.trans hnorm2).trans hbound

end U11N18

end
