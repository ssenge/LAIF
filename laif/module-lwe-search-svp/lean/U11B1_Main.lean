import Mathlib
import U11B1_Arith
import U11B1_Model

/-!
Nearly orthogonal column from the end-point trace (step 2 of Algorithm 21.11, Proposition 21.12
Case 2).

Main results:
* `col_of_abs_trV_ge`: from `|tr G'| ≥ 0.24 ϖ`, Frobenius accuracy `‖G' - G‖_F ≤ ϖ/(100 n^2)`,
  and the smooth-subspace bound `|⟨G y, w⟩| ≤ 30 m' ε' ‖y‖ ‖w‖`, any column of `G'` maximizing
  the absolute diagonal entry has norm at least `0.24 ϖ / n` and is nearly orthogonal to `S`
  with factor `1 / (8 n)`.
* `nearly_orthogonal_step2`: single-endpoint form from `|tr G| ≥ ϖ / 4 - 3 m' ε'`.
* `nearly_orthogonal_step2_choose`: two-endpoint selection maximizing `|tr G'_μ|` over `μ ∈ {0, h}`.
* `step2_trace_and_bound_of_path`: derivation of `|tr G_μ| ≥ ϖ / 4 - 3 m' ε'` and `BoundStep2`
  from the integral `G_μ = ∫_0^{h_μ} J^T Γ(λ) K dλ`, the logarithmic derivative identity
  `d/dλ ln F = tr(J^T Γ K)`, the endpoint gap `|ln F(0) - ln F_0| ≥ ϖ / 4`, the smooth end
  `|ln F(h_μ) - ln F_0| ≤ 3 m' ε'`, and the exponential smoothness bound along `[0, h_μ]`.
* `nearorth_step2_full`: composition of `step2_trace_and_bound_of_path` with
  `nearly_orthogonal_step2_choose`.
-/

set_option maxHeartbeats 1000000

open Real MeasureTheory Set

namespace U11B1

/-- Perturbed trace lower bound: from `|tr G| ≥ ϖ / 4 - 3 m' ε'` and
`‖G' - G‖_F ≤ ϖ / (100 n^2)` we have `|tr G'| ≥ 0.24 ϖ`. -/
theorem abs_trV_ge_of_trace {n : ℕ} (hn : 16 ≤ n)
    {ϖ h m' ε' C : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (G G' : Vsp n →L[ℝ] Vsp n)
    (htr : ϖ / 4 - 3 * m' * ε' ≤ |trV G|) (hG' : MoMAccStep2 ϖ G G') :
    0.24 * ϖ ≤ |trV G'| := by
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0.249 * ϖ ≤ ϖ / 4 - 3 * m' * ε' - Real.sqrt n * epsStep2 ϖ n :=
    trace_lower_bound hnr hC hh hϖ hm hε0 hε
  have h2 : |trV G| - Real.sqrt n * frob (G' - G) ≤ |trV G'| := abs_trV_sub_le G G'
  have h3 : Real.sqrt n * frob (G' - G) ≤ Real.sqrt n * epsStep2 ϖ n :=
    mul_le_mul_of_nonneg_left hG' (Real.sqrt_nonneg _)
  linarith

/-- Column extraction from `|tr G'| ≥ 0.24 ϖ`: any column `k` of `G'` whose diagonal entry has
largest absolute value satisfies `‖col G' k‖ ≥ 0.24 ϖ / n > 0` and
`|⟨col G' k, w⟩| ≤ ‖col G' k‖ / (8 n) * ‖w‖` for all `w ∈ S`. -/
theorem col_of_abs_trV_ge {n : ℕ} (hn : 16 ≤ n)
    {ϖ h m' ε' C : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (S : Submodule ℝ (Vsp n)) (G G' : Vsp n →L[ℝ] Vsp n)
    (hG' : MoMAccStep2 ϖ G G') (hb : BoundStep2 S G m' ε')
    (htr' : 0.24 * ϖ ≤ |trV G'|)
    (k : Fin n) (hk : ∀ j, |diag G' j| ≤ |diag G' k|) :
    0.24 * ϖ / n ≤ ‖col G' k‖ ∧ 0 < ‖col G' k‖ ∧
      ∀ w ∈ S, |inner ℝ (col G' k) w| ≤ ‖col G' k‖ / (8 * n) * ‖w‖ := by
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn_pos : 0 < n := by omega
  have hlow : 0.24 * ϖ / n ≤ ‖col G' k‖ := by
    calc 0.24 * ϖ / n ≤ |trV G'| / n := div_le_div_of_nonneg_right htr' hn0.le
      _ ≤ ‖col G' k‖ := abs_trV_div_le_col_norm hn_pos G' k hk
  have hpos : 0 < ‖col G' k‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hlow, hpos, ?_⟩
  intro w hw
  have hek : ‖(EuclideanSpace.single k (1 : ℝ) : Vsp n)‖ = 1 := by simp
  have h1 : |inner ℝ (col G k) w| ≤ 30 * m' * ε' * ‖w‖ := by
    have := hb w hw (EuclideanSpace.single k 1)
    rw [hek, mul_one] at this
    exact this
  have h2 : |inner ℝ (col (G' - G) k) w| ≤ epsStep2 ϖ n * ‖w‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((col_le_frob _ k).trans hG') (norm_nonneg _)
  have hsplit : inner ℝ (col G' k) w = inner ℝ (col G k) w + inner ℝ (col (G' - G) k) w := by
    rw [col_sub, inner_sub_left]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have harith : 30 * m' * ε' + epsStep2 ϖ n ≤ (0.24 * ϖ / n) / (8 * n) :=
    orth_bound_step2 hnr hC hh hϖ hm hε0 hε
  have hcol_div : (0.24 * ϖ / n) / (8 * n) ≤ ‖col G' k‖ / (8 * n) :=
    div_le_div_of_nonneg_right hlow (by positivity)
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  nlinarith

/-- Main single-endpoint theorem for step 2 of Algorithm 21.11 (Proposition 21.12, Case 2):
under `|tr G| ≥ ϖ / 4 - 3 m' ε'`, `‖G' - G‖_F ≤ ϖ / (100 n^2)`, and
`|⟨G y, w⟩| ≤ 30 m' ε' ‖y‖ ‖w‖` for `w ∈ S`, a column `k` of `G'` with maximal absolute
diagonal entry satisfies `‖col G' k‖ ≥ 0.24 ϖ / n > 0` and
`|⟨col G' k, w⟩| ≤ ‖col G' k‖ / (8 n) * ‖w‖` for all `w ∈ S`. -/
theorem nearly_orthogonal_step2 {n : ℕ} (hn : 16 ≤ n)
    {ϖ h m' ε' C : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (S : Submodule ℝ (Vsp n)) (G G' : Vsp n →L[ℝ] Vsp n)
    (htr : ϖ / 4 - 3 * m' * ε' ≤ |trV G|)
    (hG' : MoMAccStep2 ϖ G G')
    (hb : BoundStep2 S G m' ε') :
    ∃ k : Fin n, (∀ j, |diag G' j| ≤ |diag G' k|) ∧
      0.24 * ϖ / n ≤ ‖col G' k‖ ∧ 0 < ‖col G' k‖ ∧
      ∀ w ∈ S, |inner ℝ (col G' k) w| ≤ ‖col G' k‖ / (8 * n) * ‖w‖ := by
  obtain ⟨k, hk⟩ := exists_max_abs_diag (by omega : 0 < n) G'
  have htr' := abs_trV_ge_of_trace hn hϖ hh hm hε0 hC hε G G' htr hG'
  exact ⟨k, hk, col_of_abs_trV_ge hn hϖ hh hm hε0 hC hε S G G' hG' hb htr' k hk⟩

/-- Two-endpoint selection of step 2 of Algorithm 21.11: given pairs `(G0, G0')` and `(Gh, Gh')`
for the two endpoints `μ ∈ {0, h}`, both satisfying Frobenius accuracy and the smooth-subspace
bound, and with at least one exact trace satisfying `|tr G_μ| ≥ ϖ / 4 - 3 m' ε'`, choosing the
approximating matrix with larger `|tr G'_μ|` and taking a column with largest absolute diagonal
entry yields a nearly orthogonal vector of norm at least `0.24 ϖ / n`. -/
theorem nearly_orthogonal_step2_choose {n : ℕ} (hn : 16 ≤ n)
    {ϖ h m' ε' C : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (S : Submodule ℝ (Vsp n)) (G0 G0' Gh Gh' : Vsp n →L[ℝ] Vsp n)
    (htr : ϖ / 4 - 3 * m' * ε' ≤ |trV G0| ∨ ϖ / 4 - 3 * m' * ε' ≤ |trV Gh|)
    (hG0' : MoMAccStep2 ϖ G0 G0') (hGh' : MoMAccStep2 ϖ Gh Gh')
    (hb0 : BoundStep2 S G0 m' ε') (hbh : BoundStep2 S Gh m' ε') :
    let Gsel' := if |trV Gh'| ≤ |trV G0'| then G0' else Gh'
    ∀ k : Fin n, (∀ j, |diag Gsel' j| ≤ |diag Gsel' k|) →
      0.24 * ϖ / n ≤ ‖col Gsel' k‖ ∧ 0 < ‖col Gsel' k‖ ∧
      ∀ w ∈ S, |inner ℝ (col Gsel' k) w| ≤ ‖col Gsel' k‖ / (8 * n) * ‖w‖ := by
  intro Gsel' k hk
  have hmax : 0.24 * ϖ ≤ max |trV G0'| |trV Gh'| := by
    rcases htr with h0 | h1
    · exact (abs_trV_ge_of_trace hn hϖ hh hm hε0 hC hε G0 G0' h0 hG0').trans (le_max_left _ _)
    · exact (abs_trV_ge_of_trace hn hϖ hh hm hε0 hC hε Gh Gh' h1 hGh').trans (le_max_right _ _)
  by_cases hcmp : |trV Gh'| ≤ |trV G0'|
  · have hsel : Gsel' = G0' := ite_eq_left hcmp
    rw [hsel] at hk ⊢
    have htr0' : 0.24 * ϖ ≤ |trV G0'| := by rwa [max_eq_left hcmp] at hmax
    exact col_of_abs_trV_ge hn hϖ hh hm hε0 hC hε S G0 G0' hG0' hb0 htr0' k hk
  · have hsel : Gsel' = Gh' := ite_eq_right hcmp
    rw [hsel] at hk ⊢
    have htrh' : 0.24 * ϖ ≤ |trV Gh'| := by
      rwa [max_eq_right (le_of_not_ge hcmp)] at hmax
    exact col_of_abs_trV_ge hn hϖ hh hm hε0 hC hε S Gh Gh' hGh' hbh htrh' k hk

/-- Trace commutes with interval integration of a continuous family of operators on `V`. -/
theorem trV_integral {n : ℕ} {hμ : ℝ} (hhμ : 0 ≤ hμ)
    (F : ℝ → Vsp n →L[ℝ] Vsp n) (hF : ContinuousOn F (Icc 0 hμ)) :
    trV (∫ lam in (0 : ℝ)..hμ, F lam) = ∫ lam in (0 : ℝ)..hμ, trV (F lam) := by
  have hFint : IntervalIntegrable F volume 0 hμ := hF.intervalIntegrable_of_Icc hhμ
  rw [trV_eq_sum_diag]
  have hdiag : ∀ k : Fin n,
      diag (∫ lam in (0 : ℝ)..hμ, F lam) k = ∫ lam in (0 : ℝ)..hμ, diag (F lam) k := by
    intro k
    unfold diag col
    rw [ContinuousLinearMap.intervalIntegral_apply hFint (EuclideanSpace.single k (1 : ℝ))]
    have hFk : IntervalIntegrable (fun lam => F lam (EuclideanSpace.single k (1 : ℝ)))
        volume 0 hμ := by
      have hcont : ContinuousOn (fun lam => F lam (EuclideanSpace.single k (1 : ℝ)))
          (Icc 0 hμ) :=
        (ContinuousLinearMap.apply ℝ (Vsp n)
          (EuclideanSpace.single k (1 : ℝ))).continuous.comp_continuousOn hF
      exact hcont.intervalIntegrable_of_Icc hhμ
    have hcomm := (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).intervalIntegral_comp_comm hFk
    simpa [innerSL_apply_apply] using hcomm.symm
  simp_rw [hdiag]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun lam _ => ?_
    exact (trV_eq_sum_diag (F lam)).symm
  · intro k _
    have hcont : ContinuousOn (fun lam => diag (F lam) k) (Icc 0 hμ) := by
      have h1 : ContinuousOn (fun lam => F lam (EuclideanSpace.single k (1 : ℝ))) (Icc 0 hμ) :=
        (ContinuousLinearMap.apply ℝ (Vsp n)
          (EuclideanSpace.single k (1 : ℝ))).continuous.comp_continuousOn hF
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.comp_continuousOn h1 |>
        fun h2 => by simpa [diag, col, Function.comp_def, innerSL_apply_apply] using h2
    exact hcont.intervalIntegrable_of_Icc hhμ

/-- Smooth-subspace bound for the integrated operator `G = ∫_0^{hμ} J^T Γ(λ) K dλ` from
Proposition 20.9(b) along the scale path (`κ = e^λ`, `c̄ ≤ √2`), assuming `Γ(λ)` is self-adjoint
and `‖K y‖ ≤ ‖y‖`. -/
theorem boundStep2_of_path {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {hμ m' ε' : ℝ} (hhμ : 0 ≤ hμ) (hm : 0 ≤ m') (hε0 : 0 ≤ ε')
    (hε1 : ε' ≤ 1 / 2)
    (S : Submodule ℝ (Vsp n)) (J K : Vsp n →L[ℝ] E) (hK : ∀ y : Vsp n, ‖K y‖ ≤ ‖y‖)
    (Γ : ℝ → E →L[ℝ] E) (hΓ_cont : ContinuousOn Γ (Icc 0 hμ))
    (hΓ_sa : ∀ lam ∈ Icc 0 hμ, IsSelfAdjoint (Γ lam))
    (h209b : ∀ lam ∈ Icc 0 hμ, ∀ w ∈ S,
      ‖Γ lam (J w)‖ ≤ 21 * m' * (ε' ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖) :
    BoundStep2 S (∫ lam in (0 : ℝ)..hμ, ContinuousLinearMap.adjoint J ∘L Γ lam ∘L K) m' ε' := by
  set F : ℝ → Vsp n →L[ℝ] Vsp n := fun lam => ContinuousLinearMap.adjoint J ∘L Γ lam ∘L K
  set G : Vsp n →L[ℝ] Vsp n := ∫ lam in (0 : ℝ)..hμ, F lam
  have hF_cont : ContinuousOn F (Icc 0 hμ) :=
    continuousOn_const.clm_comp (hΓ_cont.clm_comp continuousOn_const)
  have hFint : IntervalIntegrable F volume 0 hμ := hF_cont.intervalIntegrable_of_Icc hhμ
  intro w hw y
  have hFy_int : IntervalIntegrable (fun lam => F lam y) volume 0 hμ :=
    ((ContinuousLinearMap.apply ℝ (Vsp n) y).continuous.comp_continuousOn
      hF_cont).intervalIntegrable_of_Icc hhμ
  have hinner : inner ℝ (G y) w = ∫ lam in (0 : ℝ)..hμ, inner ℝ (Γ lam (J w)) (K y) := by
    rw [show G y = ∫ lam in (0 : ℝ)..hμ, F lam y from
      ContinuousLinearMap.intervalIntegral_apply hFint y]
    rw [real_inner_comm]
    have hcomm := (innerSL ℝ w).intervalIntegral_comp_comm hFy_int
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun lam hlam => ?_
    rw [Set.uIcc_of_le hhμ] at hlam
    simp only [F, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact ((hΓ_sa lam hlam).isSymmetric (J w) (K y)).symm
  set c : ℝ := 21 * m' * Real.sqrt 2 * ‖w‖ * ‖y‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ lam ∈ Ioc (0 : ℝ) hμ,
      ‖inner ℝ (Γ lam (J w)) (K y)‖ ≤ c * (ε' ^ Real.exp (2 * lam)) := by
    intro lam hlam
    have hlam' : lam ∈ Icc 0 hμ := ⟨hlam.1.le, hlam.2⟩
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := h209b lam hlam' w hw
    have h2 := hK y
    have hpow : 0 ≤ ε' ^ Real.exp (2 * lam) := Real.rpow_nonneg hε0 _
    have h3 : ‖Γ lam (J w)‖ * ‖K y‖ ≤
        (21 * m' * (ε' ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖) * ‖y‖ :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hc]; ring
  have hint_exp : IntervalIntegrable (fun lam : ℝ => ε' ^ Real.exp (2 * lam)) volume 0 hμ :=
    intervalIntegrable_rpow_exp hε0
  have hint_bound : |∫ lam in (0 : ℝ)..hμ, inner ℝ (Γ lam (J w)) (K y)| ≤
      c * ∫ lam in (0 : ℝ)..hμ, ε' ^ Real.exp (2 * lam) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hhμ
      (Filter.Eventually.of_forall hpt) (hint_exp.const_mul c)
    rw [intervalIntegral.integral_const_mul] at h1
    simpa [Real.norm_eq_abs] using h1
  rw [hinner]
  have hI : ∫ lam in (0 : ℝ)..hμ, ε' ^ Real.exp (2 * lam) ≤ ε' :=
    integral_rpow_exp_le hε0 hε1 hhμ
  calc |∫ lam in (0 : ℝ)..hμ, inner ℝ (Γ lam (J w)) (K y)|
      ≤ c * ∫ lam in (0 : ℝ)..hμ, ε' ^ Real.exp (2 * lam) := hint_bound
    _ ≤ c * ε' := mul_le_mul_of_nonneg_left hI hc0
    _ = (21 * Real.sqrt 2) * (m' * ε' * ‖y‖ * ‖w‖) := by rw [hc]; ring
    _ ≤ 30 * (m' * ε' * ‖y‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right sqrt2_21 (by positivity)
    _ = 30 * m' * ε' * ‖y‖ * ‖w‖ := by ring

/-- Trace identity and trace lower bound along the scale path `G = ∫_0^{hμ} J^T Γ(λ) K dλ`:
from the derivative formula `d/dλ ln F = tr(J^T Γ K)`, the endpoint gap
`|ln F(0) - ln F_0| ≥ ϖ / 4`, and the smooth-end estimate `|ln F(hμ) - ln F_0| ≤ 3 m' ε'`,
we obtain `tr G = ln F(hμ) - ln F(0)` and `|tr G| ≥ ϖ / 4 - 3 m' ε'`. -/
theorem step2_trace_and_bound_of_path {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {hμ ϖ m' ε' : ℝ}
    (hhμ : 0 ≤ hμ) (hm : 0 ≤ m') (hε0 : 0 ≤ ε') (hε1 : ε' ≤ 1 / 2)
    (S : Submodule ℝ (Vsp n)) (J K : Vsp n →L[ℝ] E) (hK : ∀ y : Vsp n, ‖K y‖ ≤ ‖y‖)
    (Γ : ℝ → E →L[ℝ] E) (hΓ_cont : ContinuousOn Γ (Icc 0 hμ))
    (hΓ_sa : ∀ lam ∈ Icc 0 hμ, IsSelfAdjoint (Γ lam))
    (lnF : ℝ → ℝ) (lnF0 : ℝ)
    (hderiv : ∀ lam ∈ Icc 0 hμ, HasDerivWithinAt lnF
      (trV (ContinuousLinearMap.adjoint J ∘L Γ lam ∘L K)) (Icc 0 hμ) lam)
    (h5c : ϖ / 4 ≤ |lnF 0 - lnF0|)
    (h209c : |lnF hμ - lnF0| ≤ 3 * m' * ε')
    (h209b : ∀ lam ∈ Icc 0 hμ, ∀ w ∈ S,
      ‖Γ lam (J w)‖ ≤ 21 * m' * (ε' ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖) :
    let G := ∫ lam in (0 : ℝ)..hμ, ContinuousLinearMap.adjoint J ∘L Γ lam ∘L K
    trV G = lnF hμ - lnF 0 ∧
      ϖ / 4 - 3 * m' * ε' ≤ |trV G| ∧
      BoundStep2 S G m' ε' := by
  set F : ℝ → Vsp n →L[ℝ] Vsp n := fun lam => ContinuousLinearMap.adjoint J ∘L Γ lam ∘L K
  set G : Vsp n →L[ℝ] Vsp n := ∫ lam in (0 : ℝ)..hμ, F lam
  have hF_cont : ContinuousOn F (Icc 0 hμ) :=
    continuousOn_const.clm_comp (hΓ_cont.clm_comp continuousOn_const)
  have htr_cont : ContinuousOn (fun lam => trV (F lam)) (Icc 0 hμ) :=
    trV_cont.comp_continuousOn hF_cont
  have hcont_lnF : ContinuousOn lnF (Icc 0 hμ) := fun lam hlam =>
    (hderiv lam hlam).continuousWithinAt
  have hder_right : ∀ x ∈ Ioo (0 : ℝ) hμ,
      HasDerivWithinAt lnF (trV (F x)) (Ioi x) x := fun x hx =>
    ((hderiv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  have hftc : ∫ lam in (0 : ℝ)..hμ, trV (F lam) = lnF hμ - lnF 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hhμ hcont_lnF hder_right
      (htr_cont.intervalIntegrable_of_Icc hhμ)
  have htr_eq : trV G = lnF hμ - lnF 0 := by
    rw [trV_integral hhμ F hF_cont, hftc]
  have htr_ge : ϖ / 4 - 3 * m' * ε' ≤ |trV G| := by
    rw [htr_eq]
    have htri : |lnF 0 - lnF0| ≤ |lnF hμ - lnF 0| + |lnF hμ - lnF0| := by
      have heq : lnF 0 - lnF0 = -(lnF hμ - lnF 0) + (lnF hμ - lnF0) := by ring
      rw [heq]
      calc |-(lnF hμ - lnF 0) + (lnF hμ - lnF0)|
          ≤ |-(lnF hμ - lnF 0)| + |lnF hμ - lnF0| := abs_add_le _ _
        _ = |lnF hμ - lnF 0| + |lnF hμ - lnF0| := by rw [abs_neg]
    linarith
  exact ⟨htr_eq, htr_ge, boundStep2_of_path hhμ hm hε0 hε1 S J K hK Γ hΓ_cont hΓ_sa h209b⟩

/-- Full step 2 of Algorithm 21.11 (Proposition 21.12, Case 2): given the two scale paths
at `μ ∈ {0, h}` with integral matrices `G0`, `Gh`, approximating matrices `G0'`, `Gh'` within
Frobenius distance `ϖ / (100 n^2)`, the derivative formula and smooth-end estimate at both
endpoints, the smoothness bound along both paths, and the endpoint gap `|ln F(0) - ln F_0| ≥ ϖ / 4`
at least at one endpoint, choosing the approximating matrix with larger `|tr G'_μ|` and taking
a column maximizing `|diag G'_μ k|` returns a vector of norm at least `0.24 ϖ / n` that is
nearly orthogonal to `S` with factor `1 / (8 n)`. -/
theorem nearorth_step2_full {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hn : 16 ≤ n)
    {ϖ h m' ε' C h0 hh_end : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hε1 : ε' ≤ 1 / 2) (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (hh0 : 0 ≤ h0) (hhh : 0 ≤ hh_end)
    (S : Submodule ℝ (Vsp n)) (J0 Jh K : Vsp n →L[ℝ] E) (hK : ∀ y : Vsp n, ‖K y‖ ≤ ‖y‖)
    (Γ0 Γh : ℝ → E →L[ℝ] E)
    (hΓ0_cont : ContinuousOn Γ0 (Icc 0 h0)) (hΓh_cont : ContinuousOn Γh (Icc 0 hh_end))
    (hΓ0_sa : ∀ lam ∈ Icc 0 h0, IsSelfAdjoint (Γ0 lam))
    (hΓh_sa : ∀ lam ∈ Icc 0 hh_end, IsSelfAdjoint (Γh lam))
    (lnF0_path lnFh_path : ℝ → ℝ) (lnF0_0 lnF0_h : ℝ)
    (hderiv0 : ∀ lam ∈ Icc 0 h0, HasDerivWithinAt lnF0_path
      (trV (ContinuousLinearMap.adjoint J0 ∘L Γ0 lam ∘L K)) (Icc 0 h0) lam)
    (hderivh : ∀ lam ∈ Icc 0 hh_end, HasDerivWithinAt lnFh_path
      (trV (ContinuousLinearMap.adjoint Jh ∘L Γh lam ∘L K)) (Icc 0 hh_end) lam)
    (h5c : ϖ / 4 ≤ |lnF0_path 0 - lnF0_0| ∨ ϖ / 4 ≤ |lnFh_path 0 - lnF0_h|)
    (h209c0 : |lnF0_path h0 - lnF0_0| ≤ 3 * m' * ε')
    (h209ch : |lnFh_path hh_end - lnF0_h| ≤ 3 * m' * ε')
    (h209b0 : ∀ lam ∈ Icc 0 h0, ∀ w ∈ S,
      ‖Γ0 lam (J0 w)‖ ≤ 21 * m' * (ε' ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖)
    (h209bh : ∀ lam ∈ Icc 0 hh_end, ∀ w ∈ S,
      ‖Γh lam (Jh w)‖ ≤ 21 * m' * (ε' ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖)
    (G0' Gh' : Vsp n →L[ℝ] Vsp n)
    (hG0' : MoMAccStep2 ϖ (∫ lam in (0 : ℝ)..h0, ContinuousLinearMap.adjoint J0 ∘L Γ0 lam ∘L K) G0')
    (hGh' : MoMAccStep2 ϖ (∫ lam in (0 : ℝ)..hh_end, ContinuousLinearMap.adjoint Jh ∘L Γh lam ∘L K) Gh') :
    let Gsel' := if |trV Gh'| ≤ |trV G0'| then G0' else Gh'
    ∀ k : Fin n, (∀ j, |diag Gsel' j| ≤ |diag Gsel' k|) →
      0.24 * ϖ / n ≤ ‖col Gsel' k‖ ∧ 0 < ‖col Gsel' k‖ ∧
      ∀ w ∈ S, |inner ℝ (col Gsel' k) w| ≤ ‖col Gsel' k‖ / (8 * n) * ‖w‖ := by
  set G0 := ∫ lam in (0 : ℝ)..h0, ContinuousLinearMap.adjoint J0 ∘L Γ0 lam ∘L K
  set Gh := ∫ lam in (0 : ℝ)..hh_end, ContinuousLinearMap.adjoint Jh ∘L Γh lam ∘L K
  have hb0 : BoundStep2 S G0 m' ε' :=
    boundStep2_of_path hh0 hm.le hε0 hε1 S J0 K hK Γ0 hΓ0_cont hΓ0_sa h209b0
  have hbh : BoundStep2 S Gh m' ε' :=
    boundStep2_of_path hhh hm.le hε0 hε1 S Jh K hK Γh hΓh_cont hΓh_sa h209bh
  have htr : ϖ / 4 - 3 * m' * ε' ≤ |trV G0| ∨ ϖ / 4 - 3 * m' * ε' ≤ |trV Gh| := by
    rcases h5c with h0_gap | hh_gap
    · left
      exact (step2_trace_and_bound_of_path hh0 hm.le hε0 hε1 S J0 K hK Γ0 hΓ0_cont hΓ0_sa
        lnF0_path lnF0_0 hderiv0 h0_gap h209c0 h209b0).2.1
    · right
      exact (step2_trace_and_bound_of_path hhh hm.le hε0 hε1 S Jh K hK Γh hΓh_cont hΓh_sa
        lnFh_path lnF0_h hderivh hh_gap h209ch h209bh).2.1
  exact nearly_orthogonal_step2_choose hn hϖ hh hm hε0 hC hε S G0 G0' Gh Gh' htr hG0' hGh' hb0 hbh

end U11B1
