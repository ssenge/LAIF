import FinIdent.Minimax

/-!
# Theorem 3, attainment: the perturbation step of the whitened ERM

The whitened ERM over the product class solves the generalized eigenproblem `Â C = Ŝ C Λ`. In the population
`A = diag(0, D)` with `D` the (invertible) block of the nonlinear features and `S = 1`. Write `Â = A + E`,
`Ŝ = 1 + F` and split the coefficients `C` into the linear block `C_l` and the nonlinear block `C_n`.

* `perturb_identity`: the nonlinear rows of the eigen-equation give the exact identity
  `C_n + D⁻¹ E_nl C_l = D⁻¹ ((F_nl C_l + (1 + F_nn) C_n) Λ - E_nn C_n)`.
* `perturb_bound`: if `‖E‖, ‖F‖ ≤ ε ≤ 1`, `‖C_l‖ ≤ K` and `‖C_n‖, ‖Λ‖ ≤ K ε` (the classical eigenvalue and eigenspace
  perturbation bounds), then `‖C_n + D⁻¹ E_nl C_l‖ ≤ ‖D⁻¹‖ (3K² + K) ε²` in the `L∞` operator norm: the whitening
  term `F` enters only at second order.
* `half_gradient`: for a symmetric quadratic form `Â`, the derivative of `t ↦ (c + t e)ᵀ Â (c + t e)` at `0` is
  `2 eᵀ Â c`; since the population form vanishes on the cross block, `E_nl C_l` is half the empirical gradient.
* `component_coeff`, `component_avar`: the component along `ṽ` is `-ḡ/(4w)` with `w = ρ - ρᵏ`, and if
  `Var g = c² I/‖v‖²` (Theorem 1) and `4w = c I/‖v‖²` (Theorem 2), its variance is `‖v‖²/I`.
* `sqrt_remainder_tendsto`: a remainder of size `B ε_n²` with `ε_n ≤ M/√n` vanishes after scaling by `√n`.
-/

namespace FinIdent

open Matrix Filter Topology

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

variable {L N : Type*} [Fintype L] [Fintype N] [DecidableEq L] [DecidableEq N]

theorem perturb_identity (D Dinv Enn Fnn : Matrix N N ℝ) (Enl Fnl Cn : Matrix N L ℝ) (Cl Λ : Matrix L L ℝ)
    (hD : Dinv * D = 1)
    (h : Enl * Cl + (D + Enn) * Cn = (Fnl * Cl + (1 + Fnn) * Cn) * Λ) :
    Cn + Dinv * (Enl * Cl) = Dinv * ((Fnl * Cl + (1 + Fnn) * Cn) * Λ - Enn * Cn) := by
  have hc : Dinv * (Enl * Cl + (D + Enn) * Cn) = Dinv * (Enl * Cl) + Cn + Dinv * (Enn * Cn) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc Dinv D, hD, Matrix.one_mul]
    abel
  rw [Matrix.mul_sub, ← h, hc]
  abel

theorem perturb_bound (D Dinv Enn Fnn : Matrix N N ℝ) (Enl Fnl Cn : Matrix N L ℝ) (Cl Λ : Matrix L L ℝ)
    (ε K : ℝ) (hD : Dinv * D = 1)
    (h : Enl * Cl + (D + Enn) * Cn = (Fnl * Cl + (1 + Fnn) * Cn) * Λ)
    (hε : ε ≤ 1) (hK : 0 ≤ K) (hEnn : ‖Enn‖ ≤ ε) (hFnn : ‖Fnn‖ ≤ ε) (hFnl : ‖Fnl‖ ≤ ε)
    (hCl : ‖Cl‖ ≤ K) (hCn : ‖Cn‖ ≤ K * ε) (hΛ : ‖Λ‖ ≤ K * ε) :
    ‖Cn + Dinv * (Enl * Cl)‖ ≤ ‖Dinv‖ * ((3 * K ^ 2 + K) * ε ^ 2) := by
  rw [perturb_identity D Dinv Enn Fnn Enl Fnl Cn Cl Λ hD h]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hEnn
  have hX : ‖Fnl * Cl + (1 + Fnn) * Cn‖ ≤ 3 * K * ε := by
    rw [Matrix.add_mul, Matrix.one_mul]
    have h1 := linfty_opNorm_mul Fnl Cl
    have h2 := linfty_opNorm_mul Fnn Cn
    calc ‖Fnl * Cl + (Cn + Fnn * Cn)‖ ≤ ‖Fnl * Cl‖ + (‖Cn‖ + ‖Fnn * Cn‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ ε * K + (K * ε + ε * (K * ε)) := by
          gcongr
          · exact h1.trans (mul_le_mul hFnl hCl (norm_nonneg _) hε0)
          · exact h2.trans (mul_le_mul hFnn hCn (norm_nonneg _) hε0)
      _ ≤ 3 * K * ε := by nlinarith [mul_nonneg hK hε0, mul_nonneg (mul_nonneg hK hε0) hε0]
  have hY : ‖(Fnl * Cl + (1 + Fnn) * Cn) * Λ - Enn * Cn‖ ≤ (3 * K ^ 2 + K) * ε ^ 2 := by
    have h3 := linfty_opNorm_mul (Fnl * Cl + (1 + Fnn) * Cn) Λ
    have h4 := linfty_opNorm_mul Enn Cn
    calc _ ≤ ‖(Fnl * Cl + (1 + Fnn) * Cn) * Λ‖ + ‖Enn * Cn‖ := norm_sub_le _ _
      _ ≤ (3 * K * ε) * (K * ε) + ε * (K * ε) := by
          gcongr
          · exact h3.trans (mul_le_mul hX hΛ (norm_nonneg _) (by positivity))
          · exact h4.trans (mul_le_mul hEnn hCn (norm_nonneg _) hε0)
      _ = (3 * K ^ 2 + K) * ε ^ 2 := by ring
  exact (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))

omit [DecidableEq N] in
theorem quad_symm (Ah : Matrix N N ℝ) (hA : Ahᵀ = Ah) (c e : N → ℝ) : c ⬝ᵥ Ah *ᵥ e = e ⬝ᵥ Ah *ᵥ c := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem half_gradient (Ah : Matrix N N ℝ) (hA : Ahᵀ = Ah) (c e : N → ℝ) :
    HasDerivAt (fun t : ℝ => (c + t • e) ⬝ᵥ Ah *ᵥ (c + t • e)) (2 * (e ⬝ᵥ Ah *ᵥ c)) 0 := by
  have hf : (fun t : ℝ => (c + t • e) ⬝ᵥ Ah *ᵥ (c + t • e)) =
      fun t => c ⬝ᵥ Ah *ᵥ c + t * (2 * (e ⬝ᵥ Ah *ᵥ c)) + t ^ 2 * (e ⬝ᵥ Ah *ᵥ e) := by
    funext t
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [quad_symm Ah hA c e]
    ring
  rw [hf]
  have h1 : HasDerivAt (fun t : ℝ => t * (2 * (e ⬝ᵥ Ah *ᵥ c))) (2 * (e ⬝ᵥ Ah *ᵥ c)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * (e ⬝ᵥ Ah *ᵥ c))
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (e ⬝ᵥ Ah *ᵥ e)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (e ⬝ᵥ Ah *ᵥ e))
  have h3 := ((hasDerivAt_const (0 : ℝ) (c ⬝ᵥ Ah *ᵥ c)).add h1).add h2
  simp only [zero_add, add_zero] at h3
  exact h3

theorem component_coeff (g w : ℝ) : -(g / 2) / (2 * w) = -g / (4 * w) := by ring

theorem component_avar (Vg c I nv w : ℝ) (hc : c ≠ 0) (hI : I ≠ 0) (hnv : nv ≠ 0)
    (hV : Vg = c ^ 2 * I / nv ^ 2) (hw : 4 * w = c * I / nv ^ 2) : Vg / (4 * w) ^ 2 = nv ^ 2 / I := by
  rw [hV, hw]
  field_simp

theorem sqrt_remainder_tendsto (r ε : ℕ → ℝ) (B M : ℝ) (hB : 0 ≤ B) (hr : ∀ n, |r n| ≤ B * ε n ^ 2)
    (hε : ∀ n, |ε n| ≤ M / Real.sqrt n) :
    Tendsto (fun n : ℕ => Real.sqrt n * r n) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  rw [Real.sqrt_zero] at hs
  have hlim := hs.const_mul (B * M ^ 2)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have he2 : ε n ^ 2 ≤ M ^ 2 / n := by
    have := hε n
    have h0 : 0 ≤ M / Real.sqrt n := (abs_nonneg _).trans this
    calc ε n ^ 2 = |ε n| ^ 2 := (sq_abs _).symm
      _ ≤ (M / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = M ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn'.le]
  show ‖Real.sqrt n * r n‖ ≤ B * M ^ 2 * Real.sqrt (1 / (n : ℝ))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsq, Real.sqrt_div' _ hn'.le, Real.sqrt_one]
  calc Real.sqrt n * |r n| ≤ Real.sqrt n * (B * (M ^ 2 / n)) :=
        mul_le_mul_of_nonneg_left ((hr n).trans (mul_le_mul_of_nonneg_left he2 hB)) hsq.le
    _ = B * M ^ 2 * (1 / Real.sqrt n) := by
        have hs2 : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn'.le).symm
        set q := Real.sqrt (n : ℝ)
        have hq0 : q ≠ 0 := hsq.ne'
        rw [hs2]
        first | (field_simp; ring) | field_simp

/-- Regularity: under local alternatives `θ = h/√n` the limit of `√n b` is shifted by `h` times the covariance of
the influence `g_ṽ/(4w)` with the score (Le Cam's third lemma). With `E[g_ṽ s] = c I/‖v‖` (Theorem 1) and
`4w = c I/‖v‖²` (Theorem 2) the shift per unit of `h` is `‖v‖`. -/
theorem regular_shift (c I nv w : ℝ) (hc : c ≠ 0) (hI : I ≠ 0) (hnv : nv ≠ 0) (hw : 4 * w = c * I / nv ^ 2) :
    (c * I / nv) / (4 * w) = nv := by
  rw [hw]; field_simp

/-- Non-vacuity: with one linear and one nonlinear feature, `D = 2`, `E_nl = 1/10`, `C_l = 1`, `F = 0`,
`E_nn = 0`, `Λ = 0`, the eigen-equation forces `C_n = -1/20 = -D⁻¹ E_nl C_l`; the variance identity holds at
`c = I = ‖v‖ = 1`, `w = 1/4`. -/
theorem attain_nonvacuous :
    !![(1 / 10 : ℝ)] * !![1] + (!![(2 : ℝ)] + !![0]) * !![-1 / 20] =
        (!![(0 : ℝ)] * !![1] + (1 + !![0]) * !![-1 / 20]) * !![0] ∧
      !![(-1 / 20 : ℝ)] + !![1 / 2] * (!![1 / 10] * !![1]) = 0 ∧
      (1 : ℝ) / (4 * (1 / 4)) ^ 2 = 1 ^ 2 / 1 := by
  refine ⟨?_, ?_, by norm_num⟩ <;>
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]

end FinIdent
