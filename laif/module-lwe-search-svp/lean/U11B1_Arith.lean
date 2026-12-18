import Mathlib

/-!
Real arithmetic and an exponential integral bound for step 2 of the nearly orthogonal vector
procedure (Proposition 21.12, Case 2): constants and scalar integrals only, no vectors.
-/

open Real MeasureTheory

namespace U11B1

/-- The Frobenius accuracy `ε_step2 = ϖ / (100 n^2)` of the median of means in step 2. -/
noncomputable def epsStep2 (ϖ n : ℝ) : ℝ := ϖ / (100 * n ^ 2)

/-- Product bound `m' ε' ≤ ϖ / (C n^3 h)` from `ε' ≤ ϖ / (C n^3 m' h)`. -/
theorem mul_eps_le {n ϖ h m' ε' C : ℝ} (hn : 16 ≤ n) (hC : 100000 ≤ C) (hh : 1 ≤ h)
    (hϖ : 0 < ϖ) (hm : 0 < m') (hε : ε' ≤ ϖ / (C * n ^ 3 * m' * h)) :
    m' * ε' ≤ ϖ / (C * n ^ 3 * h) := by
  have hn0 : 0 < n := by linarith
  have hC0 : 0 < C := by linarith
  have hh0 : 0 < h := by linarith
  have h1 : m' * ε' ≤ m' * (ϖ / (C * n ^ 3 * m' * h)) := mul_le_mul_of_nonneg_left hε hm.le
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- Lower bound on the perturbed trace magnitude:
`ϖ / 4 - 3 m' ε' - n^{1/2} (ϖ / (100 n^2)) ≥ 0.249 ϖ` for `n ≥ 16`, `C ≥ 10^5`, `h ≥ 1`,
`ε' ≤ ϖ / (C n^3 m' h)`. -/
theorem trace_lower_bound {n ϖ h m' ε' C : ℝ} (hn : 16 ≤ n) (hC : 100000 ≤ C) (hh : 1 ≤ h)
    (hϖ : 0 < ϖ) (hm : 0 < m') (_hε0 : 0 ≤ ε') (hε : ε' ≤ ϖ / (C * n ^ 3 * m' * h)) :
    0.249 * ϖ ≤ ϖ / 4 - 3 * m' * ε' - Real.sqrt n * epsStep2 ϖ n := by
  have hn0 : 0 < n := by linarith
  have hC0 : 0 < C := by linarith
  have hh0 : 0 < h := by linarith
  have hs4 : 4 ≤ Real.sqrt n := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hn
  have hs0 : 0 < Real.sqrt n := by linarith
  have hmε : m' * ε' ≤ ϖ / (C * n ^ 3 * h) := mul_eps_le hn hC hh hϖ hm hε
  have h3 : 3 * m' * ε' ≤ ϖ / 10000 := by
    have hn2 : 256 ≤ n ^ 2 := by nlinarith
    have hn3 : 4096 ≤ n ^ 3 := by nlinarith
    have hCn3 : 100000 * 4096 ≤ C * n ^ 3 := by nlinarith
    have hden : 30000 ≤ C * n ^ 3 * h := by nlinarith
    have hdiv : ϖ / (C * n ^ 3 * h) ≤ ϖ / 30000 :=
      div_le_div_of_nonneg_left hϖ.le (by norm_num) hden
    linarith
  have hsqrt : Real.sqrt n * epsStep2 ϖ n ≤ ϖ / 6400 := by
    unfold epsStep2
    have hrew : Real.sqrt n * (ϖ / (100 * n ^ 2)) = ϖ / (100 * n * Real.sqrt n) := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
      linear_combination 100 * ϖ * n * hsq
    rw [hrew]
    exact div_le_div_of_nonneg_left hϖ.le (by norm_num) (by nlinarith)
  linarith

/-- The orthogonality error sum in step 2 is at most `0.011 ϖ / n^2`:
`30 m' ε' + ϖ / (100 n^2) ≤ 0.011 ϖ / n^2`. -/
theorem orth_term_bound {n ϖ h m' ε' C : ℝ} (hn : 16 ≤ n) (hC : 100000 ≤ C) (hh : 1 ≤ h)
    (hϖ : 0 < ϖ) (hm : 0 < m') (_hε0 : 0 ≤ ε') (hε : ε' ≤ ϖ / (C * n ^ 3 * m' * h)) :
    30 * m' * ε' + epsStep2 ϖ n ≤ 0.011 * ϖ / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hC0 : 0 < C := by linarith
  have hh0 : 0 < h := by linarith
  have hmε : m' * ε' ≤ ϖ / (C * n ^ 3 * h) := mul_eps_le hn hC hh hϖ hm hε
  have h30 : 30 * m' * ε' ≤ 0.001 * ϖ / n ^ 2 := by
    have hn2 : 0 < n ^ 2 := by positivity
    have hCn : 30000 ≤ C * n := by nlinarith
    have h1 : 30000 ≤ C * n * h := by nlinarith
    have h2 : 30000 * n ^ 2 ≤ (C * n * h) * n ^ 2 := mul_le_mul_of_nonneg_right h1 hn2.le
    have hden : 30000 * n ^ 2 ≤ C * n ^ 3 * h := by
      linarith [show (C * n * h) * n ^ 2 = C * n ^ 3 * h by ring]
    have hdiv : ϖ / (C * n ^ 3 * h) ≤ ϖ / (30000 * n ^ 2) :=
      div_le_div_of_nonneg_left hϖ.le (by positivity) hden
    have hmul : 30 * (m' * ε') ≤ 30 * (ϖ / (30000 * n ^ 2)) :=
      mul_le_mul_of_nonneg_left (hmε.trans hdiv) (by norm_num)
    have heq : 30 * (ϖ / (30000 * n ^ 2)) = 0.001 * ϖ / n ^ 2 := by
      field_simp; ring
    linarith
  have heps : epsStep2 ϖ n = 0.01 * ϖ / n ^ 2 := by
    unfold epsStep2; field_simp; ring
  have hsum : 0.001 * ϖ / n ^ 2 + 0.01 * ϖ / n ^ 2 = 0.011 * ϖ / n ^ 2 := by ring
  linarith

/-- Comparison `0.011 ϖ / n^2 ≤ (0.24 ϖ / n) / (8 n)` (since `0.011 ≤ 0.03 = 0.24 / 8`). -/
theorem orth_le_col_bound {n ϖ : ℝ} (hn : 0 < n) (hϖ : 0 < ϖ) :
    0.011 * ϖ / n ^ 2 ≤ (0.24 * ϖ / n) / (8 * n) := by
  have heq : (0.24 * ϖ / n) / (8 * n) = 0.03 * ϖ / n ^ 2 := by
    field_simp; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Combined step 2 orthogonality arithmetic:
`30 m' ε' + ϖ / (100 n^2) ≤ (0.24 ϖ / n) / (8 n)`. -/
theorem orth_bound_step2 {n ϖ h m' ε' C : ℝ} (hn : 16 ≤ n) (hC : 100000 ≤ C) (hh : 1 ≤ h)
    (hϖ : 0 < ϖ) (hm : 0 < m') (hε0 : 0 ≤ ε') (hε : ε' ≤ ϖ / (C * n ^ 3 * m' * h)) :
    30 * m' * ε' + epsStep2 ϖ n ≤ (0.24 * ϖ / n) / (8 * n) :=
  (orth_term_bound hn hC hh hϖ hm hε0 hε).trans (orth_le_col_bound (by linarith) hϖ)

/-- Elementary constant bound `21 √2 ≤ 30`. -/
theorem sqrt2_21 : 21 * Real.sqrt 2 ≤ 30 := by
  have : Real.sqrt 2 ≤ 10 / 7 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

/-- Integrability of `λ ↦ ε' ^ exp (2 λ)` on `[0, hμ]` for `0 ≤ ε'`. -/
theorem intervalIntegrable_rpow_exp {ε' hμ : ℝ} (hε0 : 0 ≤ ε') :
    IntervalIntegrable (fun lam : ℝ => ε' ^ Real.exp (2 * lam)) volume 0 hμ := by
  rcases hε0.eq_or_lt with rfl | hεpos
  · have hzero : (fun lam : ℝ => (0 : ℝ) ^ Real.exp (2 * lam)) = fun _ => 0 := by
      funext lam
      exact Real.zero_rpow (Real.exp_pos _).ne'
    rw [hzero]
    exact intervalIntegrable_const
  · have hcont : Continuous (fun lam : ℝ => ε' ^ Real.exp (2 * lam)) := by
      have heq : (fun lam : ℝ => ε' ^ Real.exp (2 * lam)) =
          fun lam => Real.exp (Real.log ε' * Real.exp (2 * lam)) := by
        funext lam
        exact Real.rpow_def_of_pos hεpos _
      rw [heq]
      exact Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    exact hcont.intervalIntegrable 0 hμ

/-- Finite-interval integral bound `∫_0^{hμ} ε' ^ exp(2 λ) dλ ≤ ε'` for `0 ≤ ε' ≤ 1/2`
and `0 ≤ hμ`. -/
theorem integral_rpow_exp_le {ε' hμ : ℝ} (hε0 : 0 ≤ ε') (hε1 : ε' ≤ 1 / 2) (hhμ : 0 ≤ hμ) :
    ∫ lam in (0 : ℝ)..hμ, ε' ^ Real.exp (2 * lam) ≤ ε' := by
  rcases hε0.eq_or_lt with rfl | hεpos
  · have hzero : (fun lam : ℝ => (0 : ℝ) ^ Real.exp (2 * lam)) = fun _ => 0 := by
      funext lam
      exact Real.zero_rpow (Real.exp_pos _).ne'
    rw [hzero]
    simp
  · have hεlt1 : ε' < 1 := by linarith
    have hlog : Real.log ε' ≤ -Real.log 2 := by
      have h1 : Real.log ε' ≤ Real.log (1 / 2) := Real.log_le_log hεpos hε1
      simpa [Real.log_inv] using h1
    have hlog_neg : Real.log ε' < 0 := Real.log_neg hεpos hεlt1
    set b : ℝ := 2 * Real.log ε' with hb
    have hb_le : b ≤ -1 := by
      have := Real.log_two_gt_d9
      linarith
    have hb_neg : b < 0 := by linarith
    have hb_ne : b ≠ 0 := hb_neg.ne
    have hpt : ∀ lam ∈ Set.Icc (0 : ℝ) hμ,
        ε' ^ Real.exp (2 * lam) ≤ ε' * Real.exp (b * lam) := by
      intro lam hlam
      rw [Real.rpow_def_of_pos hεpos]
      have h1 : 1 + 2 * lam ≤ Real.exp (2 * lam) := by
        linarith [Real.add_one_le_exp (2 * lam)]
      have h2 : Real.log ε' * Real.exp (2 * lam) ≤ Real.log ε' * (1 + 2 * lam) :=
        mul_le_mul_of_nonpos_left h1 hlog_neg.le
      calc Real.exp (Real.log ε' * Real.exp (2 * lam))
          ≤ Real.exp (Real.log ε' * (1 + 2 * lam)) := Real.exp_le_exp.2 h2
        _ = ε' * Real.exp (b * lam) := by
            rw [show Real.log ε' * (1 + 2 * lam) = Real.log ε' + b * lam by rw [hb]; ring,
              Real.exp_add, Real.exp_log hεpos]
    have hint1 : IntervalIntegrable (fun lam : ℝ => ε' ^ Real.exp (2 * lam)) volume 0 hμ :=
      intervalIntegrable_rpow_exp hεpos.le
    have hint2 : IntervalIntegrable (fun lam : ℝ => ε' * Real.exp (b * lam)) volume 0 hμ :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 hμ
    have hmono : ∫ lam in (0 : ℝ)..hμ, ε' ^ Real.exp (2 * lam) ≤
        ∫ lam in (0 : ℝ)..hμ, ε' * Real.exp (b * lam) :=
      intervalIntegral.integral_mono_on hhμ hint1 hint2 hpt
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) hμ,
        HasDerivAt (fun t => (ε' / b) * Real.exp (b * t)) (ε' * Real.exp (b * x)) x := by
      intro x _
      have h1 := ((hasDerivAt_const_mul b (x := x)).exp).const_mul (ε' / b)
      convert h1 using 1
      field_simp [hb_ne]
    have heval : ∫ lam in (0 : ℝ)..hμ, ε' * Real.exp (b * lam) =
        (ε' / b) * Real.exp (b * hμ) - (ε' / b) * Real.exp (b * 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint2
    have hbound : (ε' / b) * Real.exp (b * hμ) - (ε' / b) * Real.exp (b * 0) ≤ ε' := by
      rw [mul_zero, Real.exp_zero, mul_one]
      have hneg1 : (ε' / b) * Real.exp (b * hμ) ≤ 0 := by
        have h1 : ε' / b ≤ 0 := div_nonpos_of_nonneg_of_nonpos hεpos.le hb_neg.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
      have hneg2 : -(ε' / b) ≤ ε' := by
        have hnb : 0 < -b := by linarith
        have heq : -(ε' / b) = ε' / (-b) := by
          have hnb' : -b ≠ 0 := hnb.ne'
          field_simp [hb_ne, hnb']
        rw [heq, div_le_iff₀ hnb]
        nlinarith
      linarith
    linarith

end U11B1
