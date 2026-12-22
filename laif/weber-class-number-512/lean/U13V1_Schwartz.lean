import U13X_Formula

open Real MeasureTheory
open scoped Nat ContDiff

noncomputable section
namespace Weber512

/-- If `g` is a nonnegative function of temperate growth that grows at least like a root of
`|x|`, then `exp (-g)` is a Schwartz function. -/
lemma schwartz_exp_neg (g : ℝ → ℝ) (hg : g.HasTemperateGrowth) (hg0 : ∀ x, 0 ≤ g x)
    (m : ℕ) (A : ℝ) (hA : ∀ x, 1 + ‖x‖ ≤ A * (1 + g x) ^ m) :
    ∃ F : SchwartzMap ℝ ℝ, ∀ x, F x = exp (-g x) := by
  have hcd : ContDiff ℝ ∞ g := hg.1
  have hneg : ContDiff ℝ ∞ (fun x => -g x) := hcd.neg
  refine ⟨⟨fun x => exp (-g x), Real.contDiff_exp.comp hneg, ?_⟩, fun x => rfl⟩
  intro k n
  obtain ⟨N, C, hC0, hC⟩ := hg.norm_iteratedFDeriv_le_uniform n
  set M := k + N * n with hM
  have hA0 : 0 ≤ A := by
    have h1 := hA 0
    have h2 : 0 < (1 + g 0) ^ m := pow_pos (by linarith [hg0 0]) _
    have h3 : (0 : ℝ) < 1 + ‖(0 : ℝ)‖ := by positivity
    exact (pos_of_mul_pos_left (h3.trans_le h1) h2.le).le
  refine ⟨n ! * (C + 1) ^ n * (A ^ M * ((m * M)! * exp 1)), fun x => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hD : ‖iteratedFDeriv ℝ n (fun x => exp (-g x)) x‖ ≤
      n ! * exp (-g x) * ((C + 1) * (1 + ‖x‖) ^ N) ^ n := by
    refine norm_iteratedFDeriv_comp_le (g := Real.exp) (f := fun x => -g x) (N := ∞)
      Real.contDiff_exp hneg (by exact_mod_cast le_top) x ?_ ?_
    · intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (exp_pos _).le]
    · intro i hi1 hin
      rw [show (fun x => -g x) = -g from rfl, iteratedFDeriv_neg_apply, norm_neg]
      refine (hC i hin x).trans ?_
      have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ N := one_le_pow₀ hx1
      have h2 : 1 ≤ (C + 1) * (1 + ‖x‖) ^ N :=
        one_le_mul_of_one_le_of_one_le (by linarith) h1
      refine le_trans ?_ (le_self_pow₀ h2 (by omega))
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpow : (1 + ‖x‖) ^ M ≤ A ^ M * ((m * M)! * exp (1 + g x)) := by
    refine (pow_le_pow_left₀ (by positivity) (hA x) M).trans ?_
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA0 _)
    have h := Real.pow_div_factorial_le_exp (1 + g x) (by linarith [hg0 x]) (m * M)
    rwa [div_le_iff₀ (by positivity), mul_comm (exp _)] at h
  have hk : ‖x‖ ^ k * ((1 + ‖x‖) ^ N) ^ n ≤ (1 + ‖x‖) ^ M := by
    rw [hM, pow_add, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k) (by positivity)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => exp (-g x)) x‖
      ≤ ‖x‖ ^ k * (n ! * exp (-g x) * ((C + 1) * (1 + ‖x‖) ^ N) ^ n) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = n ! * (C + 1) ^ n * (exp (-g x) * (‖x‖ ^ k * ((1 + ‖x‖) ^ N) ^ n)) := by
        rw [mul_pow]; ring
    _ ≤ n ! * (C + 1) ^ n * (exp (-g x) * (A ^ M * ((m * M)! * exp (1 + g x)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk.trans hpow)
          (exp_pos _).le) (by positivity)
    _ = n ! * (C + 1) ^ n * (A ^ M * ((m * M)! * exp 1)) := by
        have he : exp (-g x) * exp (1 + g x) = exp 1 := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]; ring

/-- The Gaussian `exp (-(x/c)^2)` is a Schwartz function. -/
theorem gaussian_schwartz (c : ℝ) (hc : 0 < c) :
    ∃ F : SchwartzMap ℝ ℝ, (∀ x, F x = Real.exp (-((x / c) ^ 2))) := by
  refine schwartz_exp_neg (fun x => (x / c) ^ 2) ?_ (fun x => sq_nonneg _) 1 (1 + c) ?_
  · have h : (fun x : ℝ => x / c).HasTemperateGrowth := by
      simp only [div_eq_mul_inv]
      exact Function.HasTemperateGrowth.id'.mul (Function.HasTemperateGrowth.const _)
    exact h.pow 2
  · intro x
    have h1 : |x| / c ≤ 1 + (x / c) ^ 2 := by
      have : (x / c) ^ 2 = (|x| / c) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      nlinarith [sq_nonneg (|x| / c - 1), div_nonneg (abs_nonneg x) hc.le]
    have h2 : |x| ≤ c * (1 + (x / c) ^ 2) := by
      rw [div_le_iff₀ hc] at h1; linarith
    rw [Real.norm_eq_abs, pow_one]
    nlinarith [sq_nonneg (x / c)]

end Weber512
