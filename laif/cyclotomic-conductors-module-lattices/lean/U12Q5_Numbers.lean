import Mathlib

/-!
# Constants for the orthogonality estimate

Real-number inequalities in the last steps of the orthogonality estimate: the exponent `C = 20` in
`ε' ≤ (δ/(n m))^C` is the least integer for which the final bound
`‖E[R]^T w‖ ≤ 10^{-4} δ / n^2` follows for all `n ≥ 2`, `m ≥ 1`, `0 < δ ≤ 1`, and the averaging step
`(1/2)(1.8 + 7.2) m ε' ≤ 10^{-4} δ / n^2`.
-/

namespace U12Q5

/-- The bound of the first kind (`b = 1`): `18 m ε' / 10 = 1.8 m ε'`. -/
noncomputable def termOne (m e : ℝ) : ℝ := 18 * m * (e / 10)

/-- The bound of the second kind for the plain trial: `(1.6 / n) * (9 m ε')` with `n ≥ 2` gives `7.2 m ε'` at most. -/
noncomputable def termZeroPlain (m e : ℝ) : ℝ := 7.2 * m * e

/-- The bound of the second kind for module lattices, with the constant `9 n^2 m ε'` coming from
`2 π n ε' (1 + sqrt(n m / (2π))) ≤ 9 n^2 m ε'`: the matrix is multiplied by `1.6 / n`. -/
noncomputable def termZeroModule (n m e : ℝ) : ℝ := (1.6 / n) * (9 * n ^ 2 * m * e)

/-- Averaging over the bit `b`. -/
noncomputable def averaged (t1 t0 : ℝ) : ℝ := (1 / 2) * (t1 + t0)

lemma pow_ge (n m : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    10 ^ 5 * n ^ 3 * m ^ 2 ≤ (n * m) ^ 20 := by
  have h2 : (2:ℝ) ^ 17 ≤ n ^ 17 := pow_le_pow_left₀ (by norm_num) hn 17
  have h3 : (1:ℝ) ≤ m ^ 18 := one_le_pow₀ hm
  have h4 : (0:ℝ) ≤ n ^ 3 * m ^ 2 := by positivity
  have : (n * m) ^ 20 = (n ^ 3 * m ^ 2) * (n ^ 17 * m ^ 18) := by ring
  rw [this]
  have h5 : (10:ℝ) ^ 5 ≤ n ^ 17 * m ^ 18 := by
    have : (2:ℝ) ^ 17 * 1 ≤ n ^ 17 * m ^ 18 :=
      mul_le_mul h2 h3 (by norm_num) (by positivity)
    norm_num at this ⊢; linarith
  nlinarith

/-- With `C = 20`, `ε' ≤ (δ/(n m))^C` implies the hypothesis `ε' ≤ δ / (10^5 n^3 m^2)`. -/
theorem eps_hyp_of_pow (n m δ e : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (he : e ≤ (δ / (n * m)) ^ 20) : e ≤ δ / (10 ^ 5 * n ^ 3 * m ^ 2) := by
  have hnm : 0 < n * m := by positivity
  have h1 : (δ / (n * m)) ^ 20 = δ ^ 20 / (n * m) ^ 20 := by rw [div_pow]
  have h2 : δ ^ 20 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have h3 : δ ^ 20 / (n * m) ^ 20 ≤ δ / (10 ^ 5 * n ^ 3 * m ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_ge n m hn hm
    nlinarith [mul_le_mul_of_nonneg_left this (pow_pos hδ0 20).le,
      mul_le_mul_of_nonneg_right h2 (pow_pos hnm 20).le]
  linarith

/-- The exponent `19` does not suffice: for `n = 2`, `m = 1`, `δ = 1` and `ε' = (δ/(n m))^19`, the hypothesis
`ε' ≤ δ/(10^5 n^3 m^2)` fails. -/
theorem exponent_19_fails : ¬ ((1 / 2 : ℝ) ^ 19 ≤ 1 / (10 ^ 5 * 2 ^ 3 * 1 ^ 2)) := by norm_num

/-- With `C = 20` the pair `(n, m, δ) = (2, 1, 1)` is tight up to the factor `2^20 / (8 * 10^5) ≈ 1.31`. -/
theorem exponent_20_ok : (1 / 2 : ℝ) ^ 20 ≤ 1 / (10 ^ 5 * 2 ^ 3 * 1 ^ 2) := by norm_num

/-- Plain trial: `(1/2)(1.8 + 7.2) m ε' ≤ 10^{-4} δ / n^2` under the hypothesis of the trial. -/
theorem final_plain (n m δ e : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (he0 : 0 ≤ e)
    (he : e ≤ δ / (10 ^ 5 * n ^ 3 * m ^ 2)) :
    averaged (termOne m e) (termZeroPlain m e) ≤ 10 ^ (-4 : ℝ) * δ / n ^ 2 := by
  unfold averaged termOne termZeroPlain
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : m * e ≤ δ / (10 ^ 5 * n ^ 3 * m) := by
    have : m * e ≤ m * (δ / (10 ^ 5 * n ^ 3 * m ^ 2)) := mul_le_mul_of_nonneg_left he hm0.le
    calc m * e ≤ _ := this
      _ = δ / (10 ^ 5 * n ^ 3 * m) := by field_simp
  have h2 : δ / (10 ^ 5 * n ^ 3 * m) ≤ δ / (10 ^ 5 * n ^ 3) := by
    apply div_le_div_of_nonneg_left hδ0.le (by positivity)
    nlinarith [pow_pos hn0 3]
  have h3 : δ / (10 ^ 5 * n ^ 3) ≤ δ / (10 ^ 5 * n ^ 2 * 2) := by
    apply div_le_div_of_nonneg_left hδ0.le (by positivity)
    nlinarith [pow_pos hn0 2]
  have h4 : (10:ℝ) ^ (-4 : ℝ) = 1 / 10 ^ 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h4]
  have h5 : (1 / 2) * (18 * m * (e / 10) + 7.2 * m * e) = 4.5 * (m * e) := by ring
  rw [h5]
  have h6 : 4.5 * (δ / (10 ^ 5 * n ^ 2 * 2)) ≤ 1 / 10 ^ 4 * δ / n ^ 2 := by
    have h7 : 4.5 * (δ / (10 ^ 5 * n ^ 2 * 2)) = (4.5 / (2 * 10 ^ 5)) * δ / n ^ 2 := by
      field_simp
    rw [h7]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hδ0.le) (by positivity)
  nlinarith

/-- Module lattices: `(1/2)(1.8 m ε' + (1.6/n) 9 n^2 m ε') ≤ 10^{-4} δ / n^2` under the trial hypothesis. -/
theorem final_module (n m δ e : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (he0 : 0 ≤ e)
    (he : e ≤ δ / (10 ^ 5 * n ^ 3 * m ^ 2)) :
    averaged (termOne m e) (termZeroModule n m e) ≤ 10 ^ (-4 : ℝ) * δ / n ^ 2 := by
  unfold averaged termOne termZeroModule
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : (1 / 2) * (18 * m * (e / 10) + 1.6 / n * (9 * n ^ 2 * m * e)) = (0.9 + 7.2 * n) * (m * e) := by
    field_simp; ring
  rw [h1]
  have h2 : (0.9 + 7.2 * n) ≤ 8.1 * n := by linarith
  have h3 : m * e ≤ δ / (10 ^ 5 * n ^ 3 * m) := by
    have : m * e ≤ m * (δ / (10 ^ 5 * n ^ 3 * m ^ 2)) := mul_le_mul_of_nonneg_left he hm0.le
    calc m * e ≤ _ := this
      _ = δ / (10 ^ 5 * n ^ 3 * m) := by field_simp
  have h4 : (10:ℝ) ^ (-4 : ℝ) = 1 / 10 ^ 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h4]
  have hme : 0 ≤ m * e := by positivity
  calc (0.9 + 7.2 * n) * (m * e) ≤ 8.1 * n * (m * e) := mul_le_mul_of_nonneg_right h2 hme
    _ ≤ 8.1 * n * (δ / (10 ^ 5 * n ^ 3 * m)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 8.1 * δ / (10 ^ 5 * n ^ 2 * m) := by field_simp
    _ ≤ 1 / 10 ^ 4 * δ / n ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1:ℝ) ≤ m := hm
        nlinarith [mul_pos hδ0 (pow_pos hn0 2)]

/-- Module version with `C = 20`: `ε' ≤ (δ/(n m))^20` gives the final bound. -/
theorem final_module_pow (n m δ e : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ (δ / (n * m)) ^ 20) :
    averaged (termOne m e) (termZeroModule n m e) ≤ 10 ^ (-4 : ℝ) * δ / n ^ 2 :=
  final_module n m δ e hn hm hδ0 he0 (eps_hyp_of_pow n m δ e hn hm hδ0 hδ1 he)

/-- The exponent 19 does not give the final bound for modules: at `n = 2`, `m = 1`, `δ = 1`,
`ε' = (δ/(n m))^19` the averaged bound exceeds `10^{-4} δ / n^2`. -/
theorem exponent_19_fails_module :
    10 ^ (-4 : ℝ) * 1 / 2 ^ 2 < averaged (termOne 1 ((1 / 2) ^ 19)) (termZeroModule 2 1 ((1 / 2) ^ 19)) := by
  unfold averaged termOne termZeroModule
  have h4 : (10:ℝ) ^ (-4 : ℝ) = 1 / 10 ^ 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h4]; norm_num

/-- Without the hypothesis on `ε'` the final bound fails: `ε' = 1/2`, `n = 2`, `m = 1`, `δ = 1`. -/
theorem final_fails_large_eps :
    10 ^ (-4 : ℝ) * 1 / 2 ^ 2 < averaged (termOne 1 (1 / 2)) (termZeroPlain 1 (1 / 2)) := by
  unfold averaged termOne termZeroPlain
  have h4 : (10:ℝ) ^ (-4 : ℝ) = 1 / 10 ^ 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h4]; norm_num

/-- Non-vacuity: `n = 2`, `m = 1`, `δ = 1`, `ε' = (1/2)^20` satisfies the hypotheses and the bound holds. -/
theorem numbers_nonvac :
    averaged (termOne 1 ((1 / 2) ^ 20)) (termZeroModule 2 1 ((1 / 2) ^ 20)) ≤ 10 ^ (-4 : ℝ) * 1 / 2 ^ 2 :=
  final_module_pow 2 1 1 _ (le_refl _) (le_refl _) one_pos le_rfl (by positivity) (by norm_num)

end U12Q5
