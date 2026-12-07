import Mathlib

/-!
# The minimax bound under isotropic noise, one direction at a time

In the two-view spiked model `x_v = A s + B_v n_v + σ e_v` with isotropic noise, a direction `v` orthogonal to the span of
`A, B₁, B₂` decouples in the Fisher information. In the basis `(u, u)/√2, (v, v)/√2` of the stacked views the covariance is
`diag(2a² + σ², σ²)` and the score of a tilt `A ↦ A + t v` is `2a (e₁e₂ᵀ + e₂e₁ᵀ)`.

* `fisher_dir`: the Fisher information of `t` is `½ tr(D⁻¹ K D⁻¹ K) = 4a² / (σ²(2a² + σ²))`.
* `str_dir_eq`: the resulting probe-excess constant per direction,
  `a²/(a² + σ²)² · σ² · σ²(2a² + σ²)/(4a⁴)`, is the constant `σ²(2a² + σ²)/(a²(a² + σ²))` of whitened latent prediction
  times `σ²/(4(a² + σ²))`.
* `str_dir_lt`: that factor is below `1/4`.
* `pls_ratio`: the constant `σ⁴/(a²(a² + σ²))` of the unwhitened cross-covariance (`λ → ∞`) is `4(a² + σ²)/(2a² + σ²)` times
  the bound, a factor strictly between `2` and `4` (`pls_ratio_bounds`).
-/

open Matrix

namespace MaskThr

/-- **Fisher information of the tilt.** -/
theorem fisher_dir {a s2 : ℝ} (hs : 0 < s2) :
    (1 / 2 : ℝ) * trace (diagonal ![1 / (2 * a ^ 2 + s2), 1 / s2] * !![0, 2 * a; 2 * a, 0] *
      diagonal ![1 / (2 * a ^ 2 + s2), 1 / s2] * !![0, 2 * a; 2 * a, 0]) = 4 * a ^ 2 / (s2 * (2 * a ^ 2 + s2)) := by
  have h1 : (2 * a ^ 2 + s2) ≠ 0 := by positivity
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, diagonal]
  field_simp; ring

/-- The inverse covariance is the inverse. -/
theorem fisher_dir_inv {a s2 : ℝ} (hs : 0 < s2) :
    diagonal ![2 * a ^ 2 + s2, s2] * diagonal ![1 / (2 * a ^ 2 + s2), 1 / s2] = 1 := by
  have h1 : (2 * a ^ 2 + s2) ≠ 0 := by positivity
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp [h1, hs.ne']

/-- **The bound per direction against latent prediction.** -/
theorem str_dir_eq {a s2 : ℝ} (ha : a ≠ 0) (hs : 0 < s2) :
    a ^ 2 / (a ^ 2 + s2) ^ 2 * s2 * (s2 * (2 * a ^ 2 + s2) / (4 * a ^ 4)) =
      s2 * (2 * a ^ 2 + s2) / (a ^ 2 * (a ^ 2 + s2)) * (s2 / (4 * (a ^ 2 + s2))) := by
  have h1 : a ^ 2 + s2 ≠ 0 := by positivity
  field_simp

/-- The factor is below `1/4`. -/
theorem str_dir_lt {a s2 : ℝ} (ha : a ≠ 0) (hs : 0 < s2) : s2 / (4 * (a ^ 2 + s2)) < 1 / 4 := by
  have : 0 < a ^ 2 := by positivity
  rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- **The unwhitened cross-covariance against the bound.** -/
theorem pls_ratio {a s2 : ℝ} (ha : a ≠ 0) (hs : 0 < s2) :
    s2 ^ 2 / (a ^ 2 * (a ^ 2 + s2)) =
      4 * (a ^ 2 + s2) / (2 * a ^ 2 + s2) * (s2 ^ 2 * (2 * a ^ 2 + s2) / (4 * a ^ 2 * (a ^ 2 + s2) ^ 2)) := by
  have h1 : a ^ 2 + s2 ≠ 0 := by positivity
  have h2 : 2 * a ^ 2 + s2 ≠ 0 := by positivity
  field_simp

/-- The factor lies in `(2, 4)`. -/
theorem pls_ratio_bounds {a s2 : ℝ} (ha : a ≠ 0) (hs : 0 < s2) :
    2 < 4 * (a ^ 2 + s2) / (2 * a ^ 2 + s2) ∧ 4 * (a ^ 2 + s2) / (2 * a ^ 2 + s2) < 4 := by
  have : 0 < a ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ### Non-vacuity -/

/-- **Content.** For `a = σ² = 1` the Fisher information is `4/3`, the factor against latent prediction is `1/8` and the
factor of the unwhitened cross-covariance is `8/3`. -/
theorem structured_content :
    (1 / 2 : ℝ) * trace (diagonal ![1 / (2 * 1 ^ 2 + 1), 1 / 1] * !![0, 2 * 1; 2 * 1, 0] *
      diagonal ![1 / (2 * 1 ^ 2 + 1), 1 / 1] * !![0, 2 * 1; 2 * 1, 0]) = 4 / 3 ∧
    (1 : ℝ) / (4 * (1 ^ 2 + 1)) = 1 / 8 ∧ 4 * ((1 : ℝ) ^ 2 + 1) / (2 * 1 ^ 2 + 1) = 8 / 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [fisher_dir (a := 1) one_pos]; norm_num

end MaskThr
