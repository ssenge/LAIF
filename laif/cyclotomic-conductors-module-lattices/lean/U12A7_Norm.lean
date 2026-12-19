import U12Z_Norm

/-!
# The quadratic form of an element against its coefficient vector

For `x` in the ring of integers of `Q(ζ_c)` the mean square over the complex embeddings is at most
`τ_c^2` times the squared Euclidean norm of the power basis coefficients.
-/

open Targets U12L12 U12L19 Finset

namespace U12A7

noncomputable section

variable (c : ℕ) [NeZero c]

/-- `form x x ≤ τ_c^2 ‖coefficients‖^2`. -/
theorem form_le_tau (x : Rc c) :
    (form c (Kc c) x x : ℝ) ≤ tauC c ^ 2 * ∑ i, ((coef c x i : ℤ) : ℝ) ^ 2 := by
  rw [U12Z.form_coeff]
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (((coef c x i : ℤ) : ℝ))).eq_or_lt with h | h
  · have h0 : ∀ i, ((coef c x i : ℤ) : ℝ) = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (((coef c x i : ℤ) : ℝ)))).1
        h.symm i (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    simp [h0]
  · exact U12Z.gram_le c _ h

/-- Weighted version: for vectors `x_j` with weights `w_j`,
`∑ w_j^2 form(x_j, x_j) ≤ τ_c^2 ∑ w_j^2 ‖coefficients of x_j‖^2`. -/
theorem norm_vec_le {k : ℕ} (w : Fin k → ℝ) (x : Fin k → Rc c) :
    ∑ j, w j ^ 2 * (form c (Kc c) (x j) (x j) : ℝ) ≤
      tauC c ^ 2 * ∑ j, w j ^ 2 * ∑ i, ((coef c (x j) i : ℤ) : ℝ) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc w j ^ 2 * (form c (Kc c) (x j) (x j) : ℝ)
      ≤ w j ^ 2 * (tauC c ^ 2 * ∑ i, ((coef c (x j) i : ℤ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (form_le_tau c _) (sq_nonneg _)
    _ = _ := by ring

/-- The vector `(ω s, e)` with `s` of length `d` and `e` of length `m`:
`ω^2 ∑ form(s_j) + ∑ form(e_j) ≤ τ_c^2 (ω^2 ∑ ‖s_j‖^2 + ∑ ‖e_j‖^2)`. -/
theorem norm_pair_le {d m : ℕ} (ω : ℝ) (s : Fin d → Rc c) (e : Fin m → Rc c) :
    ω ^ 2 * ∑ j, (form c (Kc c) (s j) (s j) : ℝ) + ∑ j, (form c (Kc c) (e j) (e j) : ℝ) ≤
      tauC c ^ 2 * (ω ^ 2 * ∑ j, ∑ i, ((coef c (s j) i : ℤ) : ℝ) ^ 2 +
        ∑ j, ∑ i, ((coef c (e j) i : ℤ) : ℝ) ^ 2) := by
  have h1 := norm_vec_le c (fun _ : Fin d => ω) s
  have h2 := norm_vec_le c (fun _ : Fin m => (1 : ℝ)) e
  simp only [one_pow, one_mul, ← Finset.mul_sum] at h1 h2
  nlinarith

end
end U12A7
