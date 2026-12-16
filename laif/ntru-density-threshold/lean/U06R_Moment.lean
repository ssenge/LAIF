import Mathlib
namespace U06R
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Fourth derivative at zero of `t ↦ exp (a t²)` equals `12 a²`. -/
lemma iteratedDeriv_four_exp_sq (a : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (a * t ^ 2)) 0 = 12 * a ^ 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (a * t ^ 2))
      ((2 * a * t) * Real.exp (a * t ^ 2)) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).const_mul a).exp
    exact this.congr_deriv (by simp; ring)
  have e1 : deriv (fun t : ℝ => Real.exp (a * t ^ 2)) = fun t => (2 * a * t) * Real.exp (a * t ^ 2) :=
    funext fun t => (h1 t).deriv
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (2 * a * t) * Real.exp (a * t ^ 2))
      ((2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 * a)).mul (h1 t)
    exact this.congr_deriv (by simp; ring)
  have e2 : deriv (fun t : ℝ => (2 * a * t) * Real.exp (a * t ^ 2))
      = fun t => (2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2) := funext fun t => (h2 t).deriv
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2))
      ((12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2)) t := by
    intro t
    have := (((hasDerivAt_pow 2 t).const_mul (4 * a ^ 2)).const_add (2 * a)).mul (h1 t)
    exact this.congr_deriv (by simp; ring)
  have e3 : deriv (fun t : ℝ => (2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2))
      = fun t => (12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2) := funext fun t => (h3 t).deriv
  have h4 : HasDerivAt (fun t : ℝ => (12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2))
      ((12 * a ^ 2) * Real.exp (a * 0 ^ 2)) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul (12 * a ^ 2)).add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul (8 * a ^ 3))).mul (h1 0)
    exact this.congr_deriv (by simp)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [e1, e2, e3, h4.deriv]; simp

lemma gaussian_pow_four (v : ℝ≥0) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hint : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]; simp
  have h := iteratedDeriv_mgf_zero hint 4
  rw [mgf_id_gaussianReal] at h
  have e : (fun t : ℝ => rexp (0 * t + v * t ^ 2 / 2)) = fun t => rexp (((v:ℝ)/2) * t ^ 2) := by
    funext t; congr 1; ring
  rw [e, iteratedDeriv_four_exp_sq] at h
  simp only [Pi.pow_apply, id] at h
  rw [← h]; ring

lemma gaussian_pow_two (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hint : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal]; simp
  have h := iteratedDeriv_mgf_zero hint 2
  rw [mgf_id_gaussianReal] at h
  have e : (fun t : ℝ => rexp (0 * t + v * t ^ 2 / 2)) = fun t => rexp (((v:ℝ)/2) * t ^ 2) := by
    funext t; congr 1; ring
  rw [e] at h
  have h2 : iteratedDeriv 2 (fun t : ℝ => rexp (((v:ℝ)/2) * t ^ 2)) 0 = v := by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (((v:ℝ)/2) * t ^ 2))
        ((2 * ((v:ℝ)/2) * t) * Real.exp (((v:ℝ)/2) * t ^ 2)) t := by
      intro t
      have := ((hasDerivAt_pow 2 t).const_mul ((v:ℝ)/2)).exp
      exact this.congr_deriv (by simp; ring)
    have e1 : deriv (fun t : ℝ => Real.exp (((v:ℝ)/2) * t ^ 2))
        = fun t => (2 * ((v:ℝ)/2) * t) * Real.exp (((v:ℝ)/2) * t ^ 2) := funext fun t => (h1 t).deriv
    have h2 : HasDerivAt (fun t : ℝ => (2 * ((v:ℝ)/2) * t) * Real.exp (((v:ℝ)/2) * t ^ 2))
        ((2 * ((v:ℝ)/2)) * Real.exp (((v:ℝ)/2) * 0 ^ 2)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul (2 * ((v:ℝ)/2))).mul (h1 0)
      exact this.congr_deriv (by simp)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [e1, h2.deriv]; simp; ring
  rw [h2] at h
  simp only [Pi.pow_apply, id] at h
  exact h.symm

end U06R
