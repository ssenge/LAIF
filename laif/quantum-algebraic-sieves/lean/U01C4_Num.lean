import Mathlib

/-!
# Claim C4, the one-variable function for 3-set packing

`D u = 1 + 12 u + 48 u^2` and `Phi u = (1+u)^3 / D u`. The function `Phi` has the unique
minimizer `ustar = (3 + 2 sqrt 3)/4` on `(0, infinity)`, with minimum
`Phistar = (3367 - 1776 sqrt 3)/2368`, and `8 sqrt Phistar < 2.804`.
-/

namespace U01C4
open Real

/-- The quadratic `D(u) = 1 + 12 u + 48 u^2`, equal to `4^3 (w0 + w1 u + w2 u^2)`. -/
noncomputable def D (u : ℝ) : ℝ := 1 + 12 * u + 48 * u ^ 2

/-- `Phi u = (1+u)^3 / D u`. -/
noncomputable def Phi (u : ℝ) : ℝ := (1 + u) ^ 3 / D u

/-- The minimizer `(3 + 2 sqrt 3)/4`. -/
noncomputable def ustar : ℝ := (3 + 2 * √3) / 4

/-- The minimum value `(3367 - 1776 sqrt 3)/2368`. -/
noncomputable def Phistar : ℝ := (3367 - 1776 * √3) / 2368

lemma s3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma s3_bounds : (1.73205 : ℝ) < √3 ∧ √3 < 1.7320509 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma D_pos {u : ℝ} (hu : 0 ≤ u) : 0 < D u := by unfold D; positivity

lemma ustar_pos : 0 < ustar := by unfold ustar; positivity

/-- Key identity: `(1+u)^3 - Phistar D(u) = (u - ustar)^2 (u - r)` with `r < 0`. -/
lemma Phi_identity (u : ℝ) :
    (1 + u) ^ 3 - Phistar * D u = (u - ustar) ^ 2 * (u - (9435 / 148 - 37 * √3)) := by
  have h := s3
  unfold Phistar D ustar
  have h3 : (√3 : ℝ) ^ 3 = 3 * √3 := by rw [pow_succ, h]
  ring_nf
  simp only [h3, h]
  ring_nf

lemma r_neg : (9435 / 148 - 37 * √3 : ℝ) < 0 := by
  have := s3_bounds.1; nlinarith

/-- `Phi` attains its minimum on `(0, infinity)` at `ustar` only. -/
theorem Phi_ge {u : ℝ} (hu : 0 < u) : Phistar ≤ Phi u := by
  have hD := D_pos hu.le
  have hr := r_neg
  have := Phi_identity u
  unfold Phi
  rw [le_div_iff₀ hD]
  have : 0 ≤ (u - ustar) ^ 2 * (u - (9435 / 148 - 37 * √3)) := by
    apply mul_nonneg (sq_nonneg _); linarith
  linarith

theorem Phi_eq_iff {u : ℝ} (hu : 0 < u) : Phi u = Phistar ↔ u = ustar := by
  have hD := D_pos hu.le
  have hr := r_neg
  have hid := Phi_identity u
  constructor
  · intro h
    unfold Phi at h
    rw [div_eq_iff hD.ne'] at h
    have : (u - ustar) ^ 2 * (u - (9435 / 148 - 37 * √3)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 h1; linarith
    · linarith
  · rintro rfl
    unfold Phi
    rw [div_eq_iff hD.ne']
    have : (ustar - ustar) ^ 2 * (ustar - (9435 / 148 - 37 * √3)) = 0 := by simp
    linarith

lemma Phistar_pos : 0 < Phistar := by
  have := s3_bounds.2; unfold Phistar; nlinarith

/-- `8 sqrt Phistar < 2.804`. -/
theorem base_lt : 8 * √Phistar < 2.804 := by
  have h := s3_bounds.1
  have hP : Phistar < (2.804 / 8) ^ 2 := by unfold Phistar; nlinarith
  have : √Phistar < 2.804 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact hP
  linarith

/-- The three weights at the minimizer sum to one. -/
lemma D_ustar : D ustar = 73 + 42 * √3 := by
  have h := s3
  unfold D ustar; nlinarith

lemma Phistar_eq : Phi ustar = Phistar := (Phi_eq_iff ustar_pos).2 rfl

end U01C4
