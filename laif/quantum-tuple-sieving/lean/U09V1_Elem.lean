import Mathlib

/-! # Two elementary logarithm inequalities for the multiplicative Chernoff bounds

For `0 ≤ x` one has `log (1 + x) ≥ 2 x / (2 + x)`; for `0 < u ≤ 1` one has `log u ≥ (u - 1/u) / 2`.
From these: `(1 + δ) log (1 + δ) - δ ≥ δ^2 / 3` on `[0, 1]` and `(1 - δ) log (1 - δ) + δ ≥ δ^2 / 2`
on `[0, 1)`.
-/
namespace U09V1

open Real

/-- `log (1 + x) ≥ 2 x / (2 + x)` for `x ≥ 0`. -/
theorem log_one_add_ge (x : ℝ) (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / (2 + x)
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt g (y ^ 2 / ((1 + y) * (2 + y) ^ 2)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by simpa using (hasDerivAt_id y).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + y)) y := by
      simpa using h1.log (by positivity)
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    have h4 : HasDerivAt (fun y : ℝ => 2 + y) 1 y := by simpa using (hasDerivAt_id y).const_add 2
    have h5 := h3.div h4 (by positivity)
    refine (h2.sub h5).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      have hy' : (0:ℝ) ≤ y := hy
      apply ContinuousAt.continuousWithinAt
      have : (1 + y) ≠ 0 := by positivity
      have : (2 + y) ≠ 0 := by positivity
      fun_prop (disch := assumption)
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (0:ℝ) < y := hy
      rw [(hd y hy').deriv]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [g, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at this
  linarith

/-- `log u ≥ (u - 1/u) / 2` for `0 < u ≤ 1`. -/
theorem log_ge_half (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) : (u - 1 / u) / 2 ≤ Real.log u := by
  let h : ℝ → ℝ := fun u => Real.log u - (u - 1 / u) / 2
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt h (-(y - 1) ^ 2 / (2 * y ^ 2)) y := by
    intro y hy
    have h1 := Real.hasDerivAt_log hy.ne'
    have h2 : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / y ^ 2)) y := by
      simpa using (hasDerivAt_inv hy.ne')
    have h3 : HasDerivAt (fun y : ℝ => (y - 1 / y) / 2) ((1 + 1 / y ^ 2) / 2) y := by
      have := ((hasDerivAt_id y).sub h2).div_const 2
      simpa using this
    refine (h1.sub h3).congr_deriv ?_
    field_simp
    ring
  have hanti : AntitoneOn h (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · intro y hy
      apply ContinuousAt.continuousWithinAt
      have : y ≠ 0 := hy.1.ne'
      fun_prop (disch := assumption)
    · intro y hy
      rw [interior_Ioc] at hy
      exact (hd y hy.1).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      rw [(hd y hy.1).deriv]
      have : 0 < 2 * y ^ 2 := by have := hy.1; positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (y - 1)]) this.le
  have := hanti ⟨hu0, hu1⟩ ⟨one_pos, le_rfl⟩ hu1
  simp only [h, Real.log_one] at this
  norm_num at this
  rw [one_div]
  linarith

/-- `(1 + δ) log (1 + δ) - δ ≥ δ^2 / 3` for `0 ≤ δ ≤ 1`. -/
theorem upper_exponent (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  have h := log_one_add_ge δ h0
  have h2 : (1 + δ) * (2 * δ / (2 + δ)) - δ = δ ^ 2 / (2 + δ) := by
    field_simp
    ring
  have h3 : δ ^ 2 / 3 ≤ δ ^ 2 / (2 + δ) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ 1 + δ)]

/-- `(1 - δ) log (1 - δ) + δ ≥ δ^2 / 2` for `0 ≤ δ < 1`. -/
theorem lower_exponent (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  have hu : 0 < 1 - δ := by linarith
  have h := log_ge_half (1 - δ) hu (by linarith)
  have h2 : (1 - δ) * (((1 - δ) - 1 / (1 - δ)) / 2) + δ = δ ^ 2 / 2 := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left h hu.le]

end U09V1
