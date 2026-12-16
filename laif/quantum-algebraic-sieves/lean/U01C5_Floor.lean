import Mathlib
import U01C5_Num

/-!
Derivative bounds for the exponent function on a small box and the comparison of the
value at floored parameters with the value at the chosen point.
-/

namespace U01C5

open Real

/-- Lower bound for the `x`-derivative on the box. -/
lemma dx_lower (X Y : ℝ) (hX1 : 0.1648 ≤ X) (hX2 : X ≤ 0.1658) (hY1 : 0.8206 ≤ Y) (hY2 : Y ≤ 0.8216) :
    -0.08 ≤ -2 * Real.log 2 + Real.log (X / (1 - X - Y)) / 2
      + Real.log ((1 - (X + 2 * Y) / 4) / ((X + 2 * Y) / 4)) / 2 := by
  have hZ1 : 0.0126 ≤ 1 - X - Y := by linarith
  have hZ2 : 1 - X - Y ≤ 0.0146 := by linarith
  have hV : (X + 2 * Y) / 4 ≤ 0.45225 := by linarith
  have hV0 : 0.45 ≤ (X + 2 * Y) / 4 := by linarith
  have a1 : Real.log (0.1648 / 0.0146 : ℝ) ≤ Real.log (X / (1 - X - Y)) := by
    apply Real.log_le_log (by norm_num)
    exact div_le_div₀ (by linarith) hX1 (by linarith) hZ2
  have a2 : Real.log (0.54775 / 0.45225 : ℝ) ≤ Real.log ((1 - (X + 2 * Y) / 4) / ((X + 2 * Y) / 4)) := by
    apply Real.log_le_log (by norm_num)
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) hV
  have b1 : Real.log (0.1648 / 0.0146 : ℝ) = 3 * Real.log 2 + Real.log (103 / 73 : ℝ) := by
    have := log_scale (103 / 73 : ℝ) (0.1648 / 0.0146) 3 (by norm_num) (by norm_num)
    push_cast at this; linarith
  have b2 : Real.log (0.54775 / 0.45225 : ℝ) = Real.log (2191 / 1809 : ℝ) := by norm_num
  have := lg_i; have := lg_h; have := l2_lo; have := l2_hi
  nlinarith [lg_i, lg_h, l2_lo, l2_hi]

/-- Lower bound for the `y`-derivative on the box. -/
lemma dy_lower (X Y : ℝ) (hX1 : 0.1648 ≤ X) (hX2 : X ≤ 0.1658) (hY1 : 0.8206 ≤ Y) (hY2 : Y ≤ 0.8216) :
    -0.078 ≤ -(2 * Real.log 2 + Real.log 6 / 2) + Real.log (Y / (1 - X - Y)) / 2
      + Real.log ((1 - (X + 2 * Y) / 4) / ((X + 2 * Y) / 4)) := by
  have hZ1 : 0.0126 ≤ 1 - X - Y := by linarith
  have hZ2 : 1 - X - Y ≤ 0.0146 := by linarith
  have hV : (X + 2 * Y) / 4 ≤ 0.45225 := by linarith
  have a1 : Real.log (0.8206 / 0.0146 : ℝ) ≤ Real.log (Y / (1 - X - Y)) := by
    apply Real.log_le_log (by norm_num)
    exact div_le_div₀ (by linarith) hY1 (by linarith) hZ2
  have a2 : Real.log (0.54775 / 0.45225 : ℝ) ≤ Real.log ((1 - (X + 2 * Y) / 4) / ((X + 2 * Y) / 4)) := by
    apply Real.log_le_log (by norm_num)
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) hV
  have b1 : Real.log (0.8206 / 0.0146 : ℝ) = 5 * Real.log 2 + Real.log (4103 / 2336 : ℝ) := by
    have := log_scale (4103 / 2336 : ℝ) (0.8206 / 0.0146) 5 (by norm_num) (by norm_num)
    push_cast at this; linarith
  have b2 : Real.log (0.54775 / 0.45225 : ℝ) = Real.log (2191 / 1809 : ℝ) := by norm_num
  have := lg_j; have := lg_h; have := lg_d; have := l2_lo; have := l2_hi
  nlinarith [lg_j, lg_h, lg_d, l2_lo, l2_hi, log_six]

/-- Mean value bound along a line inside the box. -/
lemma mvt_line (a1 b1 a2 b2 s t C : ℝ) (hst : s ≤ t)
    (hbox : ∀ τ ∈ Set.Icc s t, 0 < a1 + b1 * τ ∧ 0 < a2 + b2 * τ ∧
      0 < 1 - (a1 + b1 * τ) - (a2 + b2 * τ) ∧
      0 < ((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4 ∧ ((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4 < 1)
    (hD : ∀ τ ∈ Set.Icc s t, C ≤
      b1 * (-2 * Real.log 2 + Real.log ((a1 + b1 * τ) / (1 - (a1 + b1 * τ) - (a2 + b2 * τ))) / 2
          + Real.log ((1 - ((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4) / (((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4)) / 2)
       + b2 * (-(2 * Real.log 2 + Real.log 6 / 2)
          + Real.log ((a2 + b2 * τ) / (1 - (a1 + b1 * τ) - (a2 + b2 * τ))) / 2
          + Real.log ((1 - ((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4) / (((a1 + b1 * τ) + 2 * (a2 + b2 * τ)) / 4)))) :
    C * (t - s) ≤ gfun (a1 + b1 * t) (a2 + b2 * t) - gfun (a1 + b1 * s) (a2 + b2 * s) := by
  have hd : ∀ τ ∈ Set.Icc s t, HasDerivAt (fun r => gfun (a1 + b1 * r) (a2 + b2 * r)) _ τ :=
    fun τ hτ => hasDerivAt_gfun_line a1 b1 a2 b2 τ (hbox τ hτ).1 (hbox τ hτ).2.1 (hbox τ hτ).2.2.1
      (hbox τ hτ).2.2.2.1 (hbox τ hτ).2.2.2.2
  have := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (f := fun r => gfun (a1 + b1 * r) (a2 + b2 * r))
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    (C := C) (fun τ hτ => by rw [(hd τ (interior_subset hτ)).deriv]; exact hD τ (interior_subset hτ))
    s (Set.left_mem_Icc.2 hst) t (Set.right_mem_Icc.2 hst) hst
  exact this

/-- Floor comparison. -/
theorem gfun_floor (x y : ℝ) (hx1 : 0.1648 ≤ x) (hx2 : x ≤ 0.1658) (hy1 : 0.8206 ≤ y) (hy2 : y ≤ 0.8216) :
    gfun x y ≤ gfun 0.1658 0.8216 + 0.08 * (0.1658 - x) + 0.078 * (0.8216 - y) := by
  -- step in x at height y
  have h1 := mvt_line 0 1 y 0 x 0.1658 (-0.08) hx2
    (fun τ hτ => by
      obtain ⟨h1, h2⟩ := hτ
      refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
    (fun τ hτ => by
      obtain ⟨h1, h2⟩ := hτ
      have := dx_lower τ y (by linarith) (by linarith) hy1 hy2
      simpa using this)
  have h2 := mvt_line 0.1658 0 0 1 y 0.8216 (-0.078) hy2
    (fun τ hτ => by
      obtain ⟨h1, h2⟩ := hτ
      refine ⟨by simp; norm_num, by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
    (fun τ hτ => by
      obtain ⟨h1, h2⟩ := hτ
      have := dy_lower 0.1658 τ (by norm_num) (by norm_num) (by linarith) (by linarith)
      simpa using this)
  simp at h1 h2
  nlinarith [h1, h2]

end U01C5
