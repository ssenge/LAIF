import Mathlib

/-!
The numerical inequality behind the exponent `25.08`. With `σ = 59/200` and
`β = (1/50, 19/100, 79/100)`, the per-block factors
`A_j = (4/(1-σ))^(6-j) σ^(-j) β_j / C(6,j)` (for `C(6,0), C(6,1), C(6,2) = 1, 6, 15`)
satisfy `A_0^2 A_1^19 A_2^79 ≤ (25.08^2)^100`.
-/

namespace U01C7

/-- Block factor with `j = 0`. -/
noncomputable def A0 : ℝ := (4 / (1 - 59 / 200 : ℝ)) ^ 6 * (1 / 50) / 1
/-- Block factor with `j = 1`. -/
noncomputable def A1 : ℝ := (4 / (1 - 59 / 200 : ℝ)) ^ 5 * (59 / 200 : ℝ)⁻¹ * (19 / 100) / 6
/-- Block factor with `j = 2`. -/
noncomputable def A2 : ℝ := (4 / (1 - 59 / 200 : ℝ)) ^ 4 * (59 / 200 : ℝ)⁻¹ ^ 2 * (79 / 100) / 15

theorem numeric_main : A0 ^ 2 * A1 ^ 19 * A2 ^ 79 ≤ ((2508 / 100 : ℝ) ^ 2) ^ 100 := by
  unfold A0 A1 A2
  norm_num

theorem A0_sq_le : A0 ^ 2 ≤ 445155 := by
  unfold A0; norm_num

theorem A0_pos : 0 < A0 := by unfold A0; norm_num
theorem A1_pos : 0 < A1 := by unfold A1; norm_num
theorem A2_pos : 0 < A2 := by unfold A2; norm_num
theorem one_le_A0 : 1 ≤ A0 := by unfold A0; norm_num
theorem one_le_A1 : 1 ≤ A1 := by unfold A1; norm_num
theorem one_le_A2 : 1 ≤ A2 := by unfold A2; norm_num

end U01C7
