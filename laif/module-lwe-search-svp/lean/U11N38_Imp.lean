import Mathlib
import U11N20_Main

/-!
# The threshold `theta0 2 1` is incompatible with the gap parameter relation

For `N = 2` the threshold `θ0 = theta0 2 1` has `varpiOf 2 θ0 = 1`. The parameter relation
`GapParam δ ϖ` demands `ϖ ≤ ln((1 + 0.9 δ)/(1 + δ/10))`, and for `0 < δ ≤ 1` this quantity is at
most `ln(1.9) < 1`. Hence a closed solver instance with `F0.θ0 = theta0 2 1` and `N_slot = 2`
cannot satisfy `hGapParam` at any solver experiment with advantage `δ ≤ 1`.
-/

noncomputable section

namespace U11N38

theorem varpiOf_theta0_two_one : U11N18.varpiOf 2 (U11G.theta0 2 1) = 1 := by
  have hh := U11N14.hh_pos_of_two_le (N := 2) le_rfl
  have h2 : (0 : ℝ) < 2 * U11G.hh 2 := by linarith
  unfold U11N18.varpiOf U11G.theta0
  rw [Real.sqrt_sq (div_pos one_pos h2).le]
  field_simp

theorem not_gapParam_theta0 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ¬ U11N20.GapParam δ (U11N18.varpiOf 2 (U11G.theta0 2 1)) := by
  intro h
  rw [varpiOf_theta0_two_one] at h
  unfold U11N20.GapParam at h
  have hp1 : 0 < (1 + 0.9 * δ) / 2 := by linarith
  have hp2 : 0 < (1 + δ / 10) / 2 := by linarith
  have hlog : Real.log ((1 + 0.9 * δ) / 2) - Real.log ((1 + δ / 10) / 2) =
      Real.log ((1 + 0.9 * δ) / (1 + δ / 10)) := by
    rw [← Real.log_div hp1.ne' hp2.ne']
    congr 1
    field_simp
  rw [hlog] at h
  have hq : 0 < (1 + 0.9 * δ) / (1 + δ / 10) := by positivity
  have hle := Real.log_le_sub_one_of_pos hq
  have hr : (1 + 0.9 * δ) / (1 + δ / 10) ≤ 1.9 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end U11N38

end
