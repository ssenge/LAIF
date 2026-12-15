import ApproxCut.Counting

/-!
# The separation step of Theorem 2, and an instance of the phase bound
-/

namespace RowApproxCut

/-- The phase bound has a concrete instance with one component and positive cost. -/
theorem phase_bound_sat :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧
      (1 : ℝ) ≤ 0 + Real.sqrt (3 / 1) + Real.sqrt (3 * 0 / 1) ∧
      (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 2 * 0 * 1 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  norm_num [Real.sqrt_nonneg]

/-- The two multiplicative approximation intervals are strictly separated. -/
theorem approximation_intervals_separate {e w Δ : ℝ}
    (he0 : 0 < e) (he : e ≤ 1 / 3) (hw : 0 < w)
    (hΔ : 3 * e * w < Δ) :
    (1 + e) * (2 * w) < (1 - e) * (2 * (w + Δ)) := by
  have hmul := mul_lt_mul_of_pos_left hΔ (by linarith : 0 < 1 - e)
  have hbase : 2 * e * w ≤ (1 - e) * (3 * e * w) := by
    nlinarith [mul_nonneg (show 0 ≤ e * w by positivity) (show 0 ≤ 1 - 3 * e by linarith)]
  nlinarith

/-- The interval separation is realized by concrete parameters. -/
theorem approximation_intervals_separate_sat :
    ∃ e w Δ : ℝ, 0 < e ∧ e ≤ 1 / 3 ∧ 0 < w ∧ 3 * e * w < Δ ∧
      (1 + e) * (2 * w) < (1 - e) * (2 * (w + Δ)) := by
  refine ⟨1 / 4, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- An output satisfying the approximation guarantee cannot serve both separated inputs. -/
theorem separated_values_have_disjoint_outputs {e x y z : ℝ}
    (hx' : z ≤ (1 + e) * x)
    (hy : (1 - e) * y ≤ z)
    (hsep : (1 + e) * x < (1 - e) * y) : False := by
  linarith

end RowApproxCut
