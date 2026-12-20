import Mathlib
import U06T1_Limit
import U06M1_Gamma

open Real

namespace U06M1

lemma exp_one_sub_gamma_bounds :
    (1516 / 1000 : ℝ) < Real.exp (1 - Real.eulerMascheroniConstant) ∧
      Real.exp (1 - Real.eulerMascheroniConstant) < 1535 / 1000 := by
  obtain ⟨g1, g2⟩ := eulerGamma_bounds
  constructor
  · have h1 : Real.exp (417 / 1000) < Real.exp (1 - Real.eulerMascheroniConstant) :=
      Real.exp_lt_exp.2 (by linarith)
    refine lt_of_lt_of_le ?_ h1.le
    refine lt_of_lt_of_le ?_ (taylor_le_exp (x := 417 / 1000) (by norm_num))
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  · have h1 : Real.exp (1 - Real.eulerMascheroniConstant) < Real.exp (428 / 1000) :=
      Real.exp_lt_exp.2 (by linarith)
    refine h1.trans_le ((exp_le_taylor (x := 428 / 1000) (by norm_num) (by norm_num)).trans ?_)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num

/-- The threshold constant lies between `1.14` and `1.15`. -/
theorem cStar_bounds : (114 / 100 : ℝ) < NtruThreshold.cStar ∧ NtruThreshold.cStar < 115 / 100 := by
  obtain ⟨e1, e2⟩ := exp_one_sub_gamma_bounds
  have hs : 0 < NtruThreshold.cStar := by unfold NtruThreshold.cStar; positivity
  have hsq := NtruThreshold.cStar_sq
  have hprod : Real.exp (Real.eulerMascheroniConstant - 1) * Real.exp (1 - Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (Real.eulerMascheroniConstant - 1)
  set a := Real.exp (Real.eulerMascheroniConstant - 1)
  set b := Real.exp (1 - Real.eulerMascheroniConstant)
  have ha1 : a < 1 / 1.516 := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  have ha2 : 1 / 1.535 < a := by
    rw [div_lt_iff₀ (by norm_num)]; nlinarith
  constructor
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith

/-- Bounds for the centre at the signature parameter `c = 117/100`. -/
theorem falcon_arg_bounds :
    (103 / 100 : ℝ) < (117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 ∧
      (117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 < 106 / 100 := by
  obtain ⟨e1, e2⟩ := exp_one_sub_gamma_bounds
  constructor <;> nlinarith

theorem falcon_centre_bounds :
    (3 / 100 : ℝ) < NtruThreshold.centre (117 / 100) ∧ NtruThreshold.centre (117 / 100) < 1 / 10 := by
  obtain ⟨a1, a2⟩ := falcon_arg_bounds
  obtain ⟨e1, e2⟩ := exp_one_sub_gamma_bounds
  have a3 : (1.0305 : ℝ) < (117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by
    nlinarith
  have a4 : (117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 < 1.0507 := by
    nlinarith
  unfold NtruThreshold.centre
  constructor
  · rw [Real.lt_log_iff_exp_lt (by linarith)]
    refine lt_of_le_of_lt ((exp_le_taylor (x := 3 / 100) (by norm_num) (by norm_num))) ?_
    refine lt_trans ?_ a3
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  · rw [Real.log_lt_iff_lt_exp (by linarith)]
    refine lt_of_lt_of_le a4 ?_
    refine le_trans ?_ (taylor_le_exp (x := 1 / 10) (by norm_num))
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num

theorem falcon_ratio_bounds :
    (103 / 100 : ℝ) < Real.exp (NtruThreshold.centre (117 / 100)) ∧
      Real.exp (NtruThreshold.centre (117 / 100)) < 106 / 100 := by
  obtain ⟨a1, a2⟩ := falcon_arg_bounds
  have : Real.exp (NtruThreshold.centre (117 / 100))
      = (117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by
    unfold NtruThreshold.centre
    rw [Real.exp_log (by linarith)]
  rw [this]; exact ⟨a1, a2⟩

end U06M1
