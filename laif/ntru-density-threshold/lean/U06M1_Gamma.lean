import Mathlib

open Real

namespace U06M1

/-- Upper Taylor bound for the exponential on `[0,1]`. -/
lemma exp_le_taylor {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) :
    Real.exp x ≤ (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) + x ^ 8 * ((8 : ℕ) + 1) / ((8 : ℕ).factorial * (8 : ℕ)) :=
  Real.exp_bound' h1 h2 (by norm_num)

/-- Lower Taylor bound for the exponential on `[0,∞)`. -/
lemma taylor_le_exp {x : ℝ} (h1 : 0 ≤ x) :
    (∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg h1 8

lemma log_five_fourths_gt : (22314 / 100000 : ℝ) < Real.log (5 / 4) := by
  have h := (Real.hasSum_log_one_add_inv (a := 4) (by norm_num))
  have h2 := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) h
  have e : (1 + (4 : ℝ)⁻¹) = 5 / 4 := by norm_num
  rw [e] at h2
  refine lt_of_lt_of_le ?_ h2
  simp [Finset.sum_range_succ]
  norm_num

lemma log_five_fourths_lt : Real.log (5 / 4) < (22315 / 100000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (taylor_le_exp (x := 22315 / 100000) (by norm_num))
  simp [Finset.sum_range_succ, Nat.factorial]
  norm_num

lemma log_hundred_eq : Real.log 100 = 6 * Real.log 2 + 2 * Real.log (5 / 4) := by
  have : (100 : ℝ) = 2 ^ 6 * (5 / 4) ^ 2 := by norm_num
  rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast; ring

lemma log_hundred_bounds : (46051 / 10000 : ℝ) < Real.log 100 ∧ Real.log 100 < 460519 / 100000 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have c := log_five_fourths_gt
  have d := log_five_fourths_lt
  rw [log_hundred_eq]
  constructor <;> norm_num at a b ⊢ <;> linarith

lemma harmonic_hundred : (harmonic 100 : ℝ) = 14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 := by
  have : harmonic 100 = (14466636279520351160221518043104131447711 / 2788815009188499086581352357412492142272 : ℚ) := by
    simp [harmonic, Finset.sum_range_succ]
    norm_num
  rw [this]; push_cast; rfl

lemma log_hundred_one_le : Real.log 101 ≤ Real.log 100 + 1 / 100 := by
  have h : Real.log (101 / 100) ≤ 101 / 100 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith

/-- Bounds on the Euler-Mascheroni constant. -/
theorem eulerGamma_bounds :
    (572 / 1000 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 583 / 1000 := by
  have l := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 100
  have u := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 100
  have hb := log_hundred_bounds
  have h1 := log_hundred_one_le
  have hh := harmonic_hundred
  unfold Real.eulerMascheroniSeq at l
  unfold Real.eulerMascheroniSeq' at u
  simp only [show (100 : ℕ) ≠ 0 by norm_num, if_false] at u
  push_cast at l u
  rw [hh] at l u
  constructor <;> norm_num at l u h1 hb ⊢ <;> linarith [hb.1, hb.2]

end U06M1
