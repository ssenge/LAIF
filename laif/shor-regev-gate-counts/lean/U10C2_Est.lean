import Mathlib
import ShorC

/-!
Real-number estimates for the size bounds of Corollary 2.
Put `L = n (log n)^(1/2+ε)` with `ε ∈ (0, 1/2]` and `n ≥ 6`.
-/

namespace U10C2

open Real

/-- `n ≤ L`. -/
lemma n_le_L {n : ℕ} (hn : 3 ≤ n) (e : ℝ) (he : 0 ≤ e) :
    (n : ℝ) ≤ n * (Real.log n) ^ e := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := ShorC.one_le_log_of_three h3
  have : 1 ≤ (Real.log n) ^ e := Real.one_le_rpow hl he
  nlinarith

/-- A multiplier of size bounded at `2n` is at most four times the bound at `n`. -/
lemma double_bound {n : ℕ} (hn : 2 ≤ n) (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (s : ℕ)
    (h : (s : ℝ) ≤ K * ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε)) :
    (s : ℝ) ≤ 4 * (K * ((n : ℝ) * (Real.log n) ^ (1 / 2 + ε))) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog : Real.log (((2 * n : ℕ) : ℝ)) ≤ 2 * Real.log n := by
    have : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    rw [this, Real.log_mul (by norm_num) hn0.ne']
    linarith
  have hlogpos : 0 ≤ Real.log (((2 * n : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    have : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    rw [this]; linarith
  have he0 : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
  have h3 : (Real.log (((2 * n : ℕ) : ℝ))) ^ (1 / 2 + ε) ≤ (2 * Real.log n) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow hlogpos hlog he0
  have h4 : (2 * Real.log n) ^ (1 / 2 + ε) = 2 ^ (1 / 2 + ε) * (Real.log n) ^ (1 / 2 + ε) :=
    Real.mul_rpow (by norm_num) hl0
  have h5 : (2 : ℝ) ^ (1 / 2 + ε) ≤ 2 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at h5
  have hp : 0 ≤ (Real.log n) ^ (1 / 2 + ε) := Real.rpow_nonneg hl0 _
  have h6 : (Real.log (((2 * n : ℕ) : ℝ))) ^ (1 / 2 + ε) ≤ 2 * (Real.log n) ^ (1 / 2 + ε) := by
    calc _ ≤ _ := h3
      _ = _ := h4
      _ ≤ 2 * (Real.log n) ^ (1 / 2 + ε) := by nlinarith
  have hc : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [hc] at h
  rw [hc] at h6
  have hK2 : 0 ≤ K * (2 * (n : ℝ)) := by positivity
  calc (s : ℝ) ≤ K * (2 * n) * (Real.log (2 * n)) ^ (1 / 2 + ε) := by
        exact h
    _ ≤ K * (2 * n) * (2 * (Real.log n) ^ (1 / 2 + ε)) := by
        apply mul_le_mul_of_nonneg_left h6 hK2
    _ = 4 * (K * ((n : ℝ) * (Real.log n) ^ (1 / 2 + ε))) := by ring

end U10C2
