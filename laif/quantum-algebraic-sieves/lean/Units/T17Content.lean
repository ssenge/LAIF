import Targets.Common
import Units.T17Lower

open Finset Real

namespace T17q3

lemma poly_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 - x) ^ 3 / 64 + 3 * x * (1 - x) ^ 2 / 16 + 3 * x ^ 2 * (1 - x) / 4 ≤ 8.3 / 64 := by
  nlinarith [sq_nonneg (x - 0.62), mul_nonneg h0 (sq_nonneg (x - 0.62)),
    mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (x - 0.62))]

/-- Every split of `p = 200` with `k = p1 + 2 p2 > 0` has `4^L / P` at least `(64/8.3)^200 / 601^2`. -/
lemma lower_200 (p0 p1 p2 : ℕ) (hs : p0 + p1 + p2 = 200) (hk : 0 < p1 + 2 * p2) :
    ((64 : ℝ) / 8.3) ^ 200 / 601 ^ 2 ≤
      (4 : ℝ) ^ (3 * p0 + 2 * p1 + p2) / Targets.packP 3 200 p0 p1 p2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((p1 + 2 * p2 : ℕ) : ℝ) / 600 := ⟨_, rfl⟩
  have hkR : (0 : ℝ) < ((p1 + 2 * p2 : ℕ) : ℝ) := by exact_mod_cast hk
  have hk400 : ((p1 + 2 * p2 : ℕ) : ℝ) ≤ 400 := by
    have : p1 + 2 * p2 ≤ 400 := by omega
    exact_mod_cast this
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by norm_num)]; linarith
  have hx1' : 0 < 1 - x := by linarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = (1 - x) ^ 3 / 64 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 3 * x * (1 - x) ^ 2 / 16 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 3 * x ^ 2 * (1 - x) / 4 := ⟨_, rfl⟩
  have c0p : 0 < c0 := by rw [hc0]; positivity
  have c1p : 0 < c1 := by rw [hc1]; positivity
  have c2p : 0 < c2 := by rw [hc2]; positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = c0 + c1 + c2 := ⟨_, rfl⟩
  have hSp : 0 < S := by rw [hS]; positivity
  have hSle : S ≤ 8.3 / 64 := by
    rw [hS, hc0, hc1, hc2]; exact poly_bound x hx0.le hx1.le
  have hx0' : x ≠ 0 := hx0.ne'
  have hx1'' : 1 - x ≠ 0 := hx1'.ne'
  have hS0 : S ≠ 0 := hSp.ne'
  have key := chain_lower 200 p0 p1 p2 hs (by norm_num) x S (c0 / S) (c1 / S) (c2 / S) hx0 hx1
    hSp (by positivity) (by positivity) (by positivity)
    (by field_simp; rw [hS])
    (by rw [hx]; push_cast; ring)
    (by rw [mul_div_cancel₀ _ hS0, hc0]; field_simp <;> norm_num)
    (by rw [mul_div_cancel₀ _ hS0, hc1]; field_simp <;> norm_num)
    (by rw [mul_div_cancel₀ _ hS0, hc2]; field_simp <;> norm_num)
  refine le_trans ?_ key
  have hinv : (64 : ℝ) / 8.3 ≤ 1 / S := by
    rw [div_le_div_iff₀ (by norm_num) hSp]; linarith
  have h1 : ((64 : ℝ) / 8.3) ^ 200 ≤ (1 / S) ^ 200 := by gcongr
  have : ((3 * ((200 : ℕ) : ℝ)) + 1) ^ 2 = 601 ^ 2 := by norm_num
  rw [this]
  gcongr

end T17q3
