import Mathlib
import U04T1_SB
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

lemma poly_le_exp (d : ℕ) (hd : 336 ≤ d) :
    1536 * ((d : ℝ) + 2) ^ 4 ≤ Real.exp (3 / 10 * d) := by
  have hdr : (336 : ℝ) ≤ d := by exact_mod_cast hd
  set u : ℝ := 1 + 3 / 200 * d with hu
  have hu6 : (6 : ℝ) ≤ u := by rw [hu]; linarith
  have h1 : (d : ℝ) + 2 ≤ 67 * u := by rw [hu]; linarith
  have h2 : ((d : ℝ) + 2) ^ 4 ≤ 67 ^ 4 * u ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 4
  have h3 : (6 : ℝ) ^ 16 ≤ u ^ 16 := pow_le_pow_left₀ (by norm_num) hu6 16
  have h4 : 1536 * ((d : ℝ) + 2) ^ 4 ≤ u ^ 20 := by
    have : (1536 : ℝ) * 67 ^ 4 ≤ u ^ 16 := by
      have : (1536 : ℝ) * 67 ^ 4 ≤ 6 ^ 16 := by norm_num
      linarith
    calc 1536 * ((d : ℝ) + 2) ^ 4 ≤ 1536 * (67 ^ 4 * u ^ 4) := by gcongr
      _ = (1536 * 67 ^ 4) * u ^ 4 := by ring
      _ ≤ u ^ 16 * u ^ 4 := by gcongr
      _ = u ^ 20 := by ring
  have h5 : u ^ 20 ≤ Real.exp (3 / 10 * d) := by
    have : u ≤ Real.exp (3 / 200 * d) := by rw [hu]; linarith [Real.add_one_le_exp (3 / 200 * (d : ℝ))]
    calc u ^ 20 ≤ (Real.exp (3 / 200 * d)) ^ 20 := pow_le_pow_left₀ (by linarith) this 20
      _ = Real.exp (3 / 10 * d) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  linarith

lemma two_pow_le_exp (d : ℕ) : (2 : ℝ) ^ d ≤ Real.exp (6932 / 10000 * d) := by
  have hlog := Real.log_two_lt_d9
  calc (2 : ℝ) ^ d = Real.exp (Real.log 2) ^ d := by rw [Real.exp_log (by norm_num)]
    _ = Real.exp (d * Real.log 2) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (6932 / 10000 * d) := by
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith

/-- The norm bound: `s^{3/2} H₁ ≤ e^{31 d}` for `d ≥ 336`, `r ≤ 2`. -/
theorem norm_bound (d r : ℕ) (hd : 336 ≤ d) (hr : r ≤ 2) :
    Real.sqrt ((d + r : ℕ) : ℝ) ^ 3 * (H1par d r : ℝ) ≤ Real.exp (31 * (d : ℝ)) := by
  set s : ℕ := d + r with hs
  have hdr : (336 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : (1 : ℝ) ≤ s := by rw [hs]; push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hsle : (s : ℝ) ≤ d + 2 := by
    rw [hs]; push_cast; have : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  have hsq : Real.sqrt (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 2 := by
    have h1 : Real.sqrt (s : ℝ) ≤ s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h2 : Real.sqrt (s : ℝ) ^ 2 = s := Real.sq_sqrt (by positivity)
    calc Real.sqrt (s : ℝ) ^ 3 = Real.sqrt s ^ 2 * Real.sqrt s := by ring
      _ ≤ (s : ℝ) * s := by rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (s : ℝ) ^ 2 := by ring
  have hT : (Tpar d : ℝ) ≤ 2 * Real.exp (10 * d) := by
    have h1 : (Tpar d : ℝ) < Real.exp (10 * d) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (10 * d) := Real.one_le_exp (by positivity)
    linarith
  have hT3 : (Tpar d : ℝ) ^ 3 ≤ 8 * Real.exp (30 * d) := by
    have : (Tpar d : ℝ) ^ 3 ≤ (2 * Real.exp (10 * d)) ^ 3 := pow_le_pow_left₀ (by positivity) hT 3
    have e : (Real.exp (10 * d)) ^ 3 = Real.exp (30 * d) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc _ ≤ _ := this
      _ = 8 * Real.exp (30 * d) := by rw [mul_pow, e]; norm_num
  have hH1 : (H1par d r : ℝ) = 48 * 2 ^ s * (s : ℝ) ^ 2 * (Tpar d : ℝ) ^ 3 := by
    rw [hs]; unfold H1par Lampar H0par; push_cast; ring
  have h2s : (2 : ℝ) ^ s ≤ 4 * 2 ^ d := by
    rw [hs, pow_add]
    have : (2 : ℝ) ^ r ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hr
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
  have hs4 : (s : ℝ) ^ 4 ≤ ((d : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by positivity) hsle 4
  have hexp : Real.exp (31 * (d : ℝ)) = Real.exp (30 * d) * Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  have hmain : 1536 * ((d : ℝ) + 2) ^ 4 * 2 ^ d ≤ Real.exp d := by
    have := poly_le_exp d hd
    have h2 := two_pow_le_exp d
    calc 1536 * ((d : ℝ) + 2) ^ 4 * 2 ^ d ≤ Real.exp (3 / 10 * d) * Real.exp (6932 / 10000 * d) := by
          gcongr
      _ ≤ Real.exp d := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
  calc Real.sqrt (s : ℝ) ^ 3 * (H1par d r : ℝ) ≤ (s : ℝ) ^ 2 * (48 * 2 ^ s * (s : ℝ) ^ 2 * (Tpar d : ℝ) ^ 3) := by
        rw [hH1]; gcongr
    _ ≤ (s : ℝ) ^ 2 * (48 * (4 * 2 ^ d) * (s : ℝ) ^ 2 * (8 * Real.exp (30 * d))) := by gcongr
    _ = (192 * 8 : ℝ) * ((s : ℝ) ^ 4 * 2 ^ d) * Real.exp (30 * d) := by ring
    _ ≤ (192 * 8 : ℝ) * (((d : ℝ) + 2) ^ 4 * 2 ^ d) * Real.exp (30 * d) := by gcongr
    _ = (1536 * ((d : ℝ) + 2) ^ 4 * 2 ^ d) * Real.exp (30 * d) := by ring
    _ ≤ Real.exp d * Real.exp (30 * d) := by gcongr
    _ = Real.exp (31 * d) := by rw [hexp]; ring

end U04T1
