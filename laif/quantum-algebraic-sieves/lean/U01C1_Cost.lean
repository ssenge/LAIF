import Mathlib
import U01C1_Mode
/-!
# The cost quantity `2^{|L|} / sqrt(ε)`

With `|L| = a + m`, `ε = A / 2^{n+1}` and `Θ² = 4^{|L|} 2^{n+1} / A`, the squared form of the cost
bound is proved for even `n = 2a` (`A = C(a-1,m)^2`, `m = ⌊a/3⌋`) and odd `n = 2a+1`
(`A = C(a,m) C(a-1,m-1)`, `m = ⌊a/3⌋+1`).
-/
namespace U01C1
open Finset

/-- Even `n = 2a`: `4^(a+m) 2^(n+1) ≤ (9a²/2) (64/9)^a A`, cleared of denominators. -/
theorem cost_even (a m : ℕ) (ha : 1 ≤ a) (hm : m = a / 3) :
    4 ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a ≤ 9 * a ^ 2 * 64 ^ a * (a - 1).choose m ^ 2 := by
  have h := mode_lower (a - 1)
  have hk : kap (a - 1) = m := by unfold kap; omega
  rw [hk] at h
  obtain ⟨e, he⟩ : ∃ e, a = m + 1 + e := ⟨a - 1 - m, by omega⟩
  have hb : bt (a - 1) m = (a - 1).choose m * 2 ^ e := by
    unfold bt; congr 2; omega
  rw [hb, show a - 1 + 1 = a by omega] at h
  have h3 : 3 ^ (a - 1) = 3 ^ (m + e) := by congr 1; omega
  rw [h3] at h
  have h2 : (3 ^ (m + e)) ^ 2 ≤ (a * ((a - 1).choose m * 2 ^ e)) ^ 2 := Nat.pow_le_pow_left h 2
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 ^ e)
  have key : 4 ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a * 4 ^ e = 9 * 64 ^ a * (3 ^ (m + e)) ^ 2 := by
    rw [he]
    have e4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    have e9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    have e64 : (64 : ℕ) = 2 ^ 6 := by norm_num
    rw [e4, e9, e64]
    simp only [← pow_mul]
    ring
  rw [key]
  calc 9 * 64 ^ a * (3 ^ (m + e)) ^ 2 ≤ 9 * 64 ^ a * (a * ((a - 1).choose m * 2 ^ e)) ^ 2 :=
        Nat.mul_le_mul_left _ h2
    _ = 9 * a ^ 2 * 64 ^ a * (a - 1).choose m ^ 2 * 4 ^ e := by
        have : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]; ring

/-- Odd `n = 2a+1`: `4^(a+m) 2^(n+1) ≤ 24 a² (a+1) (64/9)^a A`, cleared of denominators. -/
theorem cost_odd (a m : ℕ) (ha : 2 ≤ a) (hm : m = a / 3 + 1) :
    4 ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a ≤
      24 * a ^ 2 * (a + 1) * 64 ^ a * (a.choose m * (a - 1).choose (m - 1)) := by
  have hm1 : m ≤ a := by omega
  obtain ⟨e, he⟩ : ∃ e, a = m + e := ⟨a - m, by omega⟩
  -- the lower bound for C(a-1,m-1)
  have h1 := mode_lower (a - 1)
  have hk1 : kap (a - 1) = m - 1 := by unfold kap; omega
  rw [hk1, show a - 1 + 1 = a by omega] at h1
  have hb1 : bt (a - 1) (m - 1) = (a - 1).choose (m - 1) * 2 ^ e := by
    unfold bt; congr 2; omega
  rw [hb1] at h1
  -- the lower bound for C(a,m)
  have h2 : 3 ^ a ≤ 2 * a * (a + 1) * (a.choose m * 2 ^ e) := by
    have h := mode_lower a
    have hbm : bt a m = a.choose m * 2 ^ e := by unfold bt; congr 2; omega
    rcases (by unfold kap; omega : kap a = m ∨ kap a = m - 1) with hk | hk
    · rw [hk, hbm] at h
      have : (a + 1) * (a.choose m * 2 ^ e) ≤ 2 * a * (a + 1) * (a.choose m * 2 ^ e) := by
        have : 1 ≤ 2 * a := by omega
        nlinarith [Nat.zero_le ((a + 1) * (a.choose m * 2 ^ e))]
      omega
    · rw [hk] at h
      have hbm1 : bt a (m - 1) = a.choose (m - 1) * 2 ^ (e + 1) := by
        unfold bt; congr 2; omega
      rw [hbm1] at h
      have hc := choose_succ_ge a (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hc
      calc 3 ^ a ≤ (a + 1) * (a.choose (m - 1) * 2 ^ (e + 1)) := h
        _ ≤ (a + 1) * ((a * a.choose m) * 2 ^ (e + 1)) := by gcongr
        _ = _ := by ring
  have h12 : 3 ^ a * 3 ^ (a - 1) ≤
      (2 * a * (a + 1) * (a.choose m * 2 ^ e)) * (a * ((a - 1).choose (m - 1) * 2 ^ e)) := by
    have := Nat.mul_le_mul h2 h1
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 ^ e)
  have e4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  have e64 : (64 : ℕ) = 2 ^ 6 := by norm_num
  have key : 4 ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a * 4 ^ e = 4 * 64 ^ a * 9 ^ a := by
    have : a + m + e = 2 * a := by omega
    rw [e4, e9, e64]
    simp only [← pow_mul]
    have h5 : 2 ^ (2 * (a + m)) * 2 ^ (2 * e) = 2 ^ (2 * a * 2) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ (2 * (a + m)) * 2 ^ (2 * a + 2) * 3 ^ (2 * a) * 2 ^ (2 * e)
        = (2 ^ (2 * (a + m)) * 2 ^ (2 * e)) * 2 ^ (2 * a + 2) * 3 ^ (2 * a) := by ring
      _ = _ := by rw [h5]; ring
  have h9 : 9 ^ a = 3 * (3 ^ a * 3 ^ (a - 1)) := by
    rw [e9, ← pow_mul]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [key, h9]
  calc 4 * 64 ^ a * (3 * (3 ^ a * 3 ^ (a - 1)))
      ≤ 4 * 64 ^ a * (3 * ((2 * a * (a + 1) * (a.choose m * 2 ^ e)) *
          (a * ((a - 1).choose (m - 1) * 2 ^ e)))) := by gcongr
    _ = 24 * a ^ 2 * (a + 1) * 64 ^ a * (a.choose m * (a - 1).choose (m - 1)) * 4 ^ e := by
        have : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]; ring



/-- Even `n = 2a`, `n ≥ 8`: `Θ² = 4^{a+m} 2^{n+1} / A ≤ 4 n³ (8/3)^n`. -/
theorem theta_sq_even (a m : ℕ) (ha : 4 ≤ a) (hm : m = a / 3) :
    (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 1) / (((a - 1).choose m : ℕ) : ℝ) ^ 2 ≤
      4 * ((2 * a : ℕ) : ℝ) ^ 3 * (8 / 3 : ℝ) ^ (2 * a) := by
  have h := cost_even a m (by omega) hm
  have hC : 0 < (((a - 1).choose m : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hR : (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a ≤
      9 * (a : ℝ) ^ 2 * 64 ^ a * (((a - 1).choose m : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  have e : (8 / 3 : ℝ) ^ (2 * a) = 64 ^ a / 9 ^ a := by
    rw [pow_mul]; norm_num [div_pow]
  rw [e]
  have h9 : (0 : ℝ) < 9 ^ a := by positivity
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  rw [show (2 : ℝ) ^ (2 * a + 2) = 2 ^ (2 * a + 1) * 2 by ring] at hR
  set u : ℝ := (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 1) with hu
  set Y : ℝ := 64 ^ a * (((a - 1).choose m : ℕ) : ℝ) ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hR2 : u * 2 * 9 ^ a ≤ 9 * (a : ℝ) ^ 2 * Y := by rw [hY]; linarith
  have hcoef : 9 * (a : ℝ) ^ 2 ≤ 2 * (4 * ((2 * a : ℕ) : ℝ) ^ 3) := by
    push_cast; nlinarith [sq_nonneg (a : ℝ), mul_pos (by linarith : (0 : ℝ) < a) (by linarith : (0 : ℝ) < a)]
  have : u * 9 ^ a ≤ 4 * ((2 * a : ℕ) : ℝ) ^ 3 * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hcoef hY0]
  calc u = u * 9 ^ a / 9 ^ a := by field_simp
    _ ≤ 4 * ((2 * a : ℕ) : ℝ) ^ 3 * Y / 9 ^ a := by gcongr
    _ = _ := by rw [hY]; ring

/-- Odd `n = 2a+1`, `n ≥ 9`: `Θ² = 4^{a+m} 2^{n+1} / A ≤ 4 n³ (8/3)^n`. -/
theorem theta_sq_odd (a m : ℕ) (ha : 4 ≤ a) (hm : m = a / 3 + 1) :
    (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 2) /
        ((a.choose m : ℕ) * ((a - 1).choose (m - 1) : ℕ) : ℝ) ≤
      4 * ((2 * a + 1 : ℕ) : ℝ) ^ 3 * (8 / 3 : ℝ) ^ (2 * a + 1) := by
  have h := cost_odd a m (by omega) hm
  have hA : 0 < ((a.choose m : ℕ) * ((a - 1).choose (m - 1) : ℕ) : ℝ) := by
    have h1 : 0 < a.choose m := Nat.choose_pos (by omega)
    have h2 : 0 < (a - 1).choose (m - 1) := Nat.choose_pos (by omega)
    positivity
  have hR : (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 2) * 9 ^ a ≤
      24 * (a : ℝ) ^ 2 * (a + 1) * 64 ^ a *
        ((a.choose m : ℕ) * ((a - 1).choose (m - 1) : ℕ) : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ hA]
  have e : (8 / 3 : ℝ) ^ (2 * a + 1) = 8 / 3 * (64 ^ a / 9 ^ a) := by
    rw [pow_succ, pow_mul]; norm_num [div_pow]; ring
  rw [e]
  have h9 : (0 : ℝ) < 9 ^ a := by positivity
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  set u : ℝ := (4 : ℝ) ^ (a + m) * 2 ^ (2 * a + 2) with hu
  set Y : ℝ := 64 ^ a * ((a.choose m : ℕ) * ((a - 1).choose (m - 1) : ℕ) : ℝ) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hR2 : u * 9 ^ a ≤ 24 * (a : ℝ) ^ 2 * (a + 1) * Y := by rw [hY]; linarith
  have hcoef : 24 * (a : ℝ) ^ 2 * (a + 1) ≤ 4 * ((2 * a + 1 : ℕ) : ℝ) ^ 3 * (8 / 3) := by
    push_cast; nlinarith [sq_nonneg (a : ℝ), mul_pos (by linarith : (0 : ℝ) < a) (by linarith : (0 : ℝ) < a)]
  have : u * 9 ^ a ≤ 4 * ((2 * a + 1 : ℕ) : ℝ) ^ 3 * (8 / 3) * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hcoef hY0]
  calc u = u * 9 ^ a / 9 ^ a := by field_simp
    _ ≤ 4 * ((2 * a + 1 : ℕ) : ℝ) ^ 3 * (8 / 3) * Y / 9 ^ a := by gcongr
    _ = _ := by rw [hY]; ring

/-- Non-vacuity: the hypotheses hold for `a = 6` (`n = 12`), `m = 2`, and the inequality is
strict there; without `m = a / 3` the squared cost grows (here `m = 5`). -/
example : (4 : ℝ) ^ (6 + 2) * 2 ^ (2 * 6 + 1) / (((6 - 1).choose 2 : ℕ) : ℝ) ^ 2 ≤
    4 * ((2 * 6 : ℕ) : ℝ) ^ 3 * (8 / 3 : ℝ) ^ (2 * 6) := theta_sq_even 6 2 (by norm_num) (by norm_num)

example : (4 : ℝ) ^ (6 + 5) * 2 ^ (2 * 6 + 1) / (((6 - 1).choose 5 : ℕ) : ℝ) ^ 2 >
    4 * ((2 * 6 : ℕ) : ℝ) ^ 3 * (8 / 3 : ℝ) ^ (2 * 6) := by norm_num [Nat.choose]

example : (4 : ℝ) ^ (5 + 2) * 2 ^ (2 * 5 + 2) /
        ((Nat.choose 5 2 : ℕ) * ((5 - 1).choose (2 - 1) : ℕ) : ℝ) ≤
      4 * ((2 * 5 + 1 : ℕ) : ℝ) ^ 3 * (8 / 3 : ℝ) ^ (2 * 5 + 1) :=
  theta_sq_odd 5 2 (by norm_num) (by norm_num)

end U01C1
