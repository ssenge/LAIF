import Mathlib
import LegG

/-! Bounds by powers of two with a common real scale. -/

namespace U08CM

theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.logb_le_logb_of_le (b := 2) (x := 2) (y := n) (by norm_num) (by norm_num) hn'
  rwa [Real.logb_self_eq_one (by norm_num)] at this

/-- `⌈log₂(r + 1)⌉ ≤ 2 log₂ n` for `r ≤ n` and `n ≥ 2`. -/
theorem clog_le_two_logb {r n : ℕ} (hr : r ≤ n) (hn : 2 ≤ n) :
    (Nat.clog 2 (r + 1) : ℝ) ≤ 2 * Real.logb 2 n := by
  have hmono : Nat.clog 2 (r + 1) ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
  have hpos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨e, he⟩ : ∃ e, Nat.clog 2 (n + 1) = e + 1 := ⟨Nat.clog 2 (n + 1) - 1, by omega⟩
  have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  rw [he] at hlt
  simp only [Nat.add_sub_cancel] at hlt
  have hle : (2 : ℝ) ^ e ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hlt
  have h2 : Real.logb 2 ((2 : ℝ) ^ e) ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have h3 : (1 : ℝ) ≤ Real.logb 2 n := one_le_logb_two hn
  have h4 : (Nat.clog 2 (r + 1) : ℝ) ≤ (e : ℝ) + 1 := by
    have : Nat.clog 2 (r + 1) ≤ e + 1 := by omega
    exact_mod_cast this
  linarith

/-- An integer bounded by two to the power `c x`. -/
def ExpBound (x : ℝ) (c n : ℕ) : Prop :=
  (n : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * x)

namespace ExpBound

variable {x : ℝ} {a b m n : ℕ}

theorem smaller (h : ExpBound x a m) (hm : n ≤ m) : ExpBound x a n := by
  unfold ExpBound at *
  exact le_trans (Nat.cast_le.mpr hm) h

theorem grow (h : ExpBound x a m) (hx : 1 ≤ x) (hab : a ≤ b) : ExpBound x b m := by
  unfold ExpBound at *
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by linarith)))

theorem const (hx : 1 ≤ x) (n : ℕ) : ExpBound x n n := by
  unfold ExpBound
  calc
    (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * x) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_right (by positivity) hx)

theorem mul (h : ExpBound x a m) (g : ExpBound x b n) : ExpBound x (a + b) (m * n) := by
  unfold ExpBound at *
  rw [Nat.cast_mul, Nat.cast_add, add_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul h g (by positivity) (by positivity)

theorem pow (h : ExpBound x a m) (k : ℕ) : ExpBound x (a * k) (m ^ k) := by
  unfold ExpBound at *
  rw [Nat.cast_pow, Nat.cast_mul, mul_right_comm, Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) h k

theorem add (h : ExpBound x a m) (g : ExpBound x b n) (hx : 1 ≤ x) :
    ExpBound x (a + b + 1) (m + n) := by
  have hm := h.grow hx (Nat.le_add_right a b)
  have hn := g.grow hx (Nat.le_add_left b a)
  unfold ExpBound at hm hn ⊢
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    Real.rpow_add (by norm_num)]
  have ht : (2 : ℝ) ≤ (2 : ℝ) ^ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  exact le_trans (by linarith : (m : ℝ) + n ≤ (2 : ℝ) ^ (((a + b : ℕ) : ℝ) * x) * 2)
    (mul_le_mul_of_nonneg_left ht (by positivity))

theorem logScale {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ Real.sqrt (Real.logb 2 p) ∧
    ExpBound (Real.sqrt (Real.logb 2 p)) 5 (Nat.clog 2 p) := by
  have hL := one_le_logb_two hp
  have hx : 1 ≤ Real.sqrt (Real.logb 2 p) :=
    Real.le_sqrt_of_sq_le (by simpa using hL)
  have hc := clog_le_two_logb (r := p - 1) (by omega) hp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hc
  have hu := LegG.le_two_rpow_four_sqrt (Real.logb 2 p) (by linarith)
  refine ⟨hx, ?_⟩
  unfold ExpBound
  calc
    (Nat.clog 2 p : ℝ) ≤ 2 * (2 : ℝ) ^ (4 * Real.sqrt (Real.logb 2 p)) := by linarith
    _ = (2 : ℝ) ^ (1 + 4 * Real.sqrt (Real.logb 2 p)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)

end ExpBound
end U08CM
