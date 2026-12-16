import Mathlib
import LegG
import U08T2_Wrong

/-!
# Theorem 2: arithmetic of the resource bounds

For `L = log₂ p ≥ 4`: the number of tests `r = numTests p` is at most `100 (L + 3) + 1`, the number of
oracle calls `2 + r` of one candidate-test step is at most `2^{9 √L}`, the register size
`1 + ⌈log₂ p⌉ + 2m + S` is at most `(C + 503) L` when `S ≤ C L` and `m ≤ 200 (log p + 1) + 1`, and the
classical memory `(m + N + r + 3)(⌈log₂ p⌉ + 1)` is at most `2^{(C + 14) √L}` when `N ≤ 2^{C √L}`.
-/

namespace U08T2

open LegG

/-- `⌈log₂ p⌉ ≤ log₂ p + 1`. -/
lemma clog_le (p : ℕ) (hp : 2 ≤ p) : (Nat.clog 2 p : ℝ) ≤ Real.logb 2 p + 1 := by
  have hc : 1 ≤ Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
  have h := Nat.pow_pred_clog_lt_self (b := 2) (x := p) (by norm_num) (by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : ((2 : ℝ) ^ (Nat.clog 2 p - 1)) < p := by exact_mod_cast (by simpa [Nat.pred_eq_sub_one] using h)
  have h2 : ((Nat.clog 2 p - 1 : ℕ) : ℝ) < Real.logb 2 p := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hp0]
    simpa using h1
  have : ((Nat.clog 2 p - 1 : ℕ) : ℝ) = (Nat.clog 2 p : ℝ) - 1 := by
    rw [Nat.cast_sub hc]; simp
  linarith

lemma numTests_le (p : ℕ) (hp : 16 ≤ p) :
    (numTests p : ℝ) ≤ 100 * (Real.logb 2 p + 3) + 1 := by
  obtain ⟨hL4, hlog⟩ := logb_facts p hp
  have h16 : Real.log 16 ≤ 3 := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hnn : 0 ≤ 100 * (Real.log p + Real.log 16) := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    positivity
  have := Nat.ceil_lt_add_one hnn
  unfold numTests
  linarith

lemma two_add_numTests_le (p : ℕ) (hp : 16 ≤ p) :
    ((2 + numTests p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (9 * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨hL4, _⟩ := logb_facts p hp
  set L := Real.logb 2 p
  have hr := numTests_le p hp
  have hsL : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : L ≤ (2 : ℝ) ^ (4 * Real.sqrt L) := le_two_rpow_four_sqrt L (by linarith)
  have h1 : ((2 + numTests p : ℕ) : ℝ) ≤ 2 ^ (9 : ℕ) * L := by push_cast; nlinarith
  have h3 : ((2 : ℝ) ^ (9 : ℕ)) = (2 : ℝ) ^ ((9 : ℝ)) := by norm_num
  calc ((2 + numTests p : ℕ) : ℝ) ≤ 2 ^ (9 : ℕ) * L := h1
    _ ≤ (2 : ℝ) ^ (9 : ℝ) * (2 : ℝ) ^ (4 * Real.sqrt L) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ (9 + 4 * Real.sqrt L) := by rw [Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (9 * Real.sqrt L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Quantum register size. -/
lemma qspace_le (p : ℕ) (hp : 16 ≤ p) (m S : ℕ) (C : ℝ) (hm : (m : ℝ) ≤ 200 * (Real.log p + 1) + 1)
    (hS : (S : ℝ) ≤ C * Real.logb 2 p) (hC : 0 ≤ C) :
    ((1 + Nat.clog 2 p + 2 * m + S : ℕ) : ℝ) ≤ (C + 503) * Real.logb 2 p := by
  obtain ⟨hL4, hlog⟩ := logb_facts p hp
  have hc := clog_le p (by omega)
  push_cast
  nlinarith

/-- Classical memory. -/
lemma cspace_le (p : ℕ) (hp : 16 ≤ p) (m N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hm : (m : ℝ) ≤ 200 * (Real.log p + 1) + 1)
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p))) :
    (((m + N + numTests p + 3) * (Nat.clog 2 p + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((C + 14) * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨hL4, hlog⟩ := logb_facts p hp
  set L := Real.logb 2 p
  have hc := clog_le p (by omega)
  have hr := numTests_le p hp
  set X := (2 : ℝ) ^ (C * Real.sqrt L) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hsL : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : L ≤ (2 : ℝ) ^ (4 * Real.sqrt L) := le_two_rpow_four_sqrt L (by linarith)
  have hL2 : L * L ≤ (2 : ℝ) ^ (8 * Real.sqrt L) := by
    calc L * L ≤ (2 : ℝ) ^ (4 * Real.sqrt L) * (2 : ℝ) ^ (4 * Real.sqrt L) :=
          mul_le_mul h2 h2 (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (8 * Real.sqrt L) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hA : ((m : ℝ) + N + numTests p + 3) ≤ 700 * L * X := by nlinarith
  have hB : ((Nat.clog 2 p : ℝ) + 1) ≤ 2 * L := by linarith
  have hprod : (((m + N + numTests p + 3) * (Nat.clog 2 p + 1) : ℕ) : ℝ) ≤ 1400 * (L * L) * X := by
    push_cast
    have h0 : 0 ≤ (m : ℝ) + N + numTests p + 3 := by positivity
    calc ((m : ℝ) + N + numTests p + 3) * ((Nat.clog 2 p : ℝ) + 1)
        ≤ (700 * L * X) * (2 * L) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 1400 * (L * L) * X := by ring
  have h1400 : (1400 : ℝ) ≤ (2 : ℝ) ^ (6 * Real.sqrt L) := by
    have : (1400 : ℝ) ≤ 2 ^ (11 : ℕ) := by norm_num
    refine this.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  calc (((m + N + numTests p + 3) * (Nat.clog 2 p + 1) : ℕ) : ℝ) ≤ 1400 * (L * L) * X := hprod
    _ ≤ (2 : ℝ) ^ (6 * Real.sqrt L) * (2 : ℝ) ^ (8 * Real.sqrt L) * X := by
        gcongr
    _ = (2 : ℝ) ^ ((C + 14) * Real.sqrt L) := by
        rw [hXdef, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring

end U08T2
