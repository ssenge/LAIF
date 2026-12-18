import Mathlib

/-!
# DilateReduce for module lattices: the arithmetic of the run
-/

namespace U12Q2

/-- `(1 + 0.07/n^2)^J ≤ 1.44` for `J ≤ 3 n^2` (the source bound is `e^{0.21}`). -/
lemma growth_le {n J : ℕ} (hn : 1 ≤ n) (hJ : J ≤ 3 * n ^ 2) :
    (1 + 0.07 / (n : ℝ) ^ 2) ^ J ≤ 1.44 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set x : ℝ := 0.07 / (n : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : (1 + x) ^ J ≤ Real.exp (x * J) := by
    calc (1 + x) ^ J ≤ (Real.exp x) ^ J := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = Real.exp (x * J) := by rw [← Real.exp_nat_mul]; ring_nf
  have hJr : (J : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hJ
  have h2 : x * J ≤ 0.21 := by
    calc x * J ≤ x * (3 * (n : ℝ) ^ 2) := by gcongr
      _ = 0.21 := by rw [hx]; field_simp; norm_num
  have h3 : Real.exp 0.21 < 1 / (1 - 0.21) := by
    apply Real.exp_bound_div_one_sub_of_interval' <;> norm_num
  calc (1 + x) ^ J ≤ Real.exp (x * J) := h1
    _ ≤ Real.exp 0.21 := Real.exp_le_exp.2 h2
    _ ≤ 1.44 := by
      have : (1 : ℝ) / (1 - 0.21) ≤ 1.44 := by norm_num
      linarith

/-- From `(1+0.07/n^2)^J ‖y‖^2` to the norm bound with `1.2`. -/
lemma norm_le_of_growth {n J : ℕ} (hn : 1 ≤ n) (hJ : J ≤ 3 * n ^ 2) {a b : ℝ} (hb : 0 ≤ b)
    (h : a ^ 2 ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J * b ^ 2) (ha : 0 ≤ a) : a ≤ 1.2 * b := by
  have := growth_le hn hJ
  have h2 : a ^ 2 ≤ (1.2 * b) ^ 2 := by
    calc a ^ 2 ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J * b ^ 2 := h
      _ ≤ 1.44 * b ^ 2 := by gcongr
      _ = (1.2 * b) ^ 2 := by ring
  exact le_of_sq_le_sq h2 (by positivity)

/-- The determinant bookkeeping of the counting argument, in multiplicative form. -/
lemma count_alg {n r0 r r1 J : ℕ} {h d Ds L1 Md : ℝ} (hn : 2 ≤ n) (h1 : 1 ≤ h) (hd : 0 < d) (hDs : 0 < Ds)
    (hr0 : r0 ≤ r) (hr : r ≤ r1) (hr1 : r1 ≤ n)
    (hL1 : Ds * (d / Real.sqrt n) ^ (r1 - r0) ≤ L1)
    (hM : L1 * (1.97 : ℝ) ^ J ≤ Md * (2 * h * d) ^ (r1 - r))
    (hM2 : Md ≤ 1.2 ^ r0 * Ds * (h * d) ^ (r - r0)) :
    (1.97 : ℝ) ^ J ≤ (2 * h * Real.sqrt n) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  set q : ℝ := 2 * h * Real.sqrt n with hq
  have hq1 : 1 ≤ q := by rw [hq]; nlinarith
  have hq12 : (1.2 : ℝ) ≤ q := by rw [hq]; nlinarith
  -- Ds * (d/√n)^(r1-r0) * 1.97^J ≤ Md * (2hd)^(r1-r) ≤ 1.2^r0 Ds (hd)^(r-r0) (2hd)^(r1-r)
  have hA : Ds * (d / Real.sqrt n) ^ (r1 - r0) * (1.97 : ℝ) ^ J ≤
      1.2 ^ r0 * Ds * (h * d) ^ (r - r0) * (2 * h * d) ^ (r1 - r) :=
    calc Ds * (d / Real.sqrt n) ^ (r1 - r0) * (1.97 : ℝ) ^ J ≤ L1 * (1.97 : ℝ) ^ J := by gcongr
      _ ≤ Md * (2 * h * d) ^ (r1 - r) := hM
      _ ≤ _ := by gcongr
  have hB : (h * d) ^ (r - r0) * (2 * h * d) ^ (r1 - r) =
      d ^ (r1 - r0) * (h ^ (r - r0) * (2 * h) ^ (r1 - r)) := by
    rw [mul_pow, mul_pow, show r1 - r0 = (r - r0) + (r1 - r) by omega, pow_add]; ring
  have hC : (d / Real.sqrt n) ^ (r1 - r0) = d ^ (r1 - r0) / Real.sqrt n ^ (r1 - r0) := div_pow _ _ _
  have hdpos : 0 < d ^ (r1 - r0) := by positivity
  have hsqpos : 0 < Real.sqrt n ^ (r1 - r0) := by positivity
  set S : ℝ := Real.sqrt n ^ (r1 - r0) with hS
  set D : ℝ := d ^ (r1 - r0) with hD
  have hpos : 0 < Ds * D / S := by positivity
  have key : (Ds * D / S) * (1.97 : ℝ) ^ J ≤
      (Ds * D / S) * (1.2 ^ r0 * (h ^ (r - r0) * (2 * h) ^ (r1 - r)) * S) := by
    calc (Ds * D / S) * (1.97 : ℝ) ^ J = Ds * (d / Real.sqrt n) ^ (r1 - r0) * (1.97 : ℝ) ^ J := by
          rw [hC]; ring
      _ ≤ 1.2 ^ r0 * Ds * ((h * d) ^ (r - r0) * (2 * h * d) ^ (r1 - r)) := by
          rw [← mul_assoc]; exact hA
      _ = (Ds * D / S) * (1.2 ^ r0 * (h ^ (r - r0) * (2 * h) ^ (r1 - r)) * S) := by
          rw [hB]; field_simp
  have h3 := le_of_mul_le_mul_left key hpos
  -- bound the right side by q^(r1)
  have hh2 : h ≤ 2 * h := by linarith
  have e1 : h ^ (r - r0) * (2 * h) ^ (r1 - r) * S ≤ q ^ (r1 - r0) := by
    have : q ^ (r1 - r0) = (2 * h * Real.sqrt n) ^ (r - r0) * (2 * h * Real.sqrt n) ^ (r1 - r) := by
      rw [← pow_add]; congr 1; omega
    have hsplit : r1 - r0 = (r - r0) + (r1 - r) := by omega
    have m1 : (2 * h * Real.sqrt n) ^ (r - r0) = (2 * h) ^ (r - r0) * Real.sqrt n ^ (r - r0) := mul_pow _ _ _
    have m2 : (2 * h * Real.sqrt n) ^ (r1 - r) = (2 * h) ^ (r1 - r) * Real.sqrt n ^ (r1 - r) := mul_pow _ _ _
    have a1 : h ^ (r - r0) ≤ (2 * h) ^ (r - r0) := by gcongr
    have hS' : S = Real.sqrt n ^ (r - r0) * Real.sqrt n ^ (r1 - r) := by rw [hS, hsplit, pow_add]
    rw [this, hS', m1, m2]
    calc h ^ (r - r0) * (2 * h) ^ (r1 - r) * (Real.sqrt n ^ (r - r0) * Real.sqrt n ^ (r1 - r))
        = (h ^ (r - r0) * Real.sqrt n ^ (r - r0)) * ((2 * h) ^ (r1 - r) * Real.sqrt n ^ (r1 - r)) := by ring
      _ ≤ ((2 * h) ^ (r - r0) * Real.sqrt n ^ (r - r0)) * ((2 * h) ^ (r1 - r) * Real.sqrt n ^ (r1 - r)) := by
          gcongr
  have e2 : (1.2 : ℝ) ^ r0 ≤ q ^ r0 := by gcongr
  calc (1.97 : ℝ) ^ J ≤ 1.2 ^ r0 * (h ^ (r - r0) * (2 * h) ^ (r1 - r)) * S := h3
    _ = 1.2 ^ r0 * (h ^ (r - r0) * (2 * h) ^ (r1 - r) * S) := by ring
    _ ≤ q ^ r0 * q ^ (r1 - r0) := by gcongr
    _ = q ^ r1 := by rw [← pow_add]; congr 1; omega
    _ ≤ q ^ n := pow_le_pow_right₀ hq1 hr1

end U12Q2
