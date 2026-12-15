import CollList.Moments

/-!
# Falling-factorial bounds for hypergeometric moments
-/

namespace CollList

theorem descFactorial_ratio {r P : ℕ} (h : r ≤ P) (j : ℕ) :
    r.descFactorial j * P ^ j ≤ P.descFactorial j * r ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have key : (r - j) * P ≤ (P - j) * r := by
      by_cases hj : j ≤ r
      · zify [hj, hj.trans h]; nlinarith
      · have : r - j = 0 := by omega
        simp [this]
    calc (r - j) * r.descFactorial j * (P ^ j * P) = ((r - j) * P) * (r.descFactorial j * P ^ j) := by ring
      _ ≤ ((P - j) * r) * (P.descFactorial j * r ^ j) := Nat.mul_le_mul key ih
      _ = _ := by ring

theorem choose_eq_desc (n j : ℕ) : (n.choose j : ℝ) = (n.descFactorial j : ℝ) / (j.factorial : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  field_simp

/-- The mean of `C(K, j)`, for `K` the size of the intersection of a random `r`-subset of a `P`-set with a
`c`-set, is at most `(c r / P)^j / j!`. -/
theorem moment_le {c r P : ℕ} (hr : r ≤ P) (hP : 0 < P) (j : ℕ) :
    (c.choose j : ℝ) * r.choose j / P.choose j ≤ ((c : ℝ) * r / P) ^ j / j.factorial := by
  have hPj : (0 : ℝ) < P := by exact_mod_cast hP
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  by_cases hjP : j ≤ P
  · have hdP : (0 : ℝ) < P.descFactorial j := by exact_mod_cast Nat.descFactorial_pos.2 hjP
    rw [choose_eq_desc, choose_eq_desc, choose_eq_desc]
    have h1 : (c.descFactorial j : ℝ) ≤ (c : ℝ) ^ j := by exact_mod_cast Nat.descFactorial_le_pow c j
    have h2 : (r.descFactorial j : ℝ) * (P : ℝ) ^ j ≤ P.descFactorial j * (r : ℝ) ^ j := by
      exact_mod_cast descFactorial_ratio hr j
    have eL : (c.descFactorial j : ℝ) / j.factorial * (r.descFactorial j / j.factorial) /
        (P.descFactorial j / j.factorial) = (c.descFactorial j : ℝ) * r.descFactorial j / (j.factorial * P.descFactorial j) := by
      field_simp
    have eR : ((c : ℝ) * r / P) ^ j / j.factorial = (c : ℝ) ^ j * (r : ℝ) ^ j / ((P : ℝ) ^ j * j.factorial) := by
      rw [div_pow, mul_pow]; field_simp
    rw [eL, eR, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (r.descFactorial j : ℝ) ≥ 0 := by positivity
    have h4 : (c.descFactorial j : ℝ) ≥ 0 := by positivity
    calc (c.descFactorial j : ℝ) * r.descFactorial j * ((P : ℝ) ^ j * j.factorial)
        = j.factorial * ((c.descFactorial j : ℝ) * ((r.descFactorial j : ℝ) * (P : ℝ) ^ j)) := by ring
      _ ≤ j.factorial * ((c : ℝ) ^ j * ((P.descFactorial j : ℝ) * (r : ℝ) ^ j)) := by
          gcongr
      _ = _ := by ring
  · have : P.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have : r.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [*]
    positivity

end CollList
