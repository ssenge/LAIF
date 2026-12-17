import Mathlib

/-!
# Relative entropy bounds in product form

For naturals `n_i` with sum `p` and positive weights `q_i` with sum `1`:
`1 ≤ ∏ (n_i / (p q_i))^(n_i) ≤ exp (∑ (n_i - p q_i)^2 / (p q_i))`.
-/

open Finset Real

namespace T17q3

lemma pow_le_exp_mul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : t ^ n ≤ Real.exp (n * (t - 1)) := by
  have h : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc t ^ n ≤ (Real.exp (t - 1)) ^ n := pow_le_pow_left₀ ht h n
    _ = Real.exp (n * (t - 1)) := by rw [← Real.exp_nat_mul]

lemma exp_mul_le_pow (t : ℝ) (ht : 0 < t) (n : ℕ) : Real.exp (n * (1 - 1 / t)) ≤ t ^ n := by
  have h : 1 / t ≤ Real.exp (1 / t - 1) := by linarith [Real.add_one_le_exp (1 / t - 1)]
  have h2 : Real.exp (1 - 1 / t) ≤ t := by
    have : Real.exp (1 - 1 / t) = (Real.exp (1 / t - 1))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this]
    have hp : 0 < Real.exp (1 / t - 1) := Real.exp_pos _
    rw [inv_le_comm₀ hp ht]
    simpa [one_div] using h
  calc Real.exp (n * (1 - 1 / t)) = (Real.exp (1 - 1 / t)) ^ n := by rw [Real.exp_nat_mul]
    _ ≤ t ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h2 n

lemma coord_lower (p q : ℝ) (n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp (n - p * q) ≤ ((n : ℝ) / (p * q)) ^ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [Nat.cast_zero, pow_zero, zero_sub]
    rw [Real.exp_le_one_iff]; nlinarith [mul_pos hp hq]
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have ht : 0 < (n : ℝ) / (p * q) := by positivity
    have := exp_mul_le_pow _ ht n
    have e : (n : ℝ) * (1 - 1 / ((n : ℝ) / (p * q))) = n - p * q := by
      field_simp
    rwa [e] at this

lemma coord_upper (p q : ℝ) (n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ((n : ℝ) / (p * q)) ^ n ≤ Real.exp (n * ((n : ℝ) / (p * q) - 1)) :=
  pow_le_exp_mul _ (by positivity) n

lemma gibbs_lower (p q0 q1 q2 : ℝ) (n0 n1 n2 : ℕ) (hp : 0 < p) (h0 : 0 < q0) (h1 : 0 < q1)
    (h2 : 0 < q2) (hq : q0 + q1 + q2 = 1) (hn : (n0 : ℝ) + n1 + n2 = p) :
    1 ≤ ((n0 : ℝ) / (p * q0)) ^ n0 * ((n1 : ℝ) / (p * q1)) ^ n1 * ((n2 : ℝ) / (p * q2)) ^ n2 := by
  have a0 := coord_lower p q0 n0 hp h0
  have a1 := coord_lower p q1 n1 hp h1
  have a2 := coord_lower p q2 n2 hp h2
  have : Real.exp (n0 - p * q0) * Real.exp (n1 - p * q1) * Real.exp (n2 - p * q2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
    have : p * (q0 + q1 + q2) = p := by rw [hq]; ring
    nlinarith
  calc (1 : ℝ) = _ := this.symm
    _ ≤ _ := by gcongr

lemma gibbs_upper (p q0 q1 q2 : ℝ) (n0 n1 n2 : ℕ) (hp : 0 < p) (h0 : 0 < q0) (h1 : 0 < q1)
    (h2 : 0 < q2) (hq : q0 + q1 + q2 = 1) (hn : (n0 : ℝ) + n1 + n2 = p) :
    ((n0 : ℝ) / (p * q0)) ^ n0 * ((n1 : ℝ) / (p * q1)) ^ n1 * ((n2 : ℝ) / (p * q2)) ^ n2 ≤
      Real.exp (((n0 : ℝ) - p * q0) ^ 2 / (p * q0) + ((n1 : ℝ) - p * q1) ^ 2 / (p * q1)
        + ((n2 : ℝ) - p * q2) ^ 2 / (p * q2)) := by
  have a0 := coord_upper p q0 n0 hp h0
  have a1 := coord_upper p q1 n1 hp h1
  have a2 := coord_upper p q2 n2 hp h2
  have : Real.exp (n0 * ((n0 : ℝ) / (p * q0) - 1)) * Real.exp (n1 * ((n1 : ℝ) / (p * q1) - 1))
      * Real.exp (n2 * ((n2 : ℝ) / (p * q2) - 1)) =
      Real.exp (((n0 : ℝ) - p * q0) ^ 2 / (p * q0) + ((n1 : ℝ) - p * q1) ^ 2 / (p * q1)
        + ((n2 : ℝ) - p * q2) ^ 2 / (p * q2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have e : ∀ (n q : ℝ), 0 < q → n * (n / (p * q) - 1) = (n - p * q) ^ 2 / (p * q) + (n - p * q) := by
      intro n q hq'
      have hp0 : p ≠ 0 := hp.ne'
      have hq0 : q ≠ 0 := hq'.ne'
      field_simp; ring
    rw [e _ _ h0, e _ _ h1, e _ _ h2]
    have : p * (q0 + q1 + q2) = p := by rw [hq]; ring
    nlinarith
  calc _ ≤ Real.exp (n0 * ((n0 : ℝ) / (p * q0) - 1)) * Real.exp (n1 * ((n1 : ℝ) / (p * q1) - 1))
      * Real.exp (n2 * ((n2 : ℝ) / (p * q2) - 1)) := by gcongr
    _ = _ := this

/-- Binomial bound: a single term of the binomial theorem. -/
lemma binom_upper (N k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hk : k ≤ N) :
    (N.choose k : ℝ) * x ^ k * (1 - x) ^ (N - k) ≤ 1 := by
  have h : (x + (1 - x)) ^ N = 1 := by simp
  rw [add_pow] at h
  have hk' : k ∈ range (N + 1) := by simp; omega
  calc (N.choose k : ℝ) * x ^ k * (1 - x) ^ (N - k) = x ^ k * (1 - x) ^ (N - k) * N.choose k := by ring
    _ ≤ ∑ m ∈ range (N + 1), x ^ m * (1 - x) ^ (N - m) * (N.choose m : ℝ) :=
      single_le_sum (f := fun m => x ^ m * (1 - x) ^ (N - m) * (N.choose m : ℝ))
        (fun m _ => by have : 0 ≤ 1 - x := by linarith
                       positivity) hk'
    _ = 1 := h

end T17q3
