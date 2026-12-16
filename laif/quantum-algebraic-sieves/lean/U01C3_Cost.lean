import Mathlib
import U01C3_Binom

/-!
# The cost of the sieve search

For `k = 6t + ρ` with `t ≥ 1`, `ρ < 6`, the parameters are `k1 = 3t + ⌈ρ/2⌉`, `l2 = t` and
`L = k1 + l2`. With `Q = C(k1+1, k-k1-l2) C(k-k1-1, l2)` and `P = Q / 2^k`, the quantity
`2^L / √P` is at most `5 (3t+1) (8/3)^{k/2}`.
-/

namespace U01C3

/-- The probability that a random partition is admissible for a fixed path. -/
noncomputable def Pprob (t ρ : ℕ) : ℝ := (Qnum t ρ : ℝ) / 2 ^ (6 * t + ρ)

theorem Qnum_pos (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) : 0 < Qnum t ρ := by
  have := Q_lower t ρ hρ ht
  have h1 : 0 < (3 * t).choose t := Nat.choose_pos (by omega)
  have h2 : 0 < (3 * t - 1).choose t := Nat.choose_pos (by omega)
  exact lt_of_lt_of_le (Nat.mul_pos h1 h2) this

theorem Pprob_pos (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) : 0 < Pprob t ρ := by
  unfold Pprob
  have := Qnum_pos t ρ hρ ht
  positivity

/-- The squared cost estimate: `(2^L)^2 / P ≤ 25 (3t+1)^2 (8/3)^k`. -/
theorem cost_sq_real (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) :
    ((2 : ℝ) ^ (4 * t + aOf ρ)) ^ 2 / Pprob t ρ ≤
      25 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ (6 * t + ρ) := by
  have h := cost_sq t ρ hρ ht
  have hQ : (0 : ℝ) < Qnum t ρ := by exact_mod_cast Qnum_pos t ρ hρ ht
  have hP := Pprob_pos t ρ hρ ht
  have hR : (4 : ℝ) ^ (4 * t + aOf ρ) * 2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ) ≤
      25 * (3 * (t : ℝ) + 1) ^ 2 * 8 ^ (6 * t + ρ) * Qnum t ρ := by exact_mod_cast h
  rw [div_le_iff₀ hP]
  unfold Pprob
  have h4 : ((2 : ℝ) ^ (4 * t + aOf ρ)) ^ 2 = 4 ^ (4 * t + aOf ρ) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, div_pow]
  have h2 : (0 : ℝ) < 2 ^ (6 * t + ρ) := by positivity
  have h3 : (0 : ℝ) < 3 ^ (6 * t + ρ) := by positivity
  rw [show (25 : ℝ) * (3 * (t : ℝ) + 1) ^ 2 * (8 ^ (6 * t + ρ) / 3 ^ (6 * t + ρ)) *
      ((Qnum t ρ : ℝ) / 2 ^ (6 * t + ρ)) =
      25 * (3 * (t : ℝ) + 1) ^ 2 * 8 ^ (6 * t + ρ) * Qnum t ρ /
        (2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ)) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith


/-- `Q` is the number `C(k1+1, k-k1-l2) C(k-k1-1, l2)` for `k = 6t + ρ`, `k1 = 3t + ⌈ρ/2⌉`,
`l2 = t`. -/
theorem Qnum_eq (t ρ : ℕ) :
    Qnum t ρ = (3 * t + aOf ρ + 1).choose (6 * t + ρ - (3 * t + aOf ρ) - t) *
      (6 * t + ρ - (3 * t + aOf ρ) - 1).choose t := by
  unfold Qnum aOf cOf
  congr 2 <;> omega

/-- The linear form of the cost estimate: `2^L / √P ≤ 5 (3t+1) √((8/3)^k)`. -/
theorem cost_lin (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) :
    (2 : ℝ) ^ (4 * t + aOf ρ) / Real.sqrt (Pprob t ρ) ≤
      5 * (3 * (t : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * t + ρ)) := by
  have hP := Pprob_pos t ρ hρ ht
  have hsq := cost_sq_real t ρ hρ ht
  have hX : 0 ≤ (2 : ℝ) ^ (4 * t + aOf ρ) / Real.sqrt (Pprob t ρ) := by positivity
  have hY : 0 ≤ 5 * (3 * (t : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * t + ρ)) := by positivity
  apply le_of_sq_le_sq _ hY
  have e1 : ((2 : ℝ) ^ (4 * t + aOf ρ) / Real.sqrt (Pprob t ρ)) ^ 2 =
      ((2 : ℝ) ^ (4 * t + aOf ρ)) ^ 2 / Pprob t ρ := by
    rw [div_pow, Real.sq_sqrt hP.le]
  have e2 : (5 * (3 * (t : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * t + ρ))) ^ 2 =
      25 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ (6 * t + ρ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e1, e2]; exact hsq

/-- Cited result [3, Theorem 3] (Section 4 of [3], tight bounds on quantum searching): the
search algorithm for an unknown number `t` of marked items among `N`, with `0 < t ≤ 3N/4`, uses
an expected number of iterations (each one oracle call and an inversion about the mean) at most
`C √(N/t)` for an absolute constant `C`. Here `iters N t` is that expected number. -/
def SearchBound (iters : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ N t : ℕ, 0 < t → 4 * t ≤ 3 * N → iters N t ≤ C * Real.sqrt ((N : ℝ) / t)

/-- Total cost: iterations times `2^L` oracle units, bounded by
`10 C √n (3t+1) (8/3)^{k/2}`, when the marked fraction is at least `P / (4 n)`. -/
theorem search_cost {iters : ℕ → ℕ → ℝ} {C : ℝ} (hB : SearchBound iters C) (hC : 0 ≤ C)
    (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) (nV : ℕ) (hn : 1 ≤ nV) (N tm : ℕ) (hm : 0 < tm)
    (h34 : 4 * tm ≤ 3 * N) (hfrac : Pprob t ρ / (4 * nV) ≤ (tm : ℝ) / N) :
    iters N tm * 2 ^ (4 * t + aOf ρ) ≤
      10 * C * Real.sqrt nV * (3 * (t : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * t + ρ)) := by
  have hP := Pprob_pos t ρ hρ ht
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmR : (0 : ℝ) < tm := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ nV := by exact_mod_cast hn
  have hb := hB N tm hm h34
  -- N / tm ≤ 4 n / P
  have h1 : (N : ℝ) / tm ≤ 4 * nV / Pprob t ρ := by
    rw [div_le_div_iff₀ hmR hP]
    rw [div_le_div_iff₀ (by positivity) hN] at hfrac
    nlinarith
  have h2 : Real.sqrt ((N : ℝ) / tm) ≤ 2 * Real.sqrt nV / Real.sqrt (Pprob t ρ) := by
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  have hl := cost_lin t ρ hρ ht
  have hsP : 0 < Real.sqrt (Pprob t ρ) := Real.sqrt_pos.2 hP
  calc iters N tm * 2 ^ (4 * t + aOf ρ)
      ≤ C * Real.sqrt ((N : ℝ) / tm) * 2 ^ (4 * t + aOf ρ) := by
        gcongr
    _ ≤ C * (2 * Real.sqrt nV / Real.sqrt (Pprob t ρ)) * 2 ^ (4 * t + aOf ρ) := by
        gcongr
    _ = 2 * C * Real.sqrt nV * ((2 : ℝ) ^ (4 * t + aOf ρ) / Real.sqrt (Pprob t ρ)) := by
        field_simp
    _ ≤ 2 * C * Real.sqrt nV *
          (5 * (3 * (t : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * t + ρ))) := by
        gcongr
    _ = _ := by ring

end U01C3
