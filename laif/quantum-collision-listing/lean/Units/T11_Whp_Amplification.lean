import Targets.Defs

/-!
# T11: correctness with high probability and the logarithmic factors

Every query of the run is answered correctly with probability at least `1 - δ`, and a run makes at most
`m` queries on every path, so by the union bound it fails with probability at most `m δ`
(`QueryModel.Prog.fail_le`). Repeating a step with success probability at least `2/3` an odd number `t` of
times and taking the majority leaves error at most `exp(-t/18)`; with `t >= 18 c' ln N` this is at most `N^(-c')`.
Choosing `c' = a + b + c`, a run with at most `N^a` steps and at most `N^b` queries per step fails with probability
at most `N^(-c)`, at a cost factor `O(log N)` per step.
Proof: README, Section 3, last sentence ("With error N^(-c) for each of the poly(N)
steps, at a further factor O(log N), the run is correct with high probability").
-/

namespace Targets
open scoped ENNReal

/-- The probability that the majority of `t` independent trials, each correct with probability `2/3`, is wrong. -/
noncomputable def majorityErr (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), if 2 * k ≤ t then (t.choose k : ℝ) * (2 / 3) ^ k * (1 / 3) ^ (t - k) else 0

theorem majority_error (t : ℕ) : majorityErr t ≤ Real.exp (-(t : ℝ) / 18) := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hr2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have key : ∀ k ∈ Finset.range (t + 1),
      (if 2 * k ≤ t then (t.choose k : ℝ) * (2 / 3) ^ k * (1 / 3) ^ (t - k) else 0)
        ≤ Real.sqrt 2 ^ t * ((t.choose k : ℝ) * (1 / 3) ^ k * (1 / 3) ^ (t - k)) := by
    intro k _
    have hnn : 0 ≤ (t.choose k : ℝ) * (1 / 3) ^ k * (1 / 3) ^ (t - k) := by positivity
    split_ifs with h
    · have h1 : (2:ℝ) ^ k ≤ Real.sqrt 2 ^ t := by
        calc (2:ℝ) ^ k = Real.sqrt 2 ^ (2 * k) := by rw [pow_mul, hr]
          _ ≤ Real.sqrt 2 ^ t := pow_le_pow_right₀ hr1 h
      have : (t.choose k : ℝ) * (2 / 3) ^ k * (1 / 3) ^ (t - k)
          = (2:ℝ) ^ k * ((t.choose k : ℝ) * (1 / 3) ^ k * (1 / 3) ^ (t - k)) := by
        rw [show (2/3:ℝ) = 2 * (1/3) by norm_num, mul_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 hnn
    · positivity
  have hsum : ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℝ) * (1 / 3) ^ k * (1 / 3) ^ (t - k))
      = (2 / 3) ^ t := by
    have := (add_pow (1 / 3 : ℝ) (1 / 3) t).symm
    rw [show (1/3 + 1/3 : ℝ) = 2/3 by norm_num] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : Real.sqrt 2 * (2 / 3) ≤ 17 / 18 := by nlinarith
  have h3 : (17 / 18 : ℝ) ≤ Real.exp (-1 / 18) := by
    have := Real.add_one_le_exp (-1 / 18 : ℝ); linarith
  calc majorityErr t ≤ ∑ k ∈ Finset.range (t + 1),
        Real.sqrt 2 ^ t * ((t.choose k : ℝ) * (1 / 3) ^ k * (1 / 3) ^ (t - k)) :=
        Finset.sum_le_sum key
    _ = (Real.sqrt 2 * (2 / 3)) ^ t := by rw [← Finset.mul_sum, hsum, mul_pow]
    _ ≤ (17 / 18) ^ t := pow_le_pow_left₀ (by positivity) h2 t
    _ ≤ Real.exp (-1 / 18) ^ t := pow_le_pow_left₀ (by norm_num) h3 t
    _ = Real.exp (-(t : ℝ) / 18) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem amplification_size {N c' : ℝ} {t : ℕ} (hN : 2 ≤ N) (hc : 0 ≤ c') (ht : 18 * c' * Real.log N ≤ t) :
    Real.exp (-(t : ℝ) / 18) ≤ N ^ (-c') := by
  have hN0 : 0 < N := by linarith
  rw [Real.rpow_def_of_pos hN0]
  apply Real.exp_le_exp.mpr
  have : 18 * c' * Real.log N ≤ t := ht
  nlinarith

theorem union_arith {N a b c : ℝ} {n m : ℕ} (hN : 2 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : (n : ℝ) ≤ N ^ a)
    (hm : (m : ℝ) ≤ N ^ b) {δ : ℝ} (hδ : δ ≤ N ^ (-(a + b + c))) : (n : ℝ) * m * δ ≤ N ^ (-c) := by
  have hN0 : 0 < N := by linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hp : 0 < N ^ (-(a + b + c)) := Real.rpow_pos_of_pos hN0 _
  calc (n : ℝ) * m * δ ≤ (n : ℝ) * m * N ^ (-(a + b + c)) :=
        mul_le_mul_of_nonneg_left hδ (mul_nonneg hn0 hm0)
    _ ≤ (N ^ a * N ^ b) * N ^ (-(a + b + c)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hn hm hm0 (Real.rpow_nonneg hN0.le _)) hp.le
    _ = N ^ (-c) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

/-- Non-vacuity: a single trial repeated 9 times has majority error below `exp(-1/2)`. -/
theorem majority_content : majorityErr 9 ≤ Real.exp (-(9 : ℝ) / 18) ∧ majorityErr 9 < 1 := by
  refine ⟨majority_error 9, lt_of_le_of_lt (majority_error 9) ?_⟩
  exact by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)

/-- Failing case: with one trial the majority error is `1/3`, above `exp(-1/18 * 40)`. -/
theorem majority_needs_repeat : ¬ majorityErr 1 ≤ Real.exp (-(40 : ℝ) / 18) := by
  intro h
  have e1 : majorityErr 1 = 1 / 3 := by
    simp [majorityErr, Finset.sum_range_succ]
  rw [e1] at h
  have h1 : (29 / 9 : ℝ) ≤ Real.exp (20 / 9) := by
    have := Real.add_one_le_exp (20 / 9 : ℝ); linarith
  have h2 : Real.exp (-(40 : ℝ) / 18) * Real.exp (20 / 9) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 : 0 < Real.exp (-(40 : ℝ) / 18) := Real.exp_pos _
  nlinarith

end Targets
