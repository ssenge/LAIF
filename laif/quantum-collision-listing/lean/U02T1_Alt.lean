import Mathlib

/-!
# Alternating two algorithms with doubling time budgets

Round `j` runs the first algorithm and then the second one, each from scratch with budget `2^j`. If the
first algorithm has run time `T` with mean `τ ≥ 1`, then by the first moment inequality it ends within
`4 τ` with probability at least `3/4`, so from the first round with `2^j ≥ 4 τ` on, every round stops with
probability at least `3/4`. The expected total cost is at most `48 τ`.
-/

namespace U02T1

open Finset MeasureTheory

/-- The probability that rounds `0, …, j-1` all fail to stop, from the stopping probabilities `p`. -/
def reach (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => reach p j * (1 - p j)

theorem reach_nonneg {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (j : ℕ) :
    0 ≤ reach p j := by
  induction j with
  | zero => simp [reach]
  | succ j ih => simp only [reach]; exact mul_nonneg ih (by linarith [hp1 j])

theorem reach_le_one {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (j : ℕ) :
    reach p j ≤ 1 := by
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    simp only [reach]
    nlinarith [reach_nonneg hp0 hp1 j, hp0 j]

/-- First moment inequality: a nonnegative integrable variable with mean `τ > 0` is at most `4 τ` with
probability at least `3/4`. -/
theorem markov_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT0 : ∀ ω, 0 ≤ T ω) (hint : Integrable T μ) {τ : ℝ} (hτ : 0 < τ)
    (hmean : ∫ ω, T ω ∂μ = τ) : 3 / 4 ≤ μ.real {ω | T ω ≤ 4 * τ} := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := T) (Filter.Eventually.of_forall hT0) hint (4 * τ)
  rw [hmean] at h
  have hc : μ.real {ω | T ω ≤ 4 * τ} + μ.real {ω | 4 * τ ≤ T ω} ≥ 1 := by
    have : μ.real (Set.univ) ≤ μ.real {ω | T ω ≤ 4 * τ} + μ.real {ω | 4 * τ ≤ T ω} := by
      refine (measureReal_mono (fun ω _ => ?_)).trans (measureReal_union_le _ _)
      rcases le_total (T ω) (4 * τ) with h | h
      · exact Or.inl h
      · exact Or.inr h
    simpa using this
  nlinarith

/-- There is a least round with budget at least `4 τ`, and its budget is below `8 τ`. -/
theorem exists_round {τ : ℝ} (hτ : 1 ≤ τ) : ∃ j0 : ℕ, 4 * τ ≤ 2 ^ j0 ∧ (2 : ℝ) ^ j0 < 8 * τ := by
  classical
  have hex : ∃ j : ℕ, 4 * τ ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (4 * τ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero =>
    have := Nat.find_spec hex
    rw [h] at this
    norm_num at this
    linarith
  | succ k =>
    have hk : ¬ 4 * τ ≤ 2 ^ k := Nat.find_min hex (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith

/-- **Cost of the alternation (deterministic core).** If from the round `j₀` on every round stops with
probability at least `3/4`, the partial sums of `2 · 2^j · P(round j is reached)` stay below
`6 · 2^{j₀}`. -/
theorem alt_partial {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {j0 : ℕ}
    (hgood : ∀ j, j0 ≤ j → 3 / 4 ≤ p j) (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach p j ≤ 6 * (2 : ℝ) ^ j0 := by
  have hr0 := reach_nonneg hp0 hp1
  have hr1 := reach_le_one hp0 hp1
  have hdec : ∀ m, reach p (j0 + m) ≤ (1 / 4) ^ m := by
    intro m
    induction m with
    | zero => simpa using hr1 j0
    | succ m ih =>
      have : reach p (j0 + m + 1) = reach p (j0 + m) * (1 - p (j0 + m)) := rfl
      rw [show j0 + (m + 1) = j0 + m + 1 by ring, this, pow_succ]
      have h34 := hgood (j0 + m) (by omega)
      exact mul_le_mul ih (by linarith) (by linarith [hp1 (j0 + m)]) (by positivity)
  have key : ∀ m, ∑ j ∈ range (j0 + m), 2 * (2 : ℝ) ^ j * reach p j
      ≤ 2 * 2 ^ j0 + 4 * 2 ^ j0 * (1 - (1 / 2) ^ m) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, sub_self, mul_zero]
      calc ∑ j ∈ range j0, 2 * (2 : ℝ) ^ j * reach p j ≤ ∑ j ∈ range j0, 2 * (2 : ℝ) ^ j :=
            sum_le_sum fun j _ => by nlinarith [hr0 j, hr1 j, pow_pos (by norm_num : (0 : ℝ) < 2) j]
        _ ≤ 2 * 2 ^ j0 := by
            have : ∑ j ∈ range j0, (2 : ℝ) ^ j = 2 ^ j0 - 1 := by
              have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) j0
              rw [this]; norm_num
            rw [← mul_sum, this]; linarith
    | succ m ih =>
      rw [show j0 + (m + 1) = j0 + m + 1 by ring, sum_range_succ]
      have hterm : 2 * (2 : ℝ) ^ (j0 + m) * reach p (j0 + m) ≤ 2 * 2 ^ j0 * (1 / 2) ^ m := by
        have h1 : (2 : ℝ) ^ m * (1 / 4) ^ m = (1 / 2) ^ m := by
          rw [← mul_pow]; norm_num
        have h2 : (2 : ℝ) ^ (j0 + m) * (1 / 4) ^ m = 2 ^ j0 * (1 / 2) ^ m := by
          rw [pow_add, mul_assoc, h1]
        calc 2 * (2 : ℝ) ^ (j0 + m) * reach p (j0 + m)
            ≤ 2 * (2 : ℝ) ^ (j0 + m) * (1 / 4) ^ m :=
              mul_le_mul_of_nonneg_left (hdec m) (by positivity)
          _ = 2 * ((2 : ℝ) ^ (j0 + m) * (1 / 4) ^ m) := by ring
          _ = _ := by rw [h2]; ring
      rw [pow_succ]
      nlinarith
  have hn : ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach p j
      ≤ ∑ j ∈ range (j0 + n), 2 * (2 : ℝ) ^ j * reach p j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by
      have := hr0 j; positivity
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have hj0 : (0 : ℝ) < 2 ^ j0 := by positivity
  nlinarith [key n]

/-- **Expected cost of the alternation.** Let `T` be the run time of the first algorithm on a fixed input,
with mean `τ ≥ 1`. Let round `j` stop with probability `p j`, at least the probability that `T ≤ 2^j`.
Then the expected cost `Σ_j 2 · 2^j · P(round j is reached)` is at most `48 τ`. -/
theorem alt_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) (hT0 : ∀ ω, 0 ≤ T ω) (hint : Integrable T μ) {τ : ℝ} (hτ : 1 ≤ τ)
    (hmean : ∫ ω, T ω ∂μ = τ) {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hp : ∀ j, μ.real {ω | T ω ≤ 2 ^ j} ≤ p j) (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach p j ≤ 48 * τ := by
  obtain ⟨j0, hj0, hj0'⟩ := exists_round hτ
  have hq := markov_quarter μ T hT0 hint (by linarith) hmean
  have hgood : ∀ j, j0 ≤ j → 3 / 4 ≤ p j := by
    intro j hj
    refine hq.trans ((measureReal_mono fun ω hω => ?_).trans (hp j))
    have : (4 * τ) ≤ 2 ^ j := hj0.trans (pow_le_pow_right₀ (by norm_num) hj)
    exact le_trans hω this
  have := alt_partial hp0 hp1 hgood n
  linarith

/-! ## Non-vacuity -/

/-- A deterministic run time `T = 8`, `τ = 8`, stopping exactly when the budget reaches `8`: rounds
`0, 1, 2` fail, round `3` stops, and the cost `2 + 4 + 8 + 16 = 30 ≤ 48 · 8`. -/
theorem alt_content :
    ∑ j ∈ range 10, 2 * (2 : ℝ) ^ j * reach (fun j => if 3 ≤ j then 1 else 0) j ≤ 48 * 8 := by
  have : ∀ j, reach (fun j : ℕ => if 3 ≤ j then (1 : ℝ) else 0) j = if j ≤ 3 then 1 else 0 := by
    intro j
    induction j with
    | zero => simp [reach]
    | succ j ih =>
      simp only [reach, ih]
      split_ifs <;> first | omega | simp
  simp only [this]
  simp [sum_range_succ]
  norm_num

/-- Without the success probability `3/4` (a round that never stops) the cost is unbounded. -/
theorem alt_needs_success (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach (fun _ => 0) j = 2 * (2 ^ n - 1) := by
  have : ∀ j, reach (fun _ : ℕ => (0 : ℝ)) j = 1 := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [reach, ih]
  simp only [this, mul_one]
  rw [← mul_sum]
  have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n
  rw [this]; norm_num

end U02T1
