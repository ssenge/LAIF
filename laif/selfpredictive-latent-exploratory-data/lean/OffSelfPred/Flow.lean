import Mathlib

/-!
# Self-prediction from exploratory data: the algebra of the risk bound

The occupancy-flow lemma gives per-step errors `e h` (expected total variation between the latent model and the
pushforward of the true dynamics along a policy) and occupancy gaps `δ h` with `δ 0 ≤ e₀` and
`δ (h + 1) ≤ δ h + e h`. The value gap is at most `∑_{h < H} (e h + δ h)`. Concentrability turns an expected error
along a covered policy into the square root of `C` times the error under the data distribution.
-/

open Finset

namespace OffSelfPred

/-- The occupancy gap is at most the initial error plus the accumulated per-step errors. -/
theorem delta_le (e δ : ℕ → ℝ) (e₀ : ℝ) (h0 : δ 0 ≤ e₀) (hs : ∀ h, δ (h + 1) ≤ δ h + e h) :
    ∀ h, δ h ≤ e₀ + ∑ k ∈ range h, e k := by
  intro h
  induction h with
  | zero => simpa using h0
  | succ n ih => rw [sum_range_succ]; linarith [hs n]

/-- The value gap of the occupancy-flow lemma is at most `H` times the total error. -/
theorem flow_total (e δ : ℕ → ℝ) (e₀ : ℝ) (H : ℕ) (he : ∀ h, 0 ≤ e h)
    (h0 : δ 0 ≤ e₀) (hs : ∀ h, δ (h + 1) ≤ δ h + e h) :
    ∑ h ∈ range H, (e h + δ h) ≤ H * (e₀ + ∑ h ∈ range H, e h) := by
  have key : ∀ h ∈ range H, e h + δ h ≤ e₀ + ∑ k ∈ range H, e k := by
    intro h hh
    have h1 := delta_le e δ e₀ h0 hs h
    have h2 : ∑ k ∈ range (h + 1), e k ≤ ∑ k ∈ range H, e k :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt (mem_range.mp hh)))
        (fun i _ _ => he i)
    rw [sum_range_succ] at h2
    linarith
  calc ∑ h ∈ range H, (e h + δ h) ≤ ∑ _h ∈ range H, (e₀ + ∑ k ∈ range H, e k) := sum_le_sum key
    _ = H * (e₀ + ∑ h ∈ range H, e h) := by simp; ring

/-- Jensen and concentrability: if `d ≤ C μ` pointwise and `d` is a probability vector, the `d`-mean of a
nonnegative `f` is at most `√(C ∑ μ f²)`. -/
theorem mean_le_sqrt_conc {ι : Type*} [Fintype ι] (d μ f : ι → ℝ) (C : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 1) (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, d i ≤ C * μ i) :
    ∑ i, d i * f i ≤ Real.sqrt (C * ∑ i, μ i * f i ^ 2) := by
  have cs : (∑ i, d i * f i) ^ 2 ≤ ∑ i, d i * f i ^ 2 := by
    have h1 : ∑ i, d i * f i = ∑ i, Real.sqrt (d i) * (Real.sqrt (d i) * f i) := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hd i)]
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (d i)) (fun i => Real.sqrt (d i) * f i)
    rw [← h1] at hcs
    have h2 : ∑ i, Real.sqrt (d i) ^ 2 = 1 := by
      rw [← hsum]; exact sum_congr rfl (fun i _ => Real.sq_sqrt (hd i))
    have h3 : ∑ i, (Real.sqrt (d i) * f i) ^ 2 = ∑ i, d i * f i ^ 2 := by
      refine sum_congr rfl (fun i _ => ?_); rw [mul_pow, Real.sq_sqrt (hd i)]
    rw [h2, h3, one_mul] at hcs
    exact hcs
  have conc : ∑ i, d i * f i ^ 2 ≤ C * ∑ i, μ i * f i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by
      have := mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (f i)); linarith)
  have hm : 0 ≤ ∑ i, d i * f i := sum_nonneg (fun i _ => mul_nonneg (hd i) (hf i))
  rw [← Real.sqrt_sq hm]
  exact Real.sqrt_le_sqrt (cs.trans conc)

/-- Cauchy-Schwarz over the horizon: `∑_{h < H} √(a h) ≤ √(H ∑ a h)`. -/
theorem sum_sqrt_le (a : ℕ → ℝ) (H : ℕ) (ha : ∀ h, 0 ≤ a h) :
    ∑ h ∈ range H, Real.sqrt (a h) ≤ Real.sqrt (H * ∑ h ∈ range H, a h) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1 : ℝ)) (fun h => Real.sqrt (a h))
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at hcs
  have h3 : ∑ h ∈ range H, Real.sqrt (a h) ^ 2 = ∑ h ∈ range H, a h :=
    sum_congr rfl (fun h _ => Real.sq_sqrt (ha h))
  rw [h3] at hcs
  have hm : 0 ≤ ∑ h ∈ range H, Real.sqrt (a h) := sum_nonneg (fun h _ => Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hm]
  exact Real.sqrt_le_sqrt hcs

/-- Assembly: if the risk is at most `H ∑_h (e h + e' h)` and each per-step error along the two covered policies is
at most `√(C Δ h)`, then the risk is at most `2 H √(H C ∑ Δ h)`. -/
theorem risk_bound (risk C : ℝ) (e e' Δ : ℕ → ℝ) (H : ℕ) (hC : 0 ≤ C) (hΔ : ∀ h, 0 ≤ Δ h)
    (hrisk : risk ≤ H * ∑ h ∈ range H, (e h + e' h))
    (he : ∀ h, e h ≤ Real.sqrt (C * Δ h)) (he' : ∀ h, e' h ≤ Real.sqrt (C * Δ h)) :
    risk ≤ 2 * H * Real.sqrt (H * (C * ∑ h ∈ range H, Δ h)) := by
  have hs : ∑ h ∈ range H, (e h + e' h) ≤ 2 * ∑ h ∈ range H, Real.sqrt (C * Δ h) := by
    rw [mul_sum]; exact sum_le_sum (fun h _ => by linarith [he h, he' h])
  have hq := sum_sqrt_le (fun h => C * Δ h) H (fun h => mul_nonneg hC (hΔ h))
  rw [← mul_sum] at hq
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  calc risk ≤ H * ∑ h ∈ range H, (e h + e' h) := hrisk
    _ ≤ H * (2 * ∑ h ∈ range H, Real.sqrt (C * Δ h)) := mul_le_mul_of_nonneg_left hs hH
    _ ≤ H * (2 * Real.sqrt (H * (C * ∑ h ∈ range H, Δ h))) := by gcongr
    _ = 2 * H * Real.sqrt (H * (C * ∑ h ∈ range H, Δ h)) := by ring

/-- Non-vacuity: the hypotheses of `flow_total` hold with a positive error, and the bound is attained. -/
theorem flow_total_nonvacuous :
    (fun _ : ℕ => (0 : ℝ)) 0 ≤ (0 : ℝ) ∧
    ∑ h ∈ range 1, ((fun _ : ℕ => (1 / 2 : ℝ)) h + (fun _ : ℕ => (0 : ℝ)) h) =
      (1 : ℕ) * ((0 : ℝ) + ∑ h ∈ range 1, (fun _ : ℕ => (1 / 2 : ℝ)) h) := by
  norm_num

/-- Non-vacuity of `mean_le_sqrt_conc`: on two points with `d = (1/2, 1/2)`, `μ = d`, `C = 1`, `f = (0, 2)` the
mean is `1` and the bound is `√2`, so the inequality is strict and not decided by a degenerate case. -/
theorem mean_nonvacuous :
    ∑ i : Fin 2, ![1/2, 1/2] i * ![0, 2] i = (1 : ℝ) ∧
    Real.sqrt (1 * ∑ i : Fin 2, ![1/2, 1/2] i * ![(0 : ℝ), 2] i ^ 2) = Real.sqrt 2 := by
  constructor
  · norm_num [Fin.sum_univ_two]
  · congr 1; norm_num [Fin.sum_univ_two]

end OffSelfPred
