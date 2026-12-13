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

/-- Assembly: if the risk is at most `K ∑_{h < N} (e h + e' h)` and each per-step error along the two covered policies
is at most `√(C Δ h)`, then the risk is at most `2 K √(N C ∑ Δ h)`. In the theorem `K = H` and `N = H + 1` (steps
`0, …, H`, step `0` being the initial latent law). -/
theorem risk_bound (risk C K : ℝ) (e e' Δ : ℕ → ℝ) (N : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hΔ : ∀ h, 0 ≤ Δ h)
    (hrisk : risk ≤ K * ∑ h ∈ range N, (e h + e' h))
    (he : ∀ h, e h ≤ Real.sqrt (C * Δ h)) (he' : ∀ h, e' h ≤ Real.sqrt (C * Δ h)) :
    risk ≤ 2 * K * Real.sqrt (N * (C * ∑ h ∈ range N, Δ h)) := by
  have hs : ∑ h ∈ range N, (e h + e' h) ≤ 2 * ∑ h ∈ range N, Real.sqrt (C * Δ h) := by
    rw [mul_sum]; exact sum_le_sum (fun h _ => by linarith [he h, he' h])
  have hq := sum_sqrt_le (fun h => C * Δ h) N (fun h => mul_nonneg hC (hΔ h))
  rw [← mul_sum] at hq
  calc risk ≤ K * ∑ h ∈ range N, (e h + e' h) := hrisk
    _ ≤ K * (2 * ∑ h ∈ range N, Real.sqrt (C * Δ h)) := mul_le_mul_of_nonneg_left hs hK
    _ ≤ K * (2 * Real.sqrt (N * (C * ∑ h ∈ range N, Δ h))) := by gcongr
    _ = 2 * K * Real.sqrt (N * (C * ∑ h ∈ range N, Δ h)) := by ring

/-- Non-vacuity of `flow_total`: its hypotheses hold with positive errors `e h = 1/2` and gaps `δ h = h/2`, so the
bounded quantity is positive. -/
theorem flow_total_nonvacuous :
    ∃ e δ : ℕ → ℝ, (∀ h, 0 ≤ e h) ∧ δ 0 ≤ 0 ∧ (∀ h, δ (h + 1) ≤ δ h + e h) ∧
      0 < ∑ h ∈ range 3, (e h + δ h) ∧
      ∑ h ∈ range 3, (e h + δ h) ≤ (3 : ℕ) * (0 + ∑ h ∈ range 3, e h) := by
  refine ⟨fun _ => 1 / 2, fun h => (h : ℝ) / 2, fun _ => by norm_num, by norm_num,
    fun h => by push_cast; linarith, by simp [sum_range_succ]; norm_num, ?_⟩
  exact flow_total (fun _ => 1 / 2) (fun h => (h : ℝ) / 2) 0 3 (fun _ => by norm_num) (by norm_num)
    (fun h => by push_cast; linarith)

/-- Non-vacuity of `mean_le_sqrt_conc`: on two points with `d = μ = (1/2, 1/2)`, `C = 1` and `f = (0, 2)` all
hypotheses hold and the inequality is strict (`1 < √2`). -/
theorem mean_nonvacuous :
    ∃ d μ f : Fin 2 → ℝ, ∃ C : ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 1 ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, d i ≤ C * μ i) ∧
      ∑ i, d i * f i < Real.sqrt (C * ∑ i, μ i * f i ^ 2) := by
  refine ⟨![1/2, 1/2], ![1/2, 1/2], ![0, 2], 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Non-vacuity of `risk_bound`: its hypotheses hold with a positive risk `1`, and the bound is attained. -/
theorem risk_bound_nonvacuous :
    ∃ e Δ : ℕ → ℝ, (∀ h, 0 ≤ Δ h) ∧ (1 : ℝ) ≤ 1 * ∑ h ∈ range 1, (e h + e h) ∧
      (∀ h, e h ≤ Real.sqrt (1 * Δ h)) ∧
      2 * 1 * Real.sqrt ((1 : ℕ) * (1 * ∑ h ∈ range 1, Δ h)) = 1 := by
  have hs : Real.sqrt (1 * (1 / 4 : ℝ)) = 1 / 2 := by
    rw [show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun _ => 1 / 2, fun _ => 1 / 4, fun _ => by norm_num, by norm_num, fun _ => hs.ge, ?_⟩
  simp only [sum_range_one, Nat.cast_one, one_mul]
  rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by simpa using hs]; norm_num

end OffSelfPred
