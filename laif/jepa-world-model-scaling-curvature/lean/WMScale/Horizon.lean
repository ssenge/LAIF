import Mathlib

/-!
# The horizon factor of a latent mode

A mode with persistence `ρ` that the predictor does not capture contributes, per unit of variance, the average
`h_H = (1/H) Σ_{s=1}^H qˢ` with `q = ρ²` to the squared rollout error averaged over the steps `1, …, H`.

* `horizonSum_closed`: `(1 - q) Σ_{s=1}^H qˢ = q (1 - q^H)`.
* `horizonAvg_antitone`: for `0 ≤ q ≤ 1` the average `h_H` does not increase with `H`.
* `horizonAvg_lt`: for `0 < q < 1` it strictly decreases from `H` to `H + 1`.
-/

open Finset

namespace WMScale

/-- `Σ_{s=1}^H qˢ`. -/
noncomputable def horizonSum (q : ℝ) (H : ℕ) : ℝ := ∑ s ∈ range H, q ^ (s + 1)

/-- The average over the steps `1, …, H`. -/
noncomputable def horizonAvg (q : ℝ) (H : ℕ) : ℝ := horizonSum q H / H

theorem horizonSum_closed (q : ℝ) (H : ℕ) : (1 - q) * horizonSum q H = q * (1 - q ^ H) := by
  unfold horizonSum
  have h := geom_sum_mul q H
  have e : ∑ s ∈ range H, q ^ (s + 1) = (∑ i ∈ range H, q ^ i) * q := by
    rw [Finset.sum_mul]; simp [pow_succ]
  rw [e]; linear_combination (-q) * h

/-- Each term `qˢ` with `s ≤ H` is at least `q^{H+1}`, so `H q^{H+1} ≤ Σ_{s=1}^H qˢ`. -/
theorem horizonSum_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (H : ℕ) : H * q ^ (H + 1) ≤ horizonSum q H := by
  unfold horizonSum
  have : ∀ s ∈ range H, q ^ (H + 1) ≤ q ^ (s + 1) := fun s hs =>
    pow_le_pow_of_le_one h0 h1 (by have := Finset.mem_range.1 hs; omega)
  simpa using Finset.card_nsmul_le_sum (range H) (fun s => q ^ (s + 1)) _ this

theorem horizonAvg_succ_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {H : ℕ} (hH : 1 ≤ H) :
    horizonAvg q (H + 1) ≤ horizonAvg q H := by
  unfold horizonAvg
  have hs : horizonSum q (H + 1) = horizonSum q H + q ^ (H + 1) := by
    unfold horizonSum; rw [Finset.sum_range_succ]
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  rw [hs, div_le_div_iff₀ (by positivity) hHp]
  push_cast
  nlinarith [horizonSum_ge h0 h1 H]

/-- **Longer horizons average down.** -/
theorem horizonAvg_antitone {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {H H' : ℕ} (hH : 1 ≤ H) (hle : H ≤ H') :
    horizonAvg q H' ≤ horizonAvg q H := by
  induction hle with
  | refl => exact le_rfl
  | step hle ih => exact (horizonAvg_succ_le h0 h1 (hH.trans hle)).trans ih

/-- **Strict decrease** for `0 < q < 1`. -/
theorem horizonAvg_lt {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {H : ℕ} (hH : 1 ≤ H) :
    horizonAvg q (H + 1) < horizonAvg q H := by
  unfold horizonAvg
  have hs : horizonSum q (H + 1) = horizonSum q H + q ^ (H + 1) := by
    unfold horizonSum; rw [Finset.sum_range_succ]
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have strict : H * q ^ (H + 1) < horizonSum q H := by
    unfold horizonSum
    have : ∀ s ∈ range H, q ^ (H + 1) ≤ q ^ (s + 1) := fun s hs =>
      pow_le_pow_of_le_one h0.le h1.le (by have := Finset.mem_range.1 hs; omega)
    have lt0 : q ^ (H + 1) < q ^ (0 + 1) := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
    have := Finset.sum_lt_sum (s := range H) (f := fun _ => q ^ (H + 1)) (g := fun s => q ^ (s + 1)) this
      ⟨0, Finset.mem_range.2 (by omega), lt0⟩
    simpa using this
  rw [hs, div_lt_div_iff₀ (by positivity) hHp]
  push_cast
  nlinarith [strict]

/-! ### Non-vacuity -/

/-- **Content.** For `q = 1/2`: `h₁ = 1/2`, `h₂ = 3/8`, so the decrease is strict, and the closed form holds. -/
theorem horizonAvg_content : horizonAvg (1 / 2) 1 = 1 / 2 ∧ horizonAvg (1 / 2) 2 = 3 / 8 := by
  exact ⟨by norm_num [horizonAvg, horizonSum, Finset.sum_range_succ],
    by norm_num [horizonAvg, horizonSum, Finset.sum_range_succ]⟩

end WMScale
