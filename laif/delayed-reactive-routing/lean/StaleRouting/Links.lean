import Mathlib

/-!
# The counting step of Theorem 5 (m parallel links at full load)

At a switch time `s`, the `n = m - 1` links that do not receive the inflow are next chosen at times `b 0 ≤ b 1 ≤ ...`
(sorted), and consecutive holdings last at least `Δ`. A link with queue `q ≥ 0` that is not chosen during `[s, b]`
adds `q + ν max(0, b - s - q / ν) ≥ ν (b - s)` to the final total queue.

* `start_le`: if `b 0 ≥ s + Δ` and `b (i + 1) ≥ b i + Δ`, then `b i ≥ s + (i + 1) Δ`.
* `link_contrib`: `q + ν max(0, b - s - q / ν) ≥ ν (b - s)` for `ν > 0`.
* `deadline_sum`: together, the final total queue is at least `ν Δ n (n + 1) / 2`.
* `sum_succ_range`: `1 + 2 + ... + n = n (n + 1) / 2` over the reals.
* `deadline_sum_nonvacuous`: the hypotheses hold with equality for `b i = s + (i + 1) Δ` and `q = 0`.
-/

namespace StaleRouting

theorem start_le (n : ℕ) (b : Fin n → ℝ) (s Δ : ℝ) (h0 : ∀ i : Fin n, i.val = 0 → s + Δ ≤ b i)
    (hstep : ∀ i j : Fin n, j.val = i.val + 1 → b i + Δ ≤ b j) :
    ∀ i : Fin n, s + (i.val + 1) * Δ ≤ b i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => simpa using h0 ⟨0, hk⟩ rfl
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hstep ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    push_cast at h1 h2 ⊢
    linarith

theorem link_contrib (q ν b s : ℝ) (hν : 0 < ν) :
    ν * (b - s) ≤ q + ν * max 0 (b - s - q / ν) := by
  have h : ν * (b - s - q / ν) = ν * (b - s) - q := by field_simp
  have := le_max_right 0 (b - s - q / ν)
  nlinarith [mul_le_mul_of_nonneg_left this hν.le]

theorem sum_succ_range (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem deadline_sum (n : ℕ) (b q : Fin n → ℝ) (s Δ ν : ℝ) (hν : 0 < ν)
    (h0 : ∀ i : Fin n, i.val = 0 → s + Δ ≤ b i)
    (hstep : ∀ i j : Fin n, j.val = i.val + 1 → b i + Δ ≤ b j) :
    ν * Δ * (n * (n + 1) / 2) ≤ ∑ i, (q i + ν * max 0 (b i - s - q i / ν)) := by
  have hs := start_le n b s Δ h0 hstep
  have key : ∀ i : Fin n, ν * ((i.val + 1) * Δ) ≤ q i + ν * max 0 (b i - s - q i / ν) := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (by linarith [hs i]) hν.le) (link_contrib (q i) ν (b i) s hν)
  have hsum : ∑ i : Fin n, ν * ((i.val + 1) * Δ) = ν * Δ * (n * (n + 1) / 2) := by
    have e : ∑ i : Fin n, ((i.val : ℝ) + 1) = n * (n + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1)]
      exact sum_succ_range n
    calc ∑ i : Fin n, ν * ((i.val + 1) * Δ) = ν * Δ * ∑ i : Fin n, ((i.val : ℝ) + 1) := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = _ := by rw [e]
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => key i

/-- With `b i = s + (i + 1) Δ` and empty queues the hypotheses of `deadline_sum` hold and the bound is attained:
the right-hand side equals `ν Δ n (n + 1) / 2`, which is positive for `n = 2`, `Δ = ν = 1`. -/
theorem deadline_sum_nonvacuous :
    let b : Fin 2 → ℝ := fun i => (i.val : ℝ) + 1
    (∀ i : Fin 2, i.val = 0 → (0 : ℝ) + 1 ≤ b i) ∧ (∀ i j : Fin 2, j.val = i.val + 1 → b i + 1 ≤ b j) ∧
      ∑ i, ((0 : ℝ) + 1 * max 0 (b i - 0 - 0 / 1)) = 1 * 1 * (2 * (2 + 1) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i j h; simp only; rw [h]; push_cast; linarith
  · simp [Fin.sum_univ_two]; norm_num

end StaleRouting
