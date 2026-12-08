import Mathlib

/-!
# The counting step of Theorem 5 (m parallel links at full load)

At a switch time `s`, the `n = m - 1` links that do not receive the inflow are next chosen at times `b 0 ≤ b 1 ≤ ...`
(sorted), and consecutive holdings last at least `Δ`. A link with queue `q ≥ 0` that is not chosen during `[s, b]`
adds `q + ν max(0, b - s - q / ν) ≥ ν (b - s)` to the final total queue.

* `start_le`: if `b 0 ≥ s + Δ` and `b (i + 1) ≥ b i + Δ`, then `b i ≥ s + (i + 1) Δ`.
* `link_contrib`: `q + ν max(0, b - s - q / ν) ≥ ν (b - s)` for `ν > 0`.
* `deadline_sum`: together, the final total queue is at least `ν Δ n (n + 1) / 2`.
* `expiry_new_le`, `expiry_old_le`, `value_le`: the steps of Lemma 7 (time unit `Δ`, queues divided by `ν`): the
  expiry `max s E_k + m` of a link leaving the inflow satisfies the invariant `E ≤ max t E_min + m` at the switch,
  old expiries keep it, and it gives `max 0 (E - t) ≤ max 0 (E_min - t) + m`. `expiry_new_le_needs_hyp` shows that
  the case hypothesis of `expiry_new_le` cannot be dropped.
* `growth_bound`: when a link other than `C` is empty, `C` holds at most `m` and the others at most `m` each, so the
  total is at most `m ^ 2`; `growth_bound_nonvacuous` attains it.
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

/-- The new expiry `max s Ek + m` of the link leaving the inflow satisfies the invariant at the switch time
`s + 1`, when either `Ek ≤ s + 1` or the new smallest expiry `E'` is at least `Ek`. -/
theorem expiry_new_le (s Ek E' m : ℝ) (h : Ek ≤ s + 1 ∨ Ek ≤ E') :
    max s Ek + m ≤ max (s + 1) E' + m := by
  rcases h with h | h
  · have : max s Ek ≤ s + 1 := max_le (by linarith) h
    linarith [le_max_left (s + 1) E']
  · have : max s Ek ≤ max (s + 1) E' := max_le (by linarith [le_max_left (s + 1) E']) (le_trans h (le_max_right _ _))
    linarith

/-- An old expiry keeps the invariant when the smallest expiry does not decrease. -/
theorem expiry_old_le (t E Emin E' m : ℝ) (hE : E ≤ max t Emin + m) (hmin : Emin ≤ E') :
    E ≤ max t E' + m := by
  have : max t Emin ≤ max t E' := max_le_max le_rfl hmin
  linarith

/-- The invariant on expiries bounds the queues: `max 0 (E - t) ≤ max 0 (Emin - t) + m` for `m ≥ 0`. -/
theorem value_le (t E Emin m : ℝ) (hm : 0 ≤ m) (hE : E ≤ max t Emin + m) :
    max 0 (E - t) ≤ max 0 (Emin - t) + m := by
  have h1 : max t Emin - t = max 0 (Emin - t) := by
    rcases le_total t Emin with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  apply max_le
  · linarith [le_max_left 0 (Emin - t)]
  · linarith

/-- When some link other than `C` is empty, the link `C` holds at most `m` and each of the other `m - 1` links at
most `0 + m`, so the total is at most `m ^ 2`. -/
theorem growth_bound (m : ℕ) (hm : 1 ≤ m) (xC : ℝ) (x : Fin (m - 1) → ℝ) (hC : xC ≤ m) (hx : ∀ i, x i ≤ m) :
    xC + ∑ i, x i ≤ (m : ℝ) ^ 2 := by
  have h1 : ∑ i, x i ≤ ∑ _i : Fin (m - 1), (m : ℝ) := Finset.sum_le_sum fun i _ => hx i
  have h2 : ∑ _i : Fin (m - 1), (m : ℝ) = ((m - 1 : ℕ) : ℝ) * m := by simp
  have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [h2, h3] at h1
  nlinarith

/-- The hypotheses of `growth_bound` hold for `m = 3` with all values equal to `3`, and the bound `9` is attained. -/
theorem growth_bound_nonvacuous :
    ∃ (xC : ℝ) (x : Fin (3 - 1) → ℝ), xC ≤ ((3 : ℕ) : ℝ) ∧ (∀ i, x i ≤ ((3 : ℕ) : ℝ)) ∧
      xC + ∑ i, x i = ((3 : ℕ) : ℝ) ^ 2 :=
  ⟨3, fun _ => 3, by norm_num, fun _ => by norm_num, by simp; norm_num⟩

/-- Without its case hypothesis the conclusion of `expiry_new_le` fails: `s = 0`, `E_k = 5`, `E' = 0`. -/
theorem expiry_new_le_needs_hyp : ¬ (max (0 : ℝ) 5 + 1 ≤ max (0 + 1) 0 + 1) := by
  norm_num

end StaleRouting
