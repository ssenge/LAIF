import Mathlib

/-!
# Steps of Lemma 13 (a split with unequal capacities, tables comparing queue times)

Queue times are `w = q / ν`. An edge without inflow and with a queue loses queue time at rate exactly `1`, and the
edge with the inflow loses it at rate at most `1`.

* `holding_keeps_min`: if `k` has the smallest queue time at the switch time `s`, every edge other than the
  inflow edge `c` drains as `max 0 (w s - (θ - s))` on `[s, s + Δ]`, and `c` stays above that curve, then `k` keeps
  the smallest queue time on all of `[s, s + Δ]`, so no edge becomes strictly cheaper in queue time.
  `holding_keeps_min_nonvacuous` gives two edges that satisfy all hypotheses.
* `expiry_step_bounds`: the new expiry `s + Δ + w (s + Δ)` of the edge leaving the inflow lies between
  `max s E_k` and `max s E_k + a Δ` with `a = F / ν_c`. Together with `expiry_new_le` and `expiry_old_le` of
  `Links.lean` (applied with `m = a`) this is the step of the weighted expiry invariant
  `E_j ≤ max t E_min + (F / ν_j) Δ`.
* `queue_le_of_expiry`: when `E_min ≤ t`, the invariant gives `q_j = ν_j max 0 (E_j - t) ≤ F Δ`.
* `queue_C_le`: if `C` had the smallest queue time at `t - Δ`, some edge `j` is empty at `t` and fell at most `Δ`
  in queue time, and `C` grew at most at rate `F - ν_C`, then `q_C(t) ≤ F Δ`.
* `split_total_le`: `k` queues of at most `F Δ` each sum to at most `k F Δ`; `split_total_le_nonvacuous` attains it.
-/

namespace StaleRouting

theorem holding_keeps_min {ι : Type*} (w : ι → ℝ → ℝ) (s Δ : ℝ) (k c : ι) (hkc : k ≠ c)
    (hmin : ∀ j, w k s ≤ w j s)
    (hfree : ∀ j, j ≠ c → ∀ θ, s ≤ θ → θ ≤ s + Δ → w j θ = max 0 (w j s - (θ - s)))
    (hc : ∀ θ, s ≤ θ → θ ≤ s + Δ → max 0 (w c s - (θ - s)) ≤ w c θ) :
    ∀ θ, s ≤ θ → θ ≤ s + Δ → ∀ j, w k θ ≤ w j θ := by
  intro θ h1 h2 j
  rw [hfree k hkc θ h1 h2]
  by_cases hj : j = c
  · subst hj
    exact le_trans (max_le_max le_rfl (by linarith [hmin j])) (hc θ h1 h2)
  · rw [hfree j hj θ h1 h2]
    exact max_le_max le_rfl (by linarith [hmin j])

/-- Two edges: `k = 0` drains from queue time `1`, the inflow edge `c = 1` grows as `1 + θ`; all hypotheses of
`holding_keeps_min` hold with `s = 0`, `Δ = 1`, and `k` is strictly cheaper than `c` inside the interval. -/
theorem holding_keeps_min_nonvacuous :
    let w : Fin 2 → ℝ → ℝ := fun j θ => if j = 0 then max 0 (1 - θ) else 1 + θ
    (∀ j, w 0 0 ≤ w j 0) ∧
      (∀ j, j ≠ 1 → ∀ θ, (0 : ℝ) ≤ θ → θ ≤ 0 + 1 → w j θ = max 0 (w j 0 - (θ - 0))) ∧
      (∀ θ, (0 : ℝ) ≤ θ → θ ≤ 0 + 1 → max 0 (w 1 0 - (θ - 0)) ≤ w 1 θ) ∧ w 0 (1 / 2) < w 1 (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j hj θ _ _
    fin_cases j
    · norm_num
    · exact absurd rfl hj
  · intro θ h1 _
    norm_num
    constructor <;> linarith
  · norm_num

theorem expiry_step_bounds (s Ek Δ a ws wΔ : ℝ) (hws : ws = max 0 (Ek - s))
    (hup : wΔ ≤ ws + (a - 1) * Δ) (hlo : ws - Δ ≤ wΔ) :
    max s Ek ≤ s + Δ + wΔ ∧ s + Δ + wΔ ≤ max s Ek + a * Δ := by
  have e : max s Ek = s + ws := by
    rw [hws]
    rcases le_total s Ek with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  rw [e]
  constructor <;> linarith

theorem queue_le_of_expiry (t E ν F Δ : ℝ) (hν : 0 < ν) (hFΔ : 0 ≤ F * Δ) (hE : E ≤ t + F / ν * Δ) :
    ν * max 0 (E - t) ≤ F * Δ := by
  have h : ν * (F / ν * Δ) = F * Δ := by field_simp
  rcases le_total 0 (E - t) with h0 | h0
  · rw [max_eq_right h0]
    calc ν * (E - t) ≤ ν * (F / ν * Δ) := mul_le_mul_of_nonneg_left (by linarith) hν.le
      _ = F * Δ := h
  · rw [max_eq_left h0]; simpa using hFΔ

theorem queue_C_le (wCprev wjprev wjt qprev qC ν F Δ : ℝ) (hν : 0 < ν) (hq : qprev = ν * wCprev)
    (hmin : wCprev ≤ wjprev) (hfall : wjprev ≤ wjt + Δ) (hempty : wjt = 0)
    (hgrow : qC ≤ qprev + (F - ν) * Δ) : qC ≤ F * Δ := by
  have h1 : wCprev ≤ Δ := by linarith
  have h2 : qprev ≤ ν * Δ := by rw [hq]; exact mul_le_mul_of_nonneg_left h1 hν.le
  linarith

theorem split_total_le (k : ℕ) (q : Fin k → ℝ) (F Δ : ℝ) (hq : ∀ i, q i ≤ F * Δ) :
    ∑ i, q i ≤ k * (F * Δ) := by
  calc ∑ i, q i ≤ ∑ _i : Fin k, F * Δ := Finset.sum_le_sum fun i _ => hq i
    _ = k * (F * Δ) := by simp

/-- Three queues of `F Δ = 2` attain the bound `k F Δ = 6`. -/
theorem split_total_le_nonvacuous :
    ∃ q : Fin 3 → ℝ, (∀ i, q i ≤ (2 : ℝ) * 1) ∧ ∑ i, q i = ((3 : ℕ) : ℝ) * (2 * 1) :=
  ⟨fun _ => 2, fun _ => by norm_num, by simp <;> norm_num⟩

end StaleRouting
