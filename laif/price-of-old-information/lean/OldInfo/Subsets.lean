import Mathlib

/-!
# The price of old information: averaging over sets of rising routers

Steps of Theorems 3 and 4 of `laif/price-of-old-information`. Routers are `Fin (n + 1)`, so `k = n + 1`.
The cyclic windows `window r t` are sets of exactly `r` routers, and every router lies in exactly `r` of them;
averaging over them gives a set of size `r` whose window volume is at most the average. For several prefixes of
links with weights `δ i ≥ 0` the same set works for the weighted sum of positive parts. The last steps are the
square-root bound of Theorem 4 (which contains Theorem 3 for one prefix) and the share rule on one prefix.
-/

namespace OldInfo

open Finset

/-- The cyclic window of length `r` starting at router `t`. -/
def window {n : ℕ} (r : ℕ) (t : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  univ.filter (fun i => ((i - t : Fin (n + 1)) : ℕ) < r)

lemma card_lt_val {n r : ℕ} (hr : r ≤ n + 1) :
    (univ.filter (fun d : Fin (n + 1) => (d : ℕ) < r)).card = r := by
  rw [Fin.card_filter_val_lt]; omega

/-- Every window has exactly `r` routers. -/
theorem card_window {n r : ℕ} (hr : r ≤ n + 1) (t : Fin (n + 1)) : (window r t).card = r := by
  unfold window
  refine (Finset.card_nbij' (fun i => i - t) (fun d => d + t) ?_ ?_ ?_ ?_).trans (card_lt_val hr)
  · intro a ha; simpa using ha
  · intro a ha; simpa using ha
  · intro a _; simp
  · intro a _; simp

/-- Every router lies in exactly `r` windows, so the window sums add up to `r` times the total. -/
theorem sum_window {n r : ℕ} (hr : r ≤ n + 1) (x : Fin (n + 1) → ℝ) :
    ∑ t, ∑ i ∈ window r t, x i = r * ∑ i, x i := by
  unfold window
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin (n + 1),
      ∑ t : Fin (n + 1), (if ((i - t : Fin (n + 1)) : ℕ) < r then x i else 0) = r * x i := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc : (univ.filter (fun t : Fin (n + 1) => ((i - t : Fin (n + 1)) : ℕ) < r)).card = r := by
      refine (Finset.card_nbij' (fun t => i - t) (fun d => i - d) ?_ ?_ ?_ ?_).trans (card_lt_val hr)
      · intro a ha; simpa using ha
      · intro a ha; simpa using ha
      · intro a _; simp
      · intro a _; simp
    exact_mod_cast hc
  simp_rw [h, ← Finset.mul_sum]

/-- The window volume of the instance in which the routers of `S` rise. -/
noncomputable def vol {n : ℕ} (F1 F0 : Fin (n + 1) → ℝ) (S : Finset (Fin (n + 1))) : ℝ :=
  ∑ i ∈ S, F1 i + ∑ i ∈ Sᶜ, F0 i

/-- Over all windows the volumes add up to `r Σ F1 + (k - r) Σ F0`. -/
theorem sum_vol {n r : ℕ} (hr : r ≤ n + 1) (F1 F0 : Fin (n + 1) → ℝ) :
    ∑ t, vol F1 F0 (window r t) = r * ∑ i, F1 i + ((n + 1 : ℝ) - r) * ∑ i, F0 i := by
  unfold vol
  have hc : ∀ t, ∑ i ∈ (window r t)ᶜ, F0 i = ∑ i, F0 i - ∑ i ∈ window r t, F0 i :=
    fun t => eq_sub_of_add_eq (Finset.sum_compl_add_sum _ _)
  simp_rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_window hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Averaging: some set of exactly `r` routers has window volume at most
`(r/k) Σ F1 + (1 - r/k) Σ F0`. -/
theorem exists_set_le {n r : ℕ} (hr : r ≤ n + 1) (F1 F0 : Fin (n + 1) → ℝ) :
    ∃ S : Finset (Fin (n + 1)), S.card = r ∧
      vol F1 F0 S ≤ (r / (n + 1 : ℝ)) * ∑ i, F1 i + (1 - r / (n + 1 : ℝ)) * ∑ i, F0 i := by
  have hk : (0 : ℝ) < n + 1 := by positivity
  have hne : (univ : Finset (Fin (n + 1))).Nonempty := ⟨0, mem_univ _⟩
  have hle : ∑ t, vol F1 F0 (window r t) ≤
      ∑ _t : Fin (n + 1), ((r / (n + 1 : ℝ)) * ∑ i, F1 i + (1 - r / (n + 1 : ℝ)) * ∑ i, F0 i) := by
    rw [sum_vol hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    push_cast
    field_simp
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨window r t, card_window hr t, ht⟩

/-- The deficit bound of Theorems 3 and 4 for one prefix: with `Σ F0 ≤ (N - s) Δ`, `Σ F1 - N Δ ≤ V` and
`0 ≤ m`, the optimum's volume `(N - s + m) Δ` exceeds the average volume by at least `m Δ - r s Δ/k - r V/k`. -/
theorem avg_deficit_ge {n r : ℕ} (hr : r ≤ n + 1) (N s m Δ V : ℝ) (F1 F0 : Fin (n + 1) → ℝ)
    (h0 : ∑ i, F0 i ≤ (N - s) * Δ) (h1 : ∑ i, F1 i - N * Δ ≤ V) :
    m * Δ - r * s * Δ / (n + 1 : ℝ) - r * V / (n + 1 : ℝ) ≤
      (N - s + m) * Δ - ((r / (n + 1 : ℝ)) * ∑ i, F1 i + (1 - r / (n + 1 : ℝ)) * ∑ i, F0 i) := by
  have hk : (0 : ℝ) < n + 1 := by positivity
  have hq0 : 0 ≤ (r : ℝ) / (n + 1) := by positivity
  have hq1 : 0 ≤ 1 - (r : ℝ) / (n + 1) := by
    rw [sub_nonneg, div_le_one hk]; exact_mod_cast hr
  have e1 : r * s * Δ / (n + 1 : ℝ) = (r / (n + 1 : ℝ)) * (s * Δ) := by ring
  have e2 : r * V / (n + 1 : ℝ) = (r / (n + 1 : ℝ)) * V := by ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h0 hq1, mul_le_mul_of_nonneg_left h1 hq0]

/-- Several prefixes: with weights `δ p ≥ 0`, deficits `E p S = cap p - vol (F1 p) (F0 p) S`, and the averages
`lb p = cap p - ((r/k) Σ F1 p + (1 - r/k) Σ F0 p)`, some set of exactly `r` routers has
`Σ_p δ p max(E p S, 0) ≥ Σ_p δ p max(lb p, 0)`. -/
theorem exists_set_prefixes {n r : ℕ} {ι : Type*} (I : Finset ι) (hr : r ≤ n + 1) (δ cap : ι → ℝ)
    (hδ : ∀ p ∈ I, 0 ≤ δ p) (F1 F0 : ι → Fin (n + 1) → ℝ) :
    ∃ S : Finset (Fin (n + 1)), S.card = r ∧
      ∑ p ∈ I, δ p * max (cap p - ((r / (n + 1 : ℝ)) * ∑ i, F1 p i + (1 - r / (n + 1 : ℝ)) * ∑ i, F0 p i)) 0
        ≤ ∑ p ∈ I, δ p * max (cap p - vol (F1 p) (F0 p) S) 0 := by
  have hk : (0 : ℝ) < n + 1 := by positivity
  have hne : (univ : Finset (Fin (n + 1))).Nonempty := ⟨0, mem_univ _⟩
  set lb : ι → ℝ := fun p => cap p - ((r / (n + 1 : ℝ)) * ∑ i, F1 p i + (1 - r / (n + 1 : ℝ)) * ∑ i, F0 p i)
  -- for each prefix, the deficits over the windows add up to k * lb p
  have hsumE : ∀ p, ∑ t, (cap p - vol (F1 p) (F0 p) (window r t)) = (n + 1 : ℝ) * lb p := by
    intro p
    rw [Finset.sum_sub_distrib, sum_vol hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [lb]
    push_cast
    field_simp
  have hle : ∑ _t : Fin (n + 1), ∑ p ∈ I, δ p * max (lb p) 0 ≤
      ∑ t, ∑ p ∈ I, δ p * max (cap p - vol (F1 p) (F0 p) (window r t)) 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [← Finset.mul_sum]
    have hmax : (n + 1 : ℝ) * max (lb p) 0 ≤ ∑ t, max (cap p - vol (F1 p) (F0 p) (window r t)) 0 := by
      rw [mul_max_of_nonneg _ _ hk.le, mul_zero, ← hsumE p]
      apply max_le
      · exact Finset.sum_le_sum (fun t _ => le_max_left _ _)
      · exact Finset.sum_nonneg (fun t _ => le_max_right _ _)
    push_cast at hmax ⊢
    nlinarith [mul_le_mul_of_nonneg_left hmax (hδ p hp)]
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨window r t, card_window hr t, ht⟩

/-- The square-root step of Theorem 4 (and of Theorem 3 for one prefix): if the worst loss `ℓ` satisfies
`ℓ ≥ Σ_p δ p (a p - c v p)` with `c ≥ 0`, overflows `v p ≤ √(2 N p ℓ)` and `ℓ ≤ A = Σ_p δ p a p`, then
`ℓ ≥ A - c √(2A) Σ_p δ p √(N p)`. -/
theorem sqrt_step {ι : Type*} (I : Finset ι) (δ a N v : ι → ℝ) (c ℓ : ℝ) (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ)
    (hδ : ∀ p ∈ I, 0 ≤ δ p) (hN : ∀ p ∈ I, 0 ≤ N p)
    (hv : ∀ p ∈ I, v p ≤ Real.sqrt (2 * N p * ℓ))
    (hloss : ∑ p ∈ I, δ p * (a p - c * v p) ≤ ℓ) (hA : ℓ ≤ ∑ p ∈ I, δ p * a p) :
    ∑ p ∈ I, δ p * a p - c * (Real.sqrt (2 * ∑ p ∈ I, δ p * a p) * ∑ p ∈ I, δ p * Real.sqrt (N p)) ≤ ℓ := by
  set A := ∑ p ∈ I, δ p * a p
  have hvA : ∀ p ∈ I, v p ≤ Real.sqrt (2 * A) * Real.sqrt (N p) := by
    intro p hp
    rw [← Real.sqrt_mul (by linarith)]
    refine (hv p hp).trans (Real.sqrt_le_sqrt ?_)
    nlinarith [hN p hp]
  have hsum : ∑ p ∈ I, δ p * (a p - c * (Real.sqrt (2 * A) * Real.sqrt (N p))) ≤
      ∑ p ∈ I, δ p * (a p - c * v p) := by
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (hδ p hp)
    nlinarith [hvA p hp]
  have e : ∑ p ∈ I, δ p * (a p - c * (Real.sqrt (2 * A) * Real.sqrt (N p))) =
      A - c * (Real.sqrt (2 * A) * ∑ p ∈ I, δ p * Real.sqrt (N p)) := by
    simp only [A, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _; ring
  linarith

/-- The share rule on one prefix: with free capacity `S ≥ 0`, rise `β` and `1 ≤ r ≤ k`, the `r` rising routers
add `r min(β, S/k) ≤ S`, and the optimum adds `min(rβ, S)`; the difference is `max(min(rβ, S) - rS/k, 0)`. -/
theorem share_prefix {S β : ℝ} {k r : ℕ} (hS : 0 ≤ S) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    r * min β (S / k) ≤ S ∧
      min (r * β) S - r * min β (S / k) = max (min (r * β) S - r * S / k) 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hr1 hrk)
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrS : r * (S / k) ≤ S := by
    rw [mul_div_assoc', div_le_iff₀ hkpos]; nlinarith
  have e : (r : ℝ) * S / k = r * (S / k) := by ring
  rw [e]
  rcases le_total β (S / k) with h | h
  · rw [min_eq_left h]
    have hrb : r * β ≤ r * (S / k) := mul_le_mul_of_nonneg_left h hr0
    have hrbS : r * β ≤ S := hrb.trans hrS
    rw [min_eq_left hrbS]
    refine ⟨hrbS, ?_⟩
    rw [max_eq_right (by linarith)]; ring
  · rw [min_eq_right h]
    have hrb : r * (S / k) ≤ r * β := mul_le_mul_of_nonneg_left h hr0
    refine ⟨hrS, ?_⟩
    rw [max_eq_left (by rw [sub_nonneg]; exact le_min hrb hrS)]

/-- Non-vacuity: windows exist for every size `r ≤ k` (here `k = 3`, `r = 2`), and the hypotheses of `sqrt_step`
hold on an instance whose bound is positive (`A = 8`, `c = 1/2`, `N = 1`, `δ = 1`: the bound is `8 - 2 = 6`). -/
theorem nonvacuous_subsets :
    (window (n := 2) 2 0).card = 2 ∧
    ((8 : ℝ) - 1 / 2 * (Real.sqrt (2 * 8) * (1 * Real.sqrt 1)) = 6 ∧
      (0 : ℝ) ≤ Real.sqrt (2 * 1 * 8) ∧ (1 : ℝ) * (8 - 1 / 2 * 0) ≤ 8) := by
  refine ⟨card_window (by norm_num) 0, ?_, Real.sqrt_nonneg _, by norm_num⟩
  have : Real.sqrt (2 * 8) = 4 := by
    rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this, Real.sqrt_one]; norm_num

end OldInfo
