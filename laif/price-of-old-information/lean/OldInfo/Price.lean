import Mathlib

/-!
# The price of old information: arithmetic steps

Steps of Theorem 1 of `laif/price-of-old-information`: the deficit sum over the instances with one rising router,
the pigeonhole step, the minimax of the detour cost and the queue cost with its closed form, and the share rule.
-/

namespace OldInfo

open Finset

/-- Deficit of the instance in which only router `j` rises: capacity volume `ν Δ` minus the window volume `F1 j`
of `j` and the volumes `F0 i` of the other routers. -/
noncomputable def deficit {k : ℕ} (ν Δ : ℝ) (F1 F0 : Fin k → ℝ) (j : Fin k) : ℝ :=
  ν * Δ - F1 j - ∑ i ∈ univ.erase j, F0 i

/-- The deficit sum: `Σ_j D_j = k ν Δ - Σ F1 - (k - 1) Σ F0`. -/
theorem deficit_sum {k : ℕ} (ν Δ : ℝ) (F1 F0 : Fin k → ℝ) :
    ∑ j, deficit ν Δ F1 F0 j = k * (ν * Δ) - ∑ j, F1 j - (k - 1) * ∑ j, F0 j := by
  unfold deficit
  have h : ∀ j : Fin k, ∑ i ∈ univ.erase j, F0 i = ∑ i, F0 i - F0 j := by
    intro j; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- With `Σ F0 ≤ (ν - s) Δ` and an overflow bound `Σ F1 - ν Δ ≤ V`, the deficits sum to at least
`(k - 1) s Δ - V`. -/
theorem deficit_sum_ge {k : ℕ} (hk : 1 ≤ k) (ν s Δ V : ℝ) (F1 F0 : Fin k → ℝ)
    (h0 : ∑ j, F0 j ≤ (ν - s) * Δ) (h1 : ∑ j, F1 j - ν * Δ ≤ V) :
    ((k : ℝ) - 1) * s * Δ - V ≤ ∑ j, deficit ν Δ F1 F0 j := by
  rw [deficit_sum]
  have hk' : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h0 hk']

/-- Pigeonhole: some router alone faces a deficit of at least `a - V/k`, with `a = (1 - 1/k) s Δ`. -/
theorem exists_large_deficit {k : ℕ} (hk : 1 ≤ k) (ν s Δ V : ℝ) (F1 F0 : Fin k → ℝ)
    (h0 : ∑ j, F0 j ≤ (ν - s) * Δ) (h1 : ∑ j, F1 j - ν * Δ ≤ V) :
    ∃ j, (1 - 1 / (k : ℝ)) * s * Δ - V / k ≤ deficit ν Δ F1 F0 j := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := deficit_sum_ge hk ν s Δ V F1 F0 h0 h1
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  have hle : ∑ _j : Fin k, ((1 - 1 / (k : ℝ)) * s * Δ - V / k) ≤ ∑ j, deficit ν Δ F1 F0 j := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) * ((1 - 1 / (k : ℝ)) * s * Δ - V / k) = ((k : ℝ) - 1) * s * Δ - V := by
      field_simp
    linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨j, hj⟩

/-- The crossing point of the detour cost `δ (a - V/k)` and the queue cost `V^2/(2 ν)`. -/
noncomputable def Vstar (ν δ a : ℝ) (k : ℕ) : ℝ :=
  -(ν * δ / k) + Real.sqrt ((ν * δ / k) ^ 2 + 2 * ν * δ * a)

theorem Vstar_nonneg {ν δ a : ℝ} {k : ℕ} (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hk : 1 ≤ k) :
    0 ≤ Vstar ν δ a k := by
  unfold Vstar
  have hx : 0 ≤ ν * δ / k := by positivity
  have : ν * δ / k ≤ Real.sqrt ((ν * δ / k) ^ 2 + 2 * ν * δ * a) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (mul_nonneg hν.le hδ.le) ha])
  linarith

/-- The quadratic identity `V*^2 + 2 (ν δ / k) V* = 2 ν δ a`. -/
theorem Vstar_quad {ν δ a : ℝ} {k : ℕ} (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) :
    Vstar ν δ a k ^ 2 + 2 * (ν * δ / k) * Vstar ν δ a k = 2 * ν * δ * a := by
  unfold Vstar
  have hpos : 0 ≤ (ν * δ / k) ^ 2 + 2 * ν * δ * a := by
    have : 0 ≤ 2 * ν * δ * a := by positivity
    nlinarith [sq_nonneg (ν * δ / k)]
  have hs := Real.sq_sqrt hpos
  nlinarith [hs]

/-- At the crossing both costs agree: `V*^2/(2 ν) = δ (a - V*/k)`. -/
theorem crossing {ν δ a : ℝ} {k : ℕ} (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hk : 1 ≤ k) :
    Vstar ν δ a k ^ 2 / (2 * ν) = δ * (a - Vstar ν δ a k / k) := by
  have hq := Vstar_quad (k := k) hν hδ ha
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  field_simp at hq
  nlinarith [hq]

/-- The minimax: for every overflow `v ≥ 0`, the worse of the two instances costs at least `V*^2/(2 ν)`. -/
theorem minimax_ge {ν δ a v : ℝ} {k : ℕ} (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hk : 1 ≤ k) (hv : 0 ≤ v) :
    Vstar ν δ a k ^ 2 / (2 * ν) ≤ max (δ * (a - v / k)) (v ^ 2 / (2 * ν)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 := Vstar_nonneg hν hδ ha hk
  rcases le_total v (Vstar ν δ a k) with h | h
  · apply le_max_of_le_left
    rw [crossing hν hδ ha hk]
    have : v / k ≤ Vstar ν δ a k / k := div_le_div_of_nonneg_right h hkpos.le
    nlinarith
  · apply le_max_of_le_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

/-- `V* ≤ √(2 ν δ a)`, hence `L* ≥ δ a - δ √(2 ν δ a)/k`. -/
theorem lstar_ge {ν δ a : ℝ} {k : ℕ} (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hk : 1 ≤ k) :
    δ * a - δ * Real.sqrt (2 * ν * δ * a) / k ≤ Vstar ν δ a k ^ 2 / (2 * ν) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 := Vstar_nonneg hν hδ ha hk
  have hq := Vstar_quad (k := k) hν hδ ha
  have hle : Vstar ν δ a k ≤ Real.sqrt (2 * ν * δ * a) := by
    apply Real.le_sqrt_of_sq_le
    have : 0 ≤ 2 * (ν * δ / k) * Vstar ν δ a k := by positivity
    linarith
  rw [crossing hν hδ ha hk]
  have : δ * Vstar ν δ a k / k ≤ δ * Real.sqrt (2 * ν * δ * a) / k := by
    apply div_le_div_of_nonneg_right _ hkpos.le
    exact mul_le_mul_of_nonneg_left hle hδ.le
  have e : δ * (a - Vstar ν δ a k / k) = δ * a - δ * Vstar ν δ a k / k := by ring
  linarith

/-- Share rule: with `r ≤ k` rising routers the link-1 inflow `ν - s + r s/k` stays within capacity, and for
`r ≥ 1` its loss `δ (1 - r/k) s Δ` is at most `δ a`. -/
theorem share_rule {ν s δ Δ : ℝ} {k r : ℕ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ν - s + r * (s / k) ≤ ν ∧ δ * (1 - r / (k : ℝ)) * s * Δ ≤ δ * ((1 - 1 / (k : ℝ)) * s * Δ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hr1 hrk)
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  constructor
  · have : r * (s / k) ≤ s := by
      rw [mul_div_assoc']; rw [div_le_iff₀ hkpos]; nlinarith
    linarith
  · have : 1 / (k : ℝ) ≤ r / k := div_le_div_of_nonneg_right hr1' hkpos.le
    have hsd : 0 ≤ δ * s * Δ := by positivity
    nlinarith

/-- Non-vacuity: the hypotheses of `exists_large_deficit` hold for k = 2, ν = 1, s = 1/2, Δ = 1 with the share
volumes, and the minimax value is positive whenever `a > 0`. -/
theorem nonvacuous :
    (∑ j : Fin 2, (fun _ => (1 : ℝ) / 4) j ≤ (1 - 1 / 2) * 1 ∧
      ∑ j : Fin 2, (fun _ => (3 : ℝ) / 4) j - 1 * 1 ≤ 1 / 2) ∧
    ∀ {ν δ a : ℝ} {k : ℕ}, 0 < ν → 0 < δ → 0 < a → 1 ≤ k → 0 < Vstar ν δ a k ^ 2 / (2 * ν) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro ν δ a k hν hδ ha hk
  have h0 := Vstar_nonneg hν hδ ha.le hk
  have hq := Vstar_quad (k := k) hν hδ ha.le
  have hne : Vstar ν δ a k ≠ 0 := by
    intro h; rw [h] at hq; have : 0 < 2 * ν * δ * a := by positivity
    linarith
  have : 0 < Vstar ν δ a k := lt_of_le_of_ne h0 (Ne.symm hne)
  positivity

end OldInfo
