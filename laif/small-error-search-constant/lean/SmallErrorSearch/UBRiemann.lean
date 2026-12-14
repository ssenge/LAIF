import Mathlib

/-!
# A Riemann sum for the quarter disk

* `integral_sqrt_one_sub_sq_half`: `∫_0^1 √(1 - x²) dx = π/4`.
* `integral_sqrt_sq_sub_sq`: `∫_0^1 √(τ² - y²) dy = τ² π/4` for `0 ≤ τ ≤ 1` (the square root of a negative
  number is `0`).
* `quarter_disk_sum`: `J π τ²/4 ≤ ∑_{j<J} √(τ² - (j/J)²)` for `J ≥ 1` and `0 ≤ τ ≤ 1`.
-/

open Real intervalIntegral

namespace SmallErrorSearch.UB

lemma integral_sqrt_one_sub_sq_half : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  have h := integral_sqrt_one_sub_sq
  have hsplit := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hneg : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have := integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x : ℝ => √(1 - x ^ 2))
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  rw [hneg] at hsplit
  linarith

lemma integral_sqrt_sq_sub_sq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ y in (0 : ℝ)..1, √(τ ^ 2 - y ^ 2) = τ ^ 2 * (π / 4) := by
  rcases eq_or_lt_of_le hτ0 with h0 | hpos
  · subst h0
    have : ∀ y : ℝ, √((0 : ℝ) ^ 2 - y ^ 2) = 0 := fun y => by
      rw [sqrt_eq_zero']; nlinarith [sq_nonneg y]
    simp_rw [this]
    simp
  · set g : ℝ → ℝ := fun v => √(1 - v ^ 2) with hg
    have hfun : ∀ y : ℝ, √(τ ^ 2 - y ^ 2) = τ * g (y / τ) := by
      intro y
      simp only [hg]
      have e : τ ^ 2 - y ^ 2 = τ ^ 2 * (1 - (y / τ) ^ 2) := by
        have := hpos.ne'
        first | (field_simp; ring) | field_simp
      rw [e, sqrt_mul (sq_nonneg τ), sqrt_sq hτ0]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div g hpos.ne']
    have hc : Continuous g := by simp only [hg]; fun_prop
    have h1 : 1 ≤ 1 / τ := by rw [le_div_iff₀ hpos]; linarith
    have hsplit := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 1 (1 / τ))
    have hzero : ∫ v in (1 : ℝ)..(1 / τ), g v = 0 := by
      have : ∫ v in (1 : ℝ)..(1 / τ), g v = ∫ v in (1 : ℝ)..(1 / τ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le h1] at hv
        simp only [hg]
        rw [sqrt_eq_zero']
        nlinarith [hv.1]
      rw [this, intervalIntegral.integral_zero]
    have hhalf : ∫ v in (0 : ℝ)..1, g v = π / 4 := integral_sqrt_one_sub_sq_half
    rw [zero_div, smul_eq_mul, ← hsplit, hzero, hhalf]
    ring

theorem quarter_disk_sum {J : ℕ} (hJ : 1 ≤ J) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    J * π * τ ^ 2 / 4 ≤ ∑ j ∈ Finset.range J, √(τ ^ 2 - ((j : ℝ) / J) ^ 2) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hanti : AntitoneOn (fun u : ℝ => √(τ ^ 2 - (u / J) ^ 2)) (Set.Icc 0 (0 + (J : ℕ))) := by
    intro u hu v hv huv
    apply sqrt_le_sqrt
    have : (u / J) ^ 2 ≤ (v / J) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hu.1 hJ'.le) (div_le_div_of_nonneg_right huv hJ'.le) 2
    linarith
  have h := hanti.integral_le_sum
  simp only [zero_add] at h
  have hsub : ∫ u in (0 : ℝ)..J, √(τ ^ 2 - (u / J) ^ 2) =
      J * ∫ y in (0 : ℝ)..1, √(τ ^ 2 - y ^ 2) := by
    rw [intervalIntegral.integral_comp_div (fun y => √(τ ^ 2 - y ^ 2)) hJ'.ne', zero_div,
      div_self hJ'.ne', smul_eq_mul]
  rw [hsub, integral_sqrt_sq_sub_sq hτ0 hτ1] at h
  calc (J : ℝ) * π * τ ^ 2 / 4 = J * (τ ^ 2 * (π / 4)) := by ring
    _ ≤ _ := h

end SmallErrorSearch.UB
