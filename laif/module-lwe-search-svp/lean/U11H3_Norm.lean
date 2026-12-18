import Mathlib

/-!
# Normalized densities that are proportional up to a bounded factor

If two unnormalized densities satisfy `c1 * q0 ≤ q ≤ c2 * q0` pointwise, with `0 < c1`, then
the normalized densities `K * q` and `K0 * q0` (each of total mass one) satisfy
`K q ≤ (c2/c1) K0 q0` and `K0 q0 ≤ (c2/c1) K q` pointwise.
-/

open MeasureTheory ENNReal

namespace U11H3

variable {S : Type*} [MeasurableSpace S]

theorem normalized_ratio (ν : Measure S) {q q0 : S → ℝ≥0∞} (hq : Measurable q)
    (hq0 : Measurable q0) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2)
    (h1 : ∀ s, ENNReal.ofReal c1 * q0 s ≤ q s) (h2 : ∀ s, q s ≤ ENNReal.ofReal c2 * q0 s)
    {K K0 : ℝ≥0∞} (hK : ∫⁻ s, K * q s ∂ν = 1) (hK0 : ∫⁻ s, K0 * q0 s ∂ν = 1) (s : S) :
    K * q s ≤ ENNReal.ofReal (c2 / c1) * (K0 * q0 s) ∧
    K0 * q0 s ≤ ENNReal.ofReal (c2 / c1) * (K * q s) := by
  set I := ∫⁻ s, q s ∂ν with hI
  set I0 := ∫⁻ s, q0 s ∂ν with hI0
  have hKI : K * I = 1 := by
    rw [hI, ← lintegral_const_mul _ hq, hK]
  have hKI0 : K0 * I0 = 1 := by
    rw [hI0, ← lintegral_const_mul _ hq0, hK0]
  have hKtop : K ≠ ⊤ := by
    intro h; rw [h] at hKI
    rcases eq_or_ne I 0 with h0 | h0
    · rw [h0] at hKI; simp at hKI
    · rw [ENNReal.top_mul h0] at hKI; simp at hKI
  have hK0top : K0 ≠ ⊤ := by
    intro h; rw [h] at hKI0
    rcases eq_or_ne I0 0 with h0 | h0
    · rw [h0] at hKI0; simp at hKI0
    · rw [ENNReal.top_mul h0] at hKI0; simp at hKI0
  have hIlo : ENNReal.ofReal c1 * I0 ≤ I := by
    rw [hI0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono h1
  have hIhi : I ≤ ENNReal.ofReal c2 * I0 := by
    rw [hI0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono h2
  -- K * c1 ≤ K0
  have a1 : K * ENNReal.ofReal c1 ≤ K0 := by
    calc K * ENNReal.ofReal c1 = K * ENNReal.ofReal c1 * (K0 * I0) := by rw [hKI0, mul_one]
      _ = K0 * K * (ENNReal.ofReal c1 * I0) := by ring
      _ ≤ K0 * K * I := mul_le_mul_right hIlo _
      _ = K0 * (K * I) := by ring
      _ = K0 := by rw [hKI, mul_one]
  -- K0 ≤ K * c2
  have a2 : K0 ≤ K * ENNReal.ofReal c2 := by
    calc K0 = K0 * (K * I) := by rw [hKI, mul_one]
      _ = K * K0 * I := by ring
      _ ≤ K * K0 * (ENNReal.ofReal c2 * I0) := mul_le_mul_right hIhi _
      _ = K * ENNReal.ofReal c2 * (K0 * I0) := by ring
      _ = K * ENNReal.ofReal c2 := by rw [hKI0, mul_one]
  have hR : ENNReal.ofReal (c2 / c1) = (ENNReal.ofReal c1)⁻¹ * ENNReal.ofReal c2 := by
    rw [ENNReal.ofReal_div_of_pos hc1, div_eq_mul_inv, mul_comm]
  have hc1ne : ENNReal.ofReal c1 ≠ 0 := by simpa using hc1
  have key : ∀ x y : ℝ≥0∞, ENNReal.ofReal c1 * x ≤ ENNReal.ofReal c2 * y →
      x ≤ ENNReal.ofReal (c2 / c1) * y := by
    intro x y h
    rw [hR, mul_assoc]
    calc x = (ENNReal.ofReal c1)⁻¹ * (ENNReal.ofReal c1 * x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc1ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c1)⁻¹ * (ENNReal.ofReal c2 * y) := mul_le_mul_right h _
  constructor
  · apply key
    calc ENNReal.ofReal c1 * (K * q s) = (K * ENNReal.ofReal c1) * q s := by ring
      _ ≤ K0 * q s := mul_le_mul_left a1 _
      _ ≤ K0 * (ENNReal.ofReal c2 * q0 s) := mul_le_mul_right (h2 s) _
      _ = ENNReal.ofReal c2 * (K0 * q0 s) := by ring
  · apply key
    calc ENNReal.ofReal c1 * (K0 * q0 s) = K0 * (ENNReal.ofReal c1 * q0 s) := by ring
      _ ≤ K0 * q s := mul_le_mul_right (h1 s) _
      _ ≤ (K * ENNReal.ofReal c2) * q s := mul_le_mul_left a2 _
      _ = ENNReal.ofReal c2 * (K * q s) := by ring

end U11H3
