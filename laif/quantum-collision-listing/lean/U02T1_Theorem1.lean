import U02T1_Alt
import U02T1_NonDom
import U02T1_Findall
import U02T1_AlgB
import U02T1_Lemma5

/-!
# Theorem 1: the minimum of the two bounds by alternation

For one input, let `T_A` and `T_B` be the run times of the two listing algorithms, with means
`τ_A, τ_B ≥ 1`. The alternation runs both with doubling budgets, restarting from scratch. Round `j` stops
with probability at least the probability that `T_A ≤ 2^j`, and at least the probability that `T_B ≤ 2^j`.
Then the expected cost of the alternation is at most `48 min(τ_A, τ_B)`.
With `τ_A ≤ ℓ BA` and `τ_B ≤ ℓ BB` this is `48 ℓ min(BA, BB)`.

Under the promise that every class has two elements, `L = K` and `S = 0` is the bound without the
preimage search; the first bound is then at most twice the second for `K ≤ N²`, so the first algorithm
alone realises the minimum.
-/

namespace U02T1

open Finset MeasureTheory Real

/-- **Theorem 1 (cost of the alternation).** -/
theorem theorem1_min {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (TA : Ω₁ → ℝ) (TB : Ω₂ → ℝ) (hA0 : ∀ ω, 0 ≤ TA ω) (hB0 : ∀ ω, 0 ≤ TB ω)
    (hAi : Integrable TA μ₁) (hBi : Integrable TB μ₂) {τA τB : ℝ} (hτA : 1 ≤ τA) (hτB : 1 ≤ τB)
    (hmA : ∫ ω, TA ω ∂μ₁ = τA) (hmB : ∫ ω, TB ω ∂μ₂ = τB)
    {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hpA : ∀ j, μ₁.real {ω | TA ω ≤ 2 ^ j} ≤ p j) (hpB : ∀ j, μ₂.real {ω | TB ω ≤ 2 ^ j} ≤ p j)
    (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach p j ≤ 48 * min τA τB := by
  have h1 := alt_cost μ₁ TA hA0 hAi hτA hmA hp0 hp1 hpA n
  have h2 := alt_cost μ₂ TB hB0 hBi hτB hmB hp0 hp1 hpB n
  calc _ ≤ min (48 * τA) (48 * τB) := le_min h1 h2
    _ = 48 * min τA τB := (mul_min_of_nonneg _ _ (by norm_num)).symm

/-- **Theorem 1 with the stated bounds.** If the expected times are at most `ℓ · BA` and `ℓ · BB`, the
alternation costs at most `48 ℓ min(BA, BB)` in expectation. -/
theorem theorem1_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (TA : Ω₁ → ℝ) (TB : Ω₂ → ℝ) (hA0 : ∀ ω, 0 ≤ TA ω) (hB0 : ∀ ω, 0 ≤ TB ω)
    (hAi : Integrable TA μ₁) (hBi : Integrable TB μ₂) {ℓ N K L S : ℝ} (hBA : 0 ≤ BA N K S)
    (hτA : 1 ≤ ∫ ω, TA ω ∂μ₁) (hτB : 1 ≤ ∫ ω, TB ω ∂μ₂)
    (hA : ∫ ω, TA ω ∂μ₁ ≤ ℓ * BA N K S) (hB : ∫ ω, TB ω ∂μ₂ ≤ ℓ * BB N L S)
    {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hpA : ∀ j, μ₁.real {ω | TA ω ≤ 2 ^ j} ≤ p j) (hpB : ∀ j, μ₂.real {ω | TB ω ≤ 2 ^ j} ≤ p j)
    (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach p j ≤ 48 * (ℓ * min (BA N K S) (BB N L S)) := by
  have h := theorem1_min μ₁ μ₂ TA TB hA0 hB0 hAi hBi hτA hτB rfl rfl hp0 hp1 hpA hpB n
  have hl : 0 ≤ ℓ := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith : -BA N K S ≤ 0)]
  calc _ ≤ 48 * min (∫ ω, TA ω ∂μ₁) (∫ ω, TB ω ∂μ₂) := h
    _ ≤ 48 * min (ℓ * BA N K S) (ℓ * BB N L S) := by gcongr <;> assumption
    _ = 48 * (ℓ * min (BA N K S) (BB N L S)) := by
        rw [mul_min_of_nonneg _ _ hl]

/-- **Promise version.** For `0 ≤ K ≤ N²` and `N > 0`, with `L = K` and no preimage search, the first bound
is at most twice the second. -/
theorem promise_min {N K : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hKN : K ≤ N ^ 2) :
    BA N K 0 ≤ 2 * BB N K 0 := by
  unfold BA BB
  simp only [mul_zero, add_zero]
  have h1 : (1 + K) ^ ((1 : ℝ) / 3) ≤ (1 + K) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : √N * K ^ ((3 : ℝ) / 4) ≤ N ^ ((2 : ℝ) / 3) * (1 + K) ^ ((2 : ℝ) / 3) := by
    have hKa : K ^ ((3 : ℝ) / 4) = K ^ ((2 : ℝ) / 3) * K ^ ((1 : ℝ) / 12) := by
      by_cases hK0 : K = 0
      · subst hK0; simp
      · rw [← Real.rpow_add (lt_of_le_of_ne hK (Ne.symm hK0))]; norm_num
    have hK12 : K ^ ((1 : ℝ) / 12) ≤ N ^ ((1 : ℝ) / 6) := by
      calc K ^ ((1 : ℝ) / 12) ≤ (N ^ 2) ^ ((1 : ℝ) / 12) :=
            Real.rpow_le_rpow hK hKN (by norm_num)
        _ = N ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
    have hN23 : √N * N ^ ((1 : ℝ) / 6) = N ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]; norm_num
    have hK23 : K ^ ((2 : ℝ) / 3) ≤ (1 + K) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hK (by linarith) (by norm_num)
    calc √N * K ^ ((3 : ℝ) / 4) = √N * (K ^ ((2 : ℝ) / 3) * K ^ ((1 : ℝ) / 12)) := by rw [hKa]
      _ ≤ √N * (K ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 6)) := by
          gcongr
      _ = (√N * N ^ ((1 : ℝ) / 6)) * K ^ ((2 : ℝ) / 3) := by ring
      _ = N ^ ((2 : ℝ) / 3) * K ^ ((2 : ℝ) / 3) := by rw [hN23]
      _ ≤ _ := by gcongr
  have h3 : N ^ ((2 : ℝ) / 3) * (1 + K) ^ ((1 : ℝ) / 3) ≤ N ^ ((2 : ℝ) / 3) * (1 + K) ^ ((2 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-! ## Non-vacuity -/

/-- Both algorithms take time exactly `1` on a one point space, every round stops, and the hypotheses of
`theorem1_min` hold. -/
theorem theorem1_content (n : ℕ) :
    ∑ j ∈ range n, 2 * (2 : ℝ) ^ j * reach (fun _ => 1) j ≤ 48 * min 1 1 := by
  have hp : ∀ j : ℕ, (Measure.dirac ()).real {ω : Unit | (fun _ : Unit => (1 : ℝ)) ω ≤ 2 ^ j} ≤ 1 := by
    intro j
    exact measureReal_le_one
  refine theorem1_min (Measure.dirac ()) (Measure.dirac ()) (fun _ : Unit => (1 : ℝ))
    (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (integrable_const _) (integrable_const _) le_rfl le_rfl (by simp) (by simp)
    (p := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) hp hp n

/-- The promise bound is attained in the range: `N = 4`, `K = 1`. -/
theorem promise_min_content : BA 4 1 0 ≤ 2 * BB 4 1 0 :=
  promise_min (by norm_num) (by norm_num) (by norm_num)

end U02T1
