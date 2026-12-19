import Mathlib

/-!
# Tail bound for sums of squares of independent integer variables

Truncating each square at the level `B0 σ` gives bounded independent summands, to which the
one-sided Hoeffding inequality applies. Outside the event that some variable exceeds `B0 σ`,
the truncated sum equals the sum of squares.
-/

open MeasureTheory ProbabilityTheory Finset

namespace U12A7

noncomputable section

section
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The truncated square `v ↦ v^2` if `|v| ≤ L`, and `0` otherwise. -/
def trunc (L : ℝ) (v : ℤ) : ℝ := if |(v : ℝ)| ≤ L then (v : ℝ) ^ 2 else 0

lemma trunc_nonneg (L : ℝ) (v : ℤ) : 0 ≤ trunc L v := by
  unfold trunc; split_ifs <;> positivity

lemma trunc_le_sq (L : ℝ) (v : ℤ) : trunc L v ≤ (v : ℝ) ^ 2 := by
  unfold trunc; split_ifs <;> first | exact le_rfl | positivity

lemma trunc_le (L : ℝ) (hL : 0 ≤ L) (v : ℤ) : trunc L v ≤ L ^ 2 := by
  unfold trunc
  split_ifs with h
  · have := abs_nonneg (v : ℝ)
    calc (v : ℝ) ^ 2 = |(v : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ L ^ 2 := pow_le_pow_left₀ this h 2
  · positivity

lemma trunc_eq (L : ℝ) (v : ℤ) (h : |(v : ℝ)| ≤ L) : trunc L v = (v : ℝ) ^ 2 := by
  simp [trunc, h]

lemma measurable_trunc (L : ℝ) : Measurable (trunc L) := measurable_of_countable _

/-- Hoeffding for the truncated squares: the lower tail of the centred sum. -/
theorem trunc_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (y : ι → Ω → ℤ)
    (hmeas : ∀ i, Measurable (y i)) (hind : iIndepFun y μ) (L : ℝ) (hL : 0 ≤ L) (t : ℝ)
    (ht : 0 ≤ t) :
    μ {ω | t ≤ ∑ i ∈ I, trunc L (y i ω) - ∑ i ∈ I, ∫ ω', trunc L (y i ω') ∂μ} ≤
      ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / ((I.card : ℝ) * (L ^ 2) ^ 2)))) := by
  set z : ι → Ω → ℝ := fun i ω => trunc L (y i ω) with hz
  have hzm : ∀ i, Measurable (z i) := fun i => (measurable_trunc L).comp (hmeas i)
  have hzind : iIndepFun z μ := hind.comp (fun _ => trunc L) (fun _ => measurable_trunc L)
  set X : ι → Ω → ℝ := fun i ω => z i ω - ∫ ω', z i ω' ∂μ with hX
  have hXind : iIndepFun X μ :=
    hzind.comp (fun i v => v - ∫ ω', z i ω' ∂μ) (fun i => measurable_id.sub_const _)
  have hsub : ∀ i ∈ I, HasSubgaussianMGF (X i) ((‖L ^ 2 - 0‖₊ / 2) ^ 2) μ := by
    intro i _
    refine hasSubgaussianMGF_of_mem_Icc (hzm i).aemeasurable (Filter.Eventually.of_forall fun ω => ?_)
    exact ⟨trunc_nonneg _ _, trunc_le L hL _⟩
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind hsub ht
  have hset : {ω | t ≤ ∑ i ∈ I, trunc L (y i ω) - ∑ i ∈ I, ∫ ω', trunc L (y i ω') ∂μ} =
      {ω | t ≤ ∑ i ∈ I, X i ω} := by
    ext ω; simp [hX, hz, Finset.sum_sub_distrib]
  rw [hset]
  have hexp : -t ^ 2 / (2 * ((∑ _i ∈ I, (‖L ^ 2 - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
      -(2 * t ^ 2 / ((I.card : ℝ) * (L ^ 2) ^ 2)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, sub_zero]
    have hn : ‖L ^ 2‖ = L ^ 2 := by
      rw [Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)
    push_cast
    rw [hn]
    rcases Nat.eq_zero_or_pos I.card with h0 | h0
    · simp [h0]
    · have : (0 : ℝ) < I.card := by exact_mod_cast h0
      rcases hL.eq_or_lt with rfl | hLp
      · simp
      · field_simp
  rw [hexp] at h
  calc μ {ω | t ≤ ∑ i ∈ I, X i ω} = ENNReal.ofReal (μ.real {ω | t ≤ ∑ i ∈ I, X i ω}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

end

end
end U12A7
