import U12A7_Tail
import U12XT10_Thm10

/-!
# Sum of squares of independent integer variables

If `y_i` are independent integer valued with `E y_i^2 ≤ σ^2`, then the sum of squares exceeds
`(1 + η/√2) |I| σ^2` with probability at most the probability that some `|y_i|` exceeds `B0 σ`,
plus `exp(-η^2 |I| / B0^4)`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace U12A7

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The event that some variable of the family `I` exceeds `B0 σ` in absolute value. -/
def bigEvent (I : Finset ι) (y : ι → Ω → ℤ) (σe B0 : ℝ) : Set Ω :=
  {ω | ∃ i ∈ I, B0 * σe < |((y i ω : ℤ) : ℝ)|}

/-- The event that the sum of squares is at least `(1 + η/√2) |I| σ^2`. -/
def sumEvent (I : Finset ι) (y : ι → Ω → ℤ) (σe η : ℝ) : Set Ω :=
  {ω | (1 + η / Real.sqrt 2) * (I.card : ℝ) * σe ^ 2 ≤ ∑ i ∈ I, ((y i ω : ℤ) : ℝ) ^ 2}

/-- The hypothesis `E y_i^2 ≤ σ^2` for all `i ∈ I`: the squares are integrable with mean at most `σ^2`. -/
def SecondMoment (μ : Measure Ω) (I : Finset ι) (y : ι → Ω → ℤ) (σe : ℝ) : Prop :=
  ∀ i ∈ I, Integrable (fun ω => ((y i ω : ℤ) : ℝ) ^ 2) μ ∧
    ∫ ω, ((y i ω : ℤ) : ℝ) ^ 2 ∂μ ≤ σe ^ 2

/-- Truncation: the sum of squares tail bound. -/
theorem sumsq_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (y : ι → Ω → ℤ)
    (hmeas : ∀ i, Measurable (y i)) (hind : iIndepFun y μ) (σe B0 η : ℝ)
    (hσ : 0 < σe) (hB : 0 < B0) (hη : 0 < η) (hE : SecondMoment μ I y σe) :
    μ (sumEvent I y σe η) ≤
      μ (bigEvent I y σe B0) +
        ENNReal.ofReal (Real.exp (-(η ^ 2 * (I.card : ℝ) / B0 ^ 4))) := by
  set L := B0 * σe with hLdef
  have hL : 0 ≤ L := by positivity
  set t := η / Real.sqrt 2 * (I.card : ℝ) * σe ^ 2 with htdef
  have ht : 0 ≤ t := by positivity
  have hsub : sumEvent I y σe η ⊆ bigEvent I y σe B0 ∪
      {ω | t ≤ ∑ i ∈ I, trunc L (y i ω) - ∑ i ∈ I, ∫ ω', trunc L (y i ω') ∂μ} := by
    intro ω hω
    by_cases hb : ω ∈ bigEvent I y σe B0
    · exact Or.inl hb
    · right
      have hle : ∀ i ∈ I, |((y i ω : ℤ) : ℝ)| ≤ L := by
        intro i hi
        by_contra hc
        exact hb ⟨i, hi, lt_of_not_ge hc⟩
      have hs : ∑ i ∈ I, trunc L (y i ω) = ∑ i ∈ I, ((y i ω : ℤ) : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun i hi => trunc_eq L _ (hle i hi)
      have hEz : ∑ i ∈ I, ∫ ω', trunc L (y i ω') ∂μ ≤ (I.card : ℝ) * σe ^ 2 := by
        calc ∑ i ∈ I, ∫ ω', trunc L (y i ω') ∂μ ≤ ∑ _i ∈ I, σe ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨hi1, hi2⟩ := hE i hi
              refine le_trans (integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun ω' => trunc_nonneg _ _) hi1
                (Filter.Eventually.of_forall fun ω' => trunc_le_sq _ _)) hi2
          _ = _ := by simp
      show t ≤ _
      rw [hs]
      have hω' : (1 + η / Real.sqrt 2) * (I.card : ℝ) * σe ^ 2 ≤ ∑ i ∈ I, ((y i ω : ℤ) : ℝ) ^ 2 := hω
      rw [htdef]
      nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (trunc_tail μ I y hmeas hind L hL t ht).trans (le_of_eq ?_)
  congr 2
  rw [htdef, hLdef]
  rcases Nat.eq_zero_or_pos I.card with h0 | h0
  · simp [h0]
  · have hc : (0 : ℝ) < I.card := by exact_mod_cast h0
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : Real.sqrt 2 ≠ 0 := by positivity
    have := U12XT10.hoeffding_exponent η (I.card : ℝ) σe B0 hc hσ hB
    rw [mul_pow] at this ⊢
    rw [← this]
    ring_nf

end
end U12A7
