import Mathlib

/-!
# Statistical distance of probability measures

`sdM μ ν` is the supremum over measurable sets `A` of `|μ(A) - ν(A)|`.
-/

open MeasureTheory

namespace U11M3

variable {α : Type*} [MeasurableSpace α]

/-- Statistical distance: the supremum over measurable sets of `|μ A - ν A|`. -/
noncomputable def sdM (μ ν : Measure α) : ℝ :=
  ⨆ A : Set α, ⨆ _ : MeasurableSet A, |μ.real A - ν.real A|

lemma abs_real_le_one {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set α) : |μ.real A - ν.real A| ≤ 1 := by
  have h1 : 0 ≤ μ.real A := measureReal_nonneg
  have h2 : μ.real A ≤ 1 := by
    simpa using (measureReal_mono (μ := μ) (Set.subset_univ A) (by simp))
  have h3 : 0 ≤ ν.real A := measureReal_nonneg
  have h4 : ν.real A ≤ 1 := by
    simpa using (measureReal_mono (μ := ν) (Set.subset_univ A) (by simp))
  rw [abs_le]; constructor <;> linarith

lemma sdM_bdd (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun A : Set α => ⨆ _ : MeasurableSet A, |μ.real A - ν.real A|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact Real.iSup_le (fun _ => abs_real_le_one A) zero_le_one

/-- Each set difference is bounded by the statistical distance. -/
lemma abs_le_sdM (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) : |μ.real A - ν.real A| ≤ sdM μ ν := by
  unfold sdM
  refine le_trans ?_ (le_ciSup (sdM_bdd μ ν) A)
  refine le_ciSup_of_le ?_ hA le_rfl
  exact ⟨1, by rintro _ ⟨_, rfl⟩; exact abs_real_le_one A⟩

lemma sdM_self (μ : Measure α) : sdM μ μ = 0 := by
  simp [sdM]

lemma sdM_comm (μ ν : Measure α) : sdM μ ν = sdM ν μ := by
  unfold sdM
  refine iSup_congr (fun A => iSup_congr (fun _ => abs_sub_comm _ _))

lemma sdM_nonneg (μ ν : Measure α) : 0 ≤ sdM μ ν := by
  unfold sdM
  refine Real.iSup_nonneg (fun A => Real.iSup_nonneg (fun _ => abs_nonneg _))

lemma sdM_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sdM μ ν ≤ 1 := by
  unfold sdM
  exact Real.iSup_le (fun A => Real.iSup_le (fun _ => abs_real_le_one A) zero_le_one) zero_le_one

lemma sdM_triangle (μ ν ρ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : sdM μ ρ ≤ sdM μ ν + sdM ν ρ := by
  have h0 := sdM_nonneg μ ν
  have h1 := sdM_nonneg ν ρ
  unfold sdM at h0 h1 ⊢
  refine Real.iSup_le (fun A => Real.iSup_le (fun hA => ?_) (by linarith)) (by linarith)
  have a1 := abs_le_sdM μ ν hA
  have a2 := abs_le_sdM ν ρ hA
  have : |μ.real A - ρ.real A| ≤ |μ.real A - ν.real A| + |ν.real A - ρ.real A| := by
    calc _ = |(μ.real A - ν.real A) + (ν.real A - ρ.real A)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold sdM at a1 a2
  linarith

end U11M3
