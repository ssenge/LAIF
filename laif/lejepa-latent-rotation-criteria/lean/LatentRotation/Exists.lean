import LatentRotation.Energy

/-! # The root mean square criterion has minimizers -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K] [DecidableEq K]

theorem isCompact_orth : IsCompact {U : Matrix K K ℝ | U ∈ orthogonalGroup K ℝ} := by
  have hc : IsCompact (Set.univ.pi fun _ : K => Set.univ.pi fun _ : K => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hc ?_ ?_
  · have h : {U : Matrix K K ℝ | U ∈ orthogonalGroup K ℝ} = {U | Uᵀ * U = 1} :=
      Set.ext fun U => mem_orthogonalGroup_iff' _ _
    rw [h]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro U hU
    intro k _ i _
    have h1 := single_le_sum (f := fun k => U k i ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)
    rw [col_sq hU i] at h1
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)

theorem exists_minimizer {μ : Measure Ω} {D : Ω → Matrix R K ℝ} (h : SqInt μ D) : ∃ U, IsMinimizer (rms μ D) U := by
  have hc : Continuous (rms μ D) := by
    rw [show rms μ D = crit (energy μ D) from funext (rms_eq_crit h)]
    unfold crit quad
    fun_prop
  obtain ⟨U, hU, hm⟩ := (isCompact_orth (K := K)).exists_isMinOn ⟨1, one_orth⟩ hc.continuousOn
  exact ⟨U, hU, fun V hV => hm hV⟩

end LatentRotation
