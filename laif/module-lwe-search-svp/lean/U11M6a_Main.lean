import U11M6a_NonVac

/-!
# The experiment structure: main statements

Continuity of the embedding along the path, the failure of the norm bounds without the projection
property, and the instance `exExp`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

theorem prod_id_eq (g : VS n →L[ℝ] RN N) :
    (ContinuousLinearMap.id ℝ (VS n)).prod g =
      ContinuousLinearMap.inl ℝ (VS n) (RN N) + (ContinuousLinearMap.inr ℝ (VS n) (RN N)) ∘L g := by
  ext w <;> simp

/-- The embedding `J_μ` is norm continuous in `μ`. -/
theorem Jμ_continuous (E : Exp n N) : Continuous E.Jμ := by
  unfold Exp.Jμ Jof ubarOf
  simp_rw [prod_id_eq]
  have h1 : Continuous fun a : ℝ => E.ipm (E.u0 - (1 - Real.exp (-a)) • E.Pi E.u0) := by
    have : (fun a : ℝ => E.ipm (E.u0 - (1 - Real.exp (-a)) • E.Pi E.u0)) =
        fun a : ℝ => E.ipm E.u0 - (1 - Real.exp (-a)) • E.ipm (E.Pi E.u0) := by
      funext a; simp [map_sub, map_smul]
    rw [this]
    fun_prop
  fun_prop

/-- The field `J_cont` of a slot model, on the segment `[0, h]`. -/
theorem J_cont (E : Exp n N) : ContinuousOn E.Jμ (Icc 0 (hh N)) :=
  (Jμ_continuous E).continuousOn

/-- Without idempotence the lower norm bound along the path fails: for `E = 2 · 1`, which is
self-adjoint but not a projection, the map `M_a` with `a = log 2` kills the vector `(0, e)`. -/
theorem norm_Mμ_ge_fails :
    ∃ Ei : ES 16 2 →L[ℝ] ES 16 2, IsSelfAdjoint Ei ∧ ¬ (Ei ∘L Ei = Ei) ∧
      ∃ (a : ℝ) (y : ES 16 2), ‖Mμ Ei a y‖ < Real.exp (-(|a|)) * ‖y‖ := by
  have hy : toES 16 2 (0, eEx) ≠ 0 := by
    intro h
    have h2 := congrArg (fun x => (ofES 16 2 x).2) h
    have h3 : eEx = 0 := by simpa [ofES, toES] using h2
    have := eEx_norm
    rw [h3] at this
    simp at this
  have hpos : 0 < ‖toES 16 2 (0, eEx)‖ := norm_pos_iff.2 hy
  refine ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ (ES 16 2), ?_, ?_, Real.log 2, toES 16 2 (0, eEx), ?_⟩
  · exact IsSelfAdjoint.smul (IsSelfAdjoint.all 2) (IsSelfAdjoint.one _)
  · intro h
    have h2 := congrArg (fun T : ES 16 2 →L[ℝ] ES 16 2 => T (toES 16 2 (0, eEx))) h
    simp at h2
    have h3 : toES 16 2 (0, eEx) + toES 16 2 (0, eEx) = toES 16 2 (0, eEx) := by
      simpa [two_smul] using h2
    exact hy (by first | exact add_eq_left.1 h3 | exact add_left_eq_self.1 h3 | simpa using h3)
  · have hz : Mμ ((2 : ℝ) • ContinuousLinearMap.id ℝ (ES 16 2)) (Real.log 2) (toES 16 2 (0, eEx)) = 0 := by
      rw [Mμ_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      have : (1 : ℝ) + ((2 : ℝ)⁻¹ - 1) * 2 = 0 := by norm_num
      rw [← one_smul ℝ (toES 16 2 (0, eEx)), smul_smul, ← add_smul]
      simp
      exact Or.inl (by norm_num)
    rw [hz, norm_zero]
    positivity

end U11M6
