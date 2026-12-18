import U11G_Main

/-!
# Slot segments: a concrete model with `N = 2`, `n = 16`

For `N = 2` there is one slot. The model has `E_i` the orthogonal projection onto the plane `0 ⊕ R²`,
`Γ_μ = (s/2) E_i`, `J_μ = 0`, `K = 0`, `ū₀ = 0`, `ln F(c_μ) = s μ` and `ln F₀(ς(c_μ)) = (ϖ/h) μ`.
For `s = ϖ/h` all hypotheses of part (e) hold and the segment is decodable. For `s = 0` all the
hypotheses of part (e) hold except `Prop209c`, and the segment is not decodable.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11G

/-- The embedding of `R^N` as the plane `0 ⊕ R^N` of `E`. -/
def embR (n N : ℕ) : RN N →ₗ[ℝ] ES n N :=
  (WithLp.linearEquiv 2 ℝ (VS n × RN N)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ (VS n) (RN N)

theorem embR_inj (n N : ℕ) : Function.Injective (embR n N) := by
  intro a b h
  simpa [embR] using h

/-- The slot plane. -/
def plane (n N : ℕ) : Submodule ℝ (ES n N) := LinearMap.range (embR n N)

theorem finrank_plane : Module.finrank ℝ (plane 16 2) = 2 := by
  unfold plane
  rw [LinearMap.finrank_range_of_inj (embR_inj 16 2)]
  simp

/-- The orthogonal projection onto the slot plane. -/
def projE : ES 16 2 →L[ℝ] ES 16 2 := (plane 16 2).starProjection

theorem projE_idem : projE ∘L projE = projE := (plane 16 2).isIdempotentElem_starProjection

theorem trE_projE : trE projE = 2 := by
  unfold trE
  have hp : LinearMap.IsProj (plane 16 2) projE.toLinearMap :=
    ⟨fun x => (plane 16 2).starProjection_apply_mem x,
     fun x hx => (Submodule.starProjection_eq_self_iff).2 hx⟩
  rw [hp.trace, finrank_plane]
  norm_num

/-- `e = (1, 0)` in `R²`. -/
def eEx : RN 2 := EuclideanSpace.single 0 1

theorem eEx_norm : Real.sqrt ((2 : ℕ) / 2 : ℝ) * ‖eEx‖ = 1 := by
  simp [eEx]

theorem trE_smul (c : ℝ) (T : ES 16 2 →L[ℝ] ES 16 2) : trE (c • T) = c * trE T := by
  unfold trE; simp

theorem projE_sa : IsSelfAdjoint projE := isSelfAdjoint_starProjection _

theorem smul_projE_sa (c : ℝ) : IsSelfAdjoint (c • projE) :=
  IsSelfAdjoint.smul (IsSelfAdjoint.all c) projE_sa

theorem id_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ (VS 16)) := IsSelfAdjoint.one _

theorem e0_mem : WithLp.toLp 2 ((0 : VS 16), eEx) ∈ plane 16 2 :=
  ⟨eEx, by simp [embR]⟩

theorem projE_e0 : projE (WithLp.toLp 2 ((0 : VS 16), eEx)) = WithLp.toLp 2 ((0 : VS 16), eEx) :=
  (Submodule.starProjection_eq_self_iff).2 e0_mem

theorem t_const (c : ℝ) : trE (projE ∘L ((c / 2) • projE)) = c := by
  have : projE ∘L ((c / 2) • projE) = (c / 2) • projE := by
    rw [ContinuousLinearMap.comp_smul, projE_idem]
  rw [this, trE_smul, trE_projE]; ring

/-- The model with parameters `s` (the value of `t`) and `ϖ`. -/
def exModel (s ϖ : ℝ) : SlotModel 16 2 where
  Ei := projE
  Pi := ContinuousLinearMap.id ℝ _
  e := eEx
  u0 := 0
  K := 0
  J := fun _ => 0
  Γ := fun _ => (s / 2) • projE
  t := fun _ => s
  lnF := fun μ => s * μ
  lnF0 := fun μ => ϖ / hh 2 * μ
  spanX := ⊤
  Smooth := True
  Ei_sa := projE_sa
  Ei_idem := projE_idem
  Ei_tr := trE_projE
  Pi_sa := id_sa
  Pi_idem := by ext; simp
  Ei_e := projE_e0
  e_norm := eEx_norm
  Γ_sa := fun μ => smul_projE_sa (s / 2)
  Γ_cont := continuousOn_const
  J_cont := continuousOn_const
  t_def := fun μ => (t_const s).symm
  EGE := fun μ _ => by
    show projE ∘L ((s / 2) • projE) ∘L projE = ((1 / 2 : ℝ) * s) • projE
    rw [ContinuousLinearMap.smul_comp, projE_idem, ContinuousLinearMap.comp_smul, projE_idem]
    congr 1; ring
  KG := fun μ _ => by
    simp
  lnF_deriv := fun μ _ => by
    simpa using ((hasDerivAt_id μ).const_mul s).hasDerivWithinAt

theorem hh2_ge : 1 ≤ hh 2 :=
  (MlweConstants.h_facts (N := ((2 : ℕ) : ℝ)) (α := 0) (by norm_num) le_rfl).1

/-- The admissible smoothness parameter `ε' = ϖ/(C n³ m' h)` with `ϖ = m' = 1`, `C = 12`, `n = 16`. -/
def epsEx : ℝ := 1 / (12 * ((16 : ℕ) : ℝ) ^ 3 * 1 * hh 2)

theorem epsEx_pos : 0 < epsEx := by
  have := hh2_ge
  unfold epsEx; positivity

theorem epsEx_small : 3 * epsEx < 1 := by
  have h1 := hh2_ge
  unfold epsEx
  rw [mul_one_div, div_lt_one (by positivity)]
  norm_num
  nlinarith

theorem exModel_Θ (s ϖ : ℝ) : (exModel s ϖ).Θ = s ^ 2 := by
  have h := hh2_ge
  have hne : hh 2 ≠ 0 := by positivity
  simp [SlotModel.Θ, exModel, hne]

theorem exModel_b (s ϖ m' ε' : ℝ) (hm : 0 ≤ m') (hε : 0 ≤ ε') : (exModel s ϖ).Prop209b m' ε' := by
  intro μ _ w _
  simp only [exModel, ContinuousLinearMap.zero_apply, map_zero, norm_zero]
  positivity

/-- Non-vacuity of part (e): a model with `N = 2`, `n = 16` in which every hypothesis holds
and the slot segment is decodable. -/
theorem lemma5e_nonvacuous :
    ∃ (M : SlotModel 16 2) (ϖ C m' ε' : ℝ), 0 < ϖ ∧ 12 ≤ C ∧ 0 < m' ∧ 0 < ε' ∧
      ε' ≤ ϖ / (C * ((16 : ℕ) : ℝ) ^ 3 * m' * hh 2) ∧ M.Prop209b m' ε' ∧ M.Prop209c m' ε' ∧
      M.Smooth ∧ M.spanX = ⊤ ∧ ϖ ≤ |M.lnF0 (hh 2) - M.lnF0 0| ∧ M.Decodable ϖ := by
  have h := hh2_ge
  have hne : hh 2 ≠ 0 := by positivity
  have hε := epsEx_pos
  have hs := epsEx_small
  have hb : (exModel (1 / hh 2) 1).Prop209b 1 epsEx := exModel_b _ _ _ _ zero_le_one hε.le
  have hc : (exModel (1 / hh 2) 1).Prop209c 1 epsEx := by
    intro _ μ _
    simp only [exModel]
    rw [show 1 / hh 2 * μ - 1 / hh 2 * μ = 0 by ring, abs_zero]; positivity
  have hgap : (1 : ℝ) ≤ |(exModel (1 / hh 2) 1).lnF0 (hh 2) - (exModel (1 / hh 2) 1).lnF0 0| := by
    simp only [exModel]
    rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp
  have hle : epsEx ≤ 1 / (12 * ((16 : ℕ) : ℝ) ^ 3 * 1 * hh 2) := le_rfl
  refine ⟨exModel (1 / hh 2) 1, 1, 12, 1, epsEx, one_pos, le_rfl, one_pos, hε, hle, hb, hc, trivial,
    rfl, hgap, ?_⟩
  exact SlotModel.lemma5e (n := 16) (N := 2) (M := exModel (1 / hh 2) 1) (by norm_num) (by norm_num)
    (by norm_num) one_pos le_rfl one_pos hε hle hb hc trivial rfl hgap

/-- Without `Prop209c` part (e) fails: in the model with `t = 0` all other hypotheses hold, and the
slot segment is not decodable. -/
theorem lemma5e_fails_without_209c :
    ∃ (M : SlotModel 16 2) (ϖ C m' ε' : ℝ), 0 < ϖ ∧ 12 ≤ C ∧ 0 < m' ∧ 0 < ε' ∧
      ε' ≤ ϖ / (C * ((16 : ℕ) : ℝ) ^ 3 * m' * hh 2) ∧ M.Prop209b m' ε' ∧ M.Smooth ∧
      M.spanX = ⊤ ∧ ϖ ≤ |M.lnF0 (hh 2) - M.lnF0 0| ∧ ¬ M.Prop209c m' ε' ∧ ¬ M.Decodable ϖ := by
  have h := hh2_ge
  have hne : hh 2 ≠ 0 := by positivity
  have hε := epsEx_pos
  have hs := epsEx_small
  have hle : epsEx ≤ 1 / (12 * ((16 : ℕ) : ℝ) ^ 3 * 1 * hh 2) := le_rfl
  have hgap : (1 : ℝ) ≤ |(exModel 0 1).lnF0 (hh 2) - (exModel 0 1).lnF0 0| := by
    simp only [exModel]
    rw [show 1 / hh 2 * hh 2 - 1 / hh 2 * 0 = 1 by field_simp; ring]; simp
  refine ⟨exModel 0 1, 1, 12, 1, epsEx, one_pos, le_rfl, one_pos, hε, hle,
    exModel_b _ _ _ _ zero_le_one hε.le, trivial, rfl, hgap, ?_, ?_⟩
  · intro hc
    have := hc trivial (hh 2) ⟨by linarith, le_rfl⟩
    simp only [exModel] at this
    rw [show (0 : ℝ) * hh 2 - 1 / hh 2 * hh 2 = -1 by field_simp; ring] at this
    simp at this
    linarith
  · rintro ⟨h1, -⟩
    rw [exModel_Θ] at h1
    have : 0 < theta0 2 1 := by unfold theta0; positivity
    norm_num at h1
    linarith

end U11G
