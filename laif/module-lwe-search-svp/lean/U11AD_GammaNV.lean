import Mathlib
import U11AD_Gamma

/-!
# A trivial instance of the second-moment model

In dimension zero the Gaussian law is the point mass and every second moment vanishes.  The
instance shows that the hypotheses of the transfer of `Γ` can hold together.
-/

open MeasureTheory

namespace U11AD

/-- The model in dimension zero with one sample. -/
noncomputable def trivModel : U11H2.Model (EN 0) where
  m := 1
  G := ⊤
  hG := isClosed_univ
  Λ := ⊥
  hΛ := ⟨1, one_pos, fun x hx hne => absurd (by simpa using hx) hne⟩
  hΛG := fun _ _ => trivial
  μ := Measure.dirac 0
  hμ := by
    refine ⟨Measure.dirac 0, 1, ?_, ?_⟩
    · haveI : (Measure.dirac (0 : ↥(⊤ : AddSubgroup (EN 0)))).IsAddLeftInvariant :=
        ⟨fun g => by
          have : (fun x : ↥(⊤ : AddSubgroup (EN 0)) => g + x) = id :=
            funext fun x => Subsingleton.elim _ _
          rw [this, Measure.map_id]⟩
      haveI : (Measure.dirac (0 : ↥(⊤ : AddSubgroup (EN 0)))).IsOpenPosMeasure :=
        ⟨fun U hU hne => by
          obtain ⟨x, hx⟩ := hne
          have : (0 : ↥(⊤ : AddSubgroup (EN 0))) ∈ U := by
            rwa [Subsingleton.elim (0 : ↥(⊤ : AddSubgroup (EN 0))) x]
          rw [Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem this]
          simp⟩
      exact ⟨⟩
    · ext A hA
      rw [one_smul, Measure.map_apply measurable_subtype_coe hA,
        withDensity_apply _ (measurable_subtype_coe hA)]
      classical
      rw [restrict_dirac' (measurable_subtype_coe hA)]
      by_cases h0 : (0 : ↥(⊤ : AddSubgroup (EN 0))) ∈ (Subtype.val ⁻¹' A)
      · have h0' : (0 : EN 0) ∈ A := h0
        simp [h0, h0', U11H2.gaussW, Measure.dirac_apply' _ hA, Set.indicator_of_mem h0']
      · have h0' : (0 : EN 0) ∉ A := h0
        simp [h0, h0', Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0']
  Φ := fun _ => 1
  hΦm := measurable_const
  hΦ01 := fun _ => ⟨zero_le_one, le_rfl⟩
  hΦinv := fun _ _ _ _ => rfl
  Γ := 0
  hΓ := by
    intro w y
    have h1 : ∀ x : EN 0, x = 0 := fun x => Subsingleton.elim _ _
    simp [h1 w]

/-- Evaluation at the unique sample. -/
noncomputable def exTriv : (U11J.Samp trivModel.m 0 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun f => f (fun _ _ => (0 : ℝ))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Instance: the hypotheses of `gam_eq_Gamma` hold for the trivial model, and the conclusion. -/
theorem gam_eq_Gamma_instance : matOf trivModel.Γ = U11J.Gam exTriv (phiCoord trivModel) := by
  refine gam_eq_Gamma trivModel exTriv ?_ (fun a => a.elim0) (fun a => a.elim0)
  have : trivModel.F = 1 := by
    unfold U11H2.Model.F
    show ∫ _g, (1 : ℝ) ∂(Measure.pi fun _ : Fin trivModel.m => trivModel.μ) = 1
    rw [integral_const]
    simp
  rw [this]
  rfl

end U11AD
