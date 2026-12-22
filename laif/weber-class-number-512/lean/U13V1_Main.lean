import U13V1_Refute
import U13W2_Main

open NumberField Real MeasureTheory Set

noncomputable section
namespace Weber512

/-- The assembled statement with the general explicit formula in place of its Gaussian
special case. -/
theorem weber_assembled'
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation) (hP : PoitouExplicitFormula)
    (hCFT : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hp : PrincipalPrimes512)
    (hR : Rank147) (hRel : RelativeClassNumber512)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    IsTotallyReal realSubfield ∧ Module.finrank ℚ realSubfield = 128 ∧ Module.finrank ℚ CycField = 256 ∧
      classNumber realSubfield = 1 ∧ classNumber CycField = N ∧
      Nonempty (Rq ≃+* 𝓞 CycField) ∧ Subgroup.closure quotGens = ⊤ :=
  weber_assembled hERH hFE (gaussianExplicitFormula_of_poitou hP) hCFT hD hsp hp hR hRel hW1 hW2

/-- The conditions on the test function can be met. -/
theorem poitou_test_function_exists : ∃ F : SchwartzMap ℝ ℝ,
    F 0 = 1 ∧ (∀ x, F (-x) = F x) ∧ PoitouDecay F := by
  obtain ⟨F, hF⟩ := gaussian_schwartz 1 one_pos
  have h : (F : ℝ → ℝ) = gaussian 1 := funext hF
  exact ⟨F, by rw [h]; exact gaussian_zero 1, fun x => by rw [h]; exact gaussian_neg 1 x,
    by rw [h]; exact gaussian_decay 1 one_pos⟩

/-- The arithmetic identity at `c = 1`, with both integrals convergent. -/
theorem gaussian_arch_terms_one :
    archConstant = π / 2 + eulerMascheroniConstant + log (8 * π) ∧
    IntegrableOn (archIntegrand 1) (Ioi 0) ∧
    IntegrableOn (fun x => (1 - gaussian 1 x) / (2 * sinh (x / 2))) (Ioi 0) ∧
    IntegrableOn (fun x => (1 - gaussian 1 x) / (2 * cosh (x / 2))) (Ioi 0) ∧
    archIntegral 1 = (∫ x in Ioi (0 : ℝ), (1 - gaussian 1 x) / (2 * sinh (x / 2))) +
      ∫ x in Ioi (0 : ℝ), (1 - gaussian 1 x) / (2 * cosh (x / 2)) :=
  ⟨rfl, integrable_archIntegrand 1 one_pos, integrable_sinh_piece 1 one_pos,
    integrable_cosh_piece 1, archIntegral_split 1 one_pos⟩

/-- Failing case: for the constant function `1` the integral defining `Φ(1)` diverges. -/
theorem not_integrable_exp_half : ¬ Integrable (fun x : ℝ => exp (x / 2)) := by
  intro h
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
    refine Integrable.mono' h.integrableOn aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_one]
    exact Real.one_le_exp (by linarith)
  rw [integrableOn_const_iff] at h1
  simp at h1

end Weber512
