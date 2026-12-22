import U13W2_Grh

open NumberField

noncomputable section
namespace Weber512

/-- [2, end of the proof of Theorem 2.2]: for `K = ℚ(ζ_512 + ζ_512⁻¹)`, class number below 147
implies class number 1 (rank corollary of its reference [4]). Needs source read. -/
def Rank147 : Prop := classNumber realSubfield < 147 → classNumber realSubfield = 1

/-- [2, Corollary 2.4] with the relative class number: `h(ℚ(ζ_512)) = h(K) * N`, where `N` is the
relative class number. Needs source read. -/
def RelativeClassNumber512 : Prop :=
  classNumber (CyclotomicField 512 ℚ) = classNumber realSubfield * N

/-- The class numbers follow from the named pieces. -/
theorem class_numbers_assembled
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation) (hEF : GaussianExplicitFormula)
    (hCFT : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hp : PrincipalPrimes512)
    (hR : Rank147) (hRel : RelativeClassNumber512) :
    classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N := by
  have h1 : classNumber realSubfield = 1 :=
    hR (corollaryE hERH hFE hEF hCFT hD hsp discriminant512 hp)
  exact ⟨h1, by rw [hRel, h1, one_mul]⟩

theorem weber_assembled
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation) (hEF : GaussianExplicitFormula)
    (hCFT : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hp : PrincipalPrimes512)
    (hR : Rank147) (hRel : RelativeClassNumber512)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    IsTotallyReal realSubfield ∧ Module.finrank ℚ realSubfield = 128 ∧ Module.finrank ℚ CycField = 256 ∧
      classNumber realSubfield = 1 ∧ classNumber CycField = N ∧
      Nonempty (Rq ≃+* 𝓞 CycField) ∧ Subgroup.closure quotGens = ⊤ :=
  weber_main hERH hFE hCFT
    (conditional_of_conclusion
      (class_numbers_assembled hERH hFE hEF hCFT hD hsp hp hR hRel)) hW1 hW2

/-- The former conglomerate premise is a theorem of the named pieces. -/
theorem conditionalTR_of_assembled :
    GaussianExplicitFormula → HilbertClassFieldExists realSubfield →
    HilbertClassFieldData realSubfield → PrincipalSplitting realSubfield →
    PrincipalPrimes512 → Rank147 → RelativeClassNumber512 →
    ConditionalClassNumbersTotallyReal := by
  intro hEF hCFT hD hsp hp hR hRel hG
  have h1 : classNumber realSubfield = 1 :=
    hR (corollaryE_grh hG hEF hCFT hD hsp discriminant512 hp)
  exact ⟨h1, by rw [hRel, h1, one_mul]⟩

/-- Non-vacuity: each new hypothesis follows from the conclusion. -/
theorem rank147_of_conclusion
    (hC : classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N) : Rank147 :=
  fun _ => hC.1

theorem relativeClassNumber512_of_conclusion
    (hC : classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N) :
    RelativeClassNumber512 := by
  unfold RelativeClassNumber512
  rw [hC.2, hC.1, one_mul]

/-- The implication defining `Rank147` is not a tautology. -/
theorem rank147_implication_not_tautology : ∀ h : ℕ, h < 147 → h ≠ 1 → ¬ (h < 147 → h = 1) :=
  fun _ hlt hne hi => hne (hi hlt)

/-- A wrong relative class number is inconsistent with the conclusion. -/
theorem relative_wrong_N :
    classNumber realSubfield = 1 → classNumber (CyclotomicField 512 ℚ) = N →
      ¬ (classNumber (CyclotomicField 512 ℚ) = classNumber realSubfield * (N + 1)) := by
  intro h1 h2 h
  rw [h2, h1] at h
  omega

end Weber512
