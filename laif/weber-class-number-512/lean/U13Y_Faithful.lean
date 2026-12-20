import Row.Final

/-!
# Forms of the conditional class number statement of [2]

The source statements are [2, Theorem 2.2] ("Under the assumption of the generalized Riemann
hypothesis, the class number of the real cyclotomic field `ℚ(ζ_512 + ζ_512⁻¹)` is 1") and
[2, Corollary 2.4] ("Under the generalized Riemann hypothesis, the class number of the cyclotomic
field `ℚ(ζ_512)` is `N`").  Three forms of the hypothesis are compared:

* `ConditionalClassNumbersFaithful`: the Riemann hypothesis for the Dedekind zeta function of every
  number field implies the conclusion (the wording of the source);
* `ConditionalClassNumbersTotallyReal`: the Riemann hypothesis for every totally real field
  implies the conclusion (the proof of [2, Theorem 2.2] applies it to the totally real Hilbert
  class field only);
* `ConditionalClassNumbers`: the Riemann hypothesis for the zeta function of the wide Hilbert
  class field of `ℚ(ζ_512 + ζ_512⁻¹)` alone implies the conclusion.

`ConditionalClassNumbers` implies `ConditionalClassNumbersTotallyReal`
(`totallyReal_of_conditional`), which implies `ConditionalClassNumbersFaithful`
(`faithful_of_totallyReal`); the converse implications are not provable.
-/

open NumberField

namespace Weber512

/-- The Riemann hypothesis for the Dedekind zeta function of every number field. -/
def GRHAllFields : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], GRH k

/-- [2, Theorem 2.2 and Corollary 2.4], in the wording of the source: under the generalized
Riemann hypothesis the class number of `ℚ(ζ_512 + ζ_512⁻¹)` is 1 and the class number of
`ℚ(ζ_512)` is `N`. -/
def ConditionalClassNumbersFaithful : Prop :=
  GRHAllFields → classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N

/-- The conclusion of [2, Theorem 2.2 and Corollary 2.4] from the Riemann hypothesis for the
Dedekind zeta function of every totally real number field. -/
def ConditionalClassNumbersTotallyReal : Prop :=
  (∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], GRH k) →
    classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N

/-- The Riemann hypothesis for every totally real field gives the Riemann hypothesis for the
wide Hilbert class field, so the form for the Hilbert class field implies the form for totally
real fields. -/
theorem totallyReal_of_conditional (hCFT : HilbertClassFieldExists realSubfield)
    (h : ConditionalClassNumbers) : ConditionalClassNumbersTotallyReal := by
  intro hg
  obtain ⟨H, _, _, _, hH⟩ := hCFT
  have : IsTotallyReal H := hH.1.2.2.2
  exact h H hH (hg H)

/-- The form for totally real fields implies the wording of the source. -/
theorem faithful_of_totallyReal (h : ConditionalClassNumbersTotallyReal) :
    ConditionalClassNumbersFaithful := by
  intro hg
  apply h
  intro k _ _ _
  exact hg k

/-- The conclusion alone implies the form for the Hilbert class field. -/
theorem conditional_of_conclusion
    (hC : classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N) :
    ConditionalClassNumbers := by
  intro H _ _ _ _ _
  exact hC

/-- The class numbers from the extended Riemann hypothesis for totally real fields and the
form of [2] for totally real fields. -/
theorem weber_class_number_512_tr (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (h : ConditionalClassNumbersTotallyReal) :
    classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N := by
  apply h
  intro k _ _ _
  exact grh_of_erh hERH hFE k

/-- The class numbers from the Riemann hypothesis for every number field and the wording of
the source. -/
theorem weber_class_number_512_faithful (hGRH : GRHAllFields)
    (h : ConditionalClassNumbersFaithful) :
    classNumber realSubfield = 1 ∧ classNumber (CyclotomicField 512 ℚ) = N :=
  h hGRH

/-- Combined statement of `weber_main`, with the form of [2] for totally real fields in place of
the form for the Hilbert class field. -/
theorem weber_main_tr
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hMiller : ConditionalClassNumbersTotallyReal)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    IsTotallyReal realSubfield ∧ Module.finrank ℚ realSubfield = 128 ∧
      Module.finrank ℚ CycField = 256 ∧
      classNumber realSubfield = 1 ∧ classNumber CycField = N ∧
      Nonempty (Rq ≃+* 𝓞 CycField) ∧ Subgroup.closure quotGens = ⊤ :=
  weber_main hERH hFE hCFT
    (conditional_of_conclusion (weber_class_number_512_tr hERH hFE hMiller)) hW1 hW2

/-- Combined statement of `weber_main` from the Riemann hypothesis for every number field and
the wording of the source. -/
theorem weber_main_faithful
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hGRH : GRHAllFields)
    (hMiller : ConditionalClassNumbersFaithful)
    (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    IsTotallyReal realSubfield ∧ Module.finrank ℚ realSubfield = 128 ∧
      Module.finrank ℚ CycField = 256 ∧
      classNumber realSubfield = 1 ∧ classNumber CycField = N ∧
      Nonempty (Rq ≃+* 𝓞 CycField) ∧ Subgroup.closure quotGens = ⊤ :=
  weber_main hERH hFE hCFT (conditional_of_conclusion (weber_class_number_512_faithful hGRH hMiller))
    hW1 hW2

end Weber512
