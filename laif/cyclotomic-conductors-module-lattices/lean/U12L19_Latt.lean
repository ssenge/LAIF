import Mathlib
import U12L19_Basic
import U12L19_Deg
import U12L19_Norm
import U12L19_Gram
import U12L19_Nd
import U12L19_Nu
/-!
# The lattice `Z[ζ^(c/d)]` inside `Z[ζ]`

`Z[ζ^(c/d)]` is the image of the ring of integers of `Q(ζ^(c/d))`. It has a `Z`-basis of
`φ(d)` elements, and the form of the Setting of `Q(ζ_c)` restricted to it is the form of the Setting
of `Q(ζ_d)`.
-/

open Polynomial Algebra IntermediateField NumberField

set_option linter.unusedSectionVars false

namespace U12L19

variable {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ L]
  {ζ : L} {d : ℕ}

theorem Fd_numberField (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) : NumberField (Fd c d ζ) := by
  have := neZero_of_dvd hd
  have := Fd_isCyclotomic hζ hd
  exact IsCyclotomicExtension.numberField {d} ℚ _

/-- The form of the Setting of `Q(ζ^(c/d))`, a cyclotomic field of conductor `d`. -/
noncomputable def Fform (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) (x y : Fd c d ζ) : ℚ :=
  haveI := neZero_of_dvd hd
  haveI := Fd_isCyclotomic hζ hd
  haveI := Fd_numberField hζ hd
  form d (Fd c d ζ) x y

/-- The embedding of the ring of integers of `Q(ζ^(c/d))` into `L`. -/
noncomputable def toL (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    haveI := Fd_numberField hζ hd
    𝓞 (Fd c d ζ) →ₐ[ℤ] L :=
  haveI := Fd_numberField hζ hd
  ((Fd c d ζ).val.restrictScalars ℤ).comp (IsScalarTower.toAlgHom ℤ (𝓞 (Fd c d ζ)) (Fd c d ζ))

theorem toL_injective (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    Function.Injective (toL hζ hd) := by
  haveI := Fd_numberField hζ hd
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact hxy

theorem range_toL (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    (toL hζ hd).range = Rd c d ζ := by
  haveI := Fd_numberField hζ hd
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine mem_Rd_of_integral_of_mem_Fd hζ hd ?_ ?_
    · have h := y.2
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := Fd c d ζ) (B := L)).2 h
    · exact (y : Fd c d ζ).2
  · unfold Rd
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hint : IsIntegral ℤ (ζ ^ (c / d)) :=
      (hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne c))).pow _
    have hmem : ζ ^ (c / d) ∈ Fd c d ζ := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hint' : IsIntegral ℤ (⟨ζ ^ (c / d), hmem⟩ : Fd c d ζ) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := Fd c d ζ) (B := L)).1 hint
    exact ⟨⟨_, hint'⟩, rfl⟩


/-- `Z[ζ^(c/d)]` is isomorphic to the ring of integers of `Q(ζ^(c/d))`. -/
noncomputable def eqRd (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    haveI := Fd_numberField hζ hd
    𝓞 (Fd c d ζ) ≃ₐ[ℤ] ↥(Rd c d ζ) :=
  (AlgEquiv.ofInjective (toL hζ hd) (toL_injective hζ hd)).trans
    (Subalgebra.equivOfEq _ _ (range_toL hζ hd))

theorem coe_eqRd (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) (x : 𝓞 (Fd c d ζ)) :
    (((eqRd hζ hd) x : ↥(Rd c d ζ)) : L) = ((x : Fd c d ζ) : L) := rfl

/-- A `Z`-basis of `Z[ζ^(c/d)]`. -/
noncomputable def RdBasis (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    haveI := Fd_numberField hζ hd
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 (Fd c d ζ))) ℤ ↥(Rd c d ζ) :=
  haveI := Fd_numberField hζ hd
  (RingOfIntegers.basis (Fd c d ζ)).map (eqRd hζ hd).toLinearEquiv

theorem finrank_Rd (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    Module.finrank ℤ ↥(Rd c d ζ) = d.totient := by
  haveI := Fd_numberField hζ hd
  rw [← LinearEquiv.finrank_eq (eqRd hζ hd).toLinearEquiv, RingOfIntegers.rank,
    finrank_Fd hζ hd]


/-- The normalized determinant of `Z[ζ^(c/d)]` with the form of the Setting of `Q(ζ_c)` is `ν_d`. -/
theorem nd_Rd (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    haveI := Fd_numberField hζ hd
    ndOfGram (Module.finrank ℤ ↥(Rd c d ζ))
      (((gram c L (fun i => (((RdBasis hζ hd i : ↥(Rd c d ζ))) : L))).det : ℚ) : ℝ) = CycC.nu d := by
  haveI := Fd_numberField hζ hd
  haveI := IsCyclotomicExtension.numberField {c} ℚ L
  haveI := neZero_of_dvd hd
  haveI := Fd_isCyclotomic hζ hd
  have hmat : gram c L (fun i => (((RdBasis hζ hd i : ↥(Rd c d ζ))) : L)) =
      gram d (Fd c d ζ) (integralBasis (Fd c d ζ)) := by
    ext i j
    unfold gram
    simp only [Matrix.of_apply]
    have hb : ∀ i, (((RdBasis hζ hd i : ↥(Rd c d ζ))) : L) = ((integralBasis (Fd c d ζ) i : Fd c d ζ) : L) := by
      intro i
      rw [integralBasis_apply]
      simp only [RdBasis, Module.Basis.map_apply]
      rfl
    rw [hb i, hb j]
    exact form_restrict (c := c) (d := d) (Fd c d ζ) _ _
  rw [hmat, finrank_Rd hζ hd, ← IsCyclotomicExtension.Rat.finrank d (Fd c d ζ)]
  rw [nd_integralBasis d (Fd c d ζ)]
  exact nuField_eq_nu d _


/-- The Gram determinant of the basis `RdBasis` of `Z[ζ^(c/d)]` for the form of the Setting of `Q(ζ_c)`. -/
noncomputable def RdGramDet (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) : ℚ :=
  haveI := Fd_numberField hζ hd
  (gram c L (fun j => (((RdBasis hζ hd j : ↥(Rd c d ζ))) : L))).det

theorem nd_RdGramDet (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) :
    ndOfGram (Module.finrank ℤ ↥(Rd c d ζ)) ((RdGramDet hζ hd : ℚ) : ℝ) = CycC.nu d :=
  nd_Rd hζ hd

end U12L19
