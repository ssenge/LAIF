import Mathlib
import U12L19_Latt
/-!
# The normalized determinant of `Z[ζ^(c/d)]` for every `Z`-basis

The Gram determinant of any `Z`-basis of `Z[ζ^(c/d)]` for the form of the Setting of `Q(ζ_c)` is
`|Δ_{Q(ζ_d)}| / φ(d)^φ(d)`, so the normalized determinant of the lattice is `ν_d`.
-/

open Polynomial Algebra IntermediateField NumberField

set_option linter.unusedSectionVars false

namespace U12L19

variable {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ L]
  {ζ : L} {d : ℕ}

theorem det_gram_Rd_basis (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ ↥(Rd c d ζ)) :
    (gram c L (fun i => ((b i : ↥(Rd c d ζ)) : L))).det =
      |(haveI := Fd_numberField hζ hd; NumberField.discr (Fd c d ζ) : ℚ)| /
        (d.totient : ℚ) ^ d.totient := by
  haveI := Fd_numberField hζ hd
  haveI := IsCyclotomicExtension.numberField {c} ℚ L
  haveI := neZero_of_dvd hd
  haveI := Fd_isCyclotomic hζ hd
  let b' : Module.Basis ι ℤ (𝓞 (Fd c d ζ)) := b.map (eqRd hζ hd).symm.toLinearEquiv
  have hcard : Fintype.card ι = Module.finrank ℚ (Fd c d ζ) := by
    rw [← Module.finrank_eq_card_basis b, finrank_Rd hζ hd, finrank_Fd hζ hd]
  have hel : ∀ i, ((b i : ↥(Rd c d ζ)) : L) = (((b' i : 𝓞 (Fd c d ζ)) : Fd c d ζ) : L) := by
    intro i
    have : (eqRd hζ hd) (b' i) = b i := by
      simp [b']
    rw [← this]; rfl
  have hmat : gram c L (fun i => ((b i : ↥(Rd c d ζ)) : L)) =
      gram d (Fd c d ζ) (fun i => ((b' i : 𝓞 (Fd c d ζ)) : Fd c d ζ)) := by
    ext i j
    unfold gram
    simp only [Matrix.of_apply]
    rw [hel i, hel j]
    exact form_restrict (c := c) (d := d) (Fd c d ζ) _ _
  rw [hmat, det_gram d (Fd c d ζ) _ hcard]
  have h1 : Algebra.discr ℚ (fun i => ((b' i : 𝓞 (Fd c d ζ)) : Fd c d ζ)) =
      (NumberField.discr (Fd c d ζ) : ℚ) := by
    have h2 : Algebra.discr ℚ (b'.localizationLocalization ℚ (nonZeroDivisors ℤ) (Fd c d ζ)) =
        algebraMap ℤ ℚ (Algebra.discr ℤ b') :=
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (Fd c d ζ) b'
    rw [← NumberField.discr_eq_discr (Fd c d ζ) b']
    have h3 : (fun i => ((b' i : 𝓞 (Fd c d ζ)) : Fd c d ζ)) =
        ⇑(b'.localizationLocalization ℚ (nonZeroDivisors ℤ) (Fd c d ζ)) := by
      ext i; simp
    rw [h3, h2]; simp
  rw [h1, ← finrank_Fd hζ hd]


/-- For every `Z`-basis `b` of `Z[ζ^(c/d)]`, the normalized determinant of the lattice with the form of
the Setting of `Q(ζ_c)` is `ν_d`. -/
theorem nd_Rd_any (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ ↥(Rd c d ζ)) :
    ndOfGram (Module.finrank ℤ ↥(Rd c d ζ))
      (((gram c L (fun i => ((b i : ↥(Rd c d ζ)) : L))).det : ℚ) : ℝ) = CycC.nu d := by
  haveI := Fd_numberField hζ hd
  haveI := neZero_of_dvd hd
  haveI := Fd_isCyclotomic hζ hd
  rw [det_gram_Rd_basis hζ hd b, finrank_Rd hζ hd]
  have h := ndOfGram_eq (K := Fd c d ζ) d.totient (finrank_Fd hζ hd).symm
  rw [← nuField_eq_nu d (Fd c d ζ), ← h]
  congr 1
  push_cast
  simp

end U12L19
