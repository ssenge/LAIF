import Mathlib
import U12L19_Latt
import CycA
/-!
# `Z[ζ^(c/d)]` as a module lattice of conductor `d`

With the form of the Setting of `Q(ζ_c)` restricted to `Z[ζ^(c/d)]` and the isometry
`x ↦ ζ^(c/d) x`, the ring `Z[ζ^(c/d)]` is a module lattice of conductor `d` and rank one.
-/

open Polynomial Algebra IntermediateField NumberField

set_option linter.unusedSectionVars false

namespace U12L19

variable {L : Type} [Field L] [CharZero L] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ L]
  [NumberField L] {ζ : L} {d : ℕ}

lemma form_zsmul_left (m : ℤ) (x y : L) : form c L (m • x) y = m * form c L x y := by
  unfold form
  rw [smul_mul_assoc, map_zsmul]
  simp [mul_left_comm]

lemma form_zsmul_right (m : ℤ) (x y : L) : form c L x (m • y) = m * form c L x y := by
  unfold form
  rw [map_zsmul, mul_smul_comm, map_zsmul]
  simp [mul_left_comm]

/-- The form of the Setting restricted to `Z[ζ^(c/d)]`, as a `Z`-bilinear form. -/
noncomputable def RdForm : ↥(Rd c d ζ) →ₗ[ℤ] ↥(Rd c d ζ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun x y => form c L (x : L) (y : L))
    (fun x x' y => by simp [form, add_mul, mul_add, map_add])
    (fun m x y => form_zsmul_left m _ _)
    (fun x y y' => by simp [form, add_mul, mul_add, map_add])
    (fun m x y => form_zsmul_right m _ _)


/-- The Euclidean lattice `Z[ζ^(c/d)]` with the form of the Setting. -/
noncomputable def RdEuc (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) : CycA.EucLat where
  Λ := ↥(Rd c d ζ)
  B := RdForm
  symm := fun x y => form_symm c L _ _
  pos := fun x hx => form_self_pos c L (fun h => hx (Subtype.ext h))
  free := by
    haveI := Fd_numberField hζ hd
    exact Module.Free.of_basis (RdBasis hζ hd)
  fin := by
    haveI := Fd_numberField hζ hd
    exact Module.Finite.of_basis (RdBasis hζ hd)

/-- The primitive root `ζ^(c/d)` as an element of `Z[ζ^(c/d)]`. -/
noncomputable def xiR (ζ : L) (c d : ℕ) : ↥(Rd c d ζ) :=
  ⟨ζ ^ (c / d), Algebra.self_mem_adjoin_singleton ℤ _⟩

lemma xi_pow_c (hζ : IsPrimitiveRoot ζ c) : (ζ ^ (c / d)) ^ c = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

lemma form_mul_xi (hζ : IsPrimitiveRoot ζ c) (x y : L) :
    form c L (ζ ^ (c / d) * x) (ζ ^ (c / d) * y) = form c L x y := by
  unfold form
  have h1 : cj c L (ζ ^ (c / d) * y) = (ζ ^ (c / d))⁻¹ * cj c L y := by
    rw [map_mul, cj_root c L (xi_pow_c hζ)]
  have hne : ζ ^ (c / d) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne c))
  rw [h1]
  congr 2
  field_simp

lemma iso_aux (hζ : IsPrimitiveRoot ζ c) (x y : ↥(Rd c d ζ)) :
    RdForm (c := c) (d := d) (ζ := ζ) ((xiR ζ c d * x : ↥(Rd c d ζ))) ((xiR ζ c d * y : ↥(Rd c d ζ))) =
      RdForm (c := c) (d := d) (ζ := ζ) x y := by
  show form c L (((xiR ζ c d * x : ↥(Rd c d ζ))) : L) (((xiR ζ c d * y : ↥(Rd c d ζ))) : L) =
    form c L (x : L) (y : L)
  exact form_mul_xi hζ _ _

/-- `Z[ζ^(c/d)]` is a module lattice of conductor `d` and rank one, with the isometry multiplication
by `ζ^(c/d)`. -/
noncomputable def RdMod (hζ : IsPrimitiveRoot ζ c) (hd : d ∣ c) : CycA.ModLat (RdEuc hζ hd) d 1 where
  ζ := LinearMap.mulLeft ℤ (xiR ζ c d)
  iso := fun x y => iso_aux hζ x y
  root := by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne c))
    have h0 : aeval (xiR ζ c d) (cyclotomic d ℤ) = 0 := by
      apply Subtype.ext
      have := Polynomial.aeval_algHom_apply (Rd c d ζ).val (xiR ζ c d) (cyclotomic d ℤ)
      rw [Subalgebra.coe_zero]
      refine this.symm.trans ?_
      have hr := (isPrimitiveRoot_sub hζ hd).isRoot_cyclotomic hdpos
      simp only [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hr
    have h1 := Polynomial.aeval_algHom_apply (Algebra.lmul ℤ ↥(Rd c d ζ)) (xiR ζ c d)
      (cyclotomic d ℤ)
    rw [h0, map_zero] at h1
    exact h1
  rank := by
    show Module.finrank ℤ ↥(Rd c d ζ) = 1 * d.totient
    rw [one_mul]; exact finrank_Rd hζ hd

end U12L19
