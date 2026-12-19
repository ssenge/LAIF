import Mathlib
import CycA
import U12L19_Norm
import U12L19_Gram
import U12Y2_Ring
import U12Y2_Gram
import U12Y2_Ntru

/-!
# The Gram determinant of the orbit `ζ^i z` of a vector of `ℤ[ζ]^2`

For `z = (f, g)` and `u = f f̄ + g ḡ`, the squared covolume of the submodule `R z` of `ℤ[ζ]^2` is
`Nm(u)` times the squared covolume of `ℤ[ζ]`.
-/

open CycA U12A1 Polynomial U12L19 Matrix

set_option linter.unusedSectionVars false

namespace U12Y2

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)
include hζ

theorem coe_xi_pow (i : ℕ) : (((xiR ζ c c) ^ i : ↥(Rd c c ζ)) : K) = ζ ^ i := by
  have : ((xiR ζ c c : ↥(Rd c c ζ)) : K) = ζ := by
    simp [xiR, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne c))]
  simp [this]

theorem Msq_zeta_pow (i : ℕ) (x : (Rsq hζ).Λ) :
    ((Msq hζ).ζ ^ i) x = (((RMod hζ).ζ ^ i) x.1, ((RMod hζ).ζ ^ i) x.2) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
    rfl

/-- A vector of `ℤ[ζ]` as an element of the field. -/
noncomputable def cK (x : (REuc hζ).Λ) : K := ((toR hζ x : ↥(Rd c c ζ)) : K)

/-- The vector `u = f f̄ + g ḡ` of the field attached to `z = (f, g)`. -/
noncomputable def uOf (z : (Rsq hζ).Λ) : K :=
  cK hζ z.1 * cj c K (cK hζ z.1) + cK hζ z.2 * cj c K (cK hζ z.2)

theorem gram_entry (z : (Rsq hζ).Λ) (i j : ℕ) :
    (Rsq hζ).B (((Msq hζ).ζ ^ i) z) (((Msq hζ).ζ ^ j) z) =
      form c K (uOf hζ z * ζ ^ i) (ζ ^ j) := by
  rw [Msq_zeta_pow, Msq_zeta_pow]
  have e1 : ∀ (k : ℕ) (x : (REuc hζ).Λ),
      cK hζ (((RMod hζ).ζ ^ k) x) = ζ ^ k * cK hζ x := by
    intro k x
    unfold cK
    rw [RMod_zeta_pow hζ k x]
    show ((((xiR ζ c c) ^ k * toR hζ x : ↥(Rd c c ζ))) : K) = _
    rw [Subalgebra.coe_mul, coe_xi_pow hζ]
  have hB : ∀ x y : (Rsq hζ).Λ, (Rsq hζ).B x y =
      form c K (cK hζ x.1) (cK hζ y.1) + form c K (cK hζ x.2) (cK hζ y.2) := fun _ _ => rfl
  rw [hB]
  simp only [e1, uOf]
  unfold form
  simp only [map_mul]
  rw [← mul_add, ← map_add]
  congr 2
  ring

theorem detSq_REuc_eq : detSq (REuc hζ) ⊤ =
    (((Matrix.of fun (i j : Fin (Nat.totient c)) =>
      form c K (ζ ^ (i : ℕ)) (ζ ^ (j : ℕ))).det : ℚ) : ℝ) := by
  rw [detSq_eq_gram_det (REuc hζ) ⊤ ((xiB hζ).map
    (Submodule.topEquiv (R := ℤ) (M := (REuc hζ).Λ)).symm)]
  congr 2
  ext i j
  show form c K ((xiB hζ i : ↥(Rd c c ζ)) : K) ((xiB hζ j : ↥(Rd c c ζ)) : K) = _
  rw [xiB_apply, xiB_apply, coe_xi_pow hζ, coe_xi_pow hζ]
  rfl

/-- The squared covolume of `R z ⊆ ℤ[ζ]^2` is `Nm(f f̄ + g ḡ)` times that of `ℤ[ζ]`. -/
theorem detSq_Rz {z : (Rsq hζ).Λ} (hz : z ≠ 0) :
    detSq (Rsq hζ) (Rz (Msq hζ) z) =
      ((Algebra.norm ℚ (uOf hζ z) : ℚ) : ℝ) * detSq (REuc hζ) ⊤ := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  let v : Fin (Nat.totient c) → (Rsq hζ).Λ := fun i => ((Msq hζ).ζ ^ (i : ℕ)) z
  have hspan := Rz_eq_span (Msq hζ) z
  have hli : LinearIndependent ℤ v := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have h1 := finrank_Rz_eq (Msq hζ) hc hz
    rw [hspan] at h1
    exact h1.symm
  rw [hspan, detSq_eq_gram_det (Rsq hζ) _ (Module.Basis.span hli), detSq_REuc_eq hζ,
    ← Rat.cast_mul, ← det_form_mul hζ (uOf hζ z), ← Rat.coe_castHom, RingHom.map_det]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Module.Basis.span_apply, gramMat, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Rat.coe_castHom]
  exact congrArg (fun q : ℚ => (q : ℝ)) (gram_entry hζ z i j)

end U12Y2
