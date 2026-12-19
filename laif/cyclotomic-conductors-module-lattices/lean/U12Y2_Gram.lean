import Mathlib
import CycA
import U12L19_Norm
import U12L19_Gram
import U12Y2_Ring

/-!
# The Gram determinant of the orbit of a vector

For `u` in a cyclotomic field the matrix `(⟨u ζ^i, ζ^j⟩)` is the Gram matrix of the power basis
times the matrix of multiplication by `u`; its determinant is `Nm(u)` times that of the power basis.
-/

open CycA U12A1 Polynomial U12L19 Matrix

set_option linter.unusedSectionVars false

namespace U12Y2

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)
include hζ

theorem powerBasis_dim_eq : (hζ.powerBasis ℚ).dim = Nat.totient c := by
  rw [IsPrimitiveRoot.powerBasis_dim, ← (hζ.minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne c)))), natDegree_cyclotomic]

/-- The `ℚ`-basis `ζ^i` of `K`. -/
noncomputable def bK : Module.Basis (Fin (Nat.totient c)) ℚ K :=
  (hζ.powerBasis ℚ).basis.reindex (finCongr (powerBasis_dim_eq hζ))

theorem bK_apply (i : Fin (Nat.totient c)) : bK hζ i = ζ ^ (i : ℕ) := by
  simp [bK, PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen]

omit hζ in
theorem form_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℚ) (x : ι → K) (y : K) :
    form c K (∑ i ∈ s, a i • x i) y = ∑ i ∈ s, a i * form c K (x i) y := by
  unfold form
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  ring

theorem det_form_mul (u : K) :
    (Matrix.of fun (i j : Fin (Nat.totient c)) => form c K (u * ζ ^ (i : ℕ)) (ζ ^ (j : ℕ))).det =
      Algebra.norm ℚ u *
        (Matrix.of fun (i j : Fin (Nat.totient c)) => form c K (ζ ^ (i : ℕ)) (ζ ^ (j : ℕ))).det := by
  set T := Algebra.leftMulMatrix (bK hζ) u with hT
  have key : (Matrix.of fun (i j : Fin (Nat.totient c)) =>
      form c K (u * ζ ^ (i : ℕ)) (ζ ^ (j : ℕ))) =
      Tᵀ * (Matrix.of fun (i j : Fin (Nat.totient c)) => form c K (ζ ^ (i : ℕ)) (ζ ^ (j : ℕ))) := by
    ext j k
    have hs : u * ζ ^ (j : ℕ) = ∑ i, T i j • (ζ ^ (i : ℕ)) := by
      have := (bK hζ).sum_repr (u * bK hζ j)
      rw [bK_apply] at this
      simp only [bK_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT, Algebra.leftMulMatrix_eq_repr_mul, bK_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hs, form_sum_smul]
  rw [key, Matrix.det_mul, Matrix.det_transpose, hT, ← Algebra.norm_eq_matrix_det]

end U12Y2
