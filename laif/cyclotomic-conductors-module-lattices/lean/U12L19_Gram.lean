import Mathlib
import U12L19_Norm
/-!
# Gram determinant of the form of the Setting

For a family `b` of `N = [K : Q]` elements of a cyclotomic field `K`, the determinant of the Gram
matrix `(⟨b_i, b_j⟩)` of the form of the Setting equals `|disc b| / N^N`. For a `Z`-basis of the ring
of integers this is `|Δ_K| / N^N`, so the normalized determinant of the lattice is
`(|Δ_K| / N^N)^(1/(2N)) = (rd_K / N)^(1/2)`.
-/

open Polynomial Algebra IntermediateField Matrix

set_option linter.unusedSectionVars false

namespace U12L19

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K]
  [NumberField K]

/-- The Gram matrix of a family for the form of the Setting. -/
noncomputable def gram {ι : Type*} (b : ι → K) : Matrix ι ι ℚ := Matrix.of fun i j => form n K (b i) (b j)

theorem det_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → K)
    (hι : Fintype.card ι = Module.finrank ℚ K) :
    (gram n K b).det = |Algebra.discr ℚ b| / (Module.finrank ℚ K : ℚ) ^ Module.finrank ℚ K := by
  have e : ι ≃ (K →ₐ[ℚ] ℂ) := by
    refine Fintype.equivOfCardEq ?_
    rw [hι, AlgHom.card]
  set M := embeddingsMatrixReindex ℚ ℂ b e with hM
  have hMe : ∀ i j, M i j = (e j) (b i) := fun i j => by
    simp [hM, embeddingsMatrixReindex, embeddingsMatrix]
  have hG : (gram n K b).map (algebraMap ℚ ℂ) =
      (1 / (Module.finrank ℚ K : ℂ)) • (M * M.conjTranspose) := by
    ext i k
    simp only [gram, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, hMe]
    rw [show (algebraMap ℚ ℂ) (form n K (b i) (b k)) = ((form n K (b i) (b k) : ℚ) : ℂ) from rfl,
      form_cast]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun τ => by simp)
  have hdet : algebraMap ℚ ℂ (gram n K b).det =
      (1 / (Module.finrank ℚ K : ℂ)) ^ Fintype.card ι * (M.det * star M.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hG, Matrix.det_smul, Matrix.det_mul,
      Matrix.det_conjTranspose]
  have hd2 : M.det ^ 2 = algebraMap ℚ ℂ (Algebra.discr ℚ b) :=
    (discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e).symm
  have h1 : ‖M.det‖ ^ 2 = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    rw [← norm_pow, hd2]; simp
  have h2 : M.det * star M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm : M.det * star M.det = ((|Algebra.discr ℚ b| : ℚ) : ℂ) := by
    rw [h2, h1, ← Rat.cast_abs, Complex.ofReal_ratCast]
  apply (algebraMap ℚ ℂ).injective
  rw [hdet, hnorm, hι]
  have hN : (Module.finrank ℚ K : ℂ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  push_cast
  rw [one_div, inv_pow, mul_comm]
  exact (div_eq_mul_inv _ _).symm

end U12L19
