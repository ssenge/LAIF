import Mathlib
import CycA
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Gram determinants of sublattices of a Euclidean lattice.

For a sublattice `N` of a Euclidean lattice `L` and a `ℤ`-basis `b` of `N`, the Gram matrix
`(B(b i, b j))` has a determinant that does not depend on the basis and is unchanged by
isometries of `L`.
-/
open CycA Matrix

namespace U12T1

variable {L : EucLat}

/-- Gram matrix of a family of vectors of `L`. -/
noncomputable def gramMat {ι : Type*} (L : EucLat) (v : ι → L.Λ) : Matrix ι ι ℚ :=
  Matrix.of fun i j => L.B (v i) (v j)

/-- Gram matrix of a basis of a sublattice. -/
noncomputable def gramB {ι : Type*} (L : EucLat) (N : Submodule ℤ L.Λ) (b : Module.Basis ι ℤ N) : Matrix ι ι ℚ :=
  gramMat L (fun i => (b i : L.Λ))

/-- Change of basis: the Gram matrix of `b'` is `Pᵀ G P` with `P` the integer change of basis. -/
theorem gramB_change {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Submodule ℤ L.Λ)
    (b b' : Module.Basis ι ℤ N) :
    gramB L N b' = ((b.toMatrix b').map (Int.castRingHom ℚ))ᵀ * gramB L N b *
      (b.toMatrix b').map (Int.castRingHom ℚ) := by
  have key : ∀ i, (b' i : L.Λ) = ∑ k, (b.toMatrix b' k i) • (b k : L.Λ) := by
    intro i
    have h := congrArg (fun y : N => (y : L.Λ)) (b.sum_repr (b' i))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simp only [Module.Basis.toMatrix_apply]
    exact h.symm
  ext i j
  simp only [gramB, gramMat, Matrix.of_apply]
  rw [key i, key j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast]
  simp only [zsmul_eq_mul, Finset.mul_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The Gram determinant does not depend on the basis. -/
theorem det_gramB_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (N : Submodule ℤ L.Λ) (b : Module.Basis ι ℤ N) (b' : Module.Basis κ ℤ N) :
    (gramB L N b).det = (gramB L N b').det := by
  classical
  let e : ι ≃ κ := b.indexEquiv b'
  set b'' : Module.Basis ι ℤ N := b'.reindex e.symm with hb''
  have h1 : gramB L N b'' = (gramB L N b').submatrix e e := by
    ext i j; simp [gramB, gramMat, hb'']
  have h2 : (gramB L N b').det = (gramB L N b'').det := by
    rw [h1, Matrix.det_submatrix_equiv_self]
  rw [h2, gramB_change N b b'', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hb : b.toMatrix b'' = b.toMatrix b'' := rfl
  have hP : (b.toMatrix b'').det * (b''.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have hsq : ((b.toMatrix b'').det) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hP with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have : (((b.toMatrix b'').map (Int.castRingHom ℚ)).det) = ((b.toMatrix b'').det : ℚ) := by
    exact (RingHom.map_det (Int.castRingHom ℚ) (b.toMatrix b'')).symm
  simp only [Matrix.det_transpose, this]
  have hq : (((b.toMatrix b'').det : ℚ)) ^ 2 = 1 := by exact_mod_cast hsq
  have e3 : ((b.toMatrix b'').det : ℚ) * (gramB L N b).det * ((b.toMatrix b'').det : ℚ)
      = ((b.toMatrix b'').det : ℚ) ^ 2 * (gramB L N b).det := by ring
  rw [e3, hq, one_mul]

/-- Gram determinant of a sublattice (the squared covolume). -/
noncomputable def gramDet (L : EucLat) (N : Submodule ℤ L.Λ) : ℚ :=
  (gramB L N (Module.finBasis ℤ N)).det

theorem gramDet_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Submodule ℤ L.Λ)
    (b : Module.Basis ι ℤ N) : gramDet L N = (gramB L N b).det :=
  det_gramB_eq N _ b

/-- Isometries preserve Gram determinants. -/
theorem gramDet_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
    (N : Submodule ℤ L.Λ) : gramDet L (N.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = gramDet L N := by
  classical
  let b := Module.finBasis ℤ N
  let e : N ≃ₗ[ℤ] N.map (φ : L.Λ →ₗ[ℤ] L.Λ) := φ.submoduleMap N
  rw [gramDet_eq _ (b.map e), gramDet]
  congr 1
  ext i j
  simp [gramB, gramMat, b, e, hφ, LinearEquiv.submoduleMap_apply]

theorem finrank_map (φ : L.Λ ≃ₗ[ℤ] L.Λ) (N : Submodule ℤ L.Λ) :
    Module.finrank ℤ (N.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = Module.finrank ℤ N :=
  (φ.submoduleMap N).finrank_eq.symm

end U12T1
