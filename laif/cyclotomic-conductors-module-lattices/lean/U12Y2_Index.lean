import Mathlib
import CycA
import U12A1_Defs

/-!
# Squared covolume of a sublattice of finite index

If `W` is a sublattice of the same rank as `L`, then
`detSq L W = [L : W]^2 · detSq L ⊤`.
-/

open CycA U12A1 Matrix

namespace U12Y2

theorem detSq_index (L : EucLat) (W : Submodule ℤ L.Λ) (hr : rkL L W = rkL L ⊤) :
    detSq L W = (Nat.card (L.Λ ⧸ W) : ℝ) ^ 2 * detSq L ⊤ := by
  set r := Module.finrank ℤ L.Λ with hrdef
  have hrW : Module.finrank ℤ W = r := by
    have := hr; unfold rkL at this; rw [finrank_top] at this; exact this
  let b : Module.Basis (Fin r) ℤ L.Λ := Module.finBasis ℤ L.Λ
  let b' : Module.Basis (Fin r) ℤ W := (Module.finBasis ℤ W).reindex (finCongr hrW)
  have hcard := Submodule.natAbs_det_basis_change b W b'
  let P : Matrix (Fin r) (Fin r) ℤ := b.toMatrix (fun i => (b' i : L.Λ))
  have hP : (b.det (fun i => (b' i : L.Λ))) = P.det := by
    rw [Module.Basis.det_apply]
  let bT : Module.Basis (Fin r) ℤ (⊤ : Submodule ℤ L.Λ) := b.map Submodule.topEquiv.symm
  rw [detSq_eq L W b', detSq_eq L ⊤ bT]
  set Gb : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ((L.B (bT i) (bT j) : ℚ) : ℝ) with hGb
  set Gb' : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ((L.B (b' i) (b' j) : ℚ) : ℝ) with hGb'
  have key : Gb' = (P.map (Int.castRingHom ℝ))ᵀ * Gb * P.map (Int.castRingHom ℝ) := by
    have hexp : ∀ i, (b' i : L.Λ) = ∑ k, P k i • b k := by
      intro i
      have := b.sum_repr (b' i : L.Λ)
      simpa [P, Module.Basis.toMatrix_apply] using this.symm
    ext i j
    simp only [hGb', hGb, Matrix.of_apply]
    rw [hexp i, hexp j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
      zsmul_eq_mul, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
    have hbT : ∀ i, ((bT i : (⊤ : Submodule ℤ L.Λ)) : L.Λ) = b i := fun i => by simp [bT]
    simp only [hbT]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hd : (P.map (Int.castRingHom ℝ)).det = ((P.det : ℤ) : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) P).symm
  rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd, abs_mul, abs_mul]
  have : |((P.det : ℤ) : ℝ)| = (Nat.card (L.Λ ⧸ W) : ℝ) := by
    rw [← hcard]
    have hP' : (b.det (Subtype.val ∘ ⇑b')) = P.det := hP
    rw [hP']
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  ring

/-- The squared covolume as the Gram determinant of any `ℤ`-basis. -/
theorem detSq_eq_gram_det (L : EucLat) (W : Submodule ℤ L.Λ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ W) :
    detSq L W = (((gramMat L (fun i => (b i : L.Λ))).det : ℚ) : ℝ) := by
  rw [detSq_eq L W b]
  have hli : LinearIndependent ℤ (fun i => (b i : L.Λ)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hpos : 0 < (gramMat L (fun i => (b i : L.Λ))).det := (gramMat_posDef L _ hli).det_pos
  have hm : (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)) =
      (gramMat L (fun i => (b i : L.Λ))).map (Rat.castHom ℝ) := by
    ext i j; rfl
  have hd : ((gramMat L (fun i => (b i : L.Λ))).map (Rat.castHom ℝ)).det =
      (((gramMat L (fun i => (b i : L.Λ))).det : ℚ) : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) _).symm
  rw [hm, hd]
  exact abs_of_pos (by exact_mod_cast hpos)

end U12Y2
