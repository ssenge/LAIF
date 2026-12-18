import Mathlib
import U11G_Model
import U11G_Main
import U11F_Model

/-!
# Two coordinate models of the slot space

`U11G.ES n N` is the orthogonal sum `R^n ⊕ R^N` and `U11F.Esp n N` is `R^(n+N)`.  The reindexing
by `finSumFinEquiv` is a linear isometry; the Frobenius norms, columns and the bounds on
columns correspond under it.
-/

open scoped RealInnerProductSpace

namespace U11AD

variable {n N : ℕ}

/-- The reindexing isometry `R^n ⊕ R^N ≃ R^(n+N)`. -/
noncomputable def esIso (n N : ℕ) : U11G.ES n N ≃ₗᵢ[ℝ] U11F.Esp n N :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin n ⊕ Fin N => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- The Frobenius norm squared of a map `W : H → R^n` is the sum of `‖W b_j‖²` over any
orthonormal basis `b` of the domain. -/
theorem frobG_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (U11G.ES n N))
    (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    U11G.frob W ^ 2 = ∑ j, ‖W (b j)‖ ^ 2 := by
  rw [U11G.frob_sq]
  have h1 : ∀ i : Fin n, ‖ContinuousLinearMap.adjoint W ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖ ^ 2
      = ∑ j, (inner ℝ (W (b j)) ((EuclideanSpace.basisFun (Fin n) ℝ) i)) ^ 2 := by
    intro i
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
    simp [real_inner_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_right (W (b j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

/-- The standard basis of `R^(n+N)`, pulled back to `ES n N`. -/
noncomputable def esBasis (n N : ℕ) : OrthonormalBasis (Fin (n + N)) ℝ (U11G.ES n N) :=
  (EuclideanSpace.basisFun (Fin (n + N)) ℝ).map (esIso n N).symm

theorem esBasis_apply (k : Fin (n + N)) :
    esBasis n N k = (esIso n N).symm (EuclideanSpace.single k 1) := by
  simp [esBasis]

/-- Transport of a map `ES → R^n` to a map `Esp → R^n`. -/
noncomputable def toEsp (W : U11G.ES n N →L[ℝ] U11G.VS n) : U11F.Esp n N →L[ℝ] U11F.Vsp n :=
  W ∘L (esIso n N).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Transport back. -/
noncomputable def ofEsp (W : U11F.Esp n N →L[ℝ] U11F.Vsp n) : U11G.ES n N →L[ℝ] U11G.VS n :=
  W ∘L (esIso n N).toContinuousLinearEquiv.toContinuousLinearMap

theorem toEsp_apply (W : U11G.ES n N →L[ℝ] U11G.VS n) (y : U11F.Esp n N) :
    toEsp W y = W ((esIso n N).symm y) := rfl

theorem ofEsp_apply (W : U11F.Esp n N →L[ℝ] U11F.Vsp n) (x : U11G.ES n N) :
    ofEsp W x = W (esIso n N x) := rfl

theorem toEsp_ofEsp (W : U11F.Esp n N →L[ℝ] U11F.Vsp n) : toEsp (ofEsp W) = W := by
  ext y; simp [toEsp_apply, ofEsp_apply]

theorem ofEsp_toEsp (W : U11G.ES n N →L[ℝ] U11G.VS n) : ofEsp (toEsp W) = W := by
  ext x; simp [toEsp_apply, ofEsp_apply]

theorem toEsp_sub (W W' : U11G.ES n N →L[ℝ] U11G.VS n) : toEsp (W - W') = toEsp W - toEsp W' := by
  ext y; simp [toEsp_apply]

/-- The columns of the transported map are the images of the reindexed basis. -/
theorem col_toEsp (W : U11G.ES n N →L[ℝ] U11G.VS n) (k : Fin (n + N)) :
    U11F.col (toEsp W) k = W (esBasis n N k) := by
  simp [U11F.col, toEsp_apply, esBasis_apply]

/-- The two Frobenius norms agree: `frob (W ∘ esIso.symm) = frob W`. -/
theorem frob_comp (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    U11F.frob (W ∘L (esIso n N).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      U11G.frob W := by
  have h : U11F.frob (toEsp W) ^ 2 = U11G.frob W ^ 2 := by
    rw [U11F.frob_sq, frobG_sq_eq_sum (esBasis n N)]
    simp [col_toEsp]
  exact le_antisymm (le_of_sq_le_sq (le_of_eq h) (U11G.frob_nonneg W))
    (le_of_sq_le_sq (le_of_eq h.symm) (U11F.frob_nonneg _))

theorem frob_toEsp (W : U11G.ES n N →L[ℝ] U11G.VS n) : U11F.frob (toEsp W) = U11G.frob W :=
  frob_comp W

theorem frob_ofEsp (W : U11F.Esp n N →L[ℝ] U11F.Vsp n) : U11G.frob (ofEsp W) = U11F.frob W := by
  rw [← frob_toEsp, toEsp_ofEsp]

theorem frob_toEsp_sub (W W' : U11G.ES n N →L[ℝ] U11G.VS n) :
    U11F.frob (toEsp W' - toEsp W) = U11G.frob (W' - W) := by
  rw [← toEsp_sub, frob_toEsp]

/-- Transport of the accuracy statement of the median of means. -/
theorem moMAcc_toEsp {θ0 Θ Θ' : ℝ} {W W' : U11G.ES n N →L[ℝ] U11G.VS n} :
    U11F.MoMAcc θ0 Θ Θ' (toEsp W) (toEsp W') ↔
      (|Θ' - Θ| ≤ U11F.eps2 θ0 n ∧ U11G.frob (W' - W) ≤ U11F.eps2 θ0 n) := by
  unfold U11F.MoMAcc
  rw [frob_toEsp_sub]

/-- Transport of the bound of step 5(d). -/
theorem bound5d_toEsp {S : Submodule ℝ (U11F.Vsp n)} {W : U11G.ES n N →L[ℝ] U11G.VS n}
    {m' ε' h Θ : ℝ} :
    U11F.Bound5d S (toEsp W) m' ε' h Θ ↔
      ∀ (x : U11G.ES n N), ∀ w ∈ S,
        |inner ℝ (W x) w| ≤ 30 * m' * ε' * Real.exp h * Real.sqrt Θ * ‖x‖ * ‖w‖ := by
  unfold U11F.Bound5d
  constructor
  · intro H x w hw
    have := H (esIso n N x) w hw
    simpa [toEsp_apply] using this
  · intro H y w hw
    have := H ((esIso n N).symm y) w hw
    simpa [toEsp_apply] using this

/-- Transport of the dichotomy of step 5(b). -/
theorem dich_toEsp {dec : Prop} {θ0 Θ : ℝ} {W : U11G.ES n N →L[ℝ] U11G.VS n} :
    U11F.Dich dec θ0 Θ (toEsp W) ↔ (dec ∨ Θ < θ0 ∨ Θ / (40 * Real.sqrt n) < U11G.frob W) := by
  unfold U11F.Dich
  rw [frob_toEsp]

/-- Transport of the test of the first step. -/
theorem testPasses_toEsp {θ0 Θ' : ℝ} {W' : U11G.ES n N →L[ℝ] U11G.VS n} :
    U11F.TestPasses θ0 Θ' (toEsp W') ↔ (θ0 / 2 ≤ Θ' ∧ Θ' / (50 * Real.sqrt n) ≤ U11G.frob W') := by
  unfold U11F.TestPasses
  rw [frob_toEsp]

end U11AD
