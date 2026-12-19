import CycA

/-!
# Gram matrices of bases of a rational bilinear form on a free `ℤ`-module

Change of basis: the Gram matrix of a second basis is `Pᵀ G P` with `P` an integer matrix of
determinant `±1`.
-/

namespace U12A1

open Module Matrix

section Gram

variable {M : Type} [AddCommGroup M] (B : M →ₗ[ℤ] M →ₗ[ℤ] ℚ)

/-- Gram matrix of a family of vectors for the form `B`. -/
def gram {ι : Type} (b : ι → M) : Matrix ι ι ℚ := Matrix.of fun i j => B (b i) (b j)

theorem gram_basis_change {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : Basis ι ℤ M) :
    gram B b' = ((b.toMatrix b').map (Int.cast : ℤ → ℚ))ᵀ * gram B b *
      (b.toMatrix b').map (Int.cast : ℤ → ℚ) := by
  ext j k
  have hj : b' j = ∑ i, (b.toMatrix b' i j) • b i := by
    conv_lhs => rw [← b.sum_repr (b' j)]
    rfl
  have hk : b' k = ∑ i, (b.toMatrix b' i k) • b i := by
    conv_lhs => rw [← b.sum_repr (b' k)]
    rfl
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  rw [hj, hk]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    zsmul_eq_mul, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem gram_family_change {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M) (v : ι → M) :
    gram B v = ((b.toMatrix v).map (Int.cast : ℤ → ℚ))ᵀ * gram B b *
      (b.toMatrix v).map (Int.cast : ℤ → ℚ) := by
  ext j k
  have hj : v j = ∑ i, (b.toMatrix v i j) • b i := by
    conv_lhs => rw [← b.sum_repr (v j)]
    rfl
  have hk : v k = ∑ i, (b.toMatrix v i k) • b i := by
    conv_lhs => rw [← b.sum_repr (v k)]
    rfl
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  rw [hj, hk]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    zsmul_eq_mul, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem det_unimodular {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : Basis ι ℤ M) :
    ((b.toMatrix b').det) ^ 2 = 1 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hu : IsUnit (b.toMatrix b').det := IsUnit.of_mul_eq_one _ h
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> simp [h1]

theorem det_gram_eq {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : Basis ι ℤ M) :
    (gram B b').det = (gram B b).det := by
  rw [gram_basis_change B b b', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h := det_unimodular b b'
  have h' : (((b.toMatrix b').map (Int.cast : ℤ → ℚ)).det) = ((b.toMatrix b').det : ℚ) := by
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [h']
  have : ((b.toMatrix b').det : ℚ) ^ 2 = 1 := by exact_mod_cast h
  have h2 : ((b.toMatrix b').det : ℚ) * ((b.toMatrix b').det : ℚ) = 1 := by rw [← sq]; exact this
  linear_combination (gram B b).det * h2

end Gram


section Pos

open CycA

/-- Positivity of the quadratic form of a Euclidean lattice on rational coefficient vectors
with respect to a basis. -/
theorem quad_pos (L : EucLat) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L.Λ)
    (v : ι → ℚ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (gram L.B b *ᵥ v) := by
  classical
  -- common denominator
  obtain ⟨N, hN, hNv⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * v i = z := by
    refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos, fun i => ?_⟩
    have h1 : ((∏ j, (v j).den : ℕ) : ℚ) = ((v i).den : ℚ) * ((∏ j ∈ Finset.univ.erase i, (v j).den : ℕ) : ℚ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)]
      push_cast; ring
    refine ⟨(v i).num * ((∏ j ∈ Finset.univ.erase i, (v j).den : ℕ) : ℤ), ?_⟩
    rw [h1]
    have := Rat.mul_den_eq_num (v i)
    push_cast
    calc ((v i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ)) * v i
        = ((v i).den * v i) * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℚ) := by ring
      _ = _ := by rw [mul_comm ((v i).den : ℚ) (v i), this]
  choose z hz using hNv
  set x : L.Λ := ∑ i, z i • b i with hx
  have hxrepr : ∀ i, b.repr x i = z i := by
    intro i
    simp [hx, map_sum, Finsupp.single_apply]
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv
    funext i
    have : z i = 0 := by rw [← hxrepr i, h0]; simp
    have h2 : (N : ℚ) * v i = 0 := by rw [hz i, this]; simp
    have hN' : (N : ℚ) ≠ 0 := by positivity
    simpa [hN'] using h2
  have hpos := L.pos x hx0
  have hq : L.B x x = (N : ℚ) ^ 2 * (v ⬝ᵥ (gram L.B b *ᵥ v)) := by
    simp only [hx, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec,
      dotProduct, gram, Matrix.of_apply, Finset.mul_sum, zsmul_eq_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hzi : ((z i : ℤ) : ℚ) = (N : ℚ) * v i := (hz i).symm
    have hzj : ((z j : ℤ) : ℚ) = (N : ℚ) * v j := (hz j).symm
    rw [hzi, hzj]; ring
  have hN2 : (0 : ℚ) < (N : ℚ) ^ 2 := by positivity
  rw [hq] at hpos
  exact pos_of_mul_pos_right hpos hN2.le

theorem gram_transpose (L : EucLat) {ι : Type} (b : ι → L.Λ) :
    (gram L.B b)ᵀ = gram L.B b := by
  ext i j
  simp [gram, L.symm]

theorem gram_det_ne (L : EucLat) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L.Λ) :
    (gram L.B b).det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have := quad_pos L b w hw
  rw [hGw] at this
  simp at this

end Pos

section Dual

open CycA

variable (L : EucLat) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L.Λ)

/-- The inverse Gram form on `Hom(Λ, ℤ)`, computed in the basis `b`. -/
noncomputable def dualForm : (L.Λ →ₗ[ℤ] ℤ) →ₗ[ℤ] (L.Λ →ₗ[ℤ] ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ
    (fun f g => ∑ i, ∑ j, ((f (b i) : ℤ) : ℚ) * (gram L.B b)⁻¹ i j * ((g (b j) : ℤ) : ℚ))
    (by intro f f' g; simp only [LinearMap.add_apply, Int.cast_add, Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)
    (by intro c f g; simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)
    (by intro f g g'; simp only [LinearMap.add_apply, Int.cast_add, Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)
    (by intro c f g; simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)

theorem dualForm_apply (f g : L.Λ →ₗ[ℤ] ℤ) :
    dualForm L b f g = ∑ i, ∑ j, ((f (b i) : ℤ) : ℚ) * (gram L.B b)⁻¹ i j * ((g (b j) : ℤ) : ℚ) :=
  rfl

theorem dualForm_symm (f g : L.Λ →ₗ[ℤ] ℤ) : dualForm L b f g = dualForm L b g f := by
  have hs : ∀ i j, (gram L.B b)⁻¹ i j = (gram L.B b)⁻¹ j i := by
    intro i j
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (gram L.B b)) i) j
    rw [gram_transpose] at this
    simpa using this.symm
  rw [dualForm_apply, dualForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j]; ring

theorem dualForm_pos (f : L.Λ →ₗ[ℤ] ℤ) (hf : f ≠ 0) : 0 < dualForm L b f f := by
  set u : ι → ℚ := fun i => ((f (b i) : ℤ) : ℚ) with hu
  have hu0 : u ≠ 0 := by
    intro h
    apply hf
    apply b.ext
    intro i
    have := congrFun h i
    simpa [hu] using this
  set G := gram L.B b with hG
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (gram_det_ne L b)
  set w := G⁻¹ *ᵥ u with hw
  have hGw : G *ᵥ w = u := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hw0 : w ≠ 0 := by
    intro h; apply hu0; rw [← hGw, h]; simp
  have hq := quad_pos L b w hw0
  have : dualForm L b f f = u ⬝ᵥ (G⁻¹ *ᵥ u) := by
    rw [dualForm_apply]
    simp only [dotProduct, Matrix.mulVec, hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, ← hw]
  have h3 : u ⬝ᵥ w = w ⬝ᵥ (G *ᵥ w) := by rw [hGw, dotProduct_comm]
  rw [h3]; exact hq

end Dual

end U12A1
