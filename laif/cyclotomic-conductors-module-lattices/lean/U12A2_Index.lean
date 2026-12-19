import Mathlib
import U12A1_Defs

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Squared covolume of a finite-index sublattice

For a Euclidean lattice `L` and sublattices `W ≤ W'` of `L.Λ` with `W` of finite index in `W'`,
the squared covolume scales by the square of the index:
`detSq L W = (W.toAddSubgroup.relIndex W'.toAddSubgroup : ℝ) ^ 2 * detSq L W'`.
-/

open CycA U12A1 Matrix

namespace U12A2

/-- If `W ≤ W'` are `ℤ`-submodules of `L.Λ` and `W` has finite index in `W'`, then
`W` and `W'` have the same `ℤ`-rank. -/
theorem rkL_eq_of_relIndex_ne_zero (L : EucLat) (W W' : Submodule ℤ L.Λ) (hWW' : W ≤ W')
    (hfin : W.toAddSubgroup.relIndex W'.toAddSubgroup ≠ 0) :
    rkL L W = rkL L W' := by
  have hle : rkL L W ≤ rkL L W' := Submodule.finrank_mono hWW'
  set m : ℕ := W.toAddSubgroup.relIndex W'.toAddSubgroup with hm_def
  have hm_ne : m ≠ 0 := hfin
  have hmem : ∀ x : W', (m : ℤ) • (x : L.Λ) ∈ W := by
    intro x
    have hq : (m • (⟨x.1, x.2⟩ : W'.toAddSubgroup) : W'.toAddSubgroup) ∈
        W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup := by
      rw [← QuotientAddGroup.eq_zero_iff]
      have hcard : m = Nat.card (W'.toAddSubgroup ⧸ W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup) :=
        rfl
      rw [hcard, QuotientAddGroup.mk_nsmul]
      exact card_nsmul_eq_zero'
    have hq' : m • (x : L.Λ) ∈ W := hq
    simpa [natCast_zsmul] using hq'
  let f : W' →ₗ[ℤ] W :=
    { toFun := fun x => ⟨(m : ℤ) • (x : L.Λ), hmem x⟩
      map_add' := fun x y => Subtype.ext (smul_add (m : ℤ) (x : L.Λ) (y : L.Λ))
      map_smul' := fun r x => Subtype.ext (smul_comm (m : ℤ) r (x : L.Λ)) }
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hval : (m : ℤ) • ((x : L.Λ) - (y : L.Λ)) = 0 := by
      have h1 : (m : ℤ) • (x : L.Λ) = (m : ℤ) • (y : L.Λ) := congrArg Subtype.val hxy
      rw [smul_sub, h1, sub_self]
    have hB0 : L.B ((m : ℤ) • ((x : L.Λ) - (y : L.Λ))) ((m : ℤ) • ((x : L.Λ) - (y : L.Λ))) = 0 := by
      rw [hval, map_zero]
    simp only [map_smul, LinearMap.smul_apply, zsmul_eq_mul] at hB0
    have hmq : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hm_ne
    have hBxy : L.B ((x : L.Λ) - (y : L.Λ)) ((x : L.Λ) - (y : L.Λ)) = 0 := by
      have h1 := (mul_eq_zero.mp hB0).resolve_left hmq
      exact (mul_eq_zero.mp h1).resolve_left hmq
    by_contra hne
    have hsub : (x : L.Λ) - (y : L.Λ) ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
    exact (L.pos _ hsub).ne' hBxy
  have hge : rkL L W' ≤ rkL L W := LinearMap.finrank_le_finrank_of_injective hfinj
  exact le_antisymm hle hge

/-- Change-of-basis formula for Gram matrices of two equal-rank sublattices `W ≤ W'`. -/
private lemma gramB_le_change {ι : Type*} [Fintype ι] [DecidableEq ι] (L : EucLat)
    (W W' : Submodule ℤ L.Λ) (hWW' : W ≤ W')
    (bW : Module.Basis ι ℤ W) (bW' : Module.Basis ι ℤ W') :
    let v : ι → W' := fun i => ⟨(bW i : L.Λ), hWW' (bW i).2⟩
    let P : Matrix ι ι ℤ := bW'.toMatrix v
    gramB L W bW =
      (P.map (Int.castRingHom ℚ))ᵀ * gramB L W' bW' * P.map (Int.castRingHom ℚ) := by
  intro v P
  have key : ∀ i, (bW i : L.Λ) = ∑ k, P k i • (bW' k : L.Λ) := by
    intro i
    have h := congrArg (fun y : W' => (y : L.Λ)) (bW'.sum_repr (v i))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simpa [P, v, Module.Basis.toMatrix_apply] using h.symm
  ext i j
  simp only [gramB, gramMat, Matrix.of_apply]
  rw [key i, key j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
    zsmul_eq_mul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Index formula for squared covolumes when `W ≤ W'` have the same `ℤ`-rank:
`detSq L W = (W.toAddSubgroup.relIndex W'.toAddSubgroup : ℝ) ^ 2 * detSq L W'`. -/
theorem detSq_index_of_rk (L : EucLat) (W W' : Submodule ℤ L.Λ) (hWW' : W ≤ W')
    (hrk : rkL L W = rkL L W') :
    detSq L W = (W.toAddSubgroup.relIndex W'.toAddSubgroup : ℝ) ^ 2 * detSq L W' := by
  let bW' : Module.Basis (Fin (rkL L W')) ℤ W' := Module.finBasis ℤ W'
  let bW : Module.Basis (Fin (rkL L W')) ℤ W := (Module.finBasis ℤ W).reindex (finCongr hrk)
  let v : Fin (rkL L W') → W' := fun i => ⟨(bW i : L.Λ), hWW' (bW i).2⟩
  let P : Matrix (Fin (rkL L W')) (Fin (rkL L W')) ℤ := bW'.toMatrix v
  have hidx : W.toAddSubgroup.relIndex W'.toAddSubgroup = P.det.natAbs := by
    let N : Submodule ℤ W' := W.comap W'.subtype
    let eWN : W ≃ₗ[ℤ] N :=
      { toFun := fun x => ⟨⟨x.1, hWW' x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let bN : Module.Basis (Fin (rkL L W')) ℤ N := bW.map eWN
    have hdetN : (bW'.det ((↑) ∘ bN)).natAbs = Nat.card (W' ⧸ N) :=
      Submodule.natAbs_det_basis_change bW' N bN
    have hv_eq : ((↑) ∘ bN : Fin (rkL L W') → W') = v := by
      funext i; rfl
    rw [hv_eq, Module.Basis.det_apply] at hdetN
    let eW' : ↥W' ≃+ ↥W'.toAddSubgroup :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hmap : N.toAddSubgroup.map eW'.toAddMonoidHom =
        W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨⟨y, hy⟩, hyW, hxy⟩
        have hyx : y = x := congrArg Subtype.val hxy
        exact hyx ▸ hyW
      · intro hxW
        exact ⟨⟨x, hx⟩, hxW, rfl⟩
    have eQ : (↥W' ⧸ N) ≃ (↥W'.toAddSubgroup ⧸ W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup) :=
      (QuotientAddGroup.congr N.toAddSubgroup
        (W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup) eW' hmap).toEquiv
    have hcard : Nat.card (W' ⧸ N) =
        Nat.card (W'.toAddSubgroup ⧸ W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup) :=
      Nat.card_congr eQ
    calc W.toAddSubgroup.relIndex W'.toAddSubgroup
        = Nat.card (W'.toAddSubgroup ⧸ W.toAddSubgroup.addSubgroupOf W'.toAddSubgroup) := rfl
      _ = Nat.card (W' ⧸ N) := hcard.symm
      _ = P.det.natAbs := hdetN.symm
  have hgram : gramB L W bW =
      (P.map (Int.castRingHom ℚ))ᵀ * gramB L W' bW' * P.map (Int.castRingHom ℚ) :=
    gramB_le_change L W W' hWW' bW bW'
  have hdet_q : (gramB L W bW).det = (P.det : ℚ) ^ 2 * (gramB L W' bW').det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hmap : (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) P).symm
    rw [hmap]
    ring
  have hreal : ∀ (U : Submodule ℤ L.Λ) (b : Module.Basis (Fin (rkL L W')) ℤ U),
      (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)).det = ((gramB L U b).det : ℝ) := by
    intro U b
    have hm : (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)) =
        (gramB L U b).map (Rat.castHom ℝ) := by
      ext i j; rfl
    rw [hm]
    exact (RingHom.map_det (Rat.castHom ℝ) (gramB L U b)).symm
  rw [detSq_eq L W bW, detSq_eq L W' bW', hreal W bW, hreal W' bW', hdet_q,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_of_nonneg (sq_nonneg _),
    hidx, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Index formula for squared covolumes of a finite-index sublattice `W ≤ W'`:
`detSq L W = (W.toAddSubgroup.relIndex W'.toAddSubgroup : ℝ) ^ 2 * detSq L W'`. -/
theorem detSq_index (L : EucLat) (W W' : Submodule ℤ L.Λ) (hWW' : W ≤ W')
    (hfin : W.toAddSubgroup.relIndex W'.toAddSubgroup ≠ 0) :
    detSq L W = (W.toAddSubgroup.relIndex W'.toAddSubgroup : ℝ) ^ 2 * detSq L W' :=
  detSq_index_of_rk L W W' hWW' (rkL_eq_of_relIndex_ne_zero L W W' hWW' hfin)

/-- Index formula for a finite-index sublattice `W` of `L.Λ`:
`detSq L W = (W.toAddSubgroup.index : ℝ) ^ 2 * detSq L ⊤`. -/
theorem detSq_index_top (L : EucLat) (W : Submodule ℤ L.Λ) (hfin : W.toAddSubgroup.index ≠ 0) :
    detSq L W = (W.toAddSubgroup.index : ℝ) ^ 2 * detSq L ⊤ := by
  have hrel : W.toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup = W.toAddSubgroup.index :=
    AddSubgroup.relIndex_top_right W.toAddSubgroup
  rw [← hrel]
  exact detSq_index L W ⊤ le_top (by rwa [hrel])

/-- A sublattice `W ≤ W'` of the same `ℤ`-rank has finite relative index in `W'`. -/
theorem relIndex_ne_zero_of_rkL_eq (L : EucLat) (W W' : Submodule ℤ L.Λ) (hWW' : W ≤ W')
    (hrk : rkL L W = rkL L W') :
    W.toAddSubgroup.relIndex W'.toAddSubgroup ≠ 0 := by
  intro h0
  have h := detSq_index_of_rk L W W' hWW' hrk
  rw [h0, Nat.cast_zero, zero_pow two_ne_zero, zero_mul] at h
  exact (detSq_pos L W).ne' h

end U12A2
