import Mathlib
import CycA

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Euclidean lattice vocabulary

Squared covolume (`detSq`), rank (`rkL`), normalized determinant (`nd`), minimum normalized
determinant (`ndmin`), primitivity (`IsPrim`), quotient normalized determinant (`ndQ`),
semistability (`SemistableQ`), discrete Gaussian mass (`rho`), canonical filtrations
(`Chain`, `IsCanonChain`, `FiltOracle`, `IsCanonFilt`, `Xle`), and dual lattice (`dualLat`)
for Euclidean lattices `CycA.EucLat`.
-/

open CycA Matrix

namespace U12A1

/-! ### Gram matrices and squared covolumes -/

/-- Gram matrix of a family of vectors in `L`, with rational entries. -/
noncomputable def gramMat {ι : Type*} (L : EucLat) (v : ι → L.Λ) : Matrix ι ι ℚ :=
  Matrix.of fun i j => L.B (v i) (v j)

/-- Gram matrix of a `ℤ`-basis of a sublattice `W` of `L`. -/
noncomputable def gramB {ι : Type*} (L : EucLat) (W : Submodule ℤ L.Λ)
    (b : Module.Basis ι ℤ W) : Matrix ι ι ℚ :=
  gramMat L (fun i => (b i : L.Λ))

/-- The bilinear form of `L` is nonnegative on the diagonal. -/
theorem B_self_nonneg (L : EucLat) (x : L.Λ) : 0 ≤ L.B x x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (L.pos x hx).le

/-- The Gram matrix of a `ℤ`-linearly independent finite family in `L` is positive definite
over `ℚ`. -/
theorem gramMat_posDef (L : EucLat) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → L.Λ) (hv : LinearIndependent ℤ v) : (gramMat L v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [gramMat, Matrix.conjTranspose_apply, L.symm]
  · intro c hc
    set D : ℕ := ∏ i : ι, (c i).den with hD_def
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
    have hDq_pos : (0 : ℚ) < D := Nat.cast_pos.mpr hD_pos
    let z : ι → ℤ := fun i => (∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)) * (c i).num
    have hz_eq : ∀ i, ((z i : ℤ) : ℚ) = (D : ℚ) * c i := by
      intro i
      have hsplit :
          (D : ℚ) = (∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ)) * ((c i).den : ℚ) := by
        rw [hD_def, Nat.cast_prod, ← Finset.prod_erase_mul Finset.univ
          (fun j => ((c j).den : ℚ)) (Finset.mem_univ i)]
      have hnum : ((c i).den : ℚ) * c i = ((c i).num : ℚ) := by
        have hden : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_ne_zero
        have h := congrArg (fun x : ℚ => x * ((c i).den : ℚ)) (c i).num_div_den
        rw [div_mul_cancel₀ _ hden] at h
        rw [mul_comm]
        exact h.symm
      simp only [z, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hsplit, mul_assoc, hnum]
    have hx_ne : ∑ i : ι, z i • v i ≠ 0 := by
      intro h0
      apply hc
      ext i
      have hzi : z i = 0 := (linearIndependent_iff'.mp hv Finset.univ z h0) i (Finset.mem_univ i)
      have hci : (D : ℚ) * c i = 0 := by rw [← hz_eq i, hzi, Int.cast_zero]
      exact (mul_eq_zero.mp hci).resolve_left hDq_pos.ne'
    have hpos : 0 < L.B (∑ i : ι, z i • v i) (∑ j : ι, z j • v j) := L.pos _ hx_ne
    have hquad : L.B (∑ i : ι, z i • v i) (∑ j : ι, z j • v j) =
        (D : ℚ) ^ 2 * (star c ⬝ᵥ (gramMat L v *ᵥ c)) := by
      rw [map_sum L.B, LinearMap.sum_apply]
      simp only [map_sum, map_smul, LinearMap.smul_apply, zsmul_eq_mul,
        hz_eq, dotProduct, Matrix.mulVec, star_trivial, gramMat, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg (D : ℚ))

private lemma gramB_change {ι : Type*} [Fintype ι] [DecidableEq ι] (L : EucLat)
    (W : Submodule ℤ L.Λ) (b b' : Module.Basis ι ℤ W) :
    gramB L W b' = ((b.toMatrix b').map (Int.castRingHom ℚ))ᵀ * gramB L W b *
      (b.toMatrix b').map (Int.castRingHom ℚ) := by
  have key : ∀ i, (b' i : L.Λ) = ∑ k, (b.toMatrix b' k i) • (b k : L.Λ) := by
    intro i
    have h := congrArg (fun y : W => (y : L.Λ)) (b.sum_repr (b' i))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simp only [Module.Basis.toMatrix_apply]
    exact h.symm
  ext i j
  simp only [gramB, gramMat, Matrix.of_apply]
  rw [key i, key j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
    zsmul_eq_mul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma det_gramB_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L : EucLat) (W : Submodule ℤ L.Λ) (b : Module.Basis ι ℤ W) (b' : Module.Basis κ ℤ W) :
    (gramB L W b).det = (gramB L W b').det := by
  let e : ι ≃ κ := b.indexEquiv b'
  set b'' : Module.Basis ι ℤ W := b'.reindex e.symm with hb''
  have h1 : gramB L W b'' = (gramB L W b').submatrix e e := by
    ext i j; simp [gramB, gramMat, hb'']
  have h2 : (gramB L W b').det = (gramB L W b'').det := by
    rw [h1, Matrix.det_submatrix_equiv_self]
  rw [h2, gramB_change L W b b'', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hP : (b.toMatrix b'').det * (b''.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have hsq : ((b.toMatrix b'').det) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hP with h | h <;> rw [h] <;> norm_num
  have hmap : ((b.toMatrix b'').map (Int.castRingHom ℚ)).det = ((b.toMatrix b'').det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) (b.toMatrix b'')).symm
  rw [hmap]
  have hq : (((b.toMatrix b'').det : ℚ)) ^ 2 = 1 := by exact_mod_cast hsq
  symm
  calc
    ((b.toMatrix b'').det : ℚ) * (gramB L W b).det * ((b.toMatrix b'').det : ℚ)
        = (((b.toMatrix b'').det : ℚ)) ^ 2 * (gramB L W b).det := by ring
    _ = (gramB L W b).det := by rw [hq, one_mul]

private lemma det_gramB_real {ι : Type*} [Fintype ι] [DecidableEq ι] (L : EucLat)
    (W : Submodule ℤ L.Λ) (b : Module.Basis ι ℤ W) :
    (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)).det = ((gramB L W b).det : ℝ) := by
  have hm : (Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)) =
      (gramB L W b).map (Rat.castHom ℝ) := by
    ext i j; rfl
  rw [hm]
  exact (RingHom.map_det (Rat.castHom ℝ) (gramB L W b)).symm

/-- Absolute value of the Gram determinant of a `ℤ`-basis of `W` (`1` for `W = ⊥`). -/
noncomputable def detSq (L : EucLat) (W : Submodule ℤ L.Λ) : ℝ :=
  |(Matrix.of fun i j =>
    ((L.B (Module.finBasis ℤ W i) (Module.finBasis ℤ W j) : ℚ) : ℝ)).det|

/-- The squared covolume `detSq L W` is independent of the choice of `ℤ`-basis of `W`. -/
theorem detSq_eq (L : EucLat) (W : Submodule ℤ L.Λ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ W) :
    detSq L W = |(Matrix.of fun i j => ((L.B (b i) (b j) : ℚ) : ℝ)).det| := by
  rw [detSq, det_gramB_real, det_gramB_real, det_gramB_eq L W (Module.finBasis ℤ W) b]

/-- The squared covolume of every sublattice is strictly positive. -/
theorem detSq_pos (L : EucLat) (W : Submodule ℤ L.Λ) : 0 < detSq L W := by
  rw [detSq, det_gramB_real]
  have hli : LinearIndependent ℤ (fun i => ((Module.finBasis ℤ W i : W) : L.Λ)) :=
    (Module.finBasis ℤ W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hdet : 0 < (gramB L W (Module.finBasis ℤ W)).det := (gramMat_posDef L _ hli).det_pos
  exact abs_pos.mpr (Rat.cast_pos.mpr hdet).ne'

/-- The squared covolume of the zero sublattice is `1`. -/
theorem detSq_bot (L : EucLat) : detSq L ⊥ = 1 := by
  have : IsEmpty (Fin (Module.finrank ℤ (⊥ : Submodule ℤ L.Λ))) := by
    rw [finrank_bot]; infer_instance
  rw [detSq, Matrix.det_isEmpty, abs_one]

/-- Isometries of `L` preserve squared covolumes of sublattices. -/
theorem detSq_map (L : EucLat) (φ : L.Λ ≃ₗ[ℤ] L.Λ) (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y)
    (W : Submodule ℤ L.Λ) : detSq L (W.map (φ : L.Λ →ₗ[ℤ] L.Λ)) = detSq L W := by
  let b := Module.finBasis ℤ W
  let e : W ≃ₗ[ℤ] W.map (φ : L.Λ →ₗ[ℤ] L.Λ) := φ.submoduleMap W
  rw [detSq_eq L _ (b.map e), detSq]
  apply congrArg (fun M : Matrix _ _ ℝ => |M.det|)
  ext i j
  simp [b, e, hφ, LinearEquiv.submoduleMap_apply]

/-! ### Rank, normalized determinant, primitivity, and quotients -/

/-- The `ℤ`-rank of a sublattice `W` of `L`. -/
noncomputable def rkL (L : EucLat) (W : Submodule ℤ L.Λ) : ℕ := Module.finrank ℤ W

theorem rkL_bot (L : EucLat) : rkL L ⊥ = 0 := finrank_bot ℤ L.Λ

theorem rkL_top (L : EucLat) : rkL L ⊤ = Module.finrank ℤ L.Λ := finrank_top ℤ L.Λ

/-- Normalized determinant `(det W)^(1 / rk W) = (detSq L W)^(1 / (2 * rkL L W))`. -/
noncomputable def nd (L : EucLat) (W : Submodule ℤ L.Λ) : ℝ :=
  (detSq L W) ^ (1 / (2 * (rkL L W : ℝ)))

/-- The normalized determinant of every sublattice is strictly positive. -/
theorem nd_pos (L : EucLat) (W : Submodule ℤ L.Λ) : 0 < nd L W :=
  Real.rpow_pos_of_pos (detSq_pos L W) _

/-- Minimum normalized determinant over all nonzero sublattices of `L` ([1, Definition 9.3]). -/
noncomputable def ndmin (L : EucLat) : ℝ :=
  ⨅ W : {W : Submodule ℤ L.Λ // W ≠ ⊥}, nd L W.1

/-- `ndmin L` is a lower bound for `nd L W` for every nonzero sublattice `W`. -/
theorem ndmin_le_nd (L : EucLat) (W : Submodule ℤ L.Λ) (hW : W ≠ ⊥) :
    ndmin L ≤ nd L W := by
  have hbdd : BddBelow (Set.range fun V : {V : Submodule ℤ L.Λ // V ≠ ⊥} => nd L V.1) :=
    ⟨0, by rintro _ ⟨V, rfl⟩; exact (nd_pos L V.1).le⟩
  exact ciInf_le hbdd ⟨W, hW⟩

/-- `ndmin L` is nonnegative. -/
theorem ndmin_nonneg (L : EucLat) : 0 ≤ ndmin L :=
  Real.iInf_nonneg fun V => (nd_pos L V.1).le

/-- A `ℤ`-submodule `W` is primitive if `n • x ∈ W` with `0 < n` implies `x ∈ W`. -/
def IsPrim {M : Type*} [AddCommGroup M] (W : Submodule ℤ M) : Prop :=
  ∀ x : M, (∃ n : ℕ, 0 < n ∧ n • x ∈ W) → x ∈ W

/-- Normalized determinant of the quotient `W / V`, defined via additivity of covolumes as
`(detSq L W / detSq L V)^(1 / (2 * (rkL L W - rkL L V)))`. -/
noncomputable def ndQ (L : EucLat) (V W : Submodule ℤ L.Λ) : ℝ :=
  (detSq L W / detSq L V) ^ (1 / (2 * ((rkL L W : ℝ) - rkL L V)))

theorem ndQ_bot (L : EucLat) (W : Submodule ℤ L.Λ) : ndQ L ⊥ W = nd L W := by
  simp [ndQ, nd, detSq_bot, rkL_bot]

theorem ndQ_pos (L : EucLat) (V W : Submodule ℤ L.Λ) : 0 < ndQ L V W :=
  Real.rpow_pos_of_pos (div_pos (detSq_pos L W) (detSq_pos L V)) _

/-- Semistability of the quotient `W / V`: no intermediate sublattice `V < U ≤ W` has strictly
smaller quotient normalized determinant `ndQ L V U`. -/
def SemistableQ (L : EucLat) (V W : Submodule ℤ L.Λ) : Prop :=
  ∀ U : Submodule ℤ L.Λ, V < U → U ≤ W → ndQ L V W ≤ ndQ L V U

/-! ### Discrete Gaussian mass -/

/-- Discrete Gaussian mass `ρ_s(S) = ∑_{x ∈ S} exp(-π B(x, x) / s^2)` in `ENNReal`. -/
noncomputable def rho (L : EucLat) (s : ℝ) (S : Set L.Λ) : ENNReal :=
  ∑' x : S, ENNReal.ofReal (Real.exp (-Real.pi * (L.B x.1 x.1 : ℝ) / s ^ 2))

/-- The Gaussian mass is monotone in the subset `S`. -/
theorem rho_mono_set (L : EucLat) (s : ℝ) {S T : Set L.Λ} (h : S ⊆ T) :
    rho L s S ≤ rho L s T :=
  ENNReal.tsum_comp_le_tsum_of_injective (Set.inclusion_injective h)
    (fun y : T => ENNReal.ofReal (Real.exp (-Real.pi * (L.B y.1 y.1 : ℝ) / s ^ 2)))

/-- The Gaussian mass is nondecreasing in the parameter `s > 0`. -/
theorem rho_mono_s (L : EucLat) (S : Set L.Λ) {s s' : ℝ} (hs : 0 < s) (hle : s ≤ s') :
    rho L s S ≤ rho L s' S := by
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hB : 0 ≤ (L.B x.1 x.1 : ℝ) := Rat.cast_nonneg.mpr (B_self_nonneg L x.1)
  have hpiB : 0 ≤ Real.pi * (L.B x.1 x.1 : ℝ) := mul_nonneg Real.pi_pos.le hB
  have hsq : s ^ 2 ≤ s' ^ 2 := sq_le_sq' (by linarith) hle
  have hdiv : Real.pi * (L.B x.1 x.1 : ℝ) / s' ^ 2 ≤ Real.pi * (L.B x.1 x.1 : ℝ) / s ^ 2 :=
    div_le_div_of_nonneg_left hpiB (sq_pos_of_pos hs) hsq
  have hneg :
      -(Real.pi * (L.B x.1 x.1 : ℝ) / s ^ 2) ≤ -(Real.pi * (L.B x.1 x.1 : ℝ) / s' ^ 2) :=
    neg_le_neg hdiv
  simpa [neg_mul, neg_div] using hneg

/-! ### Canonical filtrations -/

/-- A chain of sublattices `X 0, ..., X s` of `L`. -/
structure Chain (L : EucLat) where
  s : ℕ
  X : ℕ → Submodule ℤ L.Λ

/-- The canonical filtration condition ([1, Theorem 10.1]): `X 0 = ⊥`, `X s = ⊤`, strictly
increasing primitive sublattices with semistable quotients and strictly increasing quotient
normalized determinants. -/
def IsCanonChain (L : EucLat) (C : Chain L) : Prop :=
  C.X 0 = ⊥ ∧ C.X C.s = ⊤ ∧
  (∀ i < C.s, C.X i < C.X (i + 1) ∧ IsPrim (C.X i) ∧ SemistableQ L (C.X i) (C.X (i + 1))) ∧
  (∀ i, i + 2 ≤ C.s → ndQ L (C.X i) (C.X (i + 1)) < ndQ L (C.X (i + 1)) (C.X (i + 2)))

/-- An oracle assigning a chain of sublattices to every Euclidean lattice. -/
def FiltOracle := ∀ L : EucLat, Chain L

/-- Predicate expressing that an oracle returns a canonical chain for every Euclidean lattice. -/
def IsCanonFilt (CF : FiltOracle) : Prop := ∀ L, IsCanonChain L (CF L)

section
open Classical

private noncomputable def XleSet (L : EucLat) (C : Chain L) (lam : ℝ) : Finset ℕ :=
  (Finset.range (C.s + 1)).filter fun i => i = 0 ∨ ndQ L (C.X (i - 1)) (C.X i) ≤ lam

/-- Index of the largest term `i ≤ C.s` with `i = 0` or `ndQ L (C.X (i - 1)) (C.X i) ≤ lam`. -/
noncomputable def XleIdx (L : EucLat) (C : Chain L) (lam : ℝ) : ℕ :=
  (XleSet L C lam).max' ⟨0, by simp [XleSet]⟩

/-- The sublattice `X^{≤ lam}` of `C` ([1, Corollary 11.4(a)]): `C.X i` for the largest
`i ≤ C.s` with `i = 0` or `ndQ L (C.X (i - 1)) (C.X i) ≤ lam`. -/
noncomputable def Xle (L : EucLat) (C : Chain L) (lam : ℝ) : Submodule ℤ L.Λ :=
  C.X (XleIdx L C lam)

theorem XleIdx_le (L : EucLat) (C : Chain L) (lam : ℝ) : XleIdx L C lam ≤ C.s := by
  have hmem : XleIdx L C lam ∈ XleSet L C lam := Finset.max'_mem _ _
  simp only [XleSet, Finset.mem_filter, Finset.mem_range] at hmem
  exact Nat.lt_succ_iff.mp hmem.1

theorem XleIdx_spec (L : EucLat) (C : Chain L) (lam : ℝ) :
    XleIdx L C lam = 0 ∨ ndQ L (C.X (XleIdx L C lam - 1)) (C.X (XleIdx L C lam)) ≤ lam := by
  have hmem : XleIdx L C lam ∈ XleSet L C lam := Finset.max'_mem _ _
  simp only [XleSet, Finset.mem_filter] at hmem
  exact hmem.2

theorem le_XleIdx (L : EucLat) (C : Chain L) (lam : ℝ) {i : ℕ} (hi : i ≤ C.s)
    (h : i = 0 ∨ ndQ L (C.X (i - 1)) (C.X i) ≤ lam) : i ≤ XleIdx L C lam :=
  Finset.le_max' (XleSet L C lam) i (by
    simp only [XleSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hi, h⟩)
end

/-! ### Dual Euclidean lattice -/

/-- Inverse Gram matrix of the canonical `ℤ`-basis of `L.Λ`. -/
noncomputable def dualGramMat (L : EucLat) :
    Matrix (Fin (Module.finrank ℤ L.Λ)) (Fin (Module.finrank ℤ L.Λ)) ℚ :=
  (gramMat L (Module.finBasis ℤ L.Λ))⁻¹

/-- Inverse Gram bilinear form on `Hom(Λ, ℤ)`. -/
noncomputable def dualForm (L : EucLat) :
    Module.Dual ℤ L.Λ →ₗ[ℤ] Module.Dual ℤ L.Λ →ₗ[ℤ] ℚ :=
  let b := Module.finBasis ℤ L.Λ
  LinearMap.mk₂ ℤ
    (fun f g => (fun i => (f (b i) : ℚ)) ⬝ᵥ (dualGramMat L *ᵥ fun j => (g (b j) : ℚ)))
    (fun f₁ f₂ g => by
      simp only [dotProduct, Matrix.mulVec, LinearMap.add_apply, Int.cast_add, add_mul,
        Finset.sum_add_distrib])
    (fun c f g => by
      simp only [dotProduct, Matrix.mulVec, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul,
        zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun f g₁ g₂ => by
      simp only [dotProduct, Matrix.mulVec, LinearMap.add_apply, Int.cast_add, mul_add,
        Finset.sum_add_distrib])
    (fun c f g => by
      simp only [dotProduct, Matrix.mulVec, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul,
        zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

private lemma dualForm_symm (L : EucLat) (f g : Module.Dual ℤ L.Λ) :
    dualForm L f g = dualForm L g f := by
  have hG : (gramMat L (Module.finBasis ℤ L.Λ)).PosDef :=
    gramMat_posDef L _ (Module.finBasis ℤ L.Λ).linearIndependent
  have hsymm : (dualGramMat L)ᵀ = dualGramMat L := by
    have hH : (dualGramMat L).IsHermitian := hG.inv.isHermitian
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun hH i) j
  show (fun i => (f _ : ℚ)) ⬝ᵥ (dualGramMat L *ᵥ fun j => (g _ : ℚ)) =
    (fun i => (g _ : ℚ)) ⬝ᵥ (dualGramMat L *ᵥ fun j => (f _ : ℚ))
  rw [← Matrix.dotProduct_transpose_mulVec, hsymm]

private lemma dualForm_pos (L : EucLat) (f : Module.Dual ℤ L.Λ) (hf : f ≠ 0) :
    0 < dualForm L f f := by
  set b := Module.finBasis ℤ L.Λ
  have hG : (gramMat L b).PosDef := gramMat_posDef L _ b.linearIndependent
  let v : Fin (Module.finrank ℤ L.Λ) → ℚ := fun i => (f (b i) : ℚ)
  have hv : v ≠ 0 := by
    intro hv0
    apply hf
    exact b.ext fun i => by
      have hi : (f (b i) : ℚ) = 0 := congr_fun hv0 i
      simpa using Int.cast_eq_zero.mp hi
  have hpos := hG.inv.dotProduct_mulVec_pos hv
  simpa [v, b, dualForm, dualGramMat, star_trivial] using hpos

/-- The dual Euclidean lattice `Hom(Λ, ℤ)` with the inverse Gram form. -/
noncomputable def dualLat (L : EucLat) : EucLat where
  Λ := Module.Dual ℤ L.Λ
  B := dualForm L
  symm := dualForm_symm L
  pos := dualForm_pos L
  free := Module.Free.of_basis (Module.finBasis ℤ L.Λ).dualBasis
  fin := Module.Finite.of_basis (Module.finBasis ℤ L.Λ).dualBasis

private lemma dualLat_B_dualBasis (L : EucLat) (i j : Fin (Module.finrank ℤ L.Λ)) :
    (dualLat L).B ((Module.finBasis ℤ L.Λ).dualBasis i) ((Module.finBasis ℤ L.Λ).dualBasis j) =
      dualGramMat L i j := by
  set b := Module.finBasis ℤ L.Λ
  change (fun k => ((b.dualBasis i (b k) : ℤ) : ℚ)) ⬝ᵥ
      (dualGramMat L *ᵥ fun l => ((b.dualBasis j (b l) : ℤ) : ℚ)) = dualGramMat L i j
  simp_rw [Module.Basis.dualBasis_apply_self, Int.cast_ite, Int.cast_one, Int.cast_zero]
  simp [dotProduct, Matrix.mulVec]

/-- The dual lattice has the same `ℤ`-rank as `L`. -/
theorem rkL_dualLat (L : EucLat) : rkL (dualLat L) ⊤ = rkL L ⊤ := by
  simp only [rkL, finrank_top]
  change Module.finrank ℤ (Module.Dual ℤ L.Λ) = Module.finrank ℤ L.Λ
  rw [Module.finrank_eq_card_basis (Module.finBasis ℤ L.Λ).dualBasis, Fintype.card_fin]

/-- The squared covolume of `dualLat L` is the inverse of the squared covolume of `L`. -/
theorem detSq_dualLat (L : EucLat) : detSq (dualLat L) ⊤ = (detSq L ⊤)⁻¹ := by
  set b := Module.finBasis ℤ L.Λ
  let bTop : Module.Basis (Fin (Module.finrank ℤ L.Λ)) ℤ (⊤ : Submodule ℤ L.Λ) :=
    b.map Submodule.topEquiv.symm
  let bDual : Module.Basis (Fin (Module.finrank ℤ L.Λ)) ℤ (dualLat L).Λ := b.dualBasis
  let bDualTop : Module.Basis (Fin (Module.finrank ℤ L.Λ)) ℤ (⊤ : Submodule ℤ (dualLat L).Λ) :=
    bDual.map Submodule.topEquiv.symm
  rw [detSq_eq L ⊤ bTop, detSq_eq (dualLat L) ⊤ bDualTop]
  have hL : (Matrix.of fun i j => ((L.B (bTop i) (bTop j) : ℚ) : ℝ)) =
      (Rat.castHom ℝ).mapMatrix (gramMat L b) := by
    ext i j; rfl
  have hD : (Matrix.of fun i j => (((dualLat L).B (bDualTop i) (bDualTop j) : ℚ) : ℝ)) =
      (Rat.castHom ℝ).mapMatrix (dualGramMat L) := by
    ext i j
    change (((dualLat L).B ((Module.finBasis ℤ L.Λ).dualBasis i)
      ((Module.finBasis ℤ L.Λ).dualBasis j) : ℚ) : ℝ) = ((dualGramMat L i j : ℚ) : ℝ)
    rw [dualLat_B_dualBasis]
  rw [hL, hD, ← RingHom.map_det (Rat.castHom ℝ), ← RingHom.map_det (Rat.castHom ℝ)]
  have hG : (gramMat L b).PosDef := gramMat_posDef L b b.linearIndependent
  have hunit : IsUnit (gramMat L b).det := hG.det_pos.ne'.isUnit
  have hdet : (dualGramMat L).det = (gramMat L b).det⁻¹ :=
    eq_inv_of_mul_eq_one_left ((gramMat L b).det_nonsing_inv_mul_det hunit)
  rw [hdet, map_inv₀, abs_inv]

/-- The normalized determinant of `dualLat L` is the inverse of the normalized determinant of `L`. -/
theorem nd_dualLat (L : EucLat) : nd (dualLat L) ⊤ = (nd L ⊤)⁻¹ := by
  rw [nd, nd, detSq_dualLat, rkL_dualLat, Real.inv_rpow (detSq_pos L ⊤).le]

/-- The bilinear form of `dualLat L` computed in any `ℤ`-basis of `L.Λ`. -/
theorem dualLat_B_eq (L : EucLat) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Module.Basis ι ℤ L.Λ) (f g : Module.Dual ℤ L.Λ) :
    (dualLat L).B f g =
      (fun i => (f (b' i) : ℚ)) ⬝ᵥ ((gramMat L b')⁻¹ *ᵥ fun j => (g (b' j) : ℚ)) := by
  set b := Module.finBasis ℤ L.Λ
  let e : Fin (Module.finrank ℤ L.Λ) ≃ ι := b.indexEquiv b'
  set b'' : Module.Basis (Fin (Module.finrank ℤ L.Λ)) ℤ L.Λ := b'.reindex e.symm with hb''
  let P : Matrix _ _ ℚ := (b.toMatrix b'').map (Int.castRingHom ℚ)
  let Q : Matrix _ _ ℚ := (b''.toMatrix b).map (Int.castRingHom ℚ)
  have hPQ : P * Q = 1 := by
    have h1 : (b.toMatrix b'') * (b''.toMatrix b) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip b b''
    calc
      P * Q = ((b.toMatrix b'') * (b''.toMatrix b)).map (Int.castRingHom ℚ) :=
        Matrix.map_mul.symm
      _ = (1 : Matrix _ _ ℤ).map (Int.castRingHom ℚ) := by rw [h1]
      _ = 1 := Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)
  have hQP : Q * P = 1 := by
    have h1 : (b''.toMatrix b) * (b.toMatrix b'') = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip b'' b
    calc
      Q * P = ((b''.toMatrix b) * (b.toMatrix b'')).map (Int.castRingHom ℚ) :=
        Matrix.map_mul.symm
      _ = (1 : Matrix _ _ ℤ).map (Int.castRingHom ℚ) := by rw [h1]
      _ = 1 := Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)
  have hGb'' : gramMat L b'' = Pᵀ * gramMat L b * P := by
    have key : ∀ i, b'' i = ∑ k, (b.toMatrix b'' k i) • b k := by
      intro i
      simp [Module.Basis.toMatrix_apply]
    ext i j
    simp only [gramMat, Matrix.of_apply]
    rw [key i, key j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
      zsmul_eq_mul, gramMat, Matrix.of_apply, P]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hG_unit : IsUnit (gramMat L b).det :=
    (gramMat_posDef L b b.linearIndependent).det_pos.ne'.isUnit
  have hGinv'' : (gramMat L b'')⁻¹ = Q * (gramMat L b)⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hGb'']
    calc
      Pᵀ * gramMat L b * P * (Q * (gramMat L b)⁻¹ * Qᵀ)
          = Pᵀ * (gramMat L b * ((P * Q) * (gramMat L b)⁻¹)) * Qᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Pᵀ * (gramMat L b * (gramMat L b)⁻¹) * Qᵀ := by rw [hPQ, Matrix.one_mul]
      _ = Pᵀ * Qᵀ := by rw [Matrix.mul_nonsing_inv _ hG_unit, Matrix.mul_one]
      _ = (Q * P)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hQP, Matrix.transpose_one]
  have hsub : gramMat L b'' = (gramMat L b').submatrix e e := by
    ext i j; simp [gramMat, hb'']
  have hG'_unit : IsUnit (gramMat L b').det :=
    (gramMat_posDef L b' b'.linearIndependent).det_pos.ne'.isUnit
  have hsub_inv : (gramMat L b'')⁻¹ = (gramMat L b')⁻¹.submatrix e e := by
    apply Matrix.inv_eq_right_inv
    rw [hsub, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hG'_unit,
      Matrix.submatrix_one_equiv]
  have hvec : ∀ (h : Module.Dual ℤ L.Λ),
      (fun i => (h (b'' i) : ℚ)) = Pᵀ *ᵥ (fun k => (h (b k) : ℚ)) := by
    intro h
    ext i
    have key : b'' i = ∑ k, (b.toMatrix b'' k i) • b k := by
      simp [Module.Basis.toMatrix_apply]
    rw [key, map_sum]
    simp only [map_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.map_apply, eq_intCast, P]
  have step1 : (dualLat L).B f g =
      (fun i => (f (b'' i) : ℚ)) ⬝ᵥ ((gramMat L b'')⁻¹ *ᵥ fun j => (g (b'' j) : ℚ)) := by
    rw [hvec f, hvec g, hGinv'']
    set u : Fin (Module.finrank ℤ L.Λ) → ℚ := fun k => (f (b k) : ℚ)
    set w : Fin (Module.finrank ℤ L.Λ) → ℚ := fun k => (g (b k) : ℚ)
    change u ⬝ᵥ ((gramMat L b)⁻¹ *ᵥ w) =
      (Pᵀ *ᵥ u) ⬝ᵥ ((Q * (gramMat L b)⁻¹ * Qᵀ) *ᵥ (Pᵀ *ᵥ w))
    symm
    calc (Pᵀ *ᵥ u) ⬝ᵥ ((Q * (gramMat L b)⁻¹ * Qᵀ) *ᵥ (Pᵀ *ᵥ w))
        = (u ᵥ* P) ⬝ᵥ (((Q * (gramMat L b)⁻¹ * Qᵀ) * Pᵀ) *ᵥ w) := by
            rw [Matrix.mulVec_transpose P u, Matrix.mulVec_mulVec]
      _ = (u ᵥ* P) ⬝ᵥ ((Q * (gramMat L b)⁻¹) *ᵥ w) := by
            rw [Matrix.mul_assoc (Q * (gramMat L b)⁻¹), ← Matrix.transpose_mul, hPQ,
              Matrix.transpose_one, Matrix.mul_one]
      _ = (u ᵥ* P) ⬝ᵥ (Q *ᵥ ((gramMat L b)⁻¹ *ᵥ w)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = ((u ᵥ* P) ᵥ* Q) ⬝ᵥ ((gramMat L b)⁻¹ *ᵥ w) :=
            Matrix.dotProduct_mulVec (u ᵥ* P) Q ((gramMat L b)⁻¹ *ᵥ w)
      _ = u ⬝ᵥ ((gramMat L b)⁻¹ *ᵥ w) := by
            rw [Matrix.vecMul_vecMul, hPQ, Matrix.vecMul_one]
  rw [step1, hsub_inv]
  have hcomp : ∀ (h : Module.Dual ℤ L.Λ) i, h (b'' i) = h (b' (e i)) := by
    intro h i; simp [hb'']
  simp only [hcomp, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  have hinner : ∀ i, ∑ y, (gramMat L b')⁻¹ i (e y) * (g (b' (e y)) : ℚ) =
      ∑ j, (gramMat L b')⁻¹ i j * (g (b' j) : ℚ) :=
    fun i => Equiv.sum_comp e (fun j => (gramMat L b')⁻¹ i j * (g (b' j) : ℚ))
  simp_rw [hinner]
  exact Equiv.sum_comp e (fun i => (f (b' i) : ℚ) * ∑ j, (gramMat L b')⁻¹ i j * (g (b' j) : ℚ))

/-- Precomposition by an isometry of `L` is an isometry of `dualLat L`. -/
theorem dualLat_B_comp (L : EucLat) (φ : L.Λ ≃ₗ[ℤ] L.Λ)
    (hφ : ∀ x y, L.B (φ x) (φ y) = L.B x y) (f g : Module.Dual ℤ L.Λ) :
    (dualLat L).B (f.comp φ.toLinearMap) (g.comp φ.toLinearMap) = (dualLat L).B f g := by
  set b := Module.finBasis ℤ L.Λ
  have hG : gramMat L (b.map φ) = gramMat L b := by
    ext i j
    simp [gramMat, hφ]
  have h1 := dualLat_B_eq L b (f.comp φ.toLinearMap) (g.comp φ.toLinearMap)
  have h2 := dualLat_B_eq L (b.map φ) f g
  rw [hG] at h2
  exact h1.trans h2.symm

end U12A1
