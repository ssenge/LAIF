import Mathlib
import CycA
import U12A1_Defs
import U12L19_Norm
import U12L19_RdLat
import U12A6_Hyp

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Embedding lattices, quotient lattices, and module-lattice structure over `ℤ[ζ_c]`

Defines:
* general sublattice utilities (`subEuc`, `detSq_subEuc_top`, `detSq_map_isom`,
  `detSq_sup_of_orth`, `finrank_ker_add_finrank_range`, `l105Idx_proved`, `l105Add_proved`),
* the weighted Hermitian form `wtNormSq` and weighted module lattice `subLat`,
* the scaled ring lattice `ringLat` (`P = R` with norm `w ‖·‖` and `nd P = w ν_c`),
* the embedding lattice `embLat` ([1, Definition 11.9]) over `R = 𝓞 K`,
* the last-coordinate projection `zProj`, the inclusion `embIncl`, and the `ModLat` structure
  `embMod` of conductor `c` and rank `k + 1`,
* the `ζ`-stability rank divisibility and image-rank lemmas used for [1, Lemma 11.5] and
  [1, Proposition 11.8].
-/

open CycA U12A1 Polynomial Algebra NumberField Matrix

namespace U12A6

/-! ### General Euclidean lattice utilities -/

section GenLat

/-- A sublattice `W` of a Euclidean lattice `L` viewed as a `EucLat` with the restricted form. -/
noncomputable def subEuc (L : EucLat) (W : Submodule ℤ L.Λ) : EucLat where
  Λ := ↥W
  B := LinearMap.mk₂ ℤ (fun x y => L.B x.1 y.1)
    (fun x₁ x₂ y => by simp)
    (fun m x y => by simp)
    (fun x y₁ y₂ => by simp)
    (fun m x y => by simp)
  symm := fun x y => L.symm x.1 y.1
  pos := fun x hx => L.pos x.1 (fun h => hx (Subtype.ext h))
  free := by
    have : Module.Finite ℤ ↥W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
    exact Module.free_of_finite_type_torsion_free'
  fin := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)

/-- An isometric `ℤ`-linear map between Euclidean lattices is injective. -/
theorem isom_injective {L₁ L₂ : EucLat} (f : L₁.Λ →ₗ[ℤ] L₂.Λ)
    (hf : ∀ x y, L₂.B (f x) (f y) = L₁.B x y) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  have hpos : 0 < L₁.B x x := L₁.pos x hne
  have hzero : L₂.B (f x) (f x) = 0 := by simp [hx]
  rw [hf] at hzero
  exact hpos.ne' hzero

/-- An isometric linear map preserves `rkL`, `detSq`, and `nd` of every sublattice. -/
theorem rkL_map_isom {L₁ L₂ : EucLat} (f : L₁.Λ →ₗ[ℤ] L₂.Λ)
    (hf : ∀ x y, L₂.B (f x) (f y) = L₁.B x y) (W : Submodule ℤ L₁.Λ) :
    rkL L₂ (W.map f) = rkL L₁ W := by
  let e0 : ↥W →ₗ[ℤ] ↥(W.map f) :=
    { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun m x => Subtype.ext (map_smul f m x.1) }
  let e : ↥W ≃ₗ[ℤ] ↥(W.map f) :=
    LinearEquiv.ofBijective e0
      ⟨fun a b hab => Subtype.ext (isom_injective f hf (congrArg Subtype.val hab)),
       fun ⟨y, hy⟩ => by
         rcases hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact (LinearEquiv.finrank_eq e).symm

theorem detSq_map_isom {L₁ L₂ : EucLat} (f : L₁.Λ →ₗ[ℤ] L₂.Λ)
    (hf : ∀ x y, L₂.B (f x) (f y) = L₁.B x y) (W : Submodule ℤ L₁.Λ) :
    detSq L₂ (W.map f) = detSq L₁ W := by
  let e0 : ↥W →ₗ[ℤ] ↥(W.map f) :=
    { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun m x => Subtype.ext (map_smul f m x.1) }
  let e : ↥W ≃ₗ[ℤ] ↥(W.map f) :=
    LinearEquiv.ofBijective e0
      ⟨fun a b hab => Subtype.ext (isom_injective f hf (congrArg Subtype.val hab)),
       fun ⟨y, hy⟩ => by
         rcases hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  let b := Module.finBasis ℤ W
  rw [detSq_eq L₂ (W.map f) (b.map e), detSq]
  apply congrArg (fun M : Matrix _ _ ℝ => |M.det|)
  ext i j
  simp only [Matrix.of_apply, Module.Basis.map_apply]
  change ((L₂.B (f (b i).1) (f (b j).1) : ℚ) : ℝ) = ((L₁.B (b i).1 (b j).1 : ℚ) : ℝ)
  rw [hf]

theorem nd_map_isom {L₁ L₂ : EucLat} (f : L₁.Λ →ₗ[ℤ] L₂.Λ)
    (hf : ∀ x y, L₂.B (f x) (f y) = L₁.B x y) (W : Submodule ℤ L₁.Λ) :
    nd L₂ (W.map f) = nd L₁ W := by
  simp only [nd, detSq_map_isom f hf W, rkL_map_isom f hf W]

theorem rkL_subEuc_sub (L : EucLat) (W : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L W).Λ) :
    rkL (subEuc L W) U = rkL L (U.map W.subtype) :=
  (rkL_map_isom (L₁ := subEuc L W) (L₂ := L) W.subtype (fun _ _ => rfl) U).symm

theorem detSq_subEuc_sub (L : EucLat) (W : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L W).Λ) :
    detSq (subEuc L W) U = detSq L (U.map W.subtype) :=
  (detSq_map_isom (L₁ := subEuc L W) (L₂ := L) W.subtype (fun _ _ => rfl) U).symm

theorem rkL_subEuc_top (L : EucLat) (W : Submodule ℤ L.Λ) :
    rkL (subEuc L W) ⊤ = rkL L W := by
  rw [rkL_subEuc_sub]
  change rkL L ((⊤ : Submodule ℤ ↥W).map W.subtype) = rkL L W
  rw [Submodule.map_top, Submodule.range_subtype]

theorem detSq_subEuc_top (L : EucLat) (W : Submodule ℤ L.Λ) :
    detSq (subEuc L W) ⊤ = detSq L W := by
  rw [detSq_subEuc_sub]
  change detSq L ((⊤ : Submodule ℤ ↥W).map W.subtype) = detSq L W
  rw [Submodule.map_top, Submodule.range_subtype]

/-- Rank-nullity over `ℤ` for a `ℤ`-linear map between Euclidean lattices. -/
theorem finrank_ker_add_finrank_range {L₁ L₂ : EucLat} (f : L₁.Λ →ₗ[ℤ] L₂.Λ) :
    rkL L₁ (LinearMap.ker f) + rkL L₂ (LinearMap.range f) = rkL L₁ ⊤ := by
  let R := LinearMap.range f
  have : Module.Finite ℤ ↥R := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian R)
  have : Module.Free ℤ ↥R := Module.free_of_finite_type_torsion_free'
  let bR := Module.finBasis ℤ R
  have hlift : ∀ i, ∃ u : L₁.Λ, f u = (bR i).1 := fun i => (bR i).2
  let s : ↥R →ₗ[ℤ] L₁.Λ := bR.constr ℤ (fun i => (hlift i).choose)
  have hfs : ∀ y : ↥R, f (s y) = y.1 := by
    intro y
    conv_lhs => rw [← bR.sum_repr y]
    rw [map_sum, map_sum]
    simp only [map_zsmul, s, Module.Basis.constr_basis]
    have hsum : (∑ i, bR.repr y i • (bR i).1) = y.1 := by
      have h := congrArg Subtype.val (bR.sum_repr y)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hlift i).choose_spec]
  let e : L₁.Λ ≃ₗ[ℤ] ↥(LinearMap.ker f) × ↥R :=
    { toFun := fun x => (⟨x - s ⟨f x, ⟨x, rfl⟩⟩, by
        simp [LinearMap.mem_ker, hfs]⟩, ⟨f x, ⟨x, rfl⟩⟩)
      map_add' := fun x₁ x₂ => by
        have hadd : (⟨f (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ : ↥R) =
            ⟨f x₁, ⟨x₁, rfl⟩⟩ + ⟨f x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext (map_add f x₁ x₂)
        apply Prod.ext
        · apply Subtype.ext
          change x₁ + x₂ - s ⟨f (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ =
            (x₁ - s ⟨f x₁, ⟨x₁, rfl⟩⟩) + (x₂ - s ⟨f x₂, ⟨x₂, rfl⟩⟩)
          rw [hadd, map_add]; abel
        · exact hadd
      map_smul' := fun m x => by
        have hsm : (⟨f (m • x), ⟨m • x, rfl⟩⟩ : ↥R) = m • ⟨f x, ⟨x, rfl⟩⟩ :=
          Subtype.ext (map_zsmul f m x)
        apply Prod.ext
        · apply Subtype.ext
          change m • x - s ⟨f (m • x), ⟨m • x, rfl⟩⟩ = m • (x - s ⟨f x, ⟨x, rfl⟩⟩)
          rw [hsm, map_zsmul, smul_sub]
        · exact hsm
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun x => by simp
      right_inv := fun ⟨⟨k, hk⟩, y⟩ => by
        have hk0 : f k = 0 := hk
        have hfy : f (k + s y) = y.1 := by simp [hk0, hfs]
        have heq : (⟨f (k + s y), ⟨k + s y, rfl⟩⟩ : ↥R) = y := Subtype.ext hfy
        apply Prod.ext
        · apply Subtype.ext
          change k + s y - s ⟨f (k + s y), ⟨k + s y, rfl⟩⟩ = k
          rw [heq]; abel
        · exact heq }
  have : Module.Finite ℤ ↥(LinearMap.ker f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker f))
  rw [rkL, rkL, rkL_top, LinearEquiv.finrank_eq e, Module.finrank_prod]

/-- Proof of [1, Lemma 10.5 (Index)] for `O = ℤ` on every `EucLat`. -/
theorem l105Idx_proved : L105Idx := by
  intro L W W' hle hrk
  let b : Module.Basis (Fin (rkL L W)) ℤ W := Module.finBasis ℤ W
  let b' : Module.Basis (Fin (rkL L W')) ℤ W' := Module.finBasis ℤ W'
  let P : Matrix (Fin (rkL L W')) (Fin (rkL L W)) ℤ :=
    Matrix.of fun k i => b'.repr ⟨(b i).1, hle (b i).2⟩ k
  let eFin : Fin (rkL L W) ≃ Fin (rkL L W') := finCongr hrk
  let Psq : Matrix (Fin (rkL L W')) (Fin (rkL L W')) ℤ :=
    P.submatrix _root_.id eFin.symm
  let b1 : Module.Basis (Fin (rkL L W')) ℤ W := b.reindex eFin
  have hlin : ∀ i, (b1 i : L.Λ) = ∑ k, Psq k i • (b' k : L.Λ) := by
    intro i
    have h := congrArg (fun y : W' => (y : L.Λ)) (b'.sum_repr ⟨(b1 i).1, hle (b1 i).2⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbi : (⟨(b1 i).1, hle (b1 i).2⟩ : W') = ⟨(b (eFin.symm i)).1, hle (b (eFin.symm i)).2⟩ :=
      Subtype.ext (congrArg (fun x : ↥W => (x : L.Λ)) (Module.Basis.reindex_apply b eFin i))
    simp only [Psq, P, Matrix.submatrix_apply, _root_.id_eq, Matrix.of_apply, hbi]
  have hgram : gramB L W b1 = (Psq.map (Int.castRingHom ℚ))ᵀ * gramB L W' b' *
      Psq.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [gramB, gramMat, Matrix.of_apply]
    rw [hlin i, hlin j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
      zsmul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdetW : detSq L W = |((gramB L W b1).det : ℝ)| := by
    rw [detSq_eq L W b1]
    have hm : (Matrix.of fun i j => ((L.B (b1 i) (b1 j) : ℚ) : ℝ)) =
        (Rat.castHom ℝ).mapMatrix (gramB L W b1) := by ext i j; rfl
    rw [hm, ← RingHom.map_det (Rat.castHom ℝ)]
    rfl
  have hdetW' : detSq L W' = |((gramB L W' b').det : ℝ)| := by
    rw [detSq_eq L W' b']
    have hm : (Matrix.of fun i j => ((L.B (b' i) (b' j) : ℚ) : ℝ)) =
        (Rat.castHom ℝ).mapMatrix (gramB L W' b') := by ext i j; rfl
    rw [hm, ← RingHom.map_det (Rat.castHom ℝ)]
    rfl
  have hdet_eq : (gramB L W b1).det = ((Psq.det : ℤ) : ℚ) ^ 2 * (gramB L W' b').det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hmap : (Psq.map (Int.castRingHom ℚ)).det = ((Psq.det : ℤ) : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) Psq).symm
    rw [hmap]; ring
  have hposW : 0 < detSq L W := detSq_pos L W
  have hposW' : 0 < detSq L W' := detSq_pos L W'
  rw [hdetW] at hposW ⊢
  rw [hdetW'] at hposW' ⊢
  have hdet_r : ((gramB L W b1).det : ℝ) = (Psq.det : ℝ) ^ 2 * ((gramB L W' b').det : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) hdet_eq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using this
  rw [hdet_r, abs_mul, abs_pow]
  have hne : Psq.det ≠ 0 := by
    intro h0
    rw [hdet_eq, h0] at hposW
    simp at hposW
  have hge1 : (1 : ℝ) ≤ |(Psq.det : ℝ)| ^ 2 := by
    have h1 : (1 : ℤ) ≤ |Psq.det| := Int.one_le_abs hne
    have h1r : (1 : ℝ) ≤ |(Psq.det : ℝ)| := by exact_mod_cast h1
    nlinarith
  nlinarith

/-- Proof of the kernel primitivity clause `L105Add` for every pair of Euclidean lattices. -/
theorem l105Add_proved : L105Add := by
  intro L L' f _ x ⟨n, hn, hnx⟩
  rw [LinearMap.mem_ker] at hnx ⊢
  rw [map_nsmul] at hnx
  have hzn : ((n : ℤ) • f x) = 0 := by simpa [natCast_zsmul] using hnx
  have : Module.IsTorsionFree ℤ L'.Λ := inferInstance
  exact (smul_eq_zero.mp hzn).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- For an orthogonal direct sum of two sublattices `A ⊔ B` (`A ⊓ B = ⊥` and `B(a, b) = 0`),
the squared covolume factors and the rank adds. -/
theorem detSq_sup_of_orth (L : EucLat) (A B : Submodule ℤ L.Λ)
    (hdisj : A ⊓ B = ⊥) (horth : ∀ a ∈ A, ∀ b ∈ B, L.B a b = 0) :
    detSq L (A ⊔ B) = detSq L A * detSq L B ∧ rkL L (A ⊔ B) = rkL L A + rkL L B := by
  let e0 : ↥A × ↥B →ₗ[ℤ] ↥(A ⊔ B) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel)
      map_smul' := fun m p => Subtype.ext (by
        change m • p.1.1 + m • p.2.1 = m • (p.1.1 + p.2.1); rw [smul_add]) }
  let e : (↥A × ↥B) ≃ₗ[ℤ] ↥(A ⊔ B) :=
    LinearEquiv.ofBijective e0
      ⟨fun p q hpq => by
        have h : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
          have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
          calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - q.1.1 - p.2.1 := by abel
            _ = (q.1.1 + q.2.1) - q.1.1 - p.2.1 := by rw [hval]
            _ = q.2.1 - p.2.1 := by abel
        have hmemA : p.1.1 - q.1.1 ∈ A := A.sub_mem p.1.2 q.1.2
        have hmemB : p.1.1 - q.1.1 ∈ B := by rw [h]; exact B.sub_mem q.2.2 p.2.2
        have h0 : p.1.1 - q.1.1 = 0 := by
          have : p.1.1 - q.1.1 ∈ A ⊓ B := ⟨hmemA, hmemB⟩
          rw [hdisj] at this
          exact this
        have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
        have h2 : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (h.symm.trans h0)).symm
        exact Prod.ext h1 h2,
       fun ⟨x, hx⟩ => by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  have : Module.Finite ℤ ↥A := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian A)
  have : Module.Finite ℤ ↥B := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian B)
  have hrk : rkL L (A ⊔ B) = rkL L A + rkL L B := by
    rw [rkL, rkL, rkL, ← LinearEquiv.finrank_eq e, Module.finrank_prod]
  let bA : Module.Basis (Fin (rkL L A)) ℤ A := Module.finBasis ℤ A
  let bB : Module.Basis (Fin (rkL L B)) ℤ B := Module.finBasis ℤ B
  let bAB : Module.Basis (Fin (rkL L A) ⊕ Fin (rkL L B)) ℤ ↥(A ⊔ B) := (bA.prod bB).map e
  rw [detSq_eq L (A ⊔ B) bAB, detSq, detSq]
  have hmat :
      (Matrix.of fun i j => ((L.B (bAB i) (bAB j) : ℚ) : ℝ)) =
        Matrix.fromBlocks
          (Matrix.of fun i j => ((L.B (bA i) (bA j) : ℚ) : ℝ))
          0
          0
          (Matrix.of fun i j => ((L.B (bB i) (bB j) : ℚ) : ℝ)) := by
    have hinl : ∀ i, (bAB (Sum.inl i) : L.Λ) = (bA i : L.Λ) := fun i => by
      simp only [bAB, Module.Basis.map_apply]
      change (bA.prod bB (Sum.inl i)).1.1 + (bA.prod bB (Sum.inl i)).2.1 = (bA i).1
      rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
      simp
    have hinr : ∀ j, (bAB (Sum.inr j) : L.Λ) = (bB j : L.Λ) := fun j => by
      simp only [bAB, Module.Basis.map_apply]
      change (bA.prod bB (Sum.inr j)).1.1 + (bA.prod bB (Sum.inr j)).2.1 = (bB j).1
      rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
      simp
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, hinl]
      | inr j =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hinl, hinr]
        rw [horth (bA i).1 (bA i).2 (bB j).1 (bB j).2]
        simp
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hinl, hinr]
        rw [L.symm, horth (bA j).1 (bA j).2 (bB i).1 (bB i).2]
        simp
      | inr j =>
        simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, hinr]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, abs_mul]
  exact ⟨rfl, hrk⟩

end GenLat

/-! ### Cyclotomic form lemmas and the scaled ring lattice -/

/-- Unconditional positivity of `CycC.nu c` for every `c ≠ 0`. -/
theorem nu_pos_uncond (c : ℕ) [NeZero c] : 0 < CycC.nu c := by
  let K := CyclotomicField c ℚ
  have : IsCyclotomicExtension {c} ℚ K := CyclotomicField.isCyclotomicExtension c ℚ
  rw [← U12L19.nuField_eq_nu c K]
  unfold U12L19.nuField
  apply Real.sqrt_pos.mpr
  apply div_pos
  · rw [NumberField.rootDiscr_def]
    have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have habs : (0 : ℝ) < |(NumberField.discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
    rw [Int.cast_abs]
    exact Real.rpow_pos_of_pos habs _
  · exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

section FormAndRing

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]

lemma form_add_left (x₁ x₂ y : K) :
    U12L19.form c K (x₁ + x₂) y = U12L19.form c K x₁ y + U12L19.form c K x₂ y := by
  simp [U12L19.form, add_mul, mul_add]

lemma form_add_right (x y₁ y₂ : K) :
    U12L19.form c K x (y₁ + y₂) = U12L19.form c K x y₁ + U12L19.form c K x y₂ := by
  simp [U12L19.form, mul_add]

lemma form_zsmul_left' (m : ℤ) (x y : K) :
    U12L19.form c K (m • x) y = m * U12L19.form c K x y := by
  unfold U12L19.form
  rw [smul_mul_assoc, map_zsmul]
  simp [mul_left_comm]

lemma form_zsmul_right' (m : ℤ) (x y : K) :
    U12L19.form c K x (m • y) = m * U12L19.form c K x y := by
  unfold U12L19.form
  rw [map_zsmul, mul_smul_comm, map_zsmul]
  simp [mul_left_comm]

lemma form_self_nonneg (x : K) : 0 ≤ U12L19.form c K x x := by
  by_cases hx : x = 0
  · subst hx; simp [U12L19.form]
  · exact (U12L19.form_self_pos c K hx).le

lemma form_one_one : U12L19.form c K 1 1 = 1 := by
  unfold U12L19.form
  have h1 : U12L19.cj c K 1 = 1 := map_one _
  rw [h1, mul_one]
  have htr : Algebra.trace ℚ K (1 : K) = (Module.finrank ℚ K : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
    simpa [nsmul_eq_mul] using h
  rw [htr]
  have hpos : (Module.finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma form_mul_root {z : K} (hz : z ^ c = 1) (x y : K) :
    U12L19.form c K (z * x) (z * y) = U12L19.form c K x y := by
  unfold U12L19.form
  have hcj : U12L19.cj c K (z * y) = z⁻¹ * U12L19.cj c K y := by
    rw [map_mul, U12L19.cj_root c K hz]
  have hne : z ≠ 0 := by
    intro h0; rw [h0, zero_pow (NeZero.ne c)] at hz; exact zero_ne_one hz
  rw [hcj]
  congr 2
  field_simp

/-- The canonical primitive `c`-th root of unity as an element of `𝓞 K`. -/
noncomputable def zetaR : 𝓞 K :=
  ⟨IsCyclotomicExtension.zeta c ℚ K,
    (IsCyclotomicExtension.zeta_spec c ℚ K).isIntegral (NeZero.pos c)⟩

lemma zetaR_coe : (zetaR c K : K) = IsCyclotomicExtension.zeta c ℚ K := rfl

lemma zetaR_pow_c : zetaR c K ^ c = 1 := by
  apply Subtype.ext
  exact (IsCyclotomicExtension.zeta_spec c ℚ K).pow_eq_one

lemma zetaR_isRoot_cyclotomic : aeval (zetaR c K) (cyclotomic c ℤ) = 0 := by
  apply Subtype.ext
  have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
    (zetaR c K) (cyclotomic c ℤ)
  change (IsScalarTower.toAlgHom ℤ (𝓞 K) K) (aeval (zetaR c K) (cyclotomic c ℤ)) = 0
  rw [← h1]
  have hr := (IsCyclotomicExtension.zeta_spec c ℚ K).isRoot_cyclotomic (NeZero.pos c)
  simp only [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hr

/-- The scaled ring lattice `P = 𝓞 K` with bilinear form `w2 * form c K`. -/
noncomputable def ringLat (w2 : ℚ) (hw : 0 < w2) : EucLat where
  Λ := 𝓞 K
  B := LinearMap.mk₂ ℤ (fun x y => w2 * U12L19.form c K (x : K) (y : K))
    (fun x₁ x₂ y => by push_cast; rw [form_add_left]; ring)
    (fun m x y => by
      have hm : ((m • x : 𝓞 K) : K) = m • (x : K) := rfl
      rw [hm, form_zsmul_left', zsmul_eq_mul]; ring)
    (fun x y₁ y₂ => by push_cast; rw [form_add_right]; ring)
    (fun m x y => by
      have hm : ((m • y : 𝓞 K) : K) = m • (y : K) := rfl
      rw [hm, form_zsmul_right', zsmul_eq_mul]; ring)
  symm := fun x y => by simp only [LinearMap.mk₂_apply, U12L19.form_symm]
  pos := fun x hx => by
    simp only [LinearMap.mk₂_apply]
    exact mul_pos hw (U12L19.form_self_pos c K (fun h => hx (Subtype.ext h)))
  free := inferInstance
  fin := inferInstance

theorem rkL_ringLat_top (w2 : ℚ) (hw : 0 < w2) :
    rkL (ringLat c K w2 hw) ⊤ = c.totient := by
  rw [rkL_top]
  change Module.finrank ℤ (𝓞 K) = c.totient
  rw [NumberField.RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank c K]

/-- Squared covolume of the scaled ring lattice `ringLat c K w2 hw`. -/
theorem detSq_ringLat_top (w2 : ℚ) (hw : 0 < w2) :
    detSq (ringLat c K w2 hw) ⊤ = (w2 : ℝ) ^ c.totient * (CycC.nu c) ^ (2 * c.totient) := by
  classical
  let b0 : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (𝓞 K) :=
    NumberField.RingOfIntegers.basis K
  let bTop : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ
      (⊤ : Submodule ℤ (ringLat c K w2 hw).Λ) :=
    b0.map (Submodule.topEquiv (R := ℤ) (M := 𝓞 K)).symm
  rw [detSq_eq (ringLat c K w2 hw) ⊤ bTop]
  have hmat :
      (Matrix.of fun i j => (((ringLat c K w2 hw).B (bTop i) (bTop j) : ℚ) : ℝ)) =
        (w2 : ℝ) • ((Rat.castHom ℝ).mapMatrix (U12L19.gram c K (NumberField.integralBasis K))) := by
    ext i j
    change ((w2 * U12L19.form c K ((b0 i : 𝓞 K) : K) ((b0 j : 𝓞 K) : K) : ℚ) : ℝ) =
      (w2 : ℝ) * ((U12L19.form c K (NumberField.integralBasis K i)
        (NumberField.integralBasis K j) : ℚ) : ℝ)
    rw [NumberField.integralBasis_apply, NumberField.integralBasis_apply]
    push_cast
    rfl
  rw [hmat, Matrix.det_smul, ← RingHom.map_det (Rat.castHom ℝ)]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = c.totient := by
    have h1 := Module.finrank_eq_card_basis (NumberField.integralBasis K)
    rw [IsCyclotomicExtension.Rat.finrank c K] at h1
    exact h1.symm
  rw [hcard, abs_mul, abs_of_pos (pow_pos (Rat.cast_pos.mpr hw) _)]
  congr 1
  simp only [Rat.coe_castHom]
  have hnd := U12L19.nd_integralBasis c K
  rw [U12L19.nuField_eq_nu c K] at hnd
  have hfin : Module.finrank ℚ K = c.totient := IsCyclotomicExtension.Rat.finrank c K
  rw [hfin] at hnd
  set g : ℝ := (((U12L19.gram c K (NumberField.integralBasis K)).det : ℚ) : ℝ)
  have hg_pos : 0 < g := by
    have hdet := U12L19.det_gram_integralBasis c K
    have hgq : 0 < (U12L19.gram c K (NumberField.integralBasis K)).det := by
      rw [hdet]
      apply div_pos
      · exact abs_pos.mpr (Rat.cast_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
      · exact pow_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)) _
    exact Rat.cast_pos.mpr hgq
  rw [abs_of_pos hg_pos]
  have htot_pos : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  have hnd_pow : (CycC.nu c) ^ (2 * c.totient) = g := by
    rw [← hnd]
    unfold U12L19.ndOfGram
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hg_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hg_pos.le]
    have hexp : (1 / 2 : ℝ) * (1 / (c.totient : ℝ)) * ((2 * c.totient : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [hexp, Real.rpow_one]
  exact hnd_pow.symm

/-- The normalized determinant of `P = ringLat c K w2 hw` is `√w2 * ν_c`. -/
theorem nd_ringLat_top (w2 : ℚ) (hw : 0 < w2) :
    nd (ringLat c K w2 hw) ⊤ = Real.sqrt (w2 : ℝ) * CycC.nu c := by
  rw [nd, detSq_ringLat_top c K w2 hw, rkL_ringLat_top c K w2 hw]
  have hw_pos : (0 : ℝ) < (w2 : ℝ) := Rat.cast_pos.mpr hw
  have hnu_pos : 0 < CycC.nu c := nu_pos_uncond c
  have htot_pos : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)
  rw [Real.mul_rpow (pow_nonneg hw_pos.le _) (pow_nonneg hnu_pos.le _),
    ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hnu_pos.le, Real.sqrt_eq_rpow]
  congr 1
  · congr 1; field_simp
  · have hexp : ((2 * c.totient : ℕ) : ℝ) * (1 / (2 * (c.totient : ℝ))) = 1 := by
      push_cast; field_simp
    rw [hexp, Real.rpow_one]

end FormAndRing

/-! ### Weighted sublattices and the embedding lattice -/

section Embedding

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]

/-- Weighted squared norm `∑ i, wt i * form c K (u i) (u i)` on `Fin k → K`. -/
noncomputable def wtNormSq {k : ℕ} (wt : Fin k → ℚ) (u : Fin k → K) : ℚ :=
  ∑ i, wt i * U12L19.form c K (u i) (u i)

lemma wtNormSq_nonneg {k : ℕ} (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (u : Fin k → K) :
    0 ≤ wtNormSq c K wt u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hwt i).le (form_self_nonneg c K (u i))

lemma wtNormSq_pos {k : ℕ} (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) {u : Fin k → K} (hu : u ≠ 0) :
    0 < wtNormSq c K wt u := by
  have ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hwt i).le (form_self_nonneg c K (u i)))
    ⟨i₀, Finset.mem_univ _, mul_pos (hwt i₀) (U12L19.form_self_pos c K hi₀)⟩

/-- An `𝓞 K`-submodule `M` of `(Fin k → 𝓞 K)` equipped with the weighted Hermitian form as a
`EucLat`. -/
noncomputable def subLat (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) : EucLat where
  Λ := ↥M
  B := LinearMap.mk₂ ℤ
    (fun x y => ∑ i, wt i * U12L19.form c K (x.1 i : K) (y.1 i : K))
    (fun x₁ x₂ y => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, form_add_left, mul_add,
        Finset.sum_add_distrib])
    (fun m x y => by
      have hsm : ∀ i, (((m • x : ↥M).1 i : 𝓞 K) : K) = m • ((x.1 i : 𝓞 K) : K) := fun _ => rfl
      simp only [hsm, form_zsmul_left']
      rw [zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun x y₁ y₂ => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, form_add_right, mul_add,
        Finset.sum_add_distrib])
    (fun m x y => by
      have hsm : ∀ i, (((m • y : ↥M).1 i : 𝓞 K) : K) = m • ((y.1 i : 𝓞 K) : K) := fun _ => rfl
      simp only [hsm, form_zsmul_right']
      rw [zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
  symm := fun x y => by
    simp only [LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [U12L19.form_symm]
  pos := fun x hx => by
    simp only [LinearMap.mk₂_apply]
    have hne : (fun i => (x.1 i : K)) ≠ 0 := by
      intro h0
      apply hx
      apply Subtype.ext
      funext i
      exact Subtype.ext (congr_fun h0 i)
    exact wtNormSq_pos c K wt hwt hne
  free := by
    have : Module.Finite ℤ ↥(M.restrictScalars ℤ) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (M.restrictScalars ℤ))
    have : Module.Finite ℤ ↥M := this
    exact Module.free_of_finite_type_torsion_free'
  fin := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (M.restrictScalars ℤ))

/-- Left embedding `(Fin k → 𝓞 K) → (Fin k → K) × K`, `x ↦ (x, 0)`. -/
def embLeft (k : ℕ) : (Fin k → 𝓞 K) →ₗ[ℤ] (Fin k → K) × K where
  toFun x := (fun i => (x i : K), 0)
  map_add' x y := by ext i <;> simp
  map_smul' m x := by ext i <;> simp

/-- Right embedding `𝓞 K → (Fin k → K) × K`, `a ↦ (a • t, a)`. -/
def embRight (k : ℕ) (t : Fin k → K) : 𝓞 K →ₗ[ℤ] (Fin k → K) × K where
  toFun a := a • (t, (1 : K))
  map_add' a b := add_smul a b (t, (1 : K))
  map_smul' m a := by
    apply Prod.ext
    · ext i
      change ((m • a : 𝓞 K) : K) * t i = m • ((a : K) * t i)
      have hm : ((m • a : 𝓞 K) : K) = m • (a : K) := rfl
      rw [hm, zsmul_eq_mul, zsmul_eq_mul]
      ring
    · change ((m • a : 𝓞 K) : K) * 1 = m • ((a : K) * 1)
      have hm : ((m • a : 𝓞 K) : K) = m • (a : K) := rfl
      rw [hm, zsmul_eq_mul, zsmul_eq_mul]
      ring

/-- Underlying `ℤ`-submodule of the embedding lattice ([1, Definition 11.9]):
`(M × 0) ⊔ span_ℤ { r • (t, 1) | r ∈ 𝓞 K } ⊆ (Fin k → K) × K`. -/
def embSub (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K) :
    Submodule ℤ ((Fin k → K) × K) :=
  (M.restrictScalars ℤ).map (embLeft K k) ⊔
    Submodule.span ℤ (Set.range fun r : 𝓞 K => r • (t, (1 : K)))

omit [NumberField K] in
lemma span_embRight_eq_range (k : ℕ) (t : Fin k → K) :
    Submodule.span ℤ (Set.range fun r : 𝓞 K => r • (t, (1 : K))) =
      LinearMap.range (embRight K k t) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨r, rfl⟩

theorem mem_embSub_iff (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K)
    (v : (Fin k → K) × K) :
    v ∈ embSub K k M t ↔
      ∃ m ∈ M, ∃ a : 𝓞 K, v = (fun i => (m i : K) + (a : K) * t i, (a : K)) := by
  unfold embSub
  rw [span_embRight_eq_range, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨m, hm, a, ?_⟩
    ext i
    · simp [embLeft, embRight, Algebra.smul_def]
    · simp [embLeft, embRight, Algebra.smul_def]
  · rintro ⟨m, hm, a, rfl⟩
    refine ⟨embLeft K k m, ⟨m, hm, rfl⟩, embRight K k t a, ⟨a, rfl⟩, ?_⟩
    ext i
    · simp [embLeft, embRight, Algebra.smul_def]
    · simp [embLeft, embRight, Algebra.smul_def]

/-- `ℤ`-linear equivalence `(↥M × 𝓞 K) ≃ₗ[ℤ] ↥(embSub K k M t)`. -/
noncomputable def embEquiv (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K) :
    (↥M × 𝓞 K) ≃ₗ[ℤ] ↥(embSub K k M t) :=
  let f : ↥M × 𝓞 K →ₗ[ℤ] ↥(embSub K k M t) :=
    { toFun := fun p =>
        ⟨(fun i => (p.1.1 i : K) + (p.2 : K) * t i, (p.2 : K)),
          (mem_embSub_iff K k M t _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
      map_add' := fun p q => by
        apply Subtype.ext
        apply Prod.ext
        · ext i
          change ((p.1.1 i : K) + (q.1.1 i : K)) + ((p.2 : K) + (q.2 : K)) * t i =
            ((p.1.1 i : K) + (p.2 : K) * t i) + ((q.1.1 i : K) + (q.2 : K) * t i)
          ring
        · rfl
      map_smul' := fun n p => by
        apply Subtype.ext
        apply Prod.ext
        · ext i
          change n • (p.1.1 i : K) + (n • (p.2 : K)) * t i =
            n • ((p.1.1 i : K) + (p.2 : K) * t i)
          rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
          ring
        · rfl }
  LinearEquiv.ofBijective f
    ⟨fun p q hpq => by
      have h2 : (p.2 : K) = (q.2 : K) := congrArg (fun v => v.1.2) hpq
      have ha : p.2 = q.2 := Subtype.ext h2
      have h1 : ∀ i, (p.1.1 i : K) + (p.2 : K) * t i = (q.1.1 i : K) + (q.2 : K) * t i :=
        fun i => congr_fun (congrArg (fun v => v.1.1) hpq) i
      have hm : p.1 = q.1 := by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        have hi := h1 i
        rw [h2] at hi
        exact add_right_cancel hi
      exact Prod.ext hm ha,
     fun ⟨v, hv⟩ => by
      rcases (mem_embSub_iff K k M t v).mp hv with ⟨m, hm, a, rfl⟩
      exact ⟨(⟨m, hm⟩, a), rfl⟩⟩

theorem embEquiv_apply (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K)
    (p : ↥M × 𝓞 K) :
    (embEquiv K k M t p).1 = (fun i => (p.1.1 i : K) + (p.2 : K) * t i, (p.2 : K)) := rfl

/-- The embedding lattice over `R = 𝓞 K` ([1, Definition 11.9]):
`X = (M × 0) + R(t, 1)` with bilinear form
`B ((y, a)) ((y', a')) = ∑ i, wt i * form c K (y i) (y' i) + w2 * form c K a a'`. -/
noncomputable def embLat (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) : EucLat where
  Λ := ↥(embSub K k M t)
  B := LinearMap.mk₂ ℤ
    (fun v v' =>
      (∑ i, wt i * U12L19.form c K (v.1.1 i) (v'.1.1 i)) + w2 * U12L19.form c K v.1.2 v'.1.2)
    (fun v₁ v₂ v' => by
      simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        form_add_left, mul_add, Finset.sum_add_distrib]
      ring)
    (fun m v v' => by
      simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        form_zsmul_left']
      rw [zsmul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · ring)
    (fun v v₁ v₂ => by
      simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        form_add_right, mul_add, Finset.sum_add_distrib]
      ring)
    (fun m v v' => by
      simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        form_zsmul_right']
      rw [zsmul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · ring)
  symm := fun v v' => by
    simp only [LinearMap.mk₂_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [U12L19.form_symm]
    · rw [U12L19.form_symm]
  pos := fun v hv => by
    simp only [LinearMap.mk₂_apply]
    have h1 : 0 ≤ wtNormSq c K wt v.1.1 := wtNormSq_nonneg c K wt hwt v.1.1
    have h2 : 0 ≤ w2 * U12L19.form c K v.1.2 v.1.2 :=
      mul_nonneg hw.le (form_self_nonneg c K v.1.2)
    by_cases h10 : v.1.1 = 0
    · have h20 : v.1.2 ≠ 0 := by
        intro h2z
        apply hv
        apply Subtype.ext
        exact Prod.ext h10 h2z
      have hpos2 : 0 < w2 * U12L19.form c K v.1.2 v.1.2 :=
        mul_pos hw (U12L19.form_self_pos c K h20)
      change 0 < wtNormSq c K wt v.1.1 + w2 * U12L19.form c K v.1.2 v.1.2
      linarith
    · have hpos1 : 0 < wtNormSq c K wt v.1.1 := wtNormSq_pos c K wt hwt h10
      change 0 < wtNormSq c K wt v.1.1 + w2 * U12L19.form c K v.1.2 v.1.2
      linarith
  free := by
    have : Module.Finite ℤ ↥M :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (M.restrictScalars ℤ))
    have : Module.Free ℤ ↥M := Module.free_of_finite_type_torsion_free'
    exact Module.Free.of_equiv (embEquiv K k M t)
  fin := by
    have : Module.Finite ℤ ↥M :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (M.restrictScalars ℤ))
    exact Module.Finite.equiv (embEquiv K k M t)

/-- The last-coordinate projection `z : embLat →ₗ[ℤ] 𝓞 K` ([1, Definition 11.9]). -/
noncomputable def zProj (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) :
    (embLat c K k M wt hwt t w2 hw).Λ →ₗ[ℤ] 𝓞 K :=
  (LinearMap.snd ℤ ↥M (𝓞 K)).comp (embEquiv K k M t).symm.toLinearMap

theorem zProj_embEquiv (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (p : ↥M × 𝓞 K) :
    zProj c K k M wt hwt t w2 hw (embEquiv K k M t p) = p.2 := by
  change ((embEquiv K k M t).symm (embEquiv K k M t p)).2 = p.2
  rw [LinearEquiv.symm_apply_apply]

theorem zProj_coe (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (v : (embLat c K k M wt hwt t w2 hw).Λ) :
    ((zProj c K k M wt hwt t w2 hw v : 𝓞 K) : K) = v.1.2 := by
  have h := (embEquiv K k M t).apply_symm_apply v
  set p := (embEquiv K k M t).symm v
  have hz : zProj c K k M wt hwt t w2 hw v = p.2 := by
    rw [← h, zProj_embEquiv]
  rw [hz, ← h]
  rfl

/-- `zProj` is a contraction from `embLat` to `ringLat`. -/
theorem zProj_contraction (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (v : (embLat c K k M wt hwt t w2 hw).Λ) :
    (ringLat c K w2 hw).B (zProj c K k M wt hwt t w2 hw v) (zProj c K k M wt hwt t w2 hw v) ≤
      (embLat c K k M wt hwt t w2 hw).B v v := by
  change w2 * U12L19.form c K (zProj c K k M wt hwt t w2 hw v : K)
      (zProj c K k M wt hwt t w2 hw v : K) ≤
    wtNormSq c K wt v.1.1 + w2 * U12L19.form c K v.1.2 v.1.2
  rw [zProj_coe]
  linarith [wtNormSq_nonneg c K wt hwt v.1.1]

/-- Isometric inclusion of `subLat` into `embLat` as `M × 0`. -/
noncomputable def embIncl (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) :
    (subLat c K k M wt hwt).Λ →ₗ[ℤ] (embLat c K k M wt hwt t w2 hw).Λ :=
  (embEquiv K k M t).toLinearMap.comp (LinearMap.inl ℤ ↥M (𝓞 K))

theorem embIncl_apply (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x : ↥M) :
    (embIncl c K k M wt hwt t w2 hw x).1 = (fun i => (x.1 i : K), 0) := by
  change (embEquiv K k M t (x, 0)).1 = _
  rw [embEquiv_apply]
  apply Prod.ext
  · ext i; simp
  · simp

theorem embIncl_isom (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x y : (subLat c K k M wt hwt).Λ) :
    (embLat c K k M wt hwt t w2 hw).B (embIncl c K k M wt hwt t w2 hw x)
      (embIncl c K k M wt hwt t w2 hw y) = (subLat c K k M wt hwt).B x y := by
  have hx : ((embIncl c K k M wt hwt t w2 hw x : ↥(embSub K k M t)).1) = (fun i => (x.1 i : K), 0) :=
    embIncl_apply c K k M wt hwt t w2 hw x
  have hy : ((embIncl c K k M wt hwt t w2 hw y : ↥(embSub K k M t)).1) = (fun i => (y.1 i : K), 0) :=
    embIncl_apply c K k M wt hwt t w2 hw y
  change (∑ i, wt i * U12L19.form c K
        (((embIncl c K k M wt hwt t w2 hw x : ↥(embSub K k M t)).1).1 i)
        (((embIncl c K k M wt hwt t w2 hw y : ↥(embSub K k M t)).1).1 i)) +
      w2 * U12L19.form c K ((embIncl c K k M wt hwt t w2 hw x : ↥(embSub K k M t)).1).2
        ((embIncl c K k M wt hwt t w2 hw y : ↥(embSub K k M t)).1).2 =
    ∑ i, wt i * U12L19.form c K (x.1 i : K) (y.1 i : K)
  rw [hx, hy]
  simp [U12L19.form]

theorem range_embIncl (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) :
    LinearMap.range (embIncl c K k M wt hwt t w2 hw) =
      LinearMap.ker (zProj c K k M wt hwt t w2 hw) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    exact zProj_embEquiv c K k M wt hwt t w2 hw (x, 0)
  · intro hv
    let v' : ↥(embSub K k M t) := v
    refine ⟨((embEquiv K k M t).symm v').1, ?_⟩
    have h2 : ((embEquiv K k M t).symm v').2 = 0 := hv
    have hpair : (((embEquiv K k M t).symm v').1, (0 : 𝓞 K)) = (embEquiv K k M t).symm v' :=
      Prod.ext rfl h2.symm
    change embEquiv K k M t (((embEquiv K k M t).symm v').1, 0) = v'
    rw [hpair, LinearEquiv.apply_symm_apply]

/-- For `x ∈ M`, the vector `(t - x, 1)` inside `embLat` ([1, Lemma 11.10 (a)]). -/
noncomputable def embVec (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x : ↥M) : (embLat c K k M wt hwt t w2 hw).Λ :=
  embEquiv K k M t (-x, 1)

theorem embVec_val (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x : ↥M) :
    (embVec c K k M wt hwt t w2 hw x).1 = (fun i => t i - (x.1 i : K), 1) := by
  unfold embVec
  rw [embEquiv_apply]
  apply Prod.ext
  · ext i
    change -(x.1 i : K) + (1 : K) * t i = t i - (x.1 i : K)
    ring
  · rfl

theorem embVec_zProj (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x : ↥M) :
    zProj c K k M wt hwt t w2 hw (embVec c K k M wt hwt t w2 hw x) = 1 :=
  zProj_embEquiv c K k M wt hwt t w2 hw (-x, 1)

theorem embVec_B (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (x : ↥M) :
    (embLat c K k M wt hwt t w2 hw).B (embVec c K k M wt hwt t w2 hw x)
      (embVec c K k M wt hwt t w2 hw x) =
      wtNormSq c K wt (fun i => t i - (x.1 i : K)) + w2 := by
  change wtNormSq c K wt (embVec c K k M wt hwt t w2 hw x).1.1 +
      w2 * U12L19.form c K (embVec c K k M wt hwt t w2 hw x).1.2
        (embVec c K k M wt hwt t w2 hw x).1.2 = _
  rw [embVec_val, form_one_one, mul_one]

/-- Every element `v ∈ embLat` with `zProj v = 1` is of the form `embVec x` for a unique `x : ↥M`. -/
theorem eq_embVec_of_zProj_eq_one (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (v : (embLat c K k M wt hwt t w2 hw).Λ)
    (hv : zProj c K k M wt hwt t w2 hw v = 1) :
    v = embVec c K k M wt hwt t w2 hw (-((embEquiv K k M t).symm v).1) := by
  let v' : ↥(embSub K k M t) := v
  have h2 : ((embEquiv K k M t).symm v').2 = 1 := hv
  have hpair : (((embEquiv K k M t).symm v').1, (1 : 𝓞 K)) = (embEquiv K k M t).symm v' :=
    Prod.ext rfl h2.symm
  change v' = embEquiv K k M t (-(-((embEquiv K k M t).symm v').1), 1)
  rw [neg_neg, hpair, LinearEquiv.apply_symm_apply]

/-! ### Action of `ζ` and `ModLat` structure on `embLat` -/

/-- Multiplication by `r : 𝓞 K` on `embSub K k M t`. -/
noncomputable def embSmul (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K)
    (r : 𝓞 K) : ↥(embSub K k M t) →ₗ[ℤ] ↥(embSub K k M t) :=
  let smulM : ↥M →ₗ[ℤ] ↥M :=
    { toFun := fun m => r • m
      map_add' := fun m₁ m₂ => smul_add r m₁ m₂
      map_smul' := fun n m => by
        change r • (n • m) = n • (r • m)
        rw [smul_comm] }
  (embEquiv K k M t).toLinearMap.comp
    ((LinearMap.prodMap smulM (LinearMap.mulLeft ℤ r)).comp
      (embEquiv K k M t).symm.toLinearMap)

theorem embSmul_val (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K)
    (r : 𝓞 K) (v : ↥(embSub K k M t)) :
    (embSmul K k M t r v).1 = (fun i => (r : K) * v.1.1 i, (r : K) * v.1.2) := by
  have hv := (embEquiv K k M t).apply_symm_apply v
  set p := (embEquiv K k M t).symm v
  have h1 : (embSmul K k M t r v).1 =
      (fun i => ((r • p.1).1 i : K) + ((r * p.2 : 𝓞 K) : K) * t i, ((r * p.2 : 𝓞 K) : K)) :=
    rfl
  rw [h1, ← hv, embEquiv_apply]
  apply Prod.ext
  · ext i
    change (r : K) * (p.1.1 i : K) + ((r : K) * (p.2 : K)) * t i =
      (r : K) * ((p.1.1 i : K) + (p.2 : K) * t i)
    ring
  · rfl

theorem embSmul_mul (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K)
    (r₁ r₂ : 𝓞 K) :
    embSmul K k M t (r₁ * r₂) = (embSmul K k M t r₁).comp (embSmul K k M t r₂) := by
  apply LinearMap.ext; intro v
  apply Subtype.ext
  rw [embSmul_val, LinearMap.comp_apply, embSmul_val, embSmul_val]
  apply Prod.ext
  · ext i
    change ((r₁ : K) * (r₂ : K)) * v.1.1 i = (r₁ : K) * ((r₂ : K) * v.1.1 i)
    ring
  · change ((r₁ : K) * (r₂ : K)) * v.1.2 = (r₁ : K) * ((r₂ : K) * v.1.2)
    ring

theorem embSmul_one (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K) :
    embSmul K k M t 1 = LinearMap.id := by
  apply LinearMap.ext; intro v
  apply Subtype.ext
  rw [embSmul_val, LinearMap.id_apply]
  apply Prod.ext
  · ext i; simp
  · simp

/-- The `ℤ`-algebra homomorphism `𝓞 K →ₐ[ℤ] End_ℤ (embSub K k M t)`. -/
noncomputable def embSmulAlgHom (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (t : Fin k → K) :
    𝓞 K →ₐ[ℤ] Module.End ℤ ↥(embSub K k M t) where
  toFun := embSmul K k M t
  map_one' := embSmul_one K k M t
  map_mul' := embSmul_mul K k M t
  map_zero' := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [embSmul_val]
    apply Prod.ext
    · ext i; simp
    · simp
  map_add' r₁ r₂ := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [embSmul_val]
    change (fun i => ((r₁ : K) + (r₂ : K)) * v.1.1 i, ((r₁ : K) + (r₂ : K)) * v.1.2) =
      (embSmul K k M t r₁ v).1 + (embSmul K k M t r₂ v).1
    rw [embSmul_val, embSmul_val]
    apply Prod.ext
    · ext i; change ((r₁ : K) + (r₂ : K)) * v.1.1 i = (r₁ : K) * v.1.1 i + (r₂ : K) * v.1.1 i; ring
    · change ((r₁ : K) + (r₂ : K)) * v.1.2 = (r₁ : K) * v.1.2 + (r₂ : K) * v.1.2; ring
  commutes' n := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [embSmul_val]
    have halg : (algebraMap ℤ (Module.End ℤ ↥(embSub K k M t)) n v).1 = n • v.1 := rfl
    rw [halg]
    apply Prod.ext
    · ext i
      change algebraMap ℤ K n * v.1.1 i = n • v.1.1 i
      rw [eq_intCast, zsmul_eq_mul]
    · change algebraMap ℤ K n * v.1.2 = n • v.1.2
      rw [eq_intCast, zsmul_eq_mul]

/-- The isometry `ζ` on `embLat` as a `ℤ`-linear equivalence. -/
noncomputable def embZetaEquiv (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) :
    (embLat c K k M wt hwt t w2 hw).Λ ≃ₗ[ℤ] (embLat c K k M wt hwt t w2 hw).Λ :=
  (LinearEquiv.ofLinear
    (embSmul K k M t (zetaR c K))
    (embSmul K k M t (zetaR c K ^ (c - 1)))
    (by
      rw [← embSmul_mul, ← pow_succ', Nat.sub_add_cancel (NeZero.one_le), zetaR_pow_c, embSmul_one])
    (by
      rw [← embSmul_mul, ← pow_succ, Nat.sub_add_cancel (NeZero.one_le), zetaR_pow_c, embSmul_one]) :
    ↥(embSub K k M t) ≃ₗ[ℤ] ↥(embSub K k M t))

theorem embZetaEquiv_iso (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (v v' : (embLat c K k M wt hwt t w2 hw).Λ) :
    (embLat c K k M wt hwt t w2 hw).B (embZetaEquiv c K k M wt hwt t w2 hw v)
      (embZetaEquiv c K k M wt hwt t w2 hw v') =
      (embLat c K k M wt hwt t w2 hw).B v v' := by
  have hz : (zetaR c K : K) ^ c = 1 := (IsCyclotomicExtension.zeta_spec c ℚ K).pow_eq_one
  let v0 : ↥(embSub K k M t) := v
  let v0' : ↥(embSub K k M t) := v'
  change (∑ i, wt i * U12L19.form c K ((embSmul K k M t (zetaR c K) v0).1.1 i)
        ((embSmul K k M t (zetaR c K) v0').1.1 i)) +
      w2 * U12L19.form c K (embSmul K k M t (zetaR c K) v0).1.2
        (embSmul K k M t (zetaR c K) v0').1.2 =
    (∑ i, wt i * U12L19.form c K (v0.1.1 i) (v0'.1.1 i)) + w2 * U12L19.form c K v0.1.2 v0'.1.2
  rw [embSmul_val, embSmul_val]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [form_mul_root c K hz]
  · rw [form_mul_root c K hz]

theorem zProj_embZetaEquiv (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (v : (embLat c K k M wt hwt t w2 hw).Λ) :
    zProj c K k M wt hwt t w2 hw (embZetaEquiv c K k M wt hwt t w2 hw v) =
      zetaR c K * zProj c K k M wt hwt t w2 hw v := by
  let v' : ↥(embSub K k M t) := v
  have h : ((zProj c K k M wt hwt t w2 hw (embZetaEquiv c K k M wt hwt t w2 hw v) : 𝓞 K) : K) =
      ((zetaR c K * zProj c K k M wt hwt t w2 hw v : 𝓞 K) : K) := by
    rw [zProj_coe]
    change ((embSmul K k M t (zetaR c K) v').1).2 =
      (zetaR c K : K) * (zProj c K k M wt hwt t w2 hw v : K)
    rw [embSmul_val, zProj_coe]
  exact Subtype.ext h

/-- When `M` has full `ℤ`-rank `k * φ(c)`, `embLat` is a module lattice of conductor `c` and
rank `k + 1` ([1, Lemma 11.10 (c)] over `ℤ[ζ_c]`). -/
noncomputable def embMod (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (hM : Module.finrank ℤ ↥M = k * c.totient)
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2) :
    ModLat (embLat c K k M wt hwt t w2 hw) c (k + 1) where
  ζ := (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap
  iso := embZetaEquiv_iso c K k M wt hwt t w2 hw
  root := by
    have h := Polynomial.aeval_algHom_apply (embSmulAlgHom K k M t) (zetaR c K) (cyclotomic c ℤ)
    rw [zetaR_isRoot_cyclotomic c K, map_zero] at h
    exact h
  rank := by
    have : Module.Finite ℤ ↥M :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (M.restrictScalars ℤ))
    change Module.finrank ℤ ↥(embSub K k M t) = (k + 1) * c.totient
    rw [← LinearEquiv.finrank_eq (embEquiv K k M t), Module.finrank_prod, hM,
      NumberField.RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank c K]
    ring

/-! ### `ζ`-stability rank divisibility and image rank -/

/-- Any `ζ`-stable `ℤ`-submodule `W` of `embLat` has `ℤ`-rank divisible by `φ(c)`
([1, Lemma 11.5 (a)] over `ℤ[ζ_c]`). -/
theorem finrank_dvd_of_zeta_stable (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (W : Submodule ℤ (embLat c K k M wt hwt t w2 hw).Λ)
    (hW : W.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap ≤ W) :
    c.totient ∣ rkL (embLat c K k M wt hwt t w2 hw) W := by
  let V := (Fin k → K) × K
  let Wq : Submodule ℚ V := Submodule.span ℚ (Set.range fun x : ↥W => x.1.1)
  have hWq_smul_zeta : ∀ v ∈ Wq, (zetaR c K : K) • v ∈ Wq := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, rfl⟩
      have hx' : embZetaEquiv c K k M wt hwt t w2 hw x.1 ∈ W := hW ⟨x.1, x.2, rfl⟩
      have hval : (embZetaEquiv c K k M wt hwt t w2 hw x.1).1 = (zetaR c K : K) • x.1.1 := by
        ext i
        · exact congr_fun (congrArg Prod.fst (embSmul_val K k M t (zetaR c K) x.1)) i
        · exact congrArg Prod.snd (embSmul_val K k M t (zetaR c K) x.1)
      rw [← hval]
      exact Submodule.subset_span ⟨⟨_, hx'⟩, rfl⟩
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂; rw [smul_add]; exact Wq.add_mem hu₁ hu₂
    · intro q u _ hu
      have hcomm : (zetaR c K : K) • (q • u) = q • ((zetaR c K : K) • u) := by
        ext i <;> simp [Algebra.smul_def, mul_left_comm]
      rw [hcomm]
      exact Wq.smul_mem q hu
  -- The `ℚ`-subalgebra of `K` stabilizing `Wq` contains `ζ`, hence is all of `K`.
  let S : Subalgebra ℚ K :=
    { carrier := {a : K | ∀ v ∈ Wq, a • v ∈ Wq}
      mul_mem' := fun {a b} ha hb v hv => by rw [mul_smul]; exact ha _ (hb v hv)
      one_mem' := fun v hv => by simpa using hv
      add_mem' := fun {a b} ha hb v hv => by rw [add_smul]; exact Wq.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by simp
      algebraMap_mem' := fun q v hv => by
        have h : algebraMap ℚ K q • v = q • v := algebraMap_smul K q v
        rw [h]; exact Wq.smul_mem q hv }
  have hStop : S = ⊤ := by
    have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := K)
      (IsCyclotomicExtension.zeta_spec c ℚ K)
    rw [_root_.eq_top_iff, ← htop, Algebra.adjoin_le_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact hWq_smul_zeta
  let Wk : Submodule K V :=
    { carrier := Wq
      add_mem' := Wq.add_mem'
      zero_mem' := Wq.zero_mem'
      smul_mem' := fun a v hv => by
        have ha : a ∈ S := by rw [hStop]; trivial
        exact ha v hv }
  have hWq_eq_Wk : Wq = Wk.restrictScalars ℚ := rfl
  -- Show `Module.finrank ℚ Wq = Module.finrank ℤ W`.
  have : Module.Finite ℤ ↥W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  have : Module.Free ℤ ↥W := Module.free_of_finite_type_torsion_free'
  let valEmb : (embLat c K k M wt hwt t w2 hw).Λ →ₗ[ℤ] V := (embSub K k M t).subtype
  let b := Module.finBasis ℤ W
  let bV : Fin (rkL (embLat c K k M wt hwt t w2 hw) W) → ↥Wq :=
    fun i => ⟨valEmb (b i).1, Submodule.subset_span ⟨b i, rfl⟩⟩
  have hbV_li : LinearIndependent ℚ bV := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    set D : ℕ := ∏ j, (g j).den with hD_def
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (g j).den_pos
    have hDq_pos : (0 : ℚ) < D := Nat.cast_pos.mpr hD_pos
    let z : Fin (rkL (embLat c K k M wt hwt t w2 hw) W) → ℤ :=
      fun j => (∏ l ∈ Finset.univ.erase j, ((g l).den : ℤ)) * (g j).num
    have hz_eq : ∀ j, ((z j : ℤ) : ℚ) = (D : ℚ) * g j := by
      intro j
      have hsplit : (D : ℚ) =
          (∏ l ∈ Finset.univ.erase j, ((g l).den : ℚ)) * ((g j).den : ℚ) := by
        rw [hD_def, Nat.cast_prod, ← Finset.prod_erase_mul Finset.univ
          (fun l => ((g l).den : ℚ)) (Finset.mem_univ j)]
      have hnum : ((g j).den : ℚ) * g j = ((g j).num : ℚ) := by
        have hden : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g j).den_ne_zero
        have h := congrArg (fun x : ℚ => x * ((g j).den : ℚ)) (g j).num_div_den
        rw [div_mul_cancel₀ _ hden] at h
        rw [mul_comm]; exact h.symm
      simp only [z, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hsplit, mul_assoc, hnum]
    have hsum0 : (∑ j, z j • b j : ↥W) = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      have hV0 : ∑ j, g j • valEmb (b j).1 = (0 : V) := by
        have h := congrArg Subtype.val hg
        simpa [bV] using h
      have hDz : ∑ j, (z j : ℚ) • valEmb (b j).1 = (0 : V) := by
        simp_rw [hz_eq, mul_smul, ← Finset.smul_sum, hV0, smul_zero]
      have hcoe : valEmb (∑ j, z j • b j : ↥W).1 = ∑ j, (z j : ℚ) • valEmb (b j).1 := by
        rw [Submodule.coe_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SetLike.val_smul, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      change valEmb (∑ j, z j • b j : ↥W).1 = 0
      rw [hcoe, hDz]
    have hzi : z i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent z hsum0 i
    have hgi : (D : ℚ) * g i = 0 := by rw [← hz_eq i, hzi, Int.cast_zero]
    exact (mul_eq_zero.mp hgi).resolve_left hDq_pos.ne'
  have hbV_span : ⊤ ≤ Submodule.span ℚ (Set.range bV) := by
    rintro ⟨v, hv⟩ _
    have hsub : Wq ≤ (Submodule.span ℚ (Set.range bV)).map Wq.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      have hxV : valEmb x.1 = ∑ i, (b.repr x i : ℚ) • valEmb (b i).1 := by
        have h1 : x.1 = ∑ i, b.repr x i • (b i).1 := by
          conv_lhs => rw [hx]
          simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      refine ⟨∑ i, (b.repr x i : ℚ) • bV i, ?_, ?_⟩
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · simp only [Submodule.coe_subtype, Submodule.coe_sum, SetLike.val_smul, bV]
        exact hxV.symm
    rcases hsub hv with ⟨u, hu, huval⟩
    have : u = ⟨v, hv⟩ := Subtype.ext huval
    rwa [← this]
  let bWq : Module.Basis (Fin (rkL (embLat c K k M wt hwt t w2 hw) W)) ℚ ↥Wq :=
    Module.Basis.mk hbV_li hbV_span
  have hfinWq : Module.finrank ℚ ↥Wq = rkL (embLat c K k M wt hwt t w2 hw) W := by
    rw [Module.finrank_eq_card_basis bWq, Fintype.card_fin]
  have : Module.Finite ℚ ↥Wq := Module.Finite.of_basis bWq
  have : Module.Finite ℚ ↥Wk := ‹Module.Finite ℚ ↥Wq›
  have : Module.Finite K ↥Wk := Module.Finite.of_restrictScalars_finite ℚ K ↥Wk
  have hmul := Module.finrank_mul_finrank ℚ K ↥Wk
  rw [IsCyclotomicExtension.Rat.finrank c K] at hmul
  have hfinWk : Module.finrank ℚ ↥Wk = rkL (embLat c K k M wt hwt t w2 hw) W := hfinWq
  rw [hfinWk] at hmul
  exact ⟨Module.finrank K ↥Wk, hmul.symm⟩

/-- If `W` is a `ζ`-stable `ℤ`-submodule of `embLat` with `1 ∈ zProj(W)`, then `zProj(W)` has
full `ℤ`-rank `φ(c)` in `ringLat`. -/
theorem finrank_zProj_eq_totient (k : ℕ) (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (t : Fin k → K) (w2 : ℚ) (hw : 0 < w2)
    (W : Submodule ℤ (embLat c K k M wt hwt t w2 hw).Λ)
    (hW : W.map (embZetaEquiv c K k M wt hwt t w2 hw).toLinearMap ≤ W)
    (h1 : ∃ v ∈ W, zProj c K k M wt hwt t w2 hw v = 1) :
    rkL (ringLat c K w2 hw) (W.map (zProj c K k M wt hwt t w2 hw)) = c.totient := by
  let Z : Submodule ℤ (𝓞 K) := W.map (zProj c K k M wt hwt t w2 hw)
  have hZ_mul : ∀ a ∈ Z, zetaR c K * a ∈ Z := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨embZetaEquiv c K k M wt hwt t w2 hw v, hW ⟨v, hv, rfl⟩,
      zProj_embZetaEquiv c K k M wt hwt t w2 hw v⟩
  have h1Z : (1 : 𝓞 K) ∈ Z := by
    rcases h1 with ⟨v, hv, hv1⟩
    exact ⟨v, hv, hv1⟩
  have hpowZ : ∀ j : ℕ, zetaR c K ^ j ∈ Z := by
    intro j
    induction j with
    | zero => simpa using h1Z
    | succ j ih => rw [pow_succ']; exact hZ_mul _ ih
  let pb := (IsCyclotomicExtension.zeta_spec c ℚ K).powerBasis ℚ
  have hdim : pb.dim = c.totient := by
    have h1 := pb.finrank
    rw [IsCyclotomicExtension.Rat.finrank c K] at h1
    exact h1.symm
  let fam : Fin pb.dim → ↥Z := fun i => ⟨zetaR c K ^ (i : ℕ), hpowZ i⟩
  have hfam_li : LinearIndependent ℤ fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hK : ∑ j : Fin pb.dim, (g j : ℚ) • pb.basis j = (0 : K) := by
      have h0 : (∑ j : Fin pb.dim, g j • (fam j).1 : 𝓞 K) = 0 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hg
      have h0K : algebraMap (𝓞 K) K (∑ j : Fin pb.dim, g j • (fam j).1) = 0 := by
        rw [h0, map_zero]
      rw [map_sum] at h0K
      rw [← h0K]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpbj : pb.basis j = algebraMap (𝓞 K) K (zetaR c K) ^ (j : ℕ) := by
        rw [PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen]; rfl
      rw [hpbj, map_zsmul]
      change (g j : ℚ) • (algebraMap (𝓞 K) K (zetaR c K)) ^ (j : ℕ) =
        g j • algebraMap (𝓞 K) K (zetaR c K ^ (j : ℕ))
      rw [map_pow, Int.cast_smul_eq_zsmul ℚ]
    have hqi : (g i : ℚ) = 0 := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
      (fun j => (g j : ℚ)) hK i
    exact Int.cast_eq_zero.mp hqi
  have : Module.Finite ℤ ↥Z := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Z)
  have hge : c.totient ≤ rkL (ringLat c K w2 hw) Z := by
    rw [← hdim]
    have hcard : pb.dim ≤ Module.finrank ℤ ↥Z := by
      simpa [Fintype.card_fin] using hfam_li.fintype_card_le_finrank
    exact hcard
  have hle : rkL (ringLat c K w2 hw) Z ≤ c.totient := by
    rw [← rkL_ringLat_top c K w2 hw, rkL_top]
    exact Submodule.finrank_le Z
  exact le_antisymm hle hge

end Embedding

end U12A6
