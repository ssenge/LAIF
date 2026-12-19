import Mathlib
import CycA
import U12A1_Defs

/-!
# Stable sublattices of a Euclidean lattice

A `ζ`-stable sublattice `F` of a Euclidean lattice `L` is a Euclidean lattice for the restricted
form; squared covolumes, ranks and normalized determinants of its sublattices agree with those
computed in `L`.
-/

open CycA U12A1

set_option linter.unusedSectionVars false

namespace U12Y2

/-- `F` is stable under the isometry `ζ` of the module lattice `M`. -/
def Stable {L : EucLat} {c k : ℕ} (M : ModLat L c k) (F : Submodule ℤ L.Λ) : Prop :=
  ∀ x ∈ F, M.ζ x ∈ F

/-- A sublattice `F` of `L` as a Euclidean lattice. -/
@[reducible] noncomputable def subEuc (L : EucLat) (F : Submodule ℤ L.Λ) : EucLat where
  Λ := F
  B := L.B.compl₁₂ F.subtype F.subtype
  symm := fun x y => L.symm x y
  pos := fun x hx => L.pos x (fun h => hx (Subtype.ext h))
  free := inferInstance
  fin := inferInstance

theorem subEuc_B (L : EucLat) (F : Submodule ℤ L.Λ) (x y : F) :
    (subEuc L F).B x y = L.B (x : L.Λ) (y : L.Λ) := rfl

/-- Image of a sublattice of `F` in `L`. -/
def img (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) : Submodule ℤ L.Λ :=
  U.map F.subtype

theorem rkL_img (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) :
    rkL L (img L F U) = rkL (subEuc L F) U :=
  (Submodule.equivMapOfInjective F.subtype F.injective_subtype U).finrank_eq.symm

theorem detSq_img (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) :
    detSq L (img L F U) = detSq (subEuc L F) U := by
  let e := Submodule.equivMapOfInjective F.subtype F.injective_subtype U
  let b := Module.finBasis ℤ U
  rw [detSq_eq L (img L F U) (b.map e), detSq]
  congr 2

theorem nd_img (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) :
    nd L (img L F U) = nd (subEuc L F) U := by
  unfold nd; rw [rkL_img, detSq_img]

theorem ndQ_img (L : EucLat) (F : Submodule ℤ L.Λ) (V U : Submodule ℤ (subEuc L F).Λ) :
    ndQ L (img L F V) (img L F U) = ndQ (subEuc L F) V U := by
  unfold ndQ; rw [rkL_img, rkL_img, detSq_img, detSq_img]

theorem img_top (L : EucLat) (F : Submodule ℤ L.Λ) : img L F ⊤ = F := by
  have : (⊤ : Submodule ℤ F).map F.subtype = F := by
    rw [Submodule.map_top, Submodule.range_subtype]
  exact this

theorem img_bot (L : EucLat) (F : Submodule ℤ L.Λ) : img L F ⊥ = ⊥ :=
  Submodule.map_bot _

theorem img_mono (L : EucLat) (F : Submodule ℤ L.Λ) {U V : Submodule ℤ (subEuc L F).Λ}
    (h : U ≤ V) : img L F U ≤ img L F V := Submodule.map_mono h

theorem img_le (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) :
    img L F U ≤ F := by
  have := img_mono L F (le_top : U ≤ ⊤)
  rwa [img_top] at this

/-- Every sublattice of `L` inside `F` is the image of a sublattice of `F`. -/
theorem exists_img (L : EucLat) (F : Submodule ℤ L.Λ) {W : Submodule ℤ L.Λ} (h : W ≤ F) :
    ∃ U : Submodule ℤ (subEuc L F).Λ, img L F U = W :=
  have key : (W.comap F.subtype).map F.subtype = W := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr h
  ⟨W.comap F.subtype, key⟩

theorem img_injective (L : EucLat) (F : Submodule ℤ L.Λ) {U V : Submodule ℤ (subEuc L F).Λ}
    (h : img L F U = img L F V) : U = V :=
  Submodule.map_injective_of_injective F.injective_subtype h

theorem img_lt_iff (L : EucLat) (F : Submodule ℤ L.Λ) {U V : Submodule ℤ (subEuc L F).Λ} :
    img L F U < img L F V ↔ U < V := by
  constructor
  · intro h
    refine lt_of_le_of_ne ?_ (fun e => h.ne (by rw [e]))
    exact (Submodule.map_le_map_iff_of_injective F.injective_subtype _ _).1 h.le
  · intro h
    refine lt_of_le_of_ne (img_mono L F h.le) (fun e => h.ne (img_injective L F e))

theorem ndQ_F (L : EucLat) (F : Submodule ℤ L.Λ) :
    ndQ L ⊥ F = ndQ (subEuc L F) ⊥ ⊤ := by
  have := ndQ_img L F ⊥ ⊤
  rwa [img_bot, img_top] at this

theorem ndQ_U (L : EucLat) (F : Submodule ℤ L.Λ) (U : Submodule ℤ (subEuc L F).Λ) :
    ndQ L ⊥ (img L F U) = ndQ (subEuc L F) ⊥ U := by
  have := ndQ_img L F ⊥ U
  rwa [img_bot] at this

/-- Semistability of `F` inside `L` is semistability of the Euclidean lattice `subEuc L F`. -/
theorem semistable_sub (L : EucLat) (F : Submodule ℤ L.Λ) :
    SemistableQ (subEuc L F) ⊥ ⊤ ↔ SemistableQ L ⊥ F := by
  constructor
  · intro h W hW hWF
    obtain ⟨U, rfl⟩ := exists_img L F hWF
    have hU : (⊥ : Submodule ℤ (subEuc L F).Λ) < U := by
      rw [← img_lt_iff L F, img_bot]; exact hW
    have := h U hU le_top
    rw [ndQ_F, ndQ_U]
    exact this
  · intro h U hU _
    have h1 := h (img L F U) (by rw [← img_bot L F, img_lt_iff]; exact hU) (img_le L F U)
    rw [ndQ_F, ndQ_U] at h1
    exact h1


section Rank

open Polynomial

/-- The restriction of `ζ` to a stable sublattice. -/
noncomputable def zetaF {L : EucLat} {c k : ℕ} (M : ModLat L c k) {F : Submodule ℤ L.Λ}
    (hF : Stable M F) : Module.End ℤ F :=
  M.ζ.restrict hF

theorem zetaF_aeval {L : EucLat} {c k : ℕ} (M : ModLat L c k) {F : Submodule ℤ L.Λ}
    (hF : Stable M F) (p : ℤ[X]) (x : F) :
    ((aeval (zetaF M hF) p x : F) : L.Λ) = aeval M.ζ p (x : L.Λ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    have : ∀ (n : ℕ) (x : F), (((zetaF M hF ^ n) x : F) : L.Λ) = (M.ζ ^ n) (x : L.Λ) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    simp [Module.algebraMap_end_apply, this]

theorem zetaF_root {L : EucLat} {c k : ℕ} (M : ModLat L c k) {F : Submodule ℤ L.Λ}
    (hF : Stable M F) : aeval (zetaF M hF) (cyclotomic c ℤ) = 0 := by
  ext x
  rw [zetaF_aeval, M.root]; rfl

/-- A stable sublattice of rank `k φ(c)` carries a module lattice structure of conductor `c`. -/
noncomputable def subMod {L : EucLat} {c k : ℕ} (M : ModLat L c k) {F : Submodule ℤ L.Λ}
    (hF : Stable M F) {k' : ℕ} (hr : Module.finrank ℤ F = k' * Nat.totient c) :
    ModLat (subEuc L F) c k' where
  ζ := zetaF M hF
  iso := fun x y => M.iso x y
  root := zetaF_root M hF
  rank := hr

end Rank


section Dvd

open Polynomial

/-- A linear endomorphism of a finite-dimensional `ℚ`-vector space that is a root of `Φ_c` makes
the space a vector space over `ℚ(ζ_c)`, so the dimension is a multiple of `φ(c)`. -/
theorem finrank_dvd_of_root {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (c : ℕ) (hc : 0 < c) (T : Module.End ℚ V) (hT : aeval T (cyclotomic c ℚ) = 0) :
    Nat.totient c ∣ Module.finrank ℚ V := by
  haveI : Fact (Irreducible (cyclotomic c ℚ)) := ⟨cyclotomic.irreducible_rat hc⟩
  let M' := Module.AEval ℚ V T
  have hM : Module.IsTorsionBySet ℚ[X] M' (Ideal.span {cyclotomic c ℚ} : Ideal ℚ[X]) := by
    intro m ⟨r, hr⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
    show (cyclotomic c ℚ * q) • m = 0
    have h0 : cyclotomic c ℚ • m = 0 := by
      obtain ⟨v, rfl⟩ := (Module.AEval.of ℚ V T).surjective m
      rw [← Module.AEval.of_aeval_smul, hT]
      simp
    rw [mul_comm, mul_smul, h0, smul_zero]
  letI : Module (AdjoinRoot (cyclotomic c ℚ)) M' := hM.module
  haveI : IsScalarTower ℚ (AdjoinRoot (cyclotomic c ℚ)) M' := inferInstance
  haveI : Module.Finite ℚ M' := Module.Finite.equiv (Module.AEval.of ℚ V T)
  have h := Module.finrank_mul_finrank ℚ (AdjoinRoot (cyclotomic c ℚ)) M'
  have hK : Module.finrank ℚ (AdjoinRoot (cyclotomic c ℚ)) = Nat.totient c := by
    rw [(AdjoinRoot.powerBasis ((cyclotomic.monic c ℚ).ne_zero)).finrank]
    simp [AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
  have hV : Module.finrank ℚ M' = Module.finrank ℚ V :=
    (Module.AEval.of ℚ V T).finrank_eq.symm
  exact ⟨Module.finrank (AdjoinRoot (cyclotomic c ℚ)) M', by rw [← hV, ← h, hK]⟩

/-- The `ℤ`-rank of a `ζ`-stable sublattice is a multiple of `φ(c)`. -/
theorem rank_dvd {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c)
    {F : Submodule ℤ L.Λ} (hF : Stable M F) : Nat.totient c ∣ Module.finrank ℤ F := by
  let b := Module.finBasis ℤ F
  let A : Matrix (Fin (Module.finrank ℤ F)) (Fin (Module.finrank ℤ F)) ℤ :=
    LinearMap.toMatrix b b (zetaF M hF)
  have hA : aeval A (cyclotomic c ℤ) = 0 := by
    have := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom
      (zetaF M hF) (cyclotomic c ℤ)
    rw [zetaF_root, map_zero] at this
    exact this
  let A' := A.map (Int.castRingHom ℚ)
  have hA' : aeval A' (cyclotomic c ℚ) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply ((Algebra.ofId ℤ ℚ).mapMatrix :
      Matrix (Fin (Module.finrank ℤ F)) (Fin (Module.finrank ℤ F)) ℤ →ₐ[ℤ] _) A (cyclotomic c ℤ)
    rw [hA, map_zero] at h1
    have h2 : aeval A' (cyclotomic c ℚ) = aeval A' (cyclotomic c ℤ) := by
      rw [← map_cyclotomic c (algebraMap ℤ ℚ)]
      exact Polynomial.aeval_map_algebraMap ℚ A' _
    rw [h2]
    have h3 : A' = (Algebra.ofId ℤ ℚ).mapMatrix A := rfl
    rw [h3]
    exact h1
  have hT : aeval (Matrix.toLin' A') (cyclotomic c ℚ) = 0 := by
    have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' :
      Matrix (Fin (Module.finrank ℤ F)) (Fin (Module.finrank ℤ F)) ℚ ≃ₐ[ℚ] _).toAlgHom A'
      (cyclotomic c ℚ)
    rw [hA', map_zero] at this
    exact this
  have := finrank_dvd_of_root (V := Fin (Module.finrank ℤ F) → ℚ) c hc _ hT
  simpa using this

end Dvd

end U12Y2
