import Mathlib
import U12L22_Setup

/-!
# Lemma 22: the ring `R = Z[X]/(Phi_c)` is a Dedekind domain

`R` is isomorphic to the ring of integers of `Q(zeta_c)`, so it is a Dedekind domain, free of rank `phi c` over `Z`.
-/

open Polynomial NumberField

namespace U12L22

noncomputable section

variable (c : ℕ) [NeZero c]

instance neZeroCastQ : NeZero (c : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne c)⟩

/-- The cyclotomic field `Q(zeta_c)`. -/
abbrev Kc := CyclotomicField c ℚ

instance isCycKc : IsCyclotomicExtension {c} ℚ (Kc c) := CyclotomicField.isCyclotomicExtension c ℚ

/-- A primitive `c`-th root of unity in `Q(zeta_c)`. -/
def zc : Kc c := IsCyclotomicExtension.zeta c ℚ (Kc c)

lemma zc_prim : IsPrimitiveRoot (zc c) c := IsCyclotomicExtension.zeta_spec c ℚ (Kc c)

lemma zc_aeval : Polynomial.aeval (zc c) (cyclotomic c ℤ) = 0 := by
  have h := (zc_prim c).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne c))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simpa [map_cyclotomic] using h

/-- The embedding `Z[X]/(Phi_c) → Q(zeta_c)`, `X ↦ zeta_c`. -/
def embR : Rc c →ₐ[ℤ] Kc c := AdjoinRoot.liftAlgHom (cyclotomic c ℤ) (Algebra.ofId ℤ (Kc c)) (zc c) (zc_aeval c)

lemma hint_zc : IsIntegral ℤ (zc c) := (zc_prim c).isIntegral (Nat.pos_of_ne_zero (NeZero.ne c))

lemma hmin_zc : cyclotomic c ℤ = minpoly ℤ (zc c) :=
  cyclotomic_eq_minpoly (zc_prim c) (Nat.pos_of_ne_zero (NeZero.ne c))

lemma embR_key : ∀ (f : ℤ[X]) (hf : f = minpoly ℤ (zc c)) (h : Polynomial.aeval (zc c) f = 0),
    Function.Injective (AdjoinRoot.liftAlgHom f (Algebra.ofId ℤ (Kc c)) (zc c) h) ∧
    ∀ y ∈ Algebra.adjoin ℤ {zc c}, ∃ r, AdjoinRoot.liftAlgHom f (Algebra.ofId ℤ (Kc c)) (zc c) h r = y := by
  intro f hf h
  subst hf
  have hcomp : AdjoinRoot.liftAlgHom (minpoly ℤ (zc c)) (Algebra.ofId ℤ (Kc c)) (zc c) h =
      (Algebra.adjoin ℤ {zc c}).val.comp (minpoly.equivAdjoin (hint_zc c)).toAlgHom := by
    apply AdjoinRoot.algHom_ext
    simp [minpoly.coe_equivAdjoin]
    first | rfl | exact AdjoinRoot.lift_root h
  rw [hcomp]
  refine ⟨Subtype.val_injective.comp (minpoly.equivAdjoin (hint_zc c)).injective, fun y hy => ?_⟩
  obtain ⟨r, hr⟩ := (minpoly.equivAdjoin (hint_zc c)).surjective ⟨y, hy⟩
  refine ⟨r, ?_⟩
  show ((minpoly.equivAdjoin (hint_zc c)) r : Kc c) = y
  rw [hr]

lemma embR_injective : Function.Injective (embR c) := (embR_key c _ (hmin_zc c) _).1

lemma embR_range (y : Kc c) (hy : y ∈ Algebra.adjoin ℤ {zc c}) : ∃ r, embR c r = y :=
  (embR_key c _ (hmin_zc c) _).2 y hy

instance finiteRc : Module.Finite ℤ (Rc c) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic c ℤ)).finite

instance freeRc : Module.Free ℤ (Rc c) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (cyclotomic.monic c ℤ)).basis

instance isDomainRc : IsDomain (Rc c) :=
  Function.Injective.isDomain (embR c).toRingHom (embR_injective c)

/-- `R` acts on `Q(zeta_c)`. -/
instance algRK : Algebra (Rc c) (Kc c) := (embR c).toRingHom.toAlgebra

instance : IsScalarTower ℤ (Rc c) (Kc c) :=
  IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])

/-- `Z[X]/(Phi_c)` is the integral closure of `Z` in `Q(zeta_c)`. -/
instance isIntegralClosureRc : IsIntegralClosure (Rc c) ℤ (Kc c) := by
  have H := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (zc_prim c)
  refine ⟨embR_injective c, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := H.isIntegral_iff.1 hx
    obtain ⟨r, hr⟩ := embR_range c y y.2
    exact ⟨r, by rw [← hy]; exact hr⟩
  · rintro ⟨r, rfl⟩
    exact (Algebra.IsIntegral.isIntegral r).map (embR c)

/-- `R = Z[X]/(Phi_c)` is a Dedekind domain. -/
instance isDedekindRc : IsDedekindDomain (Rc c) :=
  IsIntegralClosure.isDedekindDomain ℤ ℚ (Kc c) (Rc c)

end

end U12L22