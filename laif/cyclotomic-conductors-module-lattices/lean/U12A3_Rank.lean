import Mathlib
import CycA
import U12A1_Defs

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Rank divisibility for invariant sublattices

A sublattice `W` with `ζ W ⊆ W` has rank divisible by `φ(c)`, where `Φ_c(ζ) = 0`.
The proof views the rational span of `W` as a vector space over the field `ℚ[x]/(Φ_c)`.
-/

open CycA Polynomial

namespace U12A3
open U12A1

/-- A finite-dimensional rational vector space with an endomorphism killed by `Φ_c` has dimension
divisible by `φ(c)`. -/
theorem totient_dvd_finrank_of_aeval {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (c : ℕ) (hc : 0 < c) (T : Module.End ℚ V) (hT : aeval T (cyclotomic c ℚ) = 0) :
    Nat.totient c ∣ Module.finrank ℚ V := by
  have : Fact (Irreducible (cyclotomic c ℚ)) := ⟨cyclotomic.irreducible_rat hc⟩
  let φ : AdjoinRoot (cyclotomic c ℚ) →ₐ[ℚ] Module.End ℚ V :=
    Ideal.Quotient.liftₐ (Ideal.span {cyclotomic c ℚ}) (aeval T) (fun a ha => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp [hT])
  letI : Module (AdjoinRoot (cyclotomic c ℚ)) V := Module.compHom V φ.toRingHom
  haveI : IsScalarTower ℚ (AdjoinRoot (cyclotomic c ℚ)) V := ⟨fun q k v => by
    show φ (q • k) v = q • (φ k v)
    rw [map_smul]; rfl⟩
  haveI : Module.Finite (AdjoinRoot (cyclotomic c ℚ)) V :=
    Module.Finite.of_restrictScalars_finite ℚ _ V
  have hirr : Irreducible (cyclotomic c ℚ) := cyclotomic.irreducible_rat hc
  have hdeg : Module.finrank ℚ (AdjoinRoot (cyclotomic c ℚ)) = Nat.totient c := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank]
    simp [AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
  rw [← hdeg]
  exact Module.finrank_dvd_finrank_right ℚ (AdjoinRoot (cyclotomic c ℚ)) V


section
variable {L : EucLat} {c k : ℕ} (M : ModLat L c k) (W : Submodule ℤ L.Λ)

/-- The restriction of `ζ` to an invariant sublattice. -/
noncomputable def zetaRestrict (hW : W.map M.ζ ≤ W) : Module.End ℤ W :=
  M.ζ.restrict (fun x hx => hW ⟨x, hx, rfl⟩)

theorem zetaRestrict_pow (hW : W.map M.ζ ≤ W) (n : ℕ) (w : W) :
    (((zetaRestrict M W hW) ^ n) w : L.Λ) = (M.ζ ^ n) (w : L.Λ) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem zetaRestrict_aeval (hW : W.map M.ζ ≤ W) (p : ℤ[X]) (w : W) :
    ((aeval (zetaRestrict M W hW) p) w : L.Λ) = (aeval M.ζ p) (w : L.Λ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply]
    rw [Submodule.coe_smul, zetaRestrict_pow]

theorem zetaRestrict_root (hW : W.map M.ζ ≤ W) :
    aeval (zetaRestrict M W hW) (cyclotomic c ℤ) = 0 := by
  ext w
  rw [zetaRestrict_aeval, M.root]; rfl

/-- A `ζ`-invariant sublattice has rank divisible by `φ(c)`. -/
theorem rank_dvd_core (hW : W.map M.ζ ≤ W) : Nat.totient c ∣ rkL L W := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h0 : Module.finrank ℤ L.Λ = 0 := by rw [M.rank]; simp
    have : rkL L W ≤ Module.finrank ℤ L.Λ := Submodule.finrank_le W
    have : rkL L W = 0 := by omega
    rw [this]; exact dvd_zero _
  · let b := Module.finBasis ℤ W
    let A : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℤ :=
      LinearMap.toMatrix b b (zetaRestrict M W hW)
    have hA : aeval A (cyclotomic c ℤ) = 0 := by
      have := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b : _ ≃ₐ[ℤ] _).toAlgHom
        (zetaRestrict M W hW) (cyclotomic c ℤ)
      rw [zetaRestrict_root, map_zero] at this
      exact this
    let f : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℤ →ₐ[ℤ]
        Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℚ :=
      (Algebra.ofId ℤ ℚ).mapMatrix
    have hfA : aeval (f A) (cyclotomic c ℤ) = 0 := by
      rw [aeval_algHom_apply, hA, map_zero]
    have hT : aeval (Matrix.toLinAlgEquiv' (f A)) (cyclotomic c ℚ) = 0 := by
      rw [← map_cyclotomic c (algebraMap ℤ ℚ), aeval_map_algebraMap]
      let g : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℚ →ₐ[ℤ]
          Module.End ℚ (Fin (Module.finrank ℤ W) → ℚ) :=
        (Matrix.toLinAlgEquiv' : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℚ ≃ₐ[ℚ]
          Module.End ℚ (Fin (Module.finrank ℤ W) → ℚ)).toAlgHom.restrictScalars ℤ
      have h := aeval_algHom_apply g (f A) (cyclotomic c ℤ)
      rw [hfA, map_zero] at h
      exact h
    have := totient_dvd_finrank_of_aeval (V := Fin (Module.finrank ℤ W) → ℚ) c hc
      (Matrix.toLinAlgEquiv' (f A)) hT
    simpa [rkL] using this
end

end U12A3
