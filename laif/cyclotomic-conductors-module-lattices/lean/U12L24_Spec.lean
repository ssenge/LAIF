import Mathlib

open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

namespace U12L24

variable {D : ℕ}

theorem commute_aeval_left {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (h : Commute a b) (p : ℂ[X]) :
    Commute (aeval a p) b := by
  rw [aeval_eq_sum_range]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  exact ((h.pow_left i).smul_left _)

theorem commute_aeval_aeval {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (h : Commute a b) (p q : ℂ[X]) :
    Commute (aeval a p) (aeval b q) := by
  have h1 : Commute (aeval a p) b := commute_aeval_left h p
  rw [aeval_eq_sum_range (p := q)]
  exact Commute.sum_right _ _ _ fun i _ => (h1.pow_right i).smul_right _

theorem star_aeval (U : Matrix (Fin D) (Fin D) ℂ) (p : ℂ[X]) :
    star (aeval U p) = aeval (star U) (p.map (starRingEnd ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial n a =>
    simp [Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, star_smul, star_pow]

theorem isStarNormal_aeval (U : Matrix (Fin D) (Fin D) ℂ) (hU : star U * U = 1) (p : ℂ[X]) :
    IsStarNormal (aeval U p) := by
  have h : Commute U (star U) := by
    have := mul_eq_one_comm.mp hU
    exact this.trans hU.symm
  refine ⟨?_⟩
  rw [star_aeval]
  exact (commute_aeval_aeval h.symm _ _)


theorem spectrum_sub_primitiveRoots {c : ℕ} [NeZero c] [NeZero D] (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : aeval U (cyclotomic c ℂ) = 0) {k : ℂ} (hk : k ∈ spectrum ℂ U) :
    k ∈ primitiveRoots c ℂ := by
  have h := spectrum.map_polynomial_aeval_of_nonempty U (cyclotomic c ℂ) ⟨k, hk⟩
  rw [hU, spectrum.zero_eq] at h
  have : eval k (cyclotomic c ℂ) ∈ ({0} : Set ℂ) := by rw [h]; exact ⟨k, hk, rfl⟩
  have h0 : IsRoot (cyclotomic c ℂ) k := by simpa using this
  exact (mem_primitiveRoots (Nat.pos_of_ne_zero (NeZero.ne c))).mpr
    ((isRoot_cyclotomic_iff (n := c) (R := ℂ)).mp h0)

theorem exists_spectrum_norm_eq [NeZero D] (U : Matrix (Fin D) (Fin D) ℂ) (hU : star U * U = 1) (p : ℂ[X]) :
    ∃ ξ ∈ spectrum ℂ U, ‖aeval U p‖ = ‖eval ξ p‖ := by
  have := isStarNormal_aeval U hU p
  obtain ⟨k, hk, hkn⟩ := spectrum.exists_nnnorm_eq_spectralRadius (aeval U p)
  rw [IsStarNormal.spectralRadius_eq_nnnorm] at hkn
  rw [spectrum.map_polynomial_aeval_of_nonempty U p (spectrum.nonempty U)] at hk
  obtain ⟨ξ, hξ, rfl⟩ := hk
  exact ⟨ξ, hξ, by have := (ENNReal.coe_inj.mp hkn).symm; simpa only [← coe_nnnorm] using congrArg ((↑) : NNReal → ℝ) this⟩

theorem norm_eval_le_opnorm [NeZero D] (U : Matrix (Fin D) (Fin D) ℂ) (p : ℂ[X]) {ξ : ℂ}
    (hξ : ξ ∈ spectrum ℂ U) : ‖eval ξ p‖ ≤ ‖aeval U p‖ := by
  have h : eval ξ p ∈ spectrum ℂ (aeval U p) := by
    rw [spectrum.map_polynomial_aeval_of_nonempty U p ⟨ξ, hξ⟩]; exact ⟨ξ, hξ, rfl⟩
  exact spectrum.norm_le_norm_of_mem h

end U12L24
