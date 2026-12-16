import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace U12L24

variable {D : ℕ}

/-- Euclidean norm of a coordinate vector. -/
noncomputable def vnorm {𝕜 : Type*} [RCLike 𝕜] (v : Fin D → 𝕜) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin D) 𝕜).symm v‖

theorem vnorm_sq {𝕜 : Type*} [RCLike 𝕜] (v : Fin D → 𝕜) : vnorm v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vnorm
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem vnorm_nonneg {𝕜 : Type*} [RCLike 𝕜] (v : Fin D → 𝕜) : 0 ≤ vnorm v := norm_nonneg _

theorem mulVec_vnorm_le {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin D) (Fin D) 𝕜) (v : Fin D → 𝕜) :
    vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v :=
  A.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin D) 𝕜).symm v)

theorem opNorm_le_of {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin D) (Fin D) 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Fin D → 𝕜, vnorm (A *ᵥ v) ≤ B * vnorm v) : ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hB (fun w => h ((EuclideanSpace.equiv (Fin D) 𝕜) w))

theorem vnorm_ofReal (v : Fin D → ℝ) : vnorm (fun k => (v k : ℂ)) = vnorm v := by
  have h1 := vnorm_sq (fun k => (v k : ℂ))
  have h2 := vnorm_sq v
  have : vnorm (fun k => (v k : ℂ)) ^ 2 = vnorm v ^ 2 := by
    rw [h1, h2]; simp
  exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp this

/-- A real matrix and its image in the complex matrices have the same operator norm. -/
theorem norm_map_ofReal (A : Matrix (Fin D) (Fin D) ℝ) :
    ‖A.map (fun x : ℝ => (x : ℂ))‖ = ‖A‖ := by
  apply le_antisymm
  · refine opNorm_le_of _ (norm_nonneg _) fun w => ?_
    set u : Fin D → ℝ := fun k => (w k).re
    set v : Fin D → ℝ := fun k => (w k).im
    have hw : w = fun k => (u k : ℂ) + (v k : ℂ) * Complex.I := by
      funext k; simp [u, v, Complex.re_add_im]
    have hA : (A.map (fun x : ℝ => (x : ℂ))) *ᵥ w
        = fun k => ((A *ᵥ u) k : ℂ) + ((A *ᵥ v) k : ℂ) * Complex.I := by
      funext k
      rw [hw]
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_mul, mul_add, mul_assoc]

    have key : ∀ x : Fin D → ℂ, vnorm x ^ 2 =
        vnorm (fun k => (x k).re) ^ 2 + vnorm (fun k => (x k).im) ^ 2 := by
      intro x
      rw [vnorm_sq, vnorm_sq, vnorm_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hre : (fun k => ((A.map (fun x : ℝ => (x : ℂ))) *ᵥ w) k |>.re) = A *ᵥ u := by
      funext k; rw [hA]; simp
    have him : (fun k => ((A.map (fun x : ℝ => (x : ℂ))) *ᵥ w) k |>.im) = A *ᵥ v := by
      funext k; rw [hA]; simp
    have hwre : vnorm w ^ 2 = vnorm u ^ 2 + vnorm v ^ 2 := key w
    have h1 := mulVec_vnorm_le A u
    have h2 := mulVec_vnorm_le A v
    have h3 := key ((A.map (fun x : ℝ => (x : ℂ))) *ᵥ w)
    rw [hre, him] at h3
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (vnorm_nonneg _)) ?_
    rw [h3, mul_pow, hwre]
    have a1 := mul_self_le_mul_self (vnorm_nonneg _) h1
    have a2 := mul_self_le_mul_self (vnorm_nonneg _) h2
    nlinarith
  · refine opNorm_le_of _ (norm_nonneg _) fun v => ?_
    have h := mulVec_vnorm_le (A.map (fun x : ℝ => (x : ℂ))) (fun k => (v k : ℂ))
    have e : (A.map (fun x : ℝ => (x : ℂ))) *ᵥ (fun k => (v k : ℂ)) = fun k => ((A *ᵥ v) k : ℂ) := by
      funext k; simp [Matrix.mulVec, dotProduct]
    rw [e, vnorm_ofReal, vnorm_ofReal] at h
    exact h

end U12L24
