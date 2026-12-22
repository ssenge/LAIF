import Mathlib

/-!
# Operator norm facts for the adversary computations

Bounds on the spectral norm of real matrices from the action on vectors, and the Schur test for
`0/1` symmetric matrices.
-/

namespace Expectiminimax

open Finset Matrix
open scoped Matrix.Norms.L2Operator
open LinearMap (toContinuousLinearMap)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The spectral norm bounds the Euclidean length of the image. -/
theorem sq_mulVec_le (B : Matrix n n ℝ) (v : n → ℝ) :
    ∑ r, (B *ᵥ v) r ^ 2 ≤ ‖B‖ ^ 2 * ∑ s, v s ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec B ((EuclideanSpace.equiv n ℝ).symm v)
  have h1 : ‖(EuclideanSpace.equiv n ℝ).symm (B *ᵥ (EuclideanSpace.equiv n ℝ).symm v)‖ ^ 2
      = ∑ r, (B *ᵥ v) r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have h2 : ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 = ∑ s, v s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A bound on the Euclidean length of all images bounds the spectral norm. -/
theorem norm_le_of_sq (B : Matrix n n ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ v : n → ℝ, ∑ r, (B *ᵥ v) r ^ 2 ≤ K ^ 2 * ∑ s, v s ^ 2) : ‖B‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK (fun x => ?_)
  have e : ((toEuclideanLin (𝕜 := ℝ) (m := n) (n := n)).trans
      toContinuousLinearMap B) x
      = (EuclideanSpace.equiv n ℝ).symm (B *ᵥ (EuclideanSpace.equiv n ℝ x)) := by
    rfl
  rw [e]
  have h1 := h (EuclideanSpace.equiv n ℝ x)
  have a1 : ‖(EuclideanSpace.equiv n ℝ).symm (B *ᵥ (EuclideanSpace.equiv n ℝ x))‖ ^ 2
      = ∑ r, (B *ᵥ (EuclideanSpace.equiv n ℝ x)) r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have a2 : ‖x‖ ^ 2 = ∑ s, (EuclideanSpace.equiv n ℝ x) s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← a1, ← a2, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg hK (norm_nonneg _))

/-- Schur test for a symmetric `0/1` matrix: if the product of the degrees of two related rows is at most
`K`, the spectral norm is at most `√K`. -/
theorem norm_le_schur (M : Matrix n n ℝ) (hsymm : M.transpose = M)
    (h01 : ∀ r s, M r s = 0 ∨ M r s = 1) (K : ℝ) (hK : 0 ≤ K)
    (hdeg : ∀ r s, M r s = 1 → (∑ t, M r t) * (∑ t, M s t) ≤ K) : ‖M‖ ≤ Real.sqrt K := by
  apply norm_le_of_sq M _ (Real.sqrt_nonneg _)
  intro v
  rw [Real.sq_sqrt hK]
  set deg : n → ℝ := fun r => ∑ t, M r t with hdegdef
  have hM2 : ∀ r s, M r s * M r s = M r s := by
    intro r s; rcases h01 r s with h | h <;> simp [h]
  have hsym : ∀ r s, M s r = M r s := fun r s => by
    have := congrFun (congrFun hsymm r) s
    simpa using this
  have step1 : ∀ r, (M *ᵥ v) r ^ 2 ≤ deg r * ∑ s, M r s * v s ^ 2 := by
    intro r
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset n) (fun s => M r s) (fun s => M r s * v s)
    have e1 : (M *ᵥ v) r = ∑ s, M r s * (M r s * v s) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← mul_assoc, hM2]
    have e2 : ∑ s, (M r s * v s) ^ 2 = ∑ s, M r s * v s ^ 2 := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [mul_pow, sq (M r s), hM2]
    have e3 : ∑ s, (M r s) ^ 2 = deg r := by
      simp only [hdegdef]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [sq, hM2]
    rw [e1]; rw [e2, e3] at cs; exact cs
  have step2 : ∀ s, ∑ r, M r s * deg r ≤ K := by
    intro s
    by_cases hs : deg s = 0
    · have : ∀ r, M r s = 0 := by
        intro r
        have hnn : ∀ t, 0 ≤ M s t := fun t => by rcases h01 s t with h | h <;> simp [h]
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnn t)).1 hs r (mem_univ _)
        rw [hsym]; exact this
      simp [this, hK]
    · have hpos : 0 < deg s := by
        have hnn : 0 ≤ deg s := Finset.sum_nonneg (fun t _ => by rcases h01 s t with h | h <;> simp [h])
        exact lt_of_le_of_ne hnn (Ne.symm hs)
      calc ∑ r, M r s * deg r ≤ ∑ r, M r s * (K / deg s) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rcases h01 r s with h | h
            · simp [h]
            · rw [h, one_mul, one_mul, le_div_iff₀ hpos]
              have := hdeg s r (by rw [hsym]; exact h)
              linarith [this]
        _ = K := by
            rw [← Finset.sum_mul]
            have : ∑ r, M r s = deg s := by
              simp only [hdegdef]; exact Finset.sum_congr rfl (fun r _ => hsym s r ▸ rfl)
            rw [this]; field_simp
  calc ∑ r, (M *ᵥ v) r ^ 2 ≤ ∑ r, deg r * ∑ s, M r s * v s ^ 2 := Finset.sum_le_sum (fun r _ => step1 r)
    _ = ∑ s, v s ^ 2 * ∑ r, M r s * deg r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
        ring
    _ ≤ ∑ s, v s ^ 2 * K := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (step2 s) (sq_nonneg _))
    _ = K * ∑ s, v s ^ 2 := by rw [← Finset.sum_mul, mul_comm]

end Expectiminimax
