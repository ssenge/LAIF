import Mathlib
import CycF
import U12Q4_Chain

/-! # The trace of the matrix for `b = 0` and the threshold

For the conductor `c`, the matrix returned for `b = 0` and `χ = 1` is
`(8/5)(1/n) (2π û ûᵀ - Σ_z/‖z‖²)`, compressed to the span `P` of the lattice.  Its trace is computed
with the trace formula `tr(P Σ_z) = k' ∑_i sigmaSq c z_i` (Lemma 24(b)), and bounded below by
`-8/5` and, when `‖u‖ > b s`, by `(8/5)(2π - 1)`.
-/

open Matrix Polynomial

namespace U12Q4

variable {N : ℕ}

lemma trace_mul_vecMulVec (P : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) :
    trace (P * vecMulVec a b) = b ⬝ᵥ (P *ᵥ a) := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The matrix returned at `b = 0` (before compression), with normalisation `nz = ‖z‖²`, ambient
dimension `n`, indicator value `chi`, and `û`. -/
noncomputable def R0 (n : ℕ) (chi nz : ℝ) (uh : Fin N → ℝ) (Sg : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((8 / 5 : ℝ) * chi / n) • ((2 * Real.pi) • vecMulVec uh uh - (1 / nz) • Sg)

/-- Trace of the compression of `R0`: with `P û = û` and `tr(P Σ) = T`, it equals
`1.6 χ (2π ‖û‖² - T/‖z‖²)/n`. -/
theorem trace_R0 (n : ℕ) (chi nz : ℝ) (uh : Fin N → ℝ) (Sg P : Matrix (Fin N) (Fin N) ℝ)
    (hP : P *ᵥ uh = uh) {T : ℝ} (hT : trace (P * Sg) = T) :
    trace (P * R0 n chi nz uh Sg) =
      8 / 5 * chi * (2 * Real.pi * (uh ⬝ᵥ uh) - T / nz) / n := by
  unfold R0
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub,
    trace_smul, trace_smul, trace_mul_vecMulVec, hP, hT]
  simp only [smul_eq_mul]
  field_simp

/-- With the trace formula of Lemma 24(b), `T = k' ∑ sigmaSq c z_i`. -/
theorem trace_R0_module {c k' m : ℕ} (hc : 0 < c) {ζ P : Matrix (Fin N) (Fin N) ℝ}
    (hζ : ζᵀ * ζ = 1) (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (hTr : CycF.TraceFormula c k' ζ P)
    (z : Fin m → ℝ[X]) (n : ℕ) (chi nz : ℝ) (uh : Fin N → ℝ) (hP : P *ᵥ uh = uh) :
    trace (P * R0 n chi nz uh (CycF.Sigma ζ z)) =
      8 / 5 * chi * (2 * Real.pi * (uh ⬝ᵥ uh) - k' * (∑ i, CycF.sigmaSq c (z i)) / nz) / n :=
  trace_R0 n chi nz uh _ P hP (CycF.lemma24b_trace hc hζ hΦ hTr z)

/-- The effective rank `k' ∑ sigmaSq / ‖z‖²` is at most `n`, if `∑ sigmaSq ≤ τ² ‖z‖²` and
`k' τ² ≤ n` (in the cyclotomic case `τ² = φ(c)` and `k' φ(c) = k ≤ n`). -/
theorem eff_rank_le {S nz τ2 k' n : ℝ} (hnz : 0 < nz) (hk : 0 ≤ k') (hS : S ≤ τ2 * nz)
    (hn : k' * τ2 ≤ n) : k' * S / nz ≤ n := by
  rw [div_le_iff₀ hnz]
  nlinarith [mul_le_mul_of_nonneg_left hS hk]

/-- Threshold: `‖u‖ > b s` and `0 < ‖z‖ ≤ β`, `b² ≥ β² n` give `‖û‖² > n`, where `û = u/(s‖z‖)`. -/
theorem uhat_sq_gt {u2 nz s b β2 n : ℝ} (hs : 0 < s) (hnz : 0 < nz) (hzβ : nz ≤ β2)
    (hb : 0 ≤ b) (hbn : β2 * n ≤ b ^ 2) (hn : 0 ≤ n) (hu : (b * s) ^ 2 < u2) :
    n < u2 / (s ^ 2 * nz) := by
  rw [lt_div_iff₀ (by positivity)]
  have h1 : n * nz ≤ n * β2 := mul_le_mul_of_nonneg_left hzβ hn
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right hbn (sq_nonneg s), hs]

/-- Pointwise lower bounds for the trace of the `b = 0` matrix. -/
theorem trace_lower_pt {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) {uh2 T nz n : ℝ} (hn : 0 < n)
    (hnz : 0 < nz) (hT : T / nz ≤ n) (hu : 0 ≤ uh2) :
    -(8 / 5) * chi ≤ 8 / 5 * chi * (2 * Real.pi * uh2 - T / nz) / n := by
  rw [le_div_iff₀ hn]
  have : -(n) ≤ 2 * Real.pi * uh2 - T / nz := by
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hu]
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 8 / 5 * chi)]

theorem trace_lower_big {uh2 T nz n : ℝ} (hn : 0 < n) (hnz : 0 < nz) (hT : T / nz ≤ n)
    (hu : n < uh2) :
    8 / 5 * (2 * Real.pi - 1) ≤ 8 / 5 * 1 * (2 * Real.pi * uh2 - T / nz) / n := by
  rw [le_div_iff₀ hn]
  have : (2 * Real.pi - 1) * n ≤ 2 * Real.pi * uh2 - T / nz := by
    nlinarith [Real.pi_gt_three]
  nlinarith

end U12Q4
