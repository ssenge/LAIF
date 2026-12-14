import Mathlib

/-!
# The threshold for any number of prototypes, in matrix form

At the uniform state the head flow linearizes to `W' = c · P W M` on heads `W ∈ ℝ^{K×d}`, with
`P = I - 11ᵀ/K` the centring matrix and `M = R/τ_t - Σ/τ_s` symmetric (for a symmetric cross-view moment `R`).

* `pos_eigen_of_pos_form`: a symmetric matrix whose quadratic form takes a positive value has an eigenvector with a
  positive eigenvalue.
* `uniform_unstable_iff`: for `K ≥ 2`, the map `W ↦ P W M` has an eigenvector with a positive eigenvalue iff the
  quadratic form of `M` takes a positive value.
* `threshold_form_iff`: for `M = R/τ_t - Σ/τ_s` with `τ_t, τ_s > 0`, the form is positive at `v` iff
  `vᵀ R v > (τ_t/τ_s) vᵀ Σ v`; so the uniform state is unstable iff some generalized Rayleigh quotient
  `vᵀRv / vᵀΣv` exceeds `τ_t/τ_s`.
-/

namespace DinoTemp

open Matrix

/-- The centring matrix `I - 11ᵀ/K`. -/
noncomputable def centring (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := 1 - (1 / (K : ℝ)) • Matrix.of fun _ _ => 1

theorem pos_eigen_of_pos_form {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (v : Fin d → ℝ)
    (hv : 0 < v ⬝ᵥ (M *ᵥ v)) : ∃ (l : ℝ) (w : Fin d → ℝ), w ≠ 0 ∧ 0 < l ∧ M *ᵥ w = l • w := by
  have hN : (-M).IsHermitian := hM.neg
  have hnot : ¬ (-M).PosSemidef := by
    intro h
    have := h.dotProduct_mulVec_nonneg v
    simp only [star_trivial, neg_mulVec, dotProduct_neg] at this
    linarith
  obtain ⟨j, hj⟩ : ∃ j, hN.eigenvalues j < 0 := by
    by_contra hc
    push Not at hc
    exact hnot (hN.posSemidef_iff_eigenvalues_nonneg.mpr fun i => hc i)
  refine ⟨-hN.eigenvalues j, ⇑(hN.eigenvectorBasis j), ?_, by linarith, ?_⟩
  · intro h
    apply hN.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    simpa using congrFun h i
  · have := hN.mulVec_eigenvectorBasis j
    rw [neg_mulVec] at this
    rw [neg_smul, ← this, neg_neg]

/-- Row `i` of `W * M` for a symmetric `M` is `M` applied to row `i`. -/
theorem row_mul_symm {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsHermitian) (i : Fin K) : (W * M) i = M *ᵥ W i := by
  funext j
  simp only [Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : M k j = M j k := by
    have := congrFun (congrFun hM j) k
    simpa [conjTranspose_apply] using this
  rw [this, mul_comm]

theorem centring_mul_apply {K d : ℕ} (hK : 0 < K) (W : Matrix (Fin K) (Fin d) ℝ) (i : Fin K) (j : Fin d) :
    (centring K * W) i j = W i j - (1 / (K : ℝ)) * ∑ k, W k j := by
  rw [centring, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  simp

theorem uniform_unstable_iff {K d : ℕ} (hK : 2 ≤ K) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    (∃ (W : Matrix (Fin K) (Fin d) ℝ) (l : ℝ), W ≠ 0 ∧ 0 < l ∧ centring K * W * M = l • W) ↔
      ∃ v : Fin d → ℝ, 0 < v ⬝ᵥ (M *ᵥ v) := by
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  constructor
  · rintro ⟨W, l, hW, hl, h⟩
    -- the column sums of W vanish
    have hsum : ∀ j, ∑ k, W k j = 0 := by
      intro j
      have hcol : ∀ k, (centring K * W * M) k j = l * W k j := fun k => by
        rw [h]; simp
      have h1 : ∑ k, (centring K * W * M) k j = 0 := by
        simp only [Matrix.mul_apply, centring_mul_apply hK0]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
        ring
      have : l * ∑ k, W k j = 0 := by
        rw [Finset.mul_sum, ← h1]; exact Finset.sum_congr rfl fun k _ => (hcol k).symm
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 hl.ne'
      · exact h2
    have hPW : centring K * W = W := by
      ext i j; rw [centring_mul_apply hK0, hsum j]; ring
    rw [hPW] at h
    obtain ⟨i, j, hij⟩ : ∃ i j, W i j ≠ 0 := by
      by_contra hc; push Not at hc; exact hW (Matrix.ext hc)
    refine ⟨W i, ?_⟩
    have hrow : M *ᵥ W i = l • W i := by rw [← row_mul_symm W M hM i, h]; rfl
    rw [hrow, dotProduct_smul, smul_eq_mul]
    have : 0 < W i ⬝ᵥ W i := by
      simp only [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hij)
        (Finset.single_le_sum (f := fun k => W i k * W i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j))
    exact mul_pos hl this
  · rintro ⟨v, hv⟩
    obtain ⟨l, w, hw, hl, hMw⟩ := pos_eigen_of_pos_form M hM v hv
    let i0 : Fin K := ⟨0, by omega⟩
    let i1 : Fin K := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let u : Fin K → ℝ := fun k => if k = i0 then 1 else if k = i1 then -1 else 0
    have hu : ∑ k, u k = 0 := by
      simp only [u]
      rw [Finset.sum_ite, Finset.sum_ite]
      simp [Finset.filter_eq', Finset.filter_ne', h01.symm]
    let W : Matrix (Fin K) (Fin d) ℝ := Matrix.of fun k j => u k * w j
    refine ⟨W, l, ?_, hl, ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra hc; push Not at hc; exact hw (funext hc)
      intro h0
      have := congrFun (congrFun h0 i0) j
      simp [W, u, hj] at this
    · have hPW : centring K * W = W := by
        ext k j
        rw [centring_mul_apply hK0]
        simp only [W, Matrix.of_apply]
        rw [← Finset.sum_mul, hu]; ring
      rw [hPW]
      ext k j
      have hr := congrFun (row_mul_symm W M hM k) j
      rw [hr]
      simp only [W, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have : (M *ᵥ fun j => u k * w j) = u k • (M *ᵥ w) := by
        rw [show (fun j => u k * w j) = u k • w from rfl, mulVec_smul]
      rw [show (Matrix.of fun k j => u k * w j) k = fun j => u k * w j from rfl, this, hMw]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

theorem threshold_form_iff {d : ℕ} (R S : Matrix (Fin d) (Fin d) ℝ) (tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts)
    (v : Fin d → ℝ) :
    0 < v ⬝ᵥ (((1 / tt) • R - (1 / ts) • S) *ᵥ v) ↔ (tt / ts) * (v ⬝ᵥ (S *ᵥ v)) < v ⬝ᵥ (R *ᵥ v) := by
  rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, sub_pos]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h htt
    field_simp at this ⊢
    linarith
  · intro h
    have := mul_lt_mul_of_pos_left h (by positivity : 0 < 1 / tt)
    field_simp at this ⊢
    linarith

/-- Non-vacuity: for `K = 2`, `d = 1`, `M = (1)` the head `W = (1, -1)ᵀ` grows with rate `1`, and for `M = (-1)`
the quadratic form is never positive, so both sides of `uniform_unstable_iff` can fail. -/
theorem threshold_matrix_nonvacuous :
    (∃ v : Fin 1 → ℝ, 0 < v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) ∧
      ¬ (∃ v : Fin 1 → ℝ, 0 < v ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) := by
  refine ⟨⟨fun _ => 1, by simp [dotProduct]⟩, ?_⟩
  rintro ⟨v, hv⟩
  simp [dotProduct, neg_mulVec] at hv
  nlinarith [mul_self_nonneg (v 0)]

end DinoTemp
