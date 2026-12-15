import MaskThr.Basic

/-!
# Invariance under the noise-whitening map (deterministic part of Proposition 2)

For `B` with orthonormal columns and `Bᵀ A = 0`, the map `T = 1 + (t - 1) B Bᵀ` with `t = σ / √(ν + σ²)` fixes the
signal loading, rescales `B` by `t`, and maps the covariance `A Aᵀ + ν B Bᵀ + σ² 1` to `A Aᵀ + σ² 1`
(`T_fix_A`, `T_scale_B`, `T_cov`). Canonical correlation directions transform contragrediently under any invertible
linear map of the views, so the embeddings are unchanged (`cca_equivariant`, `cca_embedding_invariant`), and so is the
probe gain of a correspondingly transformed encoder (`excess_invariant`). Together with the fact that a centred
Gaussian vector is determined in law by its covariance, these steps give that the law of the CCA embedding in the
model with noise level `ν` equals its law in the model with `ν = 0`. The classical fact `GaussianLawOfCov` (a centred Gaussian vector is determined in law by its
covariance) is not needed in Lean: `T_cov` and `T_cross` identify the covariances, and with that fact the statements
above give Proposition 2.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace MaskThr

variable {d r q : Type*} [Fintype d] [Fintype r] [Fintype q] [DecidableEq d] [DecidableEq r] [DecidableEq q]

/-- The scale `σ / √(ν + σ²)`. -/
noncomputable def tScale (σ ν : ℝ) : ℝ := σ / Real.sqrt (ν + σ ^ 2)

/-- The whitening map `T = 1 + (t - 1) B Bᵀ`. -/
noncomputable def Tmap (σ ν : ℝ) (B : Matrix d q ℝ) : Matrix d d ℝ := 1 + (tScale σ ν - 1) • (B * Bᵀ)

theorem tScale_sq {σ ν : ℝ} (hν : 0 < ν) : tScale σ ν ^ 2 * (ν + σ ^ 2) = σ ^ 2 := by
  unfold tScale
  have h : 0 < ν + σ ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

theorem Tmap_symm (σ ν : ℝ) (B : Matrix d q ℝ) : (Tmap σ ν B)ᵀ = Tmap σ ν B := by
  unfold Tmap
  rw [transpose_add, transpose_one, transpose_smul, transpose_mul, transpose_transpose]

/-- **`T` fixes the signal loading.** -/
theorem T_fix_A (σ ν : ℝ) {B : Matrix d q ℝ} {A : Matrix d r ℝ} (hBA : Bᵀ * A = 0) :
    Tmap σ ν B * A = A := by
  unfold Tmap
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hBA, Matrix.mul_zero, smul_zero, add_zero]

/-- **`T` rescales `B` by `σ / √(ν + σ²)`.** -/
theorem T_scale_B (σ ν : ℝ) {B : Matrix d q ℝ} (hB : Bᵀ * B = 1) :
    Tmap σ ν B * B = tScale σ ν • B := by
  unfold Tmap
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hB, Matrix.mul_one, sub_smul, one_smul]
  abel

theorem T_sq (σ ν : ℝ) {B : Matrix d q ℝ} (hB : Bᵀ * B = 1) :
    Tmap σ ν B * (Tmap σ ν B)ᵀ = 1 + (tScale σ ν ^ 2 - 1) • (B * Bᵀ) := by
  have h1 : (B * Bᵀ) * (B * Bᵀ) = B * Bᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B, hB, Matrix.one_mul]
  rw [Tmap_symm]
  unfold Tmap
  set t := tScale σ ν
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h1]
  module

/-- **The whitened covariance.** `T (A Aᵀ + ν B Bᵀ + σ² 1) Tᵀ = A Aᵀ + σ² 1`. -/
theorem T_cov {σ ν : ℝ} (hν : 0 < ν) {B : Matrix d q ℝ} {A : Matrix d r ℝ} (hB : Bᵀ * B = 1)
    (hBA : Bᵀ * A = 0) :
    Tmap σ ν B * (A * Aᵀ + ν • (B * Bᵀ) + σ ^ 2 • (1 : Matrix d d ℝ)) * (Tmap σ ν B)ᵀ =
      A * Aᵀ + σ ^ 2 • (1 : Matrix d d ℝ) := by
  have hA := T_fix_A σ ν hBA
  have hAt : Aᵀ * (Tmap σ ν B)ᵀ = Aᵀ := by rw [← transpose_mul, hA]
  have hTB : Tmap σ ν B * (B * Bᵀ) = tScale σ ν • (B * Bᵀ) := by
    rw [← Matrix.mul_assoc, T_scale_B σ ν hB, Matrix.smul_mul]
  have hBt : (B * Bᵀ) * (Tmap σ ν B)ᵀ = tScale σ ν • (B * Bᵀ) := by
    have := congrArg transpose hTB
    simpa [transpose_mul, Tmap_symm, transpose_smul] using this
  have e1 : Tmap σ ν B * (A * Aᵀ) * (Tmap σ ν B)ᵀ = A * Aᵀ := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hAt]
  have e2 : Tmap σ ν B * (B * Bᵀ) * (Tmap σ ν B)ᵀ = tScale σ ν ^ 2 • (B * Bᵀ) := by
    rw [Matrix.mul_assoc, hBt, Matrix.mul_smul]
    have : Tmap σ ν B * (B * Bᵀ) = tScale σ ν • (B * Bᵀ) := hTB
    rw [this, smul_smul, pow_two]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, e1, e2, Matrix.mul_one, T_sq σ ν hB, smul_add, smul_smul, smul_smul]
  have ht := tScale_sq (σ := σ) hν
  match_scalars <;> first | (ring; done) | (ring_nf; ring_nf at ht; linarith)

/-- **Cross-covariance of two views is unchanged.** -/
theorem T_cross {σ ν : ℝ} {B₁ B₂ : Matrix d q ℝ} {A : Matrix d r ℝ} (h₁ : B₁ᵀ * A = 0) (h₂ : B₂ᵀ * A = 0) :
    Tmap σ ν B₁ * (A * Aᵀ) * (Tmap σ ν B₂)ᵀ = A * Aᵀ := by
  rw [← Matrix.mul_assoc, T_fix_A σ ν h₁, Matrix.mul_assoc, ← transpose_mul, T_fix_A σ ν h₂]

/-! ### Equivariance of canonical directions -/

/-- `w` solves the generalized eigenproblem `Σ₁₂ Σ₂₂⁻¹ Σ₂₁ w = ρ Σ₁₁ w`. -/
def CCAEig (S11 S12 S21 S22 : Matrix d d ℝ) (ρ : ℝ) (w : d → ℝ) : Prop :=
  (S12 * S22⁻¹ * S21) *ᵥ w = ρ • (S11 *ᵥ w)

/-- **CCA is equivariant.** If `w` solves the problem for `(x₁, x₂)`, then `T₁⁻ᵀ w` solves it for
`(T₁ x₁, T₂ x₂)`, with covariances `T_a Σ_ab T_bᵀ`, with the same `ρ`. -/
theorem cca_equivariant {S11 S12 S21 S22 T₁ T₂ : Matrix d d ℝ} (h₁ : IsUnit T₁.det) (h₂ : IsUnit T₂.det)
    {ρ : ℝ} {w : d → ℝ} (h : CCAEig S11 S12 S21 S22 ρ w) :
    CCAEig (T₁ * S11 * T₁ᵀ) (T₁ * S12 * T₂ᵀ) (T₂ * S21 * T₁ᵀ) (T₂ * S22 * T₂ᵀ) ρ (T₁⁻¹ᵀ *ᵥ w) := by
  have h₁t : IsUnit T₁ᵀ.det := by rwa [det_transpose]
  have h₂t : IsUnit T₂ᵀ.det := by rwa [det_transpose]
  unfold CCAEig at *
  have hinv : (T₂ * S22 * T₂ᵀ)⁻¹ = T₂⁻¹ᵀ * S22⁻¹ * T₂⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hT₂ : T₂⁻¹ * T₂ = 1 := nonsing_inv_mul _ h₂
  have hT₂t : T₂ᵀ * T₂⁻¹ᵀ = 1 := by rw [← transpose_mul, hT₂, transpose_one]
  have hT₁t : T₁ᵀ * T₁⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ h₁, transpose_one]
  have lhs : (T₁ * S12 * T₂ᵀ * (T₂ * S22 * T₂ᵀ)⁻¹ * (T₂ * S21 * T₁ᵀ)) = T₁ * (S12 * S22⁻¹ * S21) * T₁ᵀ := by
    rw [hinv]
    calc T₁ * S12 * T₂ᵀ * (T₂⁻¹ᵀ * S22⁻¹ * T₂⁻¹) * (T₂ * S21 * T₁ᵀ)
        = T₁ * S12 * (T₂ᵀ * T₂⁻¹ᵀ) * S22⁻¹ * (T₂⁻¹ * T₂) * S21 * T₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT₂t, hT₂, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have key : ∀ M : Matrix d d ℝ, (T₁ * M * T₁ᵀ) *ᵥ (T₁⁻¹ᵀ *ᵥ w) = T₁ *ᵥ (M *ᵥ w) := by
    intro M
    rw [← Matrix.mulVec_mulVec _ (T₁ * M) T₁ᵀ, Matrix.mulVec_mulVec _ T₁ᵀ, hT₁t, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [lhs, key, key, h, Matrix.mulVec_smul]

/-- **The embedding is unchanged.** `(T₁⁻ᵀ w)ᵀ (T₁ x) = wᵀ x`. -/
theorem cca_embedding_invariant {T₁ : Matrix d d ℝ} (h₁ : IsUnit T₁.det) (w x : d → ℝ) :
    (T₁⁻¹ᵀ *ᵥ w) ⬝ᵥ (T₁ *ᵥ x) = w ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, nonsing_inv_mul _ h₁,
    Matrix.vecMul_one]

/-- **Invariance of the excess.** The gain of `E T⁻¹` for `(T Σ Tᵀ, T A)` equals that of `E` for `(Σ, A)`. -/
theorem excess_invariant {T S : Matrix d d ℝ} (hT : IsUnit T.det) (A : Matrix d r ℝ) (E : Matrix r d ℝ) :
    probeGain (T * S * Tᵀ) (T * A) (E * T⁻¹) = probeGain S A E := by
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  have e1 : E * T⁻¹ * (T * A) = E * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, nonsing_inv_mul _ hT, Matrix.one_mul]
  have e2 : E * T⁻¹ * (T * S * Tᵀ) * (E * T⁻¹)ᵀ = E * S * Eᵀ := by
    rw [transpose_mul, transpose_nonsing_inv]
    calc E * T⁻¹ * (T * S * Tᵀ) * (Tᵀ⁻¹ * Eᵀ) = E * (T⁻¹ * T) * S * (Tᵀ * Tᵀ⁻¹) * Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [nonsing_inv_mul _ hT, mul_nonsing_inv _ hTt]
          simp
  unfold probeGain
  rw [e1, e2]

/-! ### Non-vacuity -/

/-- The signal direction `e₁`. -/
noncomputable def invA : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
/-- The noise direction `e₂`. -/
noncomputable def invB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

theorem tScale_one_three : tScale 1 3 = 1 / 2 := by
  unfold tScale
  rw [show (3 : ℝ) + 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Content of the invariance.** For `d = 2`, `r = q = 1`, `σ = 1`, `ν = 3` the hypotheses hold, `T` fixes `A`,
halves `B`, and is not the identity (so the covariance changes only through the `B` block). -/
theorem T_content :
    invBᵀ * invB = 1 ∧ invBᵀ * invA = 0 ∧ Tmap 1 3 invB * invA = invA ∧
      Tmap 1 3 invB * invB = (1 / 2 : ℝ) • invB ∧ Tmap 1 3 invB ≠ 1 := by
  have hB : invBᵀ * invB = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [invB, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : invBᵀ * invA = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [invA, invB, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hB, hBA, T_fix_A 1 3 hBA, ?_, ?_⟩
  · rw [T_scale_B 1 3 hB, tScale_one_three]
  · intro h
    have h2 := T_scale_B 1 3 hB
    rw [h, Matrix.one_mul, tScale_one_three] at h2
    have := congrFun (congrFun h2 1) 0
    simp [invB] at this

/-- **Content of the equivariance.** In dimension one with all covariances `1`, `ρ = 1`, `w = 1` and
`T₁ = T₂ = 2`, the eigenproblem holds before and after the transformation. -/
theorem cca_equivariant_content :
    ∃ (S : Matrix (Fin 1) (Fin 1) ℝ) (T : Matrix (Fin 1) (Fin 1) ℝ) (w : Fin 1 → ℝ),
      IsUnit T.det ∧ CCAEig S S S S 1 w ∧ CCAEig (T * S * Tᵀ) (T * S * Tᵀ) (T * S * Tᵀ) (T * S * Tᵀ) 1 (T⁻¹ᵀ *ᵥ w) := by
  have hT : IsUnit (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).det := by
    simp [Matrix.det_fin_one]
  have h1 : CCAEig (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 (fun _ => 1) := by
    unfold CCAEig; simp
  refine ⟨1, !![2], fun _ => 1, hT, h1, ?_⟩
  have := cca_equivariant (T₁ := !![(2 : ℝ)]) (T₂ := !![(2 : ℝ)]) hT hT h1
  simpa using this

end MaskThr
