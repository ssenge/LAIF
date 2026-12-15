import MaskThr.Basic

/-!
# Second moments of the cross-covariance and the leading constants

Expectations are abstract: `E : (Ω → ℝ) →ₗ[ℝ] ℝ` is a linear functional on real functions of a sample point, and
the moment hypotheses are stated as identities for `E`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix

namespace MaskThr

variable {Ω : Type*} {d : Type*} [Fintype d] [DecidableEq d]

/-- Entrywise expectation of a random matrix. -/
def Emat {m n : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (M : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  fun i j => E (fun ω => M ω i j)

/-- The sample cross-product `Ŝ = (1/n) Σₜ xₜ ξₜᵀ`. -/
noncomputable def Shat {n : ℕ} (x ξ : Fin n → Ω → d → ℝ) (ω : Ω) : Matrix d d ℝ :=
  ((1 : ℝ) / n) • ∑ t, vecMulVec (x t ω) (ξ t ω)

/-- Moment hypotheses for `n` i.i.d. pairs `(xₜ, ξₜ)` of centred independent vectors with `E[x xᵀ] = Σ_x`,
`E[ξ ξᵀ] = C`: the joint fourth moment factorizes, and distinct pairs are uncorrelated. -/
structure CrossMoments (E : (Ω → ℝ) →ₗ[ℝ] ℝ) {n : ℕ} (x ξ : Fin n → Ω → d → ℝ) (Sx C : Matrix d d ℝ) : Prop where
  xx : ∀ t i j, E (fun ω => x t ω i * x t ω j) = Sx i j
  ξξ : ∀ t k l, E (fun ω => ξ t ω k * ξ t ω l) = C k l
  joint : ∀ t i j k l, E (fun ω => x t ω i * x t ω j * ξ t ω k * ξ t ω l) = Sx i j * C k l
  cross : ∀ s t, s ≠ t → ∀ i j k l, E (fun ω => x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) = 0

theorem CrossMoments.C_symm {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {n : ℕ} {x ξ : Fin n → Ω → d → ℝ} {Sx C : Matrix d d ℝ}
    (h : CrossMoments E x ξ Sx C) (hn : 0 < n) : Cᵀ = C := by
  ext k l
  rw [transpose_apply, ← h.ξξ ⟨0, hn⟩ k l, ← h.ξξ ⟨0, hn⟩ l k]
  congr 1; funext ω; ring

/-- **The moment identity.** `E[Ŝ G Ŝᵀ] = (1/n) tr(G C) Σ_x` for every fixed matrix `G`. -/
theorem wishart_cross_moment {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {n : ℕ} {x ξ : Fin n → Ω → d → ℝ} {Sx C : Matrix d d ℝ}
    (h : CrossMoments E x ξ Sx C) (hn : 0 < n) (G : Matrix d d ℝ) :
    Emat E (fun ω => Shat x ξ ω * G * (Shat x ξ ω)ᵀ) = (((1 : ℝ) / n) * trace (G * C)) • Sx := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  ext i j
  have hfun : (fun ω => (Shat x ξ ω * G * (Shat x ξ ω)ᵀ) i j) =
      fun ω => ∑ k, ∑ l, ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) := by
    funext ω
    simp only [Shat, Matrix.mul_apply, transpose_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ l, ∑ k, ∑ t, ∑ s, ((1 : ℝ) / n) ^ 2 * G k l * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
          ring
      _ = ∑ k, ∑ l, ∑ s, ∑ t, ((1 : ℝ) / n) ^ 2 * G k l * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
  have hE : ∀ k l, E (fun ω => ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l))) =
      (((1 : ℝ) / n) ^ 2 * G k l) * (n * (Sx i j * C k l)) := by
    intro k l
    have e1 : (fun ω => ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l))) =
        ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) • (fun ω => x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) := by
      funext ω; simp [Finset.sum_apply]
    rw [e1, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    have : ∀ s : Fin n, ∑ t, E (fun ω => x s ω i * ξ s ω k * (x t ω j * ξ t ω l)) = Sx i j * C k l := by
      intro s
      rw [Finset.sum_eq_single s]
      · rw [← h.joint s i j k l]; congr 1; funext ω; ring
      · intro t _ hts; exact h.cross s t (Ne.symm hts) i j k l
      · simp
    simp only [← Finset.mul_sum, this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  show E (fun ω => (Shat x ξ ω * G * (Shat x ξ ω)ᵀ) i j) = _
  rw [hfun]
  have e2 : (fun ω => ∑ k, ∑ l, ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l))) =
      ∑ k, ∑ l, (fun ω => ∑ s, ∑ t, (((1 : ℝ) / n) ^ 2 * G k l) * (x s ω i * ξ s ω k * (x t ω j * ξ t ω l))) := by
    funext ω; simp [Finset.sum_apply]
  rw [e2]
  simp only [map_sum, hE]
  simp only [Matrix.smul_apply, smul_eq_mul, trace, diag, Matrix.mul_apply]
  have hC := h.C_symm hn
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have : C l k = C k l := congrFun (congrFun hC k) l
  rw [this]
  field_simp


/-! ### The spiked model -/

section Model

variable {r q : Type*} [Fintype r] [Fintype q] [DecidableEq r] [DecidableEq q]

/-- The signal loading `A = U diag(a)`. -/
noncomputable def loading (U : Matrix d r ℝ) (a : r → ℝ) : Matrix d r ℝ := U * diagonal a

/-- The view covariance `Σ_vv = A Aᵀ + ν B Bᵀ + σ² 1`. -/
noncomputable def covView (U : Matrix d r ℝ) (a : r → ℝ) (σ ν : ℝ) (B : Matrix d q ℝ) : Matrix d d ℝ :=
  loading U a * (loading U a)ᵀ + ν • (B * Bᵀ) + σ ^ 2 • (1 : Matrix d d ℝ)

/-- The cross covariance `Σ₁₂ = A Aᵀ`. -/
noncomputable def covCross (U : Matrix d r ℝ) (a : r → ℝ) : Matrix d d ℝ := loading U a * (loading U a)ᵀ

/-- The regression residual covariance `C_ξ = Σ₂₂ − Σ₂₁ Σ₁₁⁻¹ Σ₁₂`. -/
noncomputable def covResid (U : Matrix d r ℝ) (a : r → ℝ) (σ ν : ℝ) (B₁ B₂ : Matrix d q ℝ) : Matrix d d ℝ :=
  covView U a σ ν B₂ - (covCross U a)ᵀ * (covView U a σ ν B₁)⁻¹ * covCross U a

/-- The hypotheses of the model: `UᵀU = 1`, `aᵢ > 0`, `σ > 0`, `ν ≥ 0`, orthonormal `B_v` with `Aᵀ B_v = 0`. -/
structure SpikedModel (U : Matrix d r ℝ) (a : r → ℝ) (σ ν : ℝ) (B₁ B₂ : Matrix d q ℝ) : Prop where
  hU : Uᵀ * U = 1
  ha : ∀ i, 0 < a i
  hσ : 0 < σ
  hν : 0 ≤ ν
  hB₁ : B₁ᵀ * B₁ = 1
  hB₂ : B₂ᵀ * B₂ = 1
  hAB₁ : (loading U a)ᵀ * B₁ = 0
  hAB₂ : (loading U a)ᵀ * B₂ = 0

theorem UtB_zero {U : Matrix d r ℝ} {a : r → ℝ} (ha : ∀ i, 0 < a i) {B : Matrix d q ℝ}
    (h : (loading U a)ᵀ * B = 0) : Uᵀ * B = 0 := by
  have h1 : diagonal (fun i => (a i)⁻¹) * diagonal a = (1 : Matrix r r ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (ha i).ne'
  unfold loading at h
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc] at h
  calc Uᵀ * B = (diagonal (fun i => (a i)⁻¹) * diagonal a) * (Uᵀ * B) := by rw [h1, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h, Matrix.mul_zero]

theorem covView_symm (U : Matrix d r ℝ) (a : r → ℝ) (σ ν : ℝ) (B : Matrix d q ℝ) :
    (covView U a σ ν B)ᵀ = covView U a σ ν B := by
  unfold covView
  simp [transpose_add, transpose_smul, transpose_mul, Matrix.mul_assoc]

theorem covView_U {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B : Matrix d q ℝ} (hU : Uᵀ * U = 1)
    (hUB : Uᵀ * B = 0) :
    covView U a σ ν B * U = U * diagonal (fun i => a i ^ 2 + σ ^ 2) := by
  have hBU : Bᵀ * U = 0 := by
    have := congrArg transpose hUB
    simpa [transpose_mul] using this
  unfold covView loading
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc B, hBU, Matrix.mul_zero,
    smul_zero, add_zero, Matrix.one_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc (U * diagonal a),
    Matrix.mul_assoc (diagonal a), hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal,
    show (diagonal fun i => a i ^ 2 + σ ^ 2 : Matrix r r ℝ) = diagonal (fun i => a i * a i) + σ ^ 2 • 1 from by
      ext i j; by_cases h : i = j <;> simp [diagonal, h, sq],
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]

theorem covView_det {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) (B : Matrix d q ℝ) :
    IsUnit (covView U a σ ν B).det := by
  have h1 : (loading U a * (loading U a)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose (loading U a)
  have h2 : (B * Bᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have h3 : ((σ ^ 2) • (1 : Matrix d d ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have h4 : (((σ ^ 2) • (1 : Matrix d d ℝ)) + (loading U a * (loading U a)ᵀ + ν • (B * Bᵀ))).PosDef :=
    h3.add_posSemidef (h1.add (h2.smul hν))
  have : covView U a σ ν B = ((σ ^ 2) • (1 : Matrix d d ℝ)) + (loading U a * (loading U a)ᵀ + ν • (B * Bᵀ)) := by
    unfold covView; abel
  rw [this]
  exact (isUnit_iff_isUnit_det _).mp h4.isUnit

theorem cov_comm {S : Matrix d d ℝ} {U : Matrix d r ℝ} {D : Matrix r r ℝ} (hS : Sᵀ = S) (hD : Dᵀ = D) (hSU : S * U = U * D) :
    S * (U * Uᵀ) = U * Uᵀ * S := by
  have h : Uᵀ * S = Dᵀ * Uᵀ := by
    have := congrArg transpose hSU
    rwa [transpose_mul, transpose_mul, hS] at this
  rw [← Matrix.mul_assoc, hSU, Matrix.mul_assoc U Uᵀ S, h, hD, Matrix.mul_assoc]

/-- `Σ₁₁⁻¹ U = U diag(1 / (aᵢ² + σ²))`. -/
theorem covView_inv_U {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B : Matrix d q ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν)
    (hU : Uᵀ * U = 1) (hUB : Uᵀ * B = 0) :
    (covView U a σ ν B)⁻¹ * U = U * diagonal (fun i => (a i ^ 2 + σ ^ 2)⁻¹) := by
  have hd : diagonal (fun i => a i ^ 2 + σ ^ 2) * diagonal (fun i => (a i ^ 2 + σ ^ 2)⁻¹) = (1 : Matrix r r ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (by positivity)
  have hu := (covView_det (U := U) (a := a) hσ hν B)
  calc (covView U a σ ν B)⁻¹ * U
      = (covView U a σ ν B)⁻¹ * (U * (diagonal (fun i => a i ^ 2 + σ ^ 2) * diagonal (fun i => (a i ^ 2 + σ ^ 2)⁻¹))) := by
        rw [hd, Matrix.mul_one]
    _ = (covView U a σ ν B)⁻¹ * ((U * diagonal (fun i => a i ^ 2 + σ ^ 2)) * diagonal (fun i => (a i ^ 2 + σ ^ 2)⁻¹)) := by
        rw [Matrix.mul_assoc U]
    _ = U * diagonal (fun i => (a i ^ 2 + σ ^ 2)⁻¹) := by
        rw [← covView_U hU hUB, ← Matrix.mul_assoc (covView U a σ ν B)⁻¹ , ← Matrix.mul_assoc,
          nonsing_inv_mul _ hu, Matrix.one_mul]

/-- **The residual covariance on the signal span.** `Uᵀ C_ξ U = diag(σ² (2aᵢ² + σ²) / (aᵢ² + σ²))`. -/
theorem UCU {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B₁ B₂ : Matrix d q ℝ} (h : SpikedModel U a σ ν B₁ B₂) :
    Uᵀ * covResid U a σ ν B₁ B₂ * U = diagonal (fun i => σ ^ 2 * (2 * a i ^ 2 + σ ^ 2) / (a i ^ 2 + σ ^ 2)) := by
  have hUB₁ := UtB_zero h.ha h.hAB₁
  have hUB₂ := UtB_zero h.ha h.hAB₂
  have h22 : Uᵀ * covView U a σ ν B₂ * U = diagonal (fun i => a i ^ 2 + σ ^ 2) := by
    rw [Matrix.mul_assoc, covView_U h.hU hUB₂, ← Matrix.mul_assoc, h.hU, Matrix.one_mul]
  have hCU : covCross U a * U = U * diagonal (fun i => a i * a i) := by
    unfold covCross loading
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc (U * diagonal a), Matrix.mul_assoc (diagonal a), h.hU,
      Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have hCt : Uᵀ * (covCross U a)ᵀ = diagonal (fun i => a i * a i) * Uᵀ := by
    have := congrArg transpose hCU
    simpa [transpose_mul, diagonal_transpose] using this
  have hX : Uᵀ * ((covCross U a)ᵀ * (covView U a σ ν B₁)⁻¹ * covCross U a) * U =
      diagonal (fun i => a i ^ 4 / (a i ^ 2 + σ ^ 2)) := by
    have e : Uᵀ * ((covCross U a)ᵀ * (covView U a σ ν B₁)⁻¹ * covCross U a) * U =
        (Uᵀ * (covCross U a)ᵀ) * (covView U a σ ν B₁)⁻¹ * (covCross U a * U) := by
      simp only [Matrix.mul_assoc]
    have e3 : (diagonal (fun i => a i * a i) * Uᵀ) * (covView U a σ ν B₁)⁻¹ * (U * diagonal (fun i => a i * a i)) =
        diagonal (fun i => a i * a i) * (Uᵀ * ((covView U a σ ν B₁)⁻¹ * U)) * diagonal (fun i => a i * a i) := by
      simp only [Matrix.mul_assoc]
    rw [e, hCt, hCU, e3, covView_inv_U h.hσ h.hν h.hU hUB₁, ← Matrix.mul_assoc Uᵀ U, h.hU, Matrix.one_mul]
    simp only [diagonal_mul_diagonal]
    congr 1; funext i
    have := (h.ha i).ne'
    have : a i ^ 2 + σ ^ 2 ≠ 0 := by have := h.hσ; positivity
    field_simp
  unfold covResid
  rw [Matrix.mul_sub, Matrix.sub_mul, h22, hX]
  ext i j
  by_cases hij : i = j
  · subst hij
    have : a i ^ 2 + σ ^ 2 ≠ 0 := by have := h.hσ; positivity
    simp only [Matrix.sub_apply, diagonal_apply_eq]
    field_simp; ring
  · simp [diagonal, hij]

/-- `γᵢ = aᵢ² / (aᵢ² + σ²)`. -/
noncomputable def gam (a : r → ℝ) (σ : ℝ) (i : r) : ℝ := a i ^ 2 / (a i ^ 2 + σ ^ 2)

/-- `N = diag(γᵢ)`. -/
noncomputable def Nmat (a : r → ℝ) (σ : ℝ) : Matrix r r ℝ := diagonal (gam a σ)

/-- `Γ = diag(γᵢ / (aᵢ² + σ²))`. -/
noncomputable def Gmat (a : r → ℝ) (σ : ℝ) : Matrix r r ℝ := diagonal (fun i => gam a σ i / (a i ^ 2 + σ ^ 2))

/-- The first-order encoder perturbation `W₁ = (1 - P) Σ₁₁⁻¹ Ŝ U N⁻¹`. -/
noncomputable def W1 (U : Matrix d r ℝ) (a : r → ℝ) (σ ν : ℝ) (B₁ : Matrix d q ℝ) (Sh : Matrix d d ℝ) : Matrix d r ℝ :=
  (1 - U * Uᵀ) * (covView U a σ ν B₁)⁻¹ * (Sh * U) * (Nmat a σ)⁻¹

/-- The leading constant `c = (d − r) Σᵢ σ² (2aᵢ² + σ²) / (aᵢ² (aᵢ² + σ²))`. -/
noncomputable def cConst (d : Type*) [Fintype d] (a : r → ℝ) (σ : ℝ) : ℝ :=
  ((Fintype.card d : ℝ) - Fintype.card r) * ∑ i, σ ^ 2 * (2 * a i ^ 2 + σ ^ 2) / (a i ^ 2 * (a i ^ 2 + σ ^ 2))

/-- Expectation of a trace against a fixed matrix, for any index type. -/
theorem E_trace_mul_gen {m : Type*} [Fintype m] (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (K : Matrix m m ℝ) (Y : Ω → Matrix m m ℝ) :
    E (fun ω => trace (K * Y ω)) = trace (K * Emat E Y) := by
  have : (fun ω => trace (K * Y ω)) = ∑ i, ∑ j, K i j • (fun ω => Y ω j i) := by
    funext ω; simp [trace, diag, Matrix.mul_apply, Finset.sum_apply]
  rw [this]
  simp [map_sum, map_smul, trace, diag, Matrix.mul_apply, Emat]

/-- Expectation of a trace against a fixed matrix. -/
theorem E_trace_mul (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (K : Matrix d d ℝ) (Y : Ω → Matrix d d ℝ) :
    E (fun ω => trace (K * Y ω)) = trace (K * Emat E Y) := by
  have : (fun ω => trace (K * Y ω)) = ∑ i, ∑ j, K i j • (fun ω => Y ω j i) := by
    funext ω; simp [trace, diag, Matrix.mul_apply, Finset.sum_apply]
  rw [this]
  simp [map_sum, map_smul, trace, diag, Matrix.mul_apply, Emat]

theorem trace_Q {U : Matrix d r ℝ} (hU : Uᵀ * U = 1) :
    trace (1 - U * Uᵀ) = (Fintype.card d : ℝ) - Fintype.card r := by
  rw [trace_sub, trace_one, Matrix.trace_mul_comm, hU, trace_one]

/-- The pointwise reduction: `tr(Γ W₁ᵀ Σ₁₁ W₁) = tr((1 - P) Σ₁₁⁻¹ · Ŝ (U G Uᵀ) Ŝᵀ)` with `G = N⁻¹ Γ N⁻¹`. -/
theorem trace_W1 {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B₁ B₂ : Matrix d q ℝ} (h : SpikedModel U a σ ν B₁ B₂)
    (Sh : Matrix d d ℝ) :
    trace (Gmat a σ * (W1 U a σ ν B₁ Sh)ᵀ * covView U a σ ν B₁ * W1 U a σ ν B₁ Sh) =
      trace (((1 - U * Uᵀ) * (covView U a σ ν B₁)⁻¹) *
        (Sh * (U * ((Nmat a σ)⁻¹ * Gmat a σ * (Nmat a σ)⁻¹) * Uᵀ) * Shᵀ)) := by
  set S := covView U a σ ν B₁ with hSdef
  have hS : Sᵀ = S := covView_symm _ _ _ _ _
  have hu : IsUnit S.det := covView_det h.hσ h.hν B₁
  have hUB₁ := UtB_zero h.ha h.hAB₁
  have hSU : S * U = U * diagonal (fun i => a i ^ 2 + σ ^ 2) := covView_U h.hU hUB₁
  have hcomm : S * (U * Uᵀ) = U * Uᵀ * S := cov_comm hS (diagonal_transpose _) hSU
  set Q : Matrix d d ℝ := 1 - U * Uᵀ with hQdef
  have hPt : (U * Uᵀ)ᵀ = U * Uᵀ := by rw [transpose_mul, transpose_transpose]
  have hPP : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, h.hU, Matrix.one_mul]
  have hQt : Qᵀ = Q := by rw [hQdef, transpose_sub, transpose_one, hPt]
  have hQQ : Q * Q = Q := by
    rw [hQdef]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]; abel
  have hQS : Q * S = S * Q := by
    rw [hQdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
  have hQSi : Q * S⁻¹ = S⁻¹ * Q := by
    calc Q * S⁻¹ = S⁻¹ * (S * Q) * S⁻¹ := by
          rw [← Matrix.mul_assoc S⁻¹ S Q, nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = S⁻¹ * (Q * S) * S⁻¹ := by rw [hQS]
      _ = S⁻¹ * Q := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS]
  have core : S⁻¹ * Q * S * Q * S⁻¹ = Q * S⁻¹ := by
    calc S⁻¹ * Q * S * Q * S⁻¹ = S⁻¹ * (Q * S) * Q * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * Q) * Q * S⁻¹ := by rw [hQS]
      _ = (S⁻¹ * S) * Q * Q * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q * S⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.one_mul, hQQ]
  have hNn : ((Nmat a σ)⁻¹)ᵀ = (Nmat a σ)⁻¹ := by
    unfold Nmat; rw [inv_diagonal, diagonal_transpose]
  unfold W1
  rw [← hSdef, ← hQdef]
  set Nn := (Nmat a σ)⁻¹ with hNndef
  set X := Sh * U with hX
  have e1 : Gmat a σ * (Q * S⁻¹ * X * Nn)ᵀ * S * (Q * S⁻¹ * X * Nn) =
      Gmat a σ * Nn * Xᵀ * (S⁻¹ * Q * S * Q * S⁻¹) * X * Nn := by
    simp only [transpose_mul, hNn, hQt, hSit, Matrix.mul_assoc]
  rw [e1, core]
  have e2 : trace (Gmat a σ * Nn * Xᵀ * (Q * S⁻¹) * X * Nn) = trace (Nn * (Gmat a σ * Nn) * Xᵀ * (Q * S⁻¹) * X) := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e2]
  have e3 : trace (Nn * (Gmat a σ * Nn) * Xᵀ * (Q * S⁻¹) * X) =
      trace ((Q * S⁻¹) * (X * (Nn * Gmat a σ * Nn) * Xᵀ)) := by
    calc trace (Nn * (Gmat a σ * Nn) * Xᵀ * (Q * S⁻¹) * X)
        = trace ((Nn * Gmat a σ * Nn) * (Xᵀ * (Q * S⁻¹) * X)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Xᵀ * (Q * S⁻¹) * X) * (Nn * Gmat a σ * Nn)) := Matrix.trace_mul_comm _ _
      _ = trace (Xᵀ * ((Q * S⁻¹) * X * (Nn * Gmat a σ * Nn))) := by simp only [Matrix.mul_assoc]
      _ = trace (((Q * S⁻¹) * X * (Nn * Gmat a σ * Nn)) * Xᵀ) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e3, hX]
  simp only [Matrix.mul_assoc, transpose_mul]

theorem Nmat_inv {a : r → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (hσ : 0 < σ) :
    (Nmat a σ)⁻¹ = diagonal (fun i => (gam a σ i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  unfold Nmat
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  have : gam a σ i ≠ 0 := by
    have := ha i; unfold gam; positivity
  exact mul_inv_cancel₀ this

theorem NGN_eq {a : r → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (hσ : 0 < σ) :
    (Nmat a σ)⁻¹ * Gmat a σ * (Nmat a σ)⁻¹ = diagonal (fun i => (a i ^ 2)⁻¹) := by
  rw [Nmat_inv ha hσ]
  unfold Gmat
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i
  have h1 : a i ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have h2 : a i ≠ 0 := (ha i).ne'
  simp only [gam]
  field_simp

/-- **The first-order constant.** Under the moment identity of `wishart_cross_moment` for `Ŝ`, the mean of
`tr(Γ W₁ᵀ Σ₁₁ W₁)` is `c / n`. -/
theorem first_order_constant {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B₁ B₂ : Matrix d q ℝ}
    (h : SpikedModel U a σ ν B₁ B₂) {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {n : ℕ} {x ξ : Fin n → Ω → d → ℝ}
    (hm : CrossMoments E x ξ (covView U a σ ν B₁) (covResid U a σ ν B₁ B₂)) (hn : 0 < n) :
    E (fun ω => trace (Gmat a σ * (W1 U a σ ν B₁ (Shat x ξ ω))ᵀ * covView U a σ ν B₁ *
      W1 U a σ ν B₁ (Shat x ξ ω))) = cConst d a σ / n := by
  have hu : IsUnit (covView U a σ ν B₁).det := covView_det h.hσ h.hν B₁
  have e1 : (fun ω => trace (Gmat a σ * (W1 U a σ ν B₁ (Shat x ξ ω))ᵀ * covView U a σ ν B₁ *
      W1 U a σ ν B₁ (Shat x ξ ω))) = fun ω => trace (((1 - U * Uᵀ) * (covView U a σ ν B₁)⁻¹) *
        (Shat x ξ ω * (U * ((Nmat a σ)⁻¹ * Gmat a σ * (Nmat a σ)⁻¹) * Uᵀ) * (Shat x ξ ω)ᵀ)) := by
    funext ω; exact trace_W1 h _
  rw [e1, E_trace_mul, wishart_cross_moment hm hn, Matrix.mul_smul, trace_smul, NGN_eq h.ha h.hσ]
  have e2 : trace (U * diagonal (fun i => (a i ^ 2)⁻¹) * Uᵀ * covResid U a σ ν B₁ B₂) =
      ∑ i, (a i ^ 2)⁻¹ * (σ ^ 2 * (2 * a i ^ 2 + σ ^ 2) / (a i ^ 2 + σ ^ 2)) := by
    have : trace (U * diagonal (fun i => (a i ^ 2)⁻¹) * Uᵀ * covResid U a σ ν B₁ B₂) =
        trace (diagonal (fun i => (a i ^ 2)⁻¹) * (Uᵀ * covResid U a σ ν B₁ B₂ * U)) := by
      calc _ = trace (U * (diagonal (fun i => (a i ^ 2)⁻¹) * Uᵀ * covResid U a σ ν B₁ B₂)) := by
            simp only [Matrix.mul_assoc]
        _ = trace ((diagonal (fun i => (a i ^ 2)⁻¹) * Uᵀ * covResid U a σ ν B₁ B₂) * U) := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [this, UCU h, diagonal_mul_diagonal, trace_diagonal]
  have e3 : trace ((1 - U * Uᵀ) * (covView U a σ ν B₁)⁻¹ * covView U a σ ν B₁) =
      (Fintype.card d : ℝ) - Fintype.card r := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, trace_Q h.hU]
  rw [e2, smul_eq_mul, e3]
  have e4 : ∑ i, (a i ^ 2)⁻¹ * (σ ^ 2 * (2 * a i ^ 2 + σ ^ 2) / (a i ^ 2 + σ ^ 2)) =
      ∑ i, σ ^ 2 * (2 * a i ^ 2 + σ ^ 2) / (a i ^ 2 * (a i ^ 2 + σ ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : a i ^ 2 + σ ^ 2 ≠ 0 := by have := h.hσ; positivity
    have h2 : a i ≠ 0 := (h.ha i).ne'
    field_simp
  unfold cConst
  rw [e4]
  ring

end Model

/-! ### The fourth-moment identity for a Gaussian matrix -/

section Gauss

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **Isserlis' formula for fourth moments** (Wick's theorem; Gaussian fourth moments are the sum over the three
pairings of the second moments), for a `q × d` matrix `Z` of independent standard normal entries, where the second
moment `E[Zᵢⱼ Zₖₗ]` is the indicator of `(i, j) = (k, l)`. -/
def IsserlisFour (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (Z : Ω → Matrix q d ℝ) : Prop :=
  ∀ i j k l m n o p, E (fun ω => Z ω i j * Z ω k l * Z ω m n * Z ω o p) =
    (if i = k ∧ j = l then (1 : ℝ) else 0) * (if m = o ∧ n = p then 1 else 0) +
    (if i = m ∧ j = n then (1 : ℝ) else 0) * (if k = o ∧ l = p then 1 else 0) +
    (if i = o ∧ j = p then (1 : ℝ) else 0) * (if k = m ∧ l = n then 1 else 0)

theorem ite_and_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  split_ifs <;> simp_all

theorem pairing_one (u v w y : d → ℝ) (a b : ℝ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, u x₃ * v x₂ * w x₁ * y x *
      ((a * (if x₃ = x₂ then (1 : ℝ) else 0)) * (b * if x₁ = x then 1 else 0)) =
      a * b * ((∑ i, u i * v i) * ∑ i, w i * y i) := by
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

theorem pairing_two (u v w y : d → ℝ) (a b : ℝ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, u x₃ * v x₂ * w x₁ * y x *
      ((a * (if x₃ = x₁ then (1 : ℝ) else 0)) * (b * if x₂ = x then 1 else 0)) =
      a * b * ((∑ i, u i * w i) * ∑ i, v i * y i) := by
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

theorem pairing_three (u v w y : d → ℝ) (a b : ℝ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, u x₃ * v x₂ * w x₁ * y x *
      ((a * (if x₃ = x then (1 : ℝ) else 0)) * (b * if x₂ = x₁ then 1 else 0)) =
      a * b * ((∑ i, v i * w i) * ∑ i, u i * y i) := by
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- The fourth moment of four linear forms of `Z`. -/
theorem gauss_four {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {Z : Ω → Matrix q d ℝ} (hI : IsserlisFour E Z) (u v w y : d → ℝ)
    (p p' s s' : q) :
    E (fun ω => (Z ω *ᵥ u) p * (Z ω *ᵥ v) p' * (Z ω *ᵥ w) s * (Z ω *ᵥ y) s') =
      (if p = p' then 1 else 0) * (if s = s' then 1 else 0) * (u ⬝ᵥ v) * (w ⬝ᵥ y) +
      (if p = s then 1 else 0) * (if p' = s' then 1 else 0) * (u ⬝ᵥ w) * (v ⬝ᵥ y) +
      (if p = s' then 1 else 0) * (if p' = s then 1 else 0) * (u ⬝ᵥ y) * (v ⬝ᵥ w) := by
  have e1 : (fun ω => (Z ω *ᵥ u) p * (Z ω *ᵥ v) p' * (Z ω *ᵥ w) s * (Z ω *ᵥ y) s') =
      ∑ l, ∑ k, ∑ j, ∑ i, (u i * v j * w k * y l) • (fun ω => Z ω p i * Z ω p' j * Z ω s k * Z ω s' l) := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1]
  unfold IsserlisFour at hI
  simp only [map_sum, map_smul, smul_eq_mul, hI, mul_add, Finset.sum_add_distrib, ite_and_one]
  rw [pairing_one, pairing_two, pairing_three]
  simp only [dotProduct]
  ring

theorem mul_apply_eq_mulVec (Z : Matrix q d ℝ) {m : Type*} (U : Matrix d m ℝ) (p : q) (a : m) :
    (Z * U) p a = (Z *ᵥ fun i => U i a) p := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem mul4_apply {α β γ δ ε : Type*} [Fintype β] [Fintype γ] [Fintype δ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (C : Matrix γ δ ℝ) (D : Matrix δ ε ℝ) (a : α) (e : ε) :
    (A * B * C * D) a e = ∑ x, ∑ y, ∑ z, A a z * B z y * C y x * D x e := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]

/-- **The fourth-moment matrix.** For `Z_U = Z U` and `Z_⊥ = Z U_⊥` (with `U_⊥` an orthonormal basis of the
complement of `span U`), `E[Z_Uᵀ Z_⊥ Z_⊥ᵀ Z_U] = q (d − r) I`. -/
theorem kappa_moment {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {Z : Ω → Matrix q d ℝ} (hI : IsserlisFour E Z) {U : Matrix d r ℝ}
    {Up : Matrix d s ℝ} (hU : Uᵀ * U = 1) (hUp : Upᵀ * Up = 1) (hUU : Up * Upᵀ = 1 - U * Uᵀ) :
    Emat E (fun ω => (Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) =
      (((Fintype.card q : ℝ) * ((Fintype.card d : ℝ) - Fintype.card r)) • (1 : Matrix r r ℝ)) := by
  have hUUp : Uᵀ * Up = 0 := by
    have h1 : Uᵀ * (Up * Upᵀ) = 0 := by
      rw [hUU, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    calc Uᵀ * Up = Uᵀ * Up * (Upᵀ * Up) := by rw [hUp, Matrix.mul_one]
      _ = (Uᵀ * (Up * Upᵀ)) * Up := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  have hUpU : Upᵀ * U = 0 := by
    have := congrArg transpose hUUp
    simpa [transpose_mul] using this
  have hcard : (Fintype.card s : ℝ) = (Fintype.card d : ℝ) - Fintype.card r := by
    rw [← trace_Q hU, ← hUU, Matrix.trace_mul_comm, hUp, trace_one]
  ext a b
  have hfun : (fun ω => ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) a b) =
      ∑ s', ∑ t, ∑ p, (fun ω => (Z ω *ᵥ fun i => U i a) p * (Z ω *ᵥ fun i => Up i t) p *
        (Z ω *ᵥ fun i => Up i t) s' * (Z ω *ᵥ fun i => U i b) s') := by
    funext ω
    rw [mul4_apply]
    simp only [transpose_apply, mul_apply_eq_mulVec, Finset.sum_apply]
  show E (fun ω => ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) a b) = _
  rw [hfun]
  simp only [map_sum, gauss_four hI]
  have d1 : ∀ t, (fun i => U i a) ⬝ᵥ (fun i => Up i t) = 0 := by
    intro t; have := congrFun (congrFun hUUp a) t; simpa [Matrix.mul_apply, dotProduct] using this
  have d2 : ∀ t, (fun i => Up i t) ⬝ᵥ (fun i => U i b) = 0 := by
    intro t; have := congrFun (congrFun hUpU t) b; simpa [Matrix.mul_apply, dotProduct, mul_comm] using this
  have d3 : (fun i => U i a) ⬝ᵥ (fun i => U i b) = if a = b then 1 else 0 := by
    have := congrFun (congrFun hU a) b; simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using this
  have d4 : ∀ t, (fun i => Up i t) ⬝ᵥ (fun i => Up i t) = 1 := by
    intro t; have := congrFun (congrFun hUp t) t; simpa [Matrix.mul_apply, dotProduct] using this
  simp only [d1, d2, d3, d4, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  by_cases hab : a = b
  · subst hab
    simp [hcard]
    ring
  · simp [hab]

/-- `D = diag(aᵢ⁴ / (aᵢ² + σ²))`. -/
noncomputable def Dmat (a : r → ℝ) (σ : ℝ) : Matrix r r ℝ := diagonal (fun i => a i ^ 4 / (a i ^ 2 + σ ^ 2))

/-- `κ = q (d − r) Σᵢ (aᵢ² + σ²) / aᵢ⁶`. -/
noncomputable def kappaConst (q d : Type*) [Fintype q] [Fintype d] (a : r → ℝ) (σ : ℝ) : ℝ :=
  (Fintype.card q : ℝ) * ((Fintype.card d : ℝ) - Fintype.card r) * ∑ i, (a i ^ 2 + σ ^ 2) / a i ^ 6

theorem diag_inv {v : r → ℝ} (hv : ∀ i, v i ≠ 0) : (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  exact mul_inv_cancel₀ (hv i)

theorem Dmat_inv {a : r → ℝ} {σ : ℝ} (ha : ∀ i, 0 < a i) (hσ : 0 < σ) :
    (Dmat a σ)⁻¹ = diagonal (fun i => (a i ^ 2 + σ ^ 2) / a i ^ 4) := by
  unfold Dmat
  rw [diag_inv]
  · congr 1; funext i; rw [inv_div]
  · intro i; have := ha i; have : 0 < a i ^ 2 + σ ^ 2 := by positivity
    positivity

/-- **The mean of the weighted fourth-moment trace.** With `N = diag(γᵢ)` as the weight,
`E tr(N D⁻¹ Z_UᵀZ_⊥Z_⊥ᵀZ_U D⁻¹) = κ`. -/
theorem kappa_trace {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {Z : Ω → Matrix q d ℝ} (hI : IsserlisFour E Z) {U : Matrix d r ℝ}
    {Up : Matrix d s ℝ} (hU : Uᵀ * U = 1) (hUp : Upᵀ * Up = 1) (hUU : Up * Upᵀ = 1 - U * Uᵀ) {a : r → ℝ} {σ : ℝ}
    (ha : ∀ i, 0 < a i) (hσ : 0 < σ) :
    E (fun ω => trace (Nmat a σ * (Dmat a σ)⁻¹ * ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) *
      (Dmat a σ)⁻¹)) = kappaConst q d a σ := by
  have hk := kappa_moment hI hU hUp hUU
  have e1 : (fun ω => trace (Nmat a σ * (Dmat a σ)⁻¹ * ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) *
      (Dmat a σ)⁻¹)) = fun ω => trace (((Dmat a σ)⁻¹ * Nmat a σ * (Dmat a σ)⁻¹) *
        ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U))) := by
    funext ω
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, E_trace_mul_gen, hk, Matrix.mul_smul, trace_smul, Matrix.mul_one, Dmat_inv ha hσ]
  unfold Nmat gam kappaConst
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, smul_eq_mul, mul_comm, mul_assoc]
  have : ∑ i, (a i ^ 2 + σ ^ 2) / a i ^ 4 * (a i ^ 2 / (a i ^ 2 + σ ^ 2)) * ((a i ^ 2 + σ ^ 2) / a i ^ 4) =
      ∑ i, (a i ^ 2 + σ ^ 2) / a i ^ 6 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : a i ^ 2 + σ ^ 2 ≠ 0 := by have := ha i; positivity
    have h2 : a i ≠ 0 := (ha i).ne'
    field_simp
  rw [this]; ring

/-- The value of the same trace with the weight `Γ = diag(γᵢ / (aᵢ² + σ²))` in place of `N`: it equals
`q (d − r) Σᵢ aᵢ⁻⁶`, which differs from `κ` by the factor `aᵢ² + σ²` in each term. -/
theorem kappa_trace_Gmat {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {Z : Ω → Matrix q d ℝ} (hI : IsserlisFour E Z) {U : Matrix d r ℝ}
    {Up : Matrix d s ℝ} (hU : Uᵀ * U = 1) (hUp : Upᵀ * Up = 1) (hUU : Up * Upᵀ = 1 - U * Uᵀ) {a : r → ℝ} {σ : ℝ}
    (ha : ∀ i, 0 < a i) (hσ : 0 < σ) :
    E (fun ω => trace (Gmat a σ * (Dmat a σ)⁻¹ * ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) *
      (Dmat a σ)⁻¹)) =
      (Fintype.card q : ℝ) * ((Fintype.card d : ℝ) - Fintype.card r) * ∑ i, (a i ^ 6)⁻¹ := by
  have hk := kappa_moment hI hU hUp hUU
  have e1 : (fun ω => trace (Gmat a σ * (Dmat a σ)⁻¹ * ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U)) *
      (Dmat a σ)⁻¹)) = fun ω => trace (((Dmat a σ)⁻¹ * Gmat a σ * (Dmat a σ)⁻¹) *
        ((Z ω * U)ᵀ * (Z ω * Up) * (Z ω * Up)ᵀ * (Z ω * U))) := by
    funext ω
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, E_trace_mul_gen, hk, Matrix.mul_smul, trace_smul, Matrix.mul_one, Dmat_inv ha hσ]
  unfold Gmat gam
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, smul_eq_mul, mul_comm]
  have : ∑ i, (a i ^ 2 + σ ^ 2) / a i ^ 4 * (a i ^ 2 / (a i ^ 2 + σ ^ 2) / (a i ^ 2 + σ ^ 2)) *
      ((a i ^ 2 + σ ^ 2) / a i ^ 4) = ∑ i, (a i ^ 6)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : a i ^ 2 + σ ^ 2 ≠ 0 := by have := ha i; positivity
    have h2 : a i ≠ 0 := (ha i).ne'
    field_simp
  rw [this]; ring

end Gauss

/-! ### The ridge variance factors -/

section Ridge

variable {r q s : Type*} [Fintype r] [Fintype q] [Fintype s] [DecidableEq r] [DecidableEq q] [DecidableEq s]

/-- **The quadratic form.** `E (k y₂ − y₁)² = k² (a² + σ²) − 2 k a² + a² + σ²` when `y₁, y₂` have variance
`a² + σ²` and covariance `a²`. -/
theorem ridge_first_order {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {y₁ y₂ : Ω → ℝ} {a σ : ℝ}
    (h11 : E (fun ω => y₁ ω * y₁ ω) = a ^ 2 + σ ^ 2) (h22 : E (fun ω => y₂ ω * y₂ ω) = a ^ 2 + σ ^ 2)
    (h12 : E (fun ω => y₁ ω * y₂ ω) = a ^ 2) (k : ℝ) :
    E (fun ω => (k * y₂ ω - y₁ ω) ^ 2) = k ^ 2 * (a ^ 2 + σ ^ 2) - 2 * k * a ^ 2 + a ^ 2 + σ ^ 2 := by
  have : (fun ω => (k * y₂ ω - y₁ ω) ^ 2) =
      (k ^ 2) • (fun ω => y₂ ω * y₂ ω) - (2 * k) • (fun ω => y₁ ω * y₂ ω) + (fun ω => y₁ ω * y₁ ω) := by
    funext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, map_add, map_sub, map_smul, map_smul, h11, h22, h12, smul_eq_mul, smul_eq_mul]
  ring

/-- Covariance of two linear forms of vectors with `E[x_i x'_j] = S_ij`. -/
theorem E_dot_dot {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {x x' : Ω → d → ℝ} {S : Matrix d d ℝ}
    (h : ∀ i j, E (fun ω => x ω i * x' ω j) = S i j) (u v : d → ℝ) :
    E (fun ω => (u ⬝ᵥ x ω) * (v ⬝ᵥ x' ω)) = u ⬝ᵥ (S *ᵥ v) := by
  have : (fun ω => (u ⬝ᵥ x ω) * (v ⬝ᵥ x' ω)) = ∑ j, ∑ i, (u i * v j) • (fun ω => x ω i * x' ω j) := by
    funext ω
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  simp only [map_sum, map_smul, h, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem covCross_U {U : Matrix d r ℝ} {a : r → ℝ} (hU : Uᵀ * U = 1) :
    covCross U a * U = U * diagonal (fun i => a i * a i) := by
  unfold covCross loading
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc (U * diagonal a), Matrix.mul_assoc (diagonal a), hU,
    Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

theorem dot_col {U : Matrix d r ℝ} {M : Matrix d d ℝ} {f : r → ℝ} (hU : Uᵀ * U = 1)
    (hM : M * U = U * diagonal f) (i : r) :
    (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) = f i := by
  have h1 : (M *ᵥ fun k => U k i) = fun j => U j i * f i := by
    funext j
    have := congrFun (congrFun hM j) i
    rw [Matrix.mul_diagonal] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h2 : ∑ j, U j i * U j i = 1 := by
    have := congrFun (congrFun hU i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  rw [h1]
  simp only [dotProduct]
  calc ∑ j, U j i * (U j i * f i) = (∑ j, U j i * U j i) * f i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = f i := by rw [h2, one_mul]

/-- **The variances of the pooled linear forms.** For `y_v = uᵢᵀ x_v`, the variance is `aᵢ² + σ²` and the
covariance is `aᵢ²`, from the model covariances. -/
theorem ridge_y_moments {U : Matrix d r ℝ} {a : r → ℝ} {σ ν : ℝ} {B₁ B₂ : Matrix d q ℝ}
    (h : SpikedModel U a σ ν B₁ B₂) {E : (Ω → ℝ) →ₗ[ℝ] ℝ} {x₁ x₂ : Ω → d → ℝ}
    (h11 : ∀ i j, E (fun ω => x₁ ω i * x₁ ω j) = covView U a σ ν B₁ i j)
    (h22 : ∀ i j, E (fun ω => x₂ ω i * x₂ ω j) = covView U a σ ν B₂ i j)
    (h12 : ∀ i j, E (fun ω => x₁ ω i * x₂ ω j) = covCross U a i j) (i : r) :
    E (fun ω => ((fun k => U k i) ⬝ᵥ x₁ ω) * ((fun k => U k i) ⬝ᵥ x₁ ω)) = a i ^ 2 + σ ^ 2 ∧
    E (fun ω => ((fun k => U k i) ⬝ᵥ x₂ ω) * ((fun k => U k i) ⬝ᵥ x₂ ω)) = a i ^ 2 + σ ^ 2 ∧
    E (fun ω => ((fun k => U k i) ⬝ᵥ x₁ ω) * ((fun k => U k i) ⬝ᵥ x₂ ω)) = a i ^ 2 := by
  have hUB₁ := UtB_zero h.ha h.hAB₁
  have hUB₂ := UtB_zero h.ha h.hAB₂
  refine ⟨?_, ?_, ?_⟩
  · rw [E_dot_dot h11, dot_col h.hU (covView_U h.hU hUB₁)]
  · rw [E_dot_dot h22, dot_col h.hU (covView_U h.hU hUB₂)]
  · rw [E_dot_dot h12, dot_col h.hU (covCross_U h.hU)]; ring

theorem poly_proj {Pr : Matrix s s ℝ} (hPr : Pr * Pr = Pr) (p q' r' t : ℝ) :
    (p • Pr + q' • (1 : Matrix s s ℝ)) * (r' • Pr + t • (1 : Matrix s s ℝ)) =
      (p * r' + p * t + q' * r') • Pr + (q' * t) • (1 : Matrix s s ℝ) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hPr,
    smul_smul]
  module

/-- The nuisance covariance `Σ_⊥ = ν B Bᵀ + σ² (1 − P)` restricted to `range(1 − P)`, in an orthonormal basis `U_⊥`. -/
noncomputable def sigmaPerp (U : Matrix d r ℝ) (Up : Matrix d s ℝ) (B : Matrix d q ℝ) (σ ν : ℝ) : Matrix s s ℝ :=
  Upᵀ * (ν • (B * Bᵀ) + σ ^ 2 • (1 - U * Uᵀ)) * Up

/-- **The trace factor.** With `N_⊥ = Σ_⊥ + λ`,
`tr((Σ_⊥ N_⊥⁻¹)²) = q (ν + σ²)² / (ν + σ² + λ)² + (d − r − q) σ⁴ / (σ² + λ)²`. -/
theorem ridge_trace {U : Matrix d r ℝ} {Up : Matrix d s ℝ} {B : Matrix d q ℝ} (hU : Uᵀ * U = 1)
    (hUp : Upᵀ * Up = 1) (hUU : Up * Upᵀ = 1 - U * Uᵀ) (hB : Bᵀ * B = 1) (hUB : Uᵀ * B = 0) {σ ν lam : ℝ}
    (hσ : 0 < σ) (hν : 0 ≤ ν) (hl : 0 ≤ lam) :
    trace ((sigmaPerp U Up B σ ν * (sigmaPerp U Up B σ ν + lam • (1 : Matrix s s ℝ))⁻¹) *
        (sigmaPerp U Up B σ ν * (sigmaPerp U Up B σ ν + lam • (1 : Matrix s s ℝ))⁻¹)) =
      Fintype.card q * (ν + σ ^ 2) ^ 2 / (ν + σ ^ 2 + lam) ^ 2 +
        ((Fintype.card d : ℝ) - Fintype.card r - Fintype.card q) * σ ^ 4 / (σ ^ 2 + lam) ^ 2 := by
  set C : Matrix s q ℝ := Upᵀ * B with hC
  set Pr : Matrix s s ℝ := C * Cᵀ with hPrdef
  have hBU : Bᵀ * U = 0 := by
    have := congrArg transpose hUB; simpa [transpose_mul] using this
  have hCC : Cᵀ * C = 1 := by
    rw [hC, transpose_mul, transpose_transpose]
    calc Bᵀ * Up * (Upᵀ * B) = Bᵀ * (Up * Upᵀ) * B := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * B - (Bᵀ * U) * (Uᵀ * B) := by
          rw [hUU]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hB, hBU, Matrix.zero_mul, sub_zero]
  have hPr : Pr * Pr = Pr := by
    rw [hPrdef]; calc C * Cᵀ * (C * Cᵀ) = C * (Cᵀ * C) * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * Cᵀ := by rw [hCC, Matrix.mul_one]
  have htr : trace Pr = Fintype.card q := by
    rw [hPrdef, Matrix.trace_mul_comm, hCC, trace_one]
  have hcs : (Fintype.card s : ℝ) = (Fintype.card d : ℝ) - Fintype.card r := by
    rw [← trace_Q hU, ← hUU, Matrix.trace_mul_comm, hUp, trace_one]
  have h1 : Upᵀ * (B * Bᵀ) * Up = Pr := by
    rw [hPrdef, hC, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
  have h2 : Upᵀ * (1 - U * Uᵀ) * Up = 1 := by
    rw [← hUU]
    calc Upᵀ * (Up * Upᵀ) * Up = (Upᵀ * Up) * (Upᵀ * Up) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUp, Matrix.mul_one]
  have hSig : sigmaPerp U Up B σ ν = ν • Pr + σ ^ 2 • (1 : Matrix s s ℝ) := by
    unfold sigmaPerp
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  have hμ : 0 < σ ^ 2 + lam := by positivity
  have hα : 0 < ν + σ ^ 2 + lam := by positivity
  set α := (ν + σ ^ 2 + lam)⁻¹ with hαdef
  set β := (σ ^ 2 + lam)⁻¹ with hβdef
  have hαm : (ν + σ ^ 2 + lam) * α = 1 := mul_inv_cancel₀ hα.ne'
  have hβm : (σ ^ 2 + lam) * β = 1 := mul_inv_cancel₀ hμ.ne'
  have hN : sigmaPerp U Up B σ ν + lam • (1 : Matrix s s ℝ) = ν • Pr + (σ ^ 2 + lam) • (1 : Matrix s s ℝ) := by
    rw [hSig, add_assoc, ← add_smul]
  have hinv : (sigmaPerp U Up B σ ν + lam • (1 : Matrix s s ℝ))⁻¹ = (α - β) • Pr + β • (1 : Matrix s s ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hN, poly_proj hPr]
    have c0 : ν * (α - β) + ν * β + (σ ^ 2 + lam) * (α - β) = 0 := by nlinarith
    rw [c0, hβm, zero_smul, zero_add, one_smul]
  rw [hinv, hSig, poly_proj hPr]
  rw [poly_proj hPr]
  simp only [trace_add, trace_smul, htr, trace_one, hcs, smul_eq_mul]
  simp only [hαdef, hβdef]
  have h1' : ν + σ ^ 2 + lam ≠ 0 := hα.ne'
  have h2' : σ ^ 2 + lam ≠ 0 := hμ.ne'
  field_simp
  ring

end Ridge

/-! ### Non-vacuity: concrete instances -/

section Content

noncomputable section

abbrev OmA := Fin 3 × Fin 3 × Fin 3 × Fin 3

def mvE : (OmA → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (1 / 81 : ℝ) * ∑ ω, f ω
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

def mvV2 : Fin 3 → ℝ := ![1, 1, -2]
def mvW1 : Fin 3 → ℝ := ![3/2, 0, -3/2]
def mvX (ω : OmA) : Fin 2 → ℝ := ![mvV2 ω.1, mvV2 ω.2.1]
def mvXi (ω : OmA) : Fin 2 → ℝ := ![mvW1 ω.2.2.1, mvV2 ω.2.2.2]
def mvU : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
def mvB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
def mvA : Fin 1 → ℝ := fun _ => 1

theorem mv_model : SpikedModel mvU mvA 1 1 mvB mvB := by
  have hl : loading mvU mvA = mvU := by
    unfold loading mvA; rw [show (diagonal fun _ : Fin 1 => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one]
  refine ⟨?_, fun _ => one_pos, one_pos, zero_le_one, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [mvU, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [mvB, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [mvB, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hl]; ext i j; fin_cases i; fin_cases j; simp [mvU, mvB, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hl]; ext i j; fin_cases i; fin_cases j; simp [mvU, mvB, Matrix.mul_apply, Fin.sum_univ_two]

theorem mv_UU : mvU * mvUᵀ = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mvU, Matrix.mul_apply]

theorem mv_BB : mvB * mvBᵀ = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mvB, Matrix.mul_apply]

theorem mv_cov : covView mvU mvA 1 1 mvB = !![2, 0; 0, 2] := by
  have hl : loading mvU mvA = mvU := by
    unfold loading mvA; rw [show (diagonal fun _ : Fin 1 => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one]
  unfold covView; rw [hl, mv_UU, mv_BB]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem mv_cross : covCross mvU mvA = !![1, 0; 0, 0] := by
  have hl : loading mvU mvA = mvU := by
    unfold loading mvA; rw [show (diagonal fun _ : Fin 1 => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one]
  unfold covCross; rw [hl, mv_UU]

theorem mv_resid : covResid mvU mvA 1 1 mvB mvB = !![3/2, 0; 0, 2] := by
  have hinv : (covView mvU mvA 1 1 mvB)⁻¹ = !![1/2, 0; 0, 1/2] := by
    rw [mv_cov]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  unfold covResid
  rw [hinv, mv_cross, mv_cov]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

set_option maxHeartbeats 1000000 in
theorem mv_cross_moments :
    CrossMoments mvE (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) (covView mvU mvA 1 1 mvB)
      (covResid mvU mvA 1 1 mvB mvB) := by
  rw [mv_cov, mv_resid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i j
    fin_cases i <;> fin_cases j <;> simp [mvE, mvX, mvV2, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num
  · intro t i j
    fin_cases i <;> fin_cases j <;> simp [mvE, mvXi, mvV2, mvW1, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num
  · intro t i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [mvE, mvX, mvXi, mvV2, mvW1, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num
  · intro s t h
    exact absurd (Subsingleton.elim s t) h

theorem mv_Cinv_trace : trace (!![3/2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) = 7 / 2 := by
  simp [trace, Fin.sum_univ_two]; norm_num

/-- **Content of the moment identity.** -/
theorem wishart_cross_moment_content :
    CrossMoments mvE (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) (!![2, 0; 0, 2]) (!![3 / 2, 0; 0, 2]) ∧
    Emat mvE (fun ω => Shat (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) ω * 1 *
      (Shat (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) ω)ᵀ) = (7 / 2 : ℝ) • (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (7 / 2 : ℝ) • (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  have h := mv_cross_moments
  rw [mv_cov, mv_resid] at h
  refine ⟨h, ?_, ?_⟩
  · rw [wishart_cross_moment h (by norm_num) 1, Matrix.one_mul, mv_Cinv_trace]
    simp
  · intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this

theorem cConst_mv : cConst (Fin 2) mvA 1 = 3 / 2 := by
  unfold cConst mvA
  simp; norm_num

/-- **Content of the first-order constant.** In the model with `d = 2`, `r = q = 1`, `a = σ = ν = 1`, the
hypotheses hold and the mean of `tr(Γ W₁ᵀ Σ₁₁ W₁)` is `c = 3/2` (for `n = 1`). -/
theorem first_order_constant_content :
    SpikedModel mvU mvA 1 1 mvB mvB ∧
    CrossMoments mvE (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) (covView mvU mvA 1 1 mvB)
      (covResid mvU mvA 1 1 mvB mvB) ∧
    mvE (fun ω => trace (Gmat mvA 1 * (W1 mvU mvA 1 1 mvB (Shat (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) ω))ᵀ *
      covView mvU mvA 1 1 mvB * W1 mvU mvA 1 1 mvB (Shat (fun _ : Fin 1 => mvX) (fun _ : Fin 1 => mvXi) ω))) = 3 / 2 := by
  refine ⟨mv_model, mv_cross_moments, ?_⟩
  rw [first_order_constant mv_model mv_cross_moments (by norm_num), cConst_mv]
  simp

/-! ### A finite law with Gaussian moments up to order four -/

def pvals : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
def pw : Fin 5 → ℝ := ![1 / 12, 1 / 6, 1 / 2, 1 / 6, 1 / 12]

def gE : ((Fin 5 × Fin 5) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ ω, pw ω.1 * pw ω.2 * f ω
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

def gZ (ω : Fin 5 × Fin 5) : Matrix (Fin 1) (Fin 2) ℝ := !![pvals ω.1, pvals ω.2]

set_option maxHeartbeats 2000000 in
theorem gauss_isserlis : IsserlisFour gE gZ := by
  intro i j k l m n o p
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;> fin_cases o <;>
    fin_cases p <;>
    simp [gE, gZ, pvals, pw, Fintype.sum_prod_type, Fin.sum_univ_five] <;> norm_num

theorem mv_UpUp : mvB * mvBᵀ = 1 - mvU * mvUᵀ := by
  rw [mv_BB, mv_UU]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem kappaConst_mv : kappaConst (Fin 1) (Fin 2) mvA 1 = 2 := by
  unfold kappaConst mvA; simp; norm_num

/-- **Content of the fourth-moment identity.** `Z` is `1 × 2` with independent entries having Gaussian moments up
to order four. With `U = e₁`, `U_⊥ = e₂` the mean of `tr(N D⁻¹ Z_UᵀZ_⊥Z_⊥ᵀZ_U D⁻¹)` is `κ = 2`, while the same
trace with `Γ` in place of `N` has mean `1 ≠ κ`. -/
theorem kappa_moment_content :
    IsserlisFour gE gZ ∧ Emat gE (fun ω => (gZ ω * mvU)ᵀ * (gZ ω * mvB) * (gZ ω * mvB)ᵀ * (gZ ω * mvU)) =
      ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    gE (fun ω => trace (Nmat mvA 1 * (Dmat mvA 1)⁻¹ * ((gZ ω * mvU)ᵀ * (gZ ω * mvB) * (gZ ω * mvB)ᵀ * (gZ ω * mvU)) *
      (Dmat mvA 1)⁻¹)) = 2 ∧
    gE (fun ω => trace (Gmat mvA 1 * (Dmat mvA 1)⁻¹ * ((gZ ω * mvU)ᵀ * (gZ ω * mvB) * (gZ ω * mvB)ᵀ * (gZ ω * mvU)) *
      (Dmat mvA 1)⁻¹)) = 1 := by
  have hI := gauss_isserlis
  have hU := mv_model.hU
  have hUp := mv_model.hB₁
  have hUU := mv_UpUp
  refine ⟨hI, ?_, ?_, ?_⟩
  · rw [kappa_moment hI hU hUp hUU]; simp; norm_num
  · rw [kappa_trace (a := mvA) hI hU hUp hUU (fun _ => one_pos) one_pos, kappaConst_mv]
  · rw [kappa_trace_Gmat (a := mvA) hI hU hUp hUU (fun _ => one_pos) one_pos]
    simp [mvA]; norm_num

/-! ### Ridge factors -/

abbrev Om3 := Bool × Bool × Bool

def rE : (Om3 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (1 / 8 : ℝ) * ∑ ω, f ω
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

def sg (b : Bool) : ℝ := if b then 1 else -1
def ry₁ (ω : Om3) : ℝ := sg ω.1 + sg ω.2.1
def ry₂ (ω : Om3) : ℝ := sg ω.1 + sg ω.2.2

/-- **Content of the quadratic form.** For `y₁ = u + v`, `y₂ = u + w` with independent signs, the variances are
`2 = a² + σ²` and the covariance is `1 = a²` (`a = σ = 1`), and `E (2 y₂ − y₁)² = 6`. -/
theorem ridge_first_order_content :
    rE (fun ω => ry₁ ω * ry₁ ω) = 1 ^ 2 + 1 ^ 2 ∧ rE (fun ω => ry₂ ω * ry₂ ω) = 1 ^ 2 + 1 ^ 2 ∧
    rE (fun ω => ry₁ ω * ry₂ ω) = 1 ^ 2 ∧ rE (fun ω => (2 * ry₂ ω - ry₁ ω) ^ 2) = 6 := by
  have h1 : rE (fun ω => ry₁ ω * ry₁ ω) = 1 ^ 2 + 1 ^ 2 := by
    simp [rE, ry₁, sg, Fintype.sum_prod_type]; norm_num
  have h2 : rE (fun ω => ry₂ ω * ry₂ ω) = 1 ^ 2 + 1 ^ 2 := by
    simp [rE, ry₂, sg, Fintype.sum_prod_type]; norm_num
  have h3 : rE (fun ω => ry₁ ω * ry₂ ω) = 1 ^ 2 := by
    simp [rE, ry₁, ry₂, sg, Fintype.sum_prod_type]; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [ridge_first_order h1 h2 h3 2]; norm_num

def rU : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
def rUp : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 0; 0, 1]
def rB : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

/-- **Content of the trace factor.** For `d = 3`, `r = q = 1`, `σ = ν = λ = 1` the hypotheses hold and the trace is
`1 · 4/9 + 1 · 1/4 = 25/36`. -/
theorem ridge_trace_content :
    rUᵀ * rU = 1 ∧ rUpᵀ * rUp = 1 ∧ rUp * rUpᵀ = 1 - rU * rUᵀ ∧ rBᵀ * rB = 1 ∧ rUᵀ * rB = 0 ∧
    trace ((sigmaPerp rU rUp rB 1 1 * (sigmaPerp rU rUp rB 1 1 + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) *
      (sigmaPerp rU rUp rB 1 1 * (sigmaPerp rU rUp rB 1 1 + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) = 25 / 36 := by
  have hU : rUᵀ * rU = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [rU, Matrix.mul_apply, Fin.sum_univ_three]
  have hUp : rUpᵀ * rUp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rUp, Matrix.mul_apply, Fin.sum_univ_three]
  have hUU : rUp * rUpᵀ = 1 - rU * rUᵀ := by
    have e1 : rU * rUᵀ = !![1, 0, 0; 0, 0, 0; 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rU, Matrix.mul_apply]
    have e2 : rUp * rUpᵀ = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rUp, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e1, e2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  have hB : rBᵀ * rB = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [rB, Matrix.mul_apply, Fin.sum_univ_three]
  have hUB : rUᵀ * rB = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [rU, rB, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hU, hUp, hUU, hB, hUB, ?_⟩
  rw [ridge_trace hU hUp hUU hB hUB one_pos zero_le_one zero_le_one]
  simp; norm_num

end

end Content

end MaskThr
