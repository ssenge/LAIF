import LewmLinear.ZeroLoss

/-!
# Theorem 3: inverse dynamics asks for decodability, not for response

* `inv_loss`: the residual of the linear regression of the action `a` on `(z, z')` is
  `m - tr(Gᵀ (1 - M Mᵀ)⁻¹ G)` when `1 - M Mᵀ` is invertible.
* `static_dir`: a static unit direction carries no action and no noise.
* `share_formula`: the share of the action variance explained along `u_ε = (u + ε v)/√(1+ε²)`.
* `lambda_threshold`: the exact comparison of the two costs of a scalar mode.
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped MatrixOrder

namespace LewmLinear

variable {d m k : Type*} [Fintype d] [Fintype m] [Fintype k] [DecidableEq d] [DecidableEq m] [DecidableEq k]

/-- The leakage matrix is a Gram matrix. -/
lemma leak_eq_mul_transpose (At : Matrix d d ℝ) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U = (Uᵀ * At * (1 - U * Uᵀ)) * (Uᵀ * At * (1 - U * Uᵀ))ᵀ := by
  have hP : (1 - U * Uᵀ) = (1 - U * Uᵀ) * (1 - U * Uᵀ)ᵀ := by
    have : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, this]
    abel
  conv_lhs => rw [hP]
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_transpose, Matrix.mul_assoc]

/-- The covariance of the residual `r = z' - M z`: `1 - M Mᵀ = G Gᵀ + Uᵀ Qt U + leakage`. -/
lemma cov_resid_eq {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    1 - Mm At U * (Mm At U)ᵀ =
      Gm Bt U * (Gm Bt U)ᵀ + Uᵀ * Qt * U + Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U := by
  have h1 : Uᵀ * (At * Atᵀ + Bt * Btᵀ + Qt) * U = 1 := by rw [hW, Matrix.mul_one, hU]
  have hM : Mm At U * (Mm At U)ᵀ = Uᵀ * At * (U * Uᵀ) * Atᵀ * U := by
    simp only [Mm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hG : Gm Bt U * (Gm Bt U)ᵀ = Uᵀ * Bt * Btᵀ * U := by
    simp only [Gm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hM, hG]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc] at h1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [← h1]; abel

/-- `1 - M Mᵀ` is positive semidefinite. -/
lemma cov_resid_psd {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    (1 - Mm At U * (Mm At U)ᵀ).PosSemidef := by
  rw [cov_resid_eq hW hU, leak_eq_mul_transpose At hU]
  have h1 : (Gm Bt U * (Gm Bt U)ᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose (Gm Bt U)
    simp only [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have h2 : (Uᵀ * Qt * U).PosSemidef := by
    have := hQ.conjTranspose_mul_mul_same U
    simp only [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have h3 : ((Uᵀ * At * (1 - U * Uᵀ)) * (Uᵀ * At * (1 - U * Uᵀ))ᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose (Uᵀ * At * (1 - U * Uᵀ))
    simp only [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  exact (h1.add h2).add h3

/-- The error of the readout `H₁ z + H₂ z'` of the action `a`, from the second moments `Cov(a) = 1`, `Cov(a, z) = 0`,
`Cov(a, z') = Gᵀ`, `Cov(z) = Cov(z') = 1`, `Cov(z', z) = M`. -/
def invErr (M : Matrix k k ℝ) (G : Matrix k m ℝ) (H₁ H₂ : Matrix m k ℝ) : ℝ :=
  trace ((1 : Matrix m m ℝ) - H₂ * G - Gᵀ * H₂ᵀ + H₁ * H₁ᵀ + H₂ * H₂ᵀ + H₁ * Mᵀ * H₂ᵀ + H₂ * M * H₁ᵀ)

/-- The inverse-dynamics loss: the residual of the linear regression of `a` on `(z, z')`
(for jointly normal variables this is the minimum over all readouts). -/
noncomputable def invLoss (M : Matrix k k ℝ) (G : Matrix k m ℝ) : ℝ :=
  ⨅ p : Matrix m k ℝ × Matrix m k ℝ, invErr M G p.1 p.2

lemma invErr_eq_scalar (M : Matrix k k ℝ) (G : Matrix k m ℝ) (H₁ H₂ : Matrix m k ℝ) :
    invErr M G H₁ H₂ = (Fintype.card m : ℝ) - 2 * trace (H₂ * G) + trace (H₁ * H₁ᵀ) + trace (H₂ * H₂ᵀ) +
      2 * trace (H₁ * Mᵀ * H₂ᵀ) := by
  have e1 : trace (Gᵀ * H₂ᵀ) = trace (H₂ * G) := by
    rw [← transpose_mul, trace_transpose]
  have e2 : trace (H₂ * M * H₁ᵀ) = trace (H₁ * Mᵀ * H₂ᵀ) := by
    rw [← trace_transpose]; simp [transpose_mul, Matrix.mul_assoc]
  simp only [invErr, trace_add, trace_sub, trace_one, e1, e2]
  ring

/-- Completing the square for the regression on `(z, z')`. -/
lemma invErr_eq_sq (M : Matrix k k ℝ) (G : Matrix k m ℝ)
    (hC : IsUnit (1 - M * Mᵀ).det) (H₁ H₂ : Matrix m k ℝ) :
    invErr M G H₁ H₂ = ((Fintype.card m : ℝ) - trace (Gᵀ * (1 - M * Mᵀ)⁻¹ * G)) +
      trace ((H₁ + H₂ * M) * (H₁ + H₂ * M)ᵀ) +
      trace ((H₂ - Gᵀ * (1 - M * Mᵀ)⁻¹) * (1 - M * Mᵀ) * (H₂ - Gᵀ * (1 - M * Mᵀ)⁻¹)ᵀ) := by
  set C : Matrix k k ℝ := 1 - M * Mᵀ with hCdef
  have hCt : Cᵀ = C := by simp [hCdef, transpose_mul, Matrix.mul_assoc]
  have hCi : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCt]
  have hinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv _ hC
  have hinv' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hC
  rw [invErr_eq_scalar]
  set H0 : Matrix m k ℝ := Gᵀ * C⁻¹ with hH0
  have hH0t : H0ᵀ = C⁻¹ * G := by simp [hH0, transpose_mul, hCi]
  have t1 : trace (H₂ * C * H0ᵀ) = trace (H₂ * G) := by
    rw [hH0t, Matrix.mul_assoc, ← Matrix.mul_assoc C, hinv, Matrix.one_mul]
  have t2 : trace (H0 * C * H₂ᵀ) = trace (H₂ * G) := by
    rw [hH0, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹, hinv', Matrix.one_mul, ← transpose_mul,
      trace_transpose]
  have t3 : trace (H0 * C * H0ᵀ) = trace (Gᵀ * C⁻¹ * G) := by
    rw [hH0t, hH0, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹, hinv', Matrix.one_mul, Matrix.mul_assoc]
  have t4 : trace ((H₁ + H₂ * M) * (H₁ + H₂ * M)ᵀ) = trace (H₁ * H₁ᵀ) + trace (H₂ * M * Mᵀ * H₂ᵀ) +
      2 * trace (H₁ * Mᵀ * H₂ᵀ) := by
    have e2 : trace (H₂ * M * H₁ᵀ) = trace (H₁ * Mᵀ * H₂ᵀ) := by
      rw [← trace_transpose]; simp [transpose_mul, Matrix.mul_assoc]
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc] at e2 ⊢
    rw [e2]; ring
  have t5 : trace ((H₂ - H0) * C * (H₂ - H0)ᵀ) =
      trace (H₂ * C * H₂ᵀ) - trace (H₂ * C * H0ᵀ) - trace (H0 * C * H₂ᵀ) + trace (H0 * C * H0ᵀ) := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
  have t6 : trace (H₂ * C * H₂ᵀ) = trace (H₂ * H₂ᵀ) - trace (H₂ * M * Mᵀ * H₂ᵀ) := by
    simp only [hCdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub, Matrix.mul_assoc]
  rw [t5, t1, t2, t3, t6, t4]
  ring

/-- The regression residual for a positive semidefinite invertible residual covariance. -/
lemma invLoss_eq (M : Matrix k k ℝ) (G : Matrix k m ℝ) (hC : IsUnit (1 - M * Mᵀ).det)
    (hP : (1 - M * Mᵀ).PosSemidef) :
    IsLeast (Set.range fun p : Matrix m k ℝ × Matrix m k ℝ => invErr M G p.1 p.2)
      ((Fintype.card m : ℝ) - trace (Gᵀ * (1 - M * Mᵀ)⁻¹ * G)) := by
  constructor
  · refine ⟨(-(Gᵀ * (1 - M * Mᵀ)⁻¹ * M), Gᵀ * (1 - M * Mᵀ)⁻¹), ?_⟩
    simp only
    rw [invErr_eq_sq M G hC]
    simp
  · rintro _ ⟨⟨H₁, H₂⟩, rfl⟩
    simp only
    rw [invErr_eq_sq M G hC]
    have h1 := trace_mul_transpose_nonneg (H₁ + H₂ * M)
    have h2 : 0 ≤ trace ((H₂ - Gᵀ * (1 - M * Mᵀ)⁻¹) * (1 - M * Mᵀ) * (H₂ - Gᵀ * (1 - M * Mᵀ)⁻¹)ᵀ) := by
      have := hP.mul_mul_conjTranspose_same (H₂ - Gᵀ * (1 - M * Mᵀ)⁻¹)
      simpa [conjTranspose_eq_transpose_of_trivial] using this.trace_nonneg
    linarith

/-- If `Cov(r) = 1 - M Mᵀ` is invertible, the residual of the linear regression of the action on
`(z, z')` is `m - tr(Gᵀ (1 - M Mᵀ)⁻¹ G)`. -/
theorem inv_loss {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1)
    (hC : IsUnit (1 - Mm At U * (Mm At U)ᵀ).det) :
    invLoss (Mm At U) (Gm Bt U) =
      (Fintype.card m : ℝ) - trace ((Gm Bt U)ᵀ * (1 - Mm At U * (Mm At U)ᵀ)⁻¹ * Gm Bt U) := by
  have h := invLoss_eq (Mm At U) (Gm Bt U) hC (cov_resid_psd hW hQ hU)
  unfold invLoss
  exact h.csInf_eq

/-! ### Static directions -/

lemma quad_aux {n : Type*} [Fintype n] (A : Matrix d n ℝ) (x : d → ℝ) :
    x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- The quadratic form of `At Atᵀ + Bt Btᵀ + Qt = 1`. -/
lemma quad_form {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (x : d → ℝ) :
    (Atᵀ *ᵥ x) ⬝ᵥ (Atᵀ *ᵥ x) + (Btᵀ *ᵥ x) ⬝ᵥ (Btᵀ *ᵥ x) + x ⬝ᵥ (Qt *ᵥ x) = x ⬝ᵥ x := by
  have h := congrArg (fun W : Matrix d d ℝ => x ⬝ᵥ (W *ᵥ x)) hW
  simp only [Matrix.add_mulVec, dotProduct_add, quad_aux, Matrix.one_mulVec] at h
  exact h

/-- A static unit direction `Atᵀ u = u` carries no action and no noise, and `At u = u`. -/
theorem static_dir {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {u : d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hs : Atᵀ *ᵥ u = u) : Btᵀ *ᵥ u = 0 ∧ Qt *ᵥ u = 0 ∧ At *ᵥ u = u := by
  have h := quad_form hW u
  rw [hs, hu] at h
  have hb : 0 ≤ (Btᵀ *ᵥ u) ⬝ᵥ (Btᵀ *ᵥ u) := dotProduct_self_star_nonneg _
  have hq : 0 ≤ u ⬝ᵥ (Qt *ᵥ u) := by simpa using hQ.dotProduct_mulVec_nonneg u
  have hb0 : (Btᵀ *ᵥ u) ⬝ᵥ (Btᵀ *ᵥ u) = 0 := by linarith
  have hq0 : u ⬝ᵥ (Qt *ᵥ u) = 0 := by linarith
  refine ⟨dotProduct_self_eq_zero.mp hb0, (hQ.dotProduct_mulVec_zero_iff (x := u)).mp (by simpa using hq0), ?_⟩
  set y : d → ℝ := At *ᵥ u with hy
  have hyu : y ⬝ᵥ u = 1 := by
    rw [hy, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs, hu]
  have hyy : y ⬝ᵥ y = (Atᵀ *ᵥ y) ⬝ᵥ u := by
    conv_lhs => rw [hy]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  have hy2 := quad_form hW y
  have hb' : 0 ≤ (Btᵀ *ᵥ y) ⬝ᵥ (Btᵀ *ᵥ y) := dotProduct_self_star_nonneg _
  have hq' : 0 ≤ y ⬝ᵥ (Qt *ᵥ y) := by simpa using hQ.dotProduct_mulVec_nonneg y
  have hw : 0 ≤ (Atᵀ *ᵥ y - u) ⬝ᵥ (Atᵀ *ᵥ y - u) := dotProduct_self_star_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm u] at hw
  have hale : y ⬝ᵥ y ≤ 1 := by
    rw [hu] at hw
    linarith [hyy]
  have hz : (y - u) ⬝ᵥ (y - u) = 0 := by
    have h0 : 0 ≤ (y - u) ⬝ᵥ (y - u) := dotProduct_self_star_nonneg _
    have : (y - u) ⬝ᵥ (y - u) = y ⬝ᵥ y - 2 * (y ⬝ᵥ u) + u ⬝ᵥ u := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm u y]; ring
    linarith [this, hyu, hu, h0, hale]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)

/-- The unit vector `(u + ε v)/√(1+ε²)`. -/
noncomputable def uEps (u v : d → ℝ) (ε : ℝ) : d → ℝ := (Real.sqrt (1 + ε ^ 2))⁻¹ • (u + ε • v)

/-- The latent transition `M_ε`. -/
noncomputable def Meps (At : Matrix d d ℝ) (u v : d → ℝ) (ε : ℝ) : ℝ := uEps u v ε ⬝ᵥ (At *ᵥ uEps u v ε)

/-- `|G_ε|²`. -/
noncomputable def Geps (Bt : Matrix d m ℝ) (u v : d → ℝ) (ε : ℝ) : ℝ :=
  (Btᵀ *ᵥ uEps u v ε) ⬝ᵥ (Btᵀ *ᵥ uEps u v ε)

lemma sq_inv (ε : ℝ) : (Real.sqrt (1 + ε ^ 2))⁻¹ * (Real.sqrt (1 + ε ^ 2))⁻¹ = (1 + ε ^ 2)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

lemma Meps_eq {At : Matrix d d ℝ} {u v : d → ℝ} (hu : u ⬝ᵥ u = 1) (hs : At *ᵥ u = u) (hs' : Atᵀ *ᵥ u = u)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (ε : ℝ) :
    Meps At u v ε = (1 + ε ^ 2 * (v ⬝ᵥ (At *ᵥ v))) / (1 + ε ^ 2) := by
  have h1 : u ⬝ᵥ (At *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs', huv]
  have h2 : v ⬝ᵥ (At *ᵥ u) = 0 := by rw [hs, dotProduct_comm, huv]
  have h3 : u ⬝ᵥ (At *ᵥ u) = 1 := by rw [hs, hu]
  simp only [Meps, uEps, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, dotProduct_add, add_dotProduct, smul_eq_mul, h1, h2, h3]
  have hq := sq_inv ε
  generalize (Real.sqrt (1 + ε ^ 2))⁻¹ = s at *
  generalize v ⬝ᵥ (At *ᵥ v) = a at *
  calc _ = s * s * (1 + ε ^ 2 * a) := by ring
    _ = _ := by rw [hq]; field_simp

lemma Geps_eq {Bt : Matrix d m ℝ} {u v : d → ℝ} (hB : Btᵀ *ᵥ u = 0) (ε : ℝ) :
    Geps Bt u v ε = ε ^ 2 * ((Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v)) / (1 + ε ^ 2) := by
  simp only [Geps, uEps, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, dotProduct_add, add_dotProduct,
    smul_eq_mul, hB, zero_add, dotProduct_zero, zero_dotProduct]
  have hq := sq_inv ε
  generalize (Real.sqrt (1 + ε ^ 2))⁻¹ = s at *
  generalize (Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v) = c at *
  calc _ = s * s * (ε ^ 2 * c) := by ring
    _ = _ := by rw [hq]; field_simp

open Filter Topology in
/-- Let `u` be static, `v` a unit vector orthogonal to `u` with `a = vᵀ At v < 1`, and
`u_ε = (u + ε v)/√(1+ε²)`. Then `M_ε = (1 + ε² a)/(1+ε²)`, `|G_ε|² = ε² c/(1+ε²)` with `c = |Btᵀ v|²`, the explained
share is `|G_ε|²/(1 - M_ε²) = c/((1 + M_ε)(1 - a))` for `ε ≠ 0`, and it tends to `c/(2(1 - a))` as `ε → 0`. -/
theorem share_formula {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {u v : d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hs : Atᵀ *ᵥ u = u) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (ha : v ⬝ᵥ (At *ᵥ v) < 1) :
    (∀ ε : ℝ, Meps At u v ε = (1 + ε ^ 2 * (v ⬝ᵥ (At *ᵥ v))) / (1 + ε ^ 2)) ∧
    (∀ ε : ℝ, Geps Bt u v ε = ε ^ 2 * ((Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v)) / (1 + ε ^ 2)) ∧
    (∀ ε : ℝ, ε ≠ 0 → Geps Bt u v ε / (1 - Meps At u v ε ^ 2) =
      ((Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v)) / ((1 + Meps At u v ε) * (1 - v ⬝ᵥ (At *ᵥ v)))) ∧
    Tendsto (fun ε : ℝ => Geps Bt u v ε / (1 - Meps At u v ε ^ 2)) (𝓝[≠] 0)
      (𝓝 (((Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v)) / (2 * (1 - v ⬝ᵥ (At *ᵥ v))))) := by
  obtain ⟨hB, -, hA⟩ := static_dir hW hQ hu hs
  set a := v ⬝ᵥ (At *ᵥ v) with hadef
  set c := (Btᵀ *ᵥ v) ⬝ᵥ (Btᵀ *ᵥ v) with hcdef
  have hM := Meps_eq hu hA hs hv huv
  have hG := Geps_eq (v := v) hB
  have hshare : ∀ ε : ℝ, ε ≠ 0 → Geps Bt u v ε / (1 - Meps At u v ε ^ 2) = c / ((1 + Meps At u v ε) * (1 - a)) := by
    intro ε hε
    have h1 : 1 - Meps At u v ε = ε ^ 2 * (1 - a) / (1 + ε ^ 2) := by
      rw [hM]; field_simp; ring
    have hpos : (0 : ℝ) < 1 + ε ^ 2 := by positivity
    have hε2 : 0 < ε ^ 2 := by positivity
    have ha' : 1 - a ≠ 0 := by linarith
    by_cases h0 : 1 + Meps At u v ε = 0
    · have : 1 - Meps At u v ε ^ 2 = 0 := by
        have : 1 - Meps At u v ε ^ 2 = (1 - Meps At u v ε) * (1 + Meps At u v ε) := by ring
        rw [this, h0, mul_zero]
      rw [this, h0]; simp
    · have : 1 - Meps At u v ε ^ 2 = (ε ^ 2 * (1 - a) / (1 + ε ^ 2)) * (1 + Meps At u v ε) := by
        rw [← h1]; ring
      rw [this, hG]
      field_simp
      rfl
  refine ⟨hM, hG, hshare, ?_⟩
  have hlim : Tendsto (fun ε : ℝ => (1 + ε ^ 2 * a) / (1 + ε ^ 2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => (1 + ε ^ 2 * a) / (1 + ε ^ 2)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun ε => by positivity)
    simpa using hc.tendsto 0
  have hg : Tendsto (fun ε : ℝ => c / ((1 + (1 + ε ^ 2 * a) / (1 + ε ^ 2)) * (1 - a))) (𝓝 0)
      (𝓝 (c / ((1 + 1) * (1 - a)))) := by
    refine tendsto_const_nhds.div ((tendsto_const_nhds.add hlim).mul tendsto_const_nhds) ?_
    have : (1 : ℝ) - a ≠ 0 := by linarith
    norm_num; exact this
  have hg' := (hg.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at hg'
  refine hg'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hshare ε hε, hM]

/-! ### The threshold of a scalar mode -/

/-- The cost of keeping the mode at full scale: `q + λ (1 - b²/(b²+q))`. -/
noncomputable def costFull (b q lam : ℝ) : ℝ := q + lam * (1 - b ^ 2 / (b ^ 2 + q))

/-- The cost of carrying the mode on a static latent in the limit: `λ (1 - b²/(b² + q + (1-α)²))`. -/
noncomputable def costStatic (α b q lam : ℝ) : ℝ := lam * (1 - b ^ 2 / (b ^ 2 + q + (1 - α) ^ 2))

/-- The threshold `λ_i = 2 (1 + α) q / b²`. -/
noncomputable def lamThr (α b q : ℝ) : ℝ := 2 * (1 + α) * q / b ^ 2

/-- For a scalar mode with `α² + b² + q = 1`, `b > 0`, `q ≥ 0`: the difference of the two costs is
`λ b²/(2 (1+α)) - q`, so the full-scale cost is smaller exactly when `λ > 2(1+α) q / b²`, equal at the threshold,
and larger below. -/
theorem lambda_threshold {α b q lam : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (h : α ^ 2 + b ^ 2 + q = 1) :
    costStatic α b q lam - costFull b q lam = lam * b ^ 2 / (2 * (1 + α)) - q ∧
    (costFull b q lam < costStatic α b q lam ↔ lamThr α b q < lam) ∧
    (costFull b q lam = costStatic α b q lam ↔ lam = lamThr α b q) ∧
    (costStatic α b q lam < costFull b q lam ↔ lam < lamThr α b q) := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hα1 : 0 < 1 - α := by nlinarith
  have hα2 : 0 < 1 + α := by nlinarith
  have e1 : b ^ 2 + q = (1 - α) * (1 + α) := by nlinarith
  have e2 : b ^ 2 + q + (1 - α) ^ 2 = 2 * (1 - α) := by nlinarith
  have hdiff : costStatic α b q lam - costFull b q lam = lam * b ^ 2 / (2 * (1 + α)) - q := by
    unfold costStatic costFull
    rw [e2, e1]
    field_simp
    ring
  have hkey : costStatic α b q lam - costFull b q lam = (lam - lamThr α b q) * (b ^ 2 / (2 * (1 + α))) := by
    rw [hdiff, lamThr]; field_simp
  have hpos : 0 < b ^ 2 / (2 * (1 + α)) := by positivity
  refine ⟨hdiff, ?_, ?_, ?_⟩
  · constructor
    · intro h'; by_contra h2; push_neg at h2; nlinarith
    · intro h'; nlinarith
  · constructor
    · intro h'
      have : (lam - lamThr α b q) * (b ^ 2 / (2 * (1 + α))) = 0 := by rw [← hkey]; linarith
      have := (mul_eq_zero.mp this).resolve_right hpos.ne'
      linarith
    · intro h'
      have : costStatic α b q lam - costFull b q lam = 0 := by rw [hkey, h', sub_self, zero_mul]
      linarith
  · constructor
    · intro h'; by_contra h2; push_neg at h2; nlinarith
    · intro h'; nlinarith

/-! ### Non-vacuity -/

/-- **Non-vacuity of `inv_loss`.** In the scalar world `At = Bt = Qt = 1/2` with `U = 1`, `1 - M Mᵀ = 3/4` is
invertible and the inverse-dynamics loss is `1 - (1/4)(4/3) = 2/3`; the prediction loss is `1/2`. -/
theorem inv_loss_nonvacuous :
    (!![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] = 1) ∧
    (!![(1 / 2 : ℝ)]).PosSemidef ∧ ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1) ∧
    IsUnit (1 - Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ).det ∧
    invLoss (Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Gm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ))
      = 2 / 3 := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := loss_ge_smallest_nonvacuous
  have hC : (1 - Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) = !![(3 / 4 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [Mm, Matrix.mul_apply, Matrix.vecMul, dotProduct]; norm_num
  have hdet : IsUnit (1 - Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (Mm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ).det := by
    rw [hC]; simp
  refine ⟨h1, h2, h3, hdet, ?_⟩
  rw [inv_loss h1 h2 h3 hdet, hC]
  have hinv : (!![(3 / 4 : ℝ)])⁻¹ = !![(4 / 3 : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp
  rw [hinv]
  simp [Gm, trace_fin_one, Matrix.mul_apply]; norm_num

/-- **Non-vacuity of `static_dir`.** In the world `exA, exB, exQ` the direction `e₁` is static, `exB ≠ 0`, and the
conclusion holds. -/
theorem static_dir_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧ (![(1 : ℝ), 0] ⬝ᵥ ![(1 : ℝ), 0] = 1) ∧
    exAᵀ *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0] ∧ exB ≠ 0 ∧
    (exBᵀ *ᵥ ![(1 : ℝ), 0] = 0 ∧ exQ *ᵥ ![(1 : ℝ), 0] = 0 ∧ exA *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0]) := by
  obtain ⟨h1, h2, -, -, hB⟩ := response_zero_nonvacuous
  obtain ⟨-, hQ, -⟩ := loss_zero_iff_nonvacuous
  have hs : exAᵀ *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [exA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu : (![(1 : ℝ), 0] ⬝ᵥ ![(1 : ℝ), 0] = 1) := by simp [dotProduct, Fin.sum_univ_two]
  exact ⟨h1, hQ, hu, hs, hB, static_dir h1 hQ hu hs⟩

open Filter Topology in
/-- **Non-vacuity of `share_formula`.** In the world `exA, exB, exQ`, `u = e₁` is static, `v = e₂` is a unit vector
orthogonal to it with `vᵀ At v = 0 < 1` and `|Btᵀ v|² = 1/4`; the explained share tends to `1/8`. -/
theorem share_formula_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧ exAᵀ *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0] ∧
    (![(0 : ℝ), 1] ⬝ᵥ (exA *ᵥ ![(0 : ℝ), 1]) = 0) ∧
    ((exBᵀ *ᵥ ![(0 : ℝ), 1]) ⬝ᵥ (exBᵀ *ᵥ ![(0 : ℝ), 1]) = 1 / 4) ∧
    Tendsto (fun ε : ℝ => Geps exB ![(1 : ℝ), 0] ![(0 : ℝ), 1] ε /
        (1 - Meps exA ![(1 : ℝ), 0] ![(0 : ℝ), 1] ε ^ 2)) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
  obtain ⟨h1, hQ, hu, hs, -, -⟩ := static_dir_nonvacuous
  have hv : (![(0 : ℝ), 1] ⬝ᵥ ![(0 : ℝ), 1] = 1) := by simp [dotProduct, Fin.sum_univ_two]
  have huv : (![(1 : ℝ), 0] ⬝ᵥ ![(0 : ℝ), 1] = 0) := by simp [dotProduct, Fin.sum_univ_two]
  have ha : (![(0 : ℝ), 1] ⬝ᵥ (exA *ᵥ ![(0 : ℝ), 1]) = 0) := by
    simp [exA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc : ((exBᵀ *ᵥ ![(0 : ℝ), 1]) ⬝ᵥ (exBᵀ *ᵥ ![(0 : ℝ), 1]) = 1 / 4) := by
    simp [exB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨h1, hQ, hs, ha, hc, ?_⟩
  have := (share_formula h1 hQ hu hs hv huv (by rw [ha]; norm_num)).2.2.2
  rw [ha, hc] at this
  convert this using 2; norm_num

/-- **Non-vacuity of `lambda_threshold`.** For `α = b = q = 1/2`: `α² + b² + q = 1`, the threshold is `6`; at
`λ = 7` the full-scale cost is smaller and at `λ = 5` the static cost is smaller. -/
theorem lambda_threshold_nonvacuous :
    (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + 1 / 2 = 1 ∧ lamThr (1 / 2) (1 / 2) (1 / 2) = 6 ∧
    costFull (1 / 2) (1 / 2) 7 < costStatic (1 / 2) (1 / 2) (1 / 2) 7 ∧
    costStatic (1 / 2) (1 / 2) (1 / 2) 5 < costFull (1 / 2) (1 / 2) 5 := by
  refine ⟨by norm_num, by norm_num [lamThr], ?_, ?_⟩ <;> norm_num [costFull, costStatic]

end LewmLinear
