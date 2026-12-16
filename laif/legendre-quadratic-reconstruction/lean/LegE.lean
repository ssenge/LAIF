import Mathlib
import LegA
/-! Odd n: hyperplane reduction D7 (a)-(d)
Statement-first: YES.


-- STATEMENTS (review block)
-- Setting: F a field, A a symmetric invertible n x n matrix, s a vector, D a scalar,
-- f(x) = (x+s)^T A (x+s) - D,  Q*(nu) = nu^T A^{-1} nu.
-- Hyperplane H = {x : nu.x = beta}, nu != 0, with x = x0 + P y, P : F^m -> nu^perp a bijection
-- (m + 1 = n is implied).
-- (a) `perp_gram_invertible_iff`   : IsUnit (P^T A P).det  <->  Q*(nu) != 0.
-- (b) `stationary_point`           : c_H = -s + mu A^{-1} nu, mu = (beta+nu.s)/Q*(nu), lies on H, is
--                                    the unique stationary point of f on H, and
--                                    f(c_H + P y) = y^T (P^T A P) y - D_H, D_H = D - (beta+nu.s)^2/Q*(nu).
--     `restriction_nondegenerate_iff`: restriction nondegenerate <-> Q*(nu) != 0 and D_H != 0.
-- (c) `centre_on_line`, `centre_shift`, `lines_meet_in_neg_s` : centre on the line -s + F A^{-1} nu,
--                                    parallel hyperplanes shift it by ((beta'-beta)/Q*) A^{-1} nu,
--                                    two independent normals give lines meeting exactly in -s.
-- (d) `through_neg_s`, `three_normals_determine` : for beta = -nu.s one gets c_H = -s, D_H = D, and
--                                    three independent normals determine C = A/D from the restrictions.
-/
namespace LegE

noncomputable section

open Matrix

variable {F : Type*} [Field F] {n m : ℕ}

/-- The dual quadratic form `Q*(nu) = nu^T A^{-1} nu`. -/
def Qstar (A : Matrix (Fin n) (Fin n) F) (ν : Fin n → F) : F := ν ⬝ᵥ (A⁻¹ *ᵥ ν)

/-- The quadric `f(x) = (x+s)^T A (x+s) - D`. -/
def fq (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) (x : Fin n → F) : F :=
  (x + s) ⬝ᵥ (A *ᵥ (x + s)) - D

/-- Constant `D_H = D - (beta + nu.s)^2 / Q*(nu)` of the restriction to `nu.x = beta`. -/
def DH (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) (ν : Fin n → F) (β : F) : F :=
  D - (β + ν ⬝ᵥ s) ^ 2 / Qstar A ν

/-- Lagrange multiplier `mu = (beta + nu.s) / Q*(nu)`. -/
def mu (A : Matrix (Fin n) (Fin n) F) (s ν : Fin n → F) (β : F) : F := (β + ν ⬝ᵥ s) / Qstar A ν

/-- Centre `c_H = -s + mu A^{-1} nu` of the restriction. -/
def cH (A : Matrix (Fin n) (Fin n) F) (s ν : Fin n → F) (β : F) : Fin n → F :=
  -s + mu A s ν β • (A⁻¹ *ᵥ ν)

/-- `P` parametrises `nu^perp` bijectively. -/
def IsPerpBasis (ν : Fin n → F) (P : Matrix (Fin n) (Fin m) F) : Prop :=
  Function.Injective P.mulVec ∧ ∀ x, ν ⬝ᵥ x = 0 ↔ ∃ y, x = P *ᵥ y

/-! ### Step 0: elementary lemmas -/

theorem dot_mulVec_symm {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) (u v : Fin n → F) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← hA.eq, Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

theorem mulVec_inv_self {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (v : Fin n → F) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem inv_mulVec_self {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (v : Fin n → F) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- A linear form vanishing on `nu^perp` is a multiple of `nu`. -/
theorem perp_functional {ν : Fin n → F} (hν : ν ≠ 0) (v : Fin n → F)
    (h : ∀ x, ν ⬝ᵥ x = 0 → x ⬝ᵥ v = 0) : ∃ l : F, v = l • ν := by
  obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra hc; push Not at hc; exact hν (funext hc)
  refine ⟨v i / ν i, funext fun j => ?_⟩
  have := h (ν i • Pi.single j (1 : F) - ν j • Pi.single i (1 : F)) (by
    simp [dotProduct_sub, dotProduct_smul, dotProduct_single]; ring)
  simp [sub_dotProduct, smul_dotProduct, single_dotProduct] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination this

/-- Quadratic part of the restriction in terms of the Gram matrix. -/
theorem quad_part (A : Matrix (Fin n) (Fin n) F) (P : Matrix (Fin n) (Fin m) F) (y : Fin m → F) :
    (P *ᵥ y) ⬝ᵥ (A *ᵥ (P *ᵥ y)) = y ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y,
    Matrix.vecMul_transpose]

/-- Expansion of `f(x0 + P y)` (written step of D7). -/
theorem restriction_expansion {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) (s : Fin n → F) (D : F)
    (x0 : Fin n → F) (P : Matrix (Fin n) (Fin m) F) (y : Fin m → F) :
    fq A s D (x0 + P *ᵥ y) =
      y ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) + 2 * ((P *ᵥ y) ⬝ᵥ (A *ᵥ (x0 + s))) + fq A s D x0 := by
  rw [← quad_part]
  unfold fq
  have e : x0 + P *ᵥ y + s = (x0 + s) + P *ᵥ y := by abel
  have key : ∀ u v : Fin n → F, (u + v) ⬝ᵥ (A *ᵥ (u + v)) =
      v ⬝ᵥ (A *ᵥ v) + 2 * (v ⬝ᵥ (A *ᵥ u)) + u ⬝ᵥ (A *ᵥ u) := by
    intro u v
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dot_mulVec_symm hA u v]
    ring
  rw [e, key]
  ring

/-! ### (a) invertibility of the Gram matrix -/

theorem Pt_nu_eq_zero {ν : Fin n → F} {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P) :
    Pᵀ *ᵥ ν = 0 := by
  funext j
  have h := (hP.2 (P *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩
  rw [Matrix.mulVec_transpose, Matrix.mulVec_single_one] at *
  simpa [Matrix.vecMul, dotProduct] using h

theorem gram_mulVec {A : Matrix (Fin n) (Fin n) F} {P : Matrix (Fin n) (Fin m) F} (y : Fin m → F) :
    (Pᵀ * A * P) *ᵥ y = Pᵀ *ᵥ (A *ᵥ (P *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- The vectors orthogonal to the range of `Pᵀ A P y`'s image are multiples of `nu`. -/
theorem gram_kernel {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) (hdet : IsUnit A.det)
    {ν : Fin n → F} (hν : ν ≠ 0) {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P)
    (y : Fin m → F) (hy : (Pᵀ * A * P) *ᵥ y = 0) :
    ∃ l : F, P *ᵥ y = l • (A⁻¹ *ᵥ ν) := by
  rw [gram_mulVec] at hy
  obtain ⟨l, hl⟩ := perp_functional hν (A *ᵥ (P *ᵥ y)) (by
    intro x hx
    obtain ⟨z, rfl⟩ := (hP.2 x).1 hx
    have : z ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ (P *ᵥ y))) = 0 := by rw [hy]; simp
    rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this)
  refine ⟨l, ?_⟩
  rw [← inv_mulVec_self hdet (P *ᵥ y), hl, Matrix.mulVec_smul]

/-- (a) `P^T A P` is invertible iff `Q*(nu) != 0`. -/
theorem perp_gram_invertible_iff {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (hdet : IsUnit A.det) {ν : Fin n → F} (hν : ν ≠ 0) {P : Matrix (Fin n) (Fin m) F}
    (hP : IsPerpBasis ν P) : IsUnit (Pᵀ * A * P) ↔ Qstar A ν ≠ 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj hQ
    have hw : ν ⬝ᵥ (A⁻¹ *ᵥ ν) = 0 := hQ
    obtain ⟨y0, hy0⟩ := (hP.2 _).1 hw
    have hw0 : A⁻¹ *ᵥ ν ≠ 0 := by
      intro h; apply hν; simpa [mulVec_inv_self hdet] using congrArg (fun v => A *ᵥ v) h
    have hy0' : y0 ≠ 0 := by rintro rfl; simp at hy0; exact hw0 hy0
    apply hy0'
    apply hinj
    rw [gram_mulVec, ← hy0, mulVec_inv_self hdet, Pt_nu_eq_zero hP]
    simp
  · intro hQ y1 y2 h
    apply hP.1
    have hd : (Pᵀ * A * P) *ᵥ (y1 - y2) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    obtain ⟨l, hl⟩ := gram_kernel hA hdet hν hP _ hd
    have h0 : ν ⬝ᵥ (P *ᵥ (y1 - y2)) = 0 := (hP.2 _).2 ⟨_, rfl⟩
    rw [hl, dotProduct_smul] at h0
    have hl0 : l = 0 := by
      have : l * Qstar A ν = 0 := by simpa [Qstar] using h0
      exact (mul_eq_zero.1 this).resolve_right hQ
    rw [hl0, zero_smul, Matrix.mulVec_sub, sub_eq_zero] at hl
    exact hl

/-- (a), determinant form. -/
theorem perp_gram_det_iff {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (hdet : IsUnit A.det) {ν : Fin n → F} (hν : ν ≠ 0) {P : Matrix (Fin n) (Fin m) F}
    (hP : IsPerpBasis ν P) : IsUnit (Pᵀ * A * P).det ↔ Qstar A ν ≠ 0 := by
  rw [← Matrix.isUnit_iff_isUnit_det]; exact perp_gram_invertible_iff hA hdet hν hP

/-! ### (b) stationary point and constant term -/

theorem Qstar_comm (A : Matrix (Fin n) (Fin n) F) (ν : Fin n → F) :
    (A⁻¹ *ᵥ ν) ⬝ᵥ ν = Qstar A ν := dotProduct_comm _ _

/-- `A (c_H + s) = mu nu`. -/
theorem A_cH_add_s {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s ν : Fin n → F) (β : F) :
    A *ᵥ (cH A s ν β + s) = mu A s ν β • ν := by
  have : cH A s ν β + s = mu A s ν β • (A⁻¹ *ᵥ ν) := by unfold cH; abel
  rw [this, Matrix.mulVec_smul, mulVec_inv_self hdet]

/-- `nu . c_H = beta`: the centre lies on the hyperplane. -/
theorem cH_mem {A : Matrix (Fin n) (Fin n) F} (s ν : Fin n → F) (β : F) (hQ : Qstar A ν ≠ 0) :
    ν ⬝ᵥ cH A s ν β = β := by
  unfold cH
  rw [dotProduct_add, dotProduct_smul, dotProduct_neg]
  have : mu A s ν β * Qstar A ν = β + ν ⬝ᵥ s := by unfold mu; field_simp
  simp only [smul_eq_mul]
  unfold Qstar at this
  linear_combination this

/-- Stationarity: the gradient of `f` at `c_H` is orthogonal to `nu^perp`. -/
theorem cH_stationary {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s ν : Fin n → F)
    (β : F) {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P) (y : Fin m → F) :
    (P *ᵥ y) ⬝ᵥ (A *ᵥ (cH A s ν β + s)) = 0 := by
  rw [A_cH_add_s hdet, dotProduct_smul, dotProduct_comm, (hP.2 _).2 ⟨y, rfl⟩]; simp

/-- Value of `f` at `c_H`: `f(c_H) = - D_H`. -/
theorem fq_cH {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s ν : Fin n → F) (D β : F)
    (hQ : Qstar A ν ≠ 0) : fq A s D (cH A s ν β) = -DH A s D ν β := by
  have : cH A s ν β + s = mu A s ν β • (A⁻¹ *ᵥ ν) := by unfold cH; abel
  unfold fq DH
  rw [this, Matrix.mulVec_smul, mulVec_inv_self hdet, dotProduct_smul, smul_dotProduct,
    Qstar_comm]
  unfold mu
  simp only [smul_eq_mul]
  field_simp
  ring

/-- (b) The restriction of `f` to `H`: `f(c_H + P y) = y^T (P^T A P) y - D_H`. -/
theorem restriction_at_centre {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) (hdet : IsUnit A.det)
    (s ν : Fin n → F) (D β : F) (hQ : Qstar A ν ≠ 0) {P : Matrix (Fin n) (Fin m) F}
    (hP : IsPerpBasis ν P) (y : Fin m → F) :
    fq A s D (cH A s ν β + P *ᵥ y) = y ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) - DH A s D ν β := by
  rw [restriction_expansion hA, cH_stationary hdet s ν β hP y, fq_cH hdet s ν D β hQ]
  ring

/-- (b) `c_H` is the unique stationary point of `f` on `H`. -/
theorem stationary_point_unique {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det)
    (s ν : Fin n → F) (hν : ν ≠ 0) (β : F) (hQ : Qstar A ν ≠ 0)
    {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P) (c : Fin n → F)
    (hc : ν ⬝ᵥ c = β) (hst : ∀ y, (P *ᵥ y) ⬝ᵥ (A *ᵥ (c + s)) = 0) : c = cH A s ν β := by
  obtain ⟨l, hl⟩ := perp_functional hν (A *ᵥ (c + s)) (by
    intro x hx
    obtain ⟨z, rfl⟩ := (hP.2 x).1 hx
    exact hst z)
  have h1 : c + s = l • (A⁻¹ *ᵥ ν) := by
    rw [← inv_mulVec_self hdet (c + s), hl, Matrix.mulVec_smul]
  have h2 : l * Qstar A ν = β + ν ⬝ᵥ s := by
    have := congrArg (fun v => ν ⬝ᵥ v) h1
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    unfold Qstar; rw [hc] at this; linear_combination -this
  have h3 : l = mu A s ν β := by unfold mu; rw [eq_div_iff hQ]; exact h2
  unfold cH
  rw [← h3]; linear_combination h1

/-- (b) The restriction is a nondegenerate quadric in `n-1` variables iff `Q*(nu) != 0` and
`D_H != 0`. -/
theorem restriction_nondegenerate_iff {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (hdet : IsUnit A.det) (s : Fin n → F) (D : F) {ν : Fin n → F} (hν : ν ≠ 0) (β : F)
    {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P) :
    (IsUnit (Pᵀ * A * P) ∧ DH A s D ν β ≠ 0) ↔ (Qstar A ν ≠ 0 ∧ DH A s D ν β ≠ 0) := by
  rw [perp_gram_invertible_iff hA hdet hν hP]

/-! ### (c) centre on a line -/

/-- (c) `c_H + s` is a multiple of `A^{-1} nu`: `c_H` lies on the line `-s + F A^{-1} nu`. -/
theorem centre_on_line (A : Matrix (Fin n) (Fin n) F) (s ν : Fin n → F) (β : F) :
    ∃ t : F, cH A s ν β = -s + t • (A⁻¹ *ᵥ ν) := ⟨_, rfl⟩

theorem A_inv_ne_zero {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) {ν : Fin n → F}
    (hν : ν ≠ 0) : A⁻¹ *ᵥ ν ≠ 0 := by
  intro h; apply hν; simpa [mulVec_inv_self hdet] using congrArg (fun v => A *ᵥ v) h

/-- (c) Parallel hyperplanes: `c_H' - c_H = ((beta' - beta)/Q*) A^{-1} nu`, a nonzero shift along the
line when `beta != beta'`. -/
theorem centre_shift (A : Matrix (Fin n) (Fin n) F) (s ν : Fin n → F) (β β' : F) :
    cH A s ν β' - cH A s ν β = ((β' - β) / Qstar A ν) • (A⁻¹ *ᵥ ν) := by
  unfold cH mu
  have : (β' - β) / Qstar A ν = (β' + ν ⬝ᵥ s) / Qstar A ν - (β + ν ⬝ᵥ s) / Qstar A ν := by ring
  rw [this, sub_smul]
  abel

theorem mu_ne_of_ne {A : Matrix (Fin n) (Fin n) F} (s ν : Fin n → F) (hQ : Qstar A ν ≠ 0)
    {β β' : F} (h : β ≠ β') : mu A s ν β ≠ mu A s ν β' := by
  unfold mu
  intro h'
  rw [div_left_inj' hQ] at h'
  exact h (by linear_combination h')

theorem centre_ne_of_ne {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s : Fin n → F)
    {ν : Fin n → F} (hν : ν ≠ 0) (hQ : Qstar A ν ≠ 0) {β β' : F} (h : β ≠ β') :
    cH A s ν β ≠ cH A s ν β' := by
  intro h'
  have := centre_shift A s ν β β'
  rw [h', sub_self] at this
  have h0 : ((β' - β) / Qstar A ν) = 0 :=
    (smul_eq_zero.1 this.symm).resolve_right (A_inv_ne_zero hdet hν)
  exact h (by rw [div_eq_zero_iff] at h0; rcases h0 with h0 | h0
              · linear_combination -h0
              · exact absurd h0 hQ)

/-- (c) Two independent normals: the lines `-s + F A^{-1} nu_1` and `-s + F A^{-1} nu_2` meet exactly
in `-s`. -/
theorem lines_meet_in_neg_s {A : Matrix (Fin n) (Fin n) F} (hdet : IsUnit A.det) (s : Fin n → F)
    {ν₁ ν₂ : Fin n → F} (hind : LinearIndependent F ![ν₁, ν₂]) (p : Fin n → F) :
    ((∃ a : F, p = -s + a • (A⁻¹ *ᵥ ν₁)) ∧ (∃ b : F, p = -s + b • (A⁻¹ *ᵥ ν₂))) ↔ p = -s := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h : a • (A⁻¹ *ᵥ ν₁) = b • (A⁻¹ *ᵥ ν₂) := by
      have := ha.symm.trans hb; simpa using this
    have h2 := congrArg (fun v => A *ᵥ v) h
    simp only [Matrix.mulVec_smul, mulVec_inv_self hdet] at h2
    have h3 : a • ν₁ + (-b) • ν₂ = 0 := by rw [neg_smul, h2]; abel
    have := (LinearIndependent.pair_iff.1 hind) a (-b) h3
    rw [ha, this.1]; simp
  · rintro rfl
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-! ### (d) the matrix `C = A / D` -/

/-- (d) Through `-s`: `beta = -nu.s` gives `c_H = -s` and `D_H = D`. -/
theorem through_neg_s (A : Matrix (Fin n) (Fin n) F) (s ν : Fin n → F) (D : F) :
    cH A s ν (-(ν ⬝ᵥ s)) = -s ∧ DH A s D ν (-(ν ⬝ᵥ s)) = D := by
  constructor
  · simp [cH, mu]
  · simp [DH]

/-- (d) At `beta = -nu.s` the even-case output is `P^T C P` with `C = A/D`:
`f(-s + P y) = D (y^T (P^T C P) y - 1)`. -/
theorem restriction_through_neg_s {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (hdet : IsUnit A.det) (s : Fin n → F) {D : F} (hD : D ≠ 0) {ν : Fin n → F} (hQ : Qstar A ν ≠ 0)
    {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P) (y : Fin m → F) :
    fq A s D (-s + P *ᵥ y) =
      D * (y ⬝ᵥ ((Pᵀ * (D⁻¹ • A) * P) *ᵥ y) - 1) := by
  have h := restriction_at_centre hA hdet s ν D (-(ν ⬝ᵥ s)) hQ hP y
  rw [(through_neg_s A s ν D).1, (through_neg_s A s ν D).2] at h
  rw [h]
  have : Pᵀ * (D⁻¹ • A) * P = D⁻¹ • (Pᵀ * A * P) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [this, Matrix.smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp

/-- A bilinear identity: a matrix `E` with `x^T E y = 0` for all `x, y` is zero. -/
theorem matrix_eq_zero_of_bilin {E : Matrix (Fin n) (Fin n) F}
    (h : ∀ x y : Fin n → F, x ⬝ᵥ (E *ᵥ y) = 0) : E = 0 := by
  ext a b
  have := h (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec_single_one, single_dotProduct] using this

/-- Bilinear form of `P^T E P` as a form on `F^n`. -/
theorem bilin_of_gram (E : Matrix (Fin n) (Fin n) F) (P : Matrix (Fin n) (Fin m) F)
    (z₁ z₂ : Fin m → F) : (P *ᵥ z₁) ⬝ᵥ (E *ᵥ (P *ᵥ z₂)) = z₁ ⬝ᵥ ((Pᵀ * E * P) *ᵥ z₂) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z₁,
    Matrix.vecMul_transpose]

/-- Restrictions agreeing means the difference vanishes on `nu_i^perp x nu_i^perp`. -/
theorem diff_vanishes {ν : Fin n → F} {P : Matrix (Fin n) (Fin m) F} (hP : IsPerpBasis ν P)
    {C C' : Matrix (Fin n) (Fin n) F} (h : Pᵀ * C * P = Pᵀ * C' * P) (x y : Fin n → F)
    (hx : ν ⬝ᵥ x = 0) (hy : ν ⬝ᵥ y = 0) : x ⬝ᵥ ((C - C') *ᵥ y) = 0 := by
  obtain ⟨z₁, rfl⟩ := (hP.2 x).1 hx
  obtain ⟨z₂, rfl⟩ := (hP.2 y).1 hy
  rw [bilin_of_gram, Matrix.mul_sub, Matrix.sub_mul, h, sub_self]
  simp

/-- (d) Three independent normals determine `C` from the restrictions `P_i^T C P_i`
(`nu_i^perp = range P_i`, `i = 0, 1, 2`). -/
theorem three_normals_determine {ν : Fin 3 → Fin n → F} (hind : LinearIndependent F ν)
    {P : Fin 3 → Matrix (Fin n) (Fin m) F} (hP : ∀ i, IsPerpBasis (ν i) (P i))
    {C C' : Matrix (Fin n) (Fin n) F} (h : ∀ i, (P i)ᵀ * C * P i = (P i)ᵀ * C' * P i) :
    C = C' := by
  set E : Matrix (Fin n) (Fin n) F := C - C' with hE
  have hv : ∀ i x y, ν i ⬝ᵥ x = 0 → ν i ⬝ᵥ y = 0 → x ⬝ᵥ (E *ᵥ y) = 0 :=
    fun i x y hx hy => diff_vanishes (hP i) (h i) x y hx hy
  -- dual vectors u j with nu_i . u_j = delta_ij
  have surj : (Matrix.of ν).mulVec.Surjective := LinearIndependent.mulVec_surjective hind
  choose u hu using fun j : Fin 3 => surj (Pi.single j 1)
  have hu' : ∀ i j, ν i ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (hu j) i
    simpa [Matrix.mulVec, Pi.single_apply] using this
  have hz : ∀ i j, i ≠ j → ν i ⬝ᵥ u j = 0 := fun i j hij => by rw [hu']; simp [hij]
  have hB : ∀ x y : Fin n → F, x ⬝ᵥ (E *ᵥ y) = 0 := by
    intro x y
    -- decompose
    have dec : ∀ x : Fin n → F, ∃ k, (∀ i, ν i ⬝ᵥ k = 0) ∧
        x = (∑ j, (ν j ⬝ᵥ x) • u j) + k := by
      intro x
      refine ⟨x - ∑ j, (ν j ⬝ᵥ x) • u j, fun i => ?_, by abel⟩
      simp only [dotProduct_sub, dotProduct_sum, dotProduct_smul, hu', smul_eq_mul]
      simp
    obtain ⟨k, hk, hxk⟩ := dec x
    obtain ⟨k', hk', hyk⟩ := dec y
    rw [hxk, hyk]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul]
    have hjl : ∀ j l, u j ⬝ᵥ (E *ᵥ u l) = 0 := by
      intro j l
      obtain ⟨i, hij, hil⟩ : ∃ i : Fin 3, i ≠ j ∧ i ≠ l := by revert j l; decide
      exact hv i _ _ (hz i j hij) (hz i l hil)
    have hjk : ∀ j, u j ⬝ᵥ (E *ᵥ k') = 0 := by
      intro j
      obtain ⟨i, hij⟩ : ∃ i : Fin 3, i ≠ j := by revert j; decide
      exact hv i _ _ (hz i j hij) (hk' i)
    have hkl : ∀ l, k ⬝ᵥ (E *ᵥ u l) = 0 := by
      intro l
      obtain ⟨i, hil⟩ : ∃ i : Fin 3, i ≠ l := by revert l; decide
      exact hv i _ _ (hk i) (hz i l hil)
    have hkk : k ⬝ᵥ (E *ᵥ k') = 0 := hv 0 _ _ (hk 0) (hk' 0)
    simp [hjl, hjk, hkl, hkk]
  have := matrix_eq_zero_of_bilin hB
  rw [hE, sub_eq_zero] at this
  exact this

/-! ### Non-vacuity (over `ZMod 5`, `n = 3`, `m = 2`) -/

section Content

abbrev K := ZMod 5

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Basis of `nu^perp` for `nu = e_0`. -/
def Pe0 : Matrix (Fin 3) (Fin 2) K := !![0, 0; 1, 0; 0, 1]
def Pe1 : Matrix (Fin 3) (Fin 2) K := !![1, 0; 0, 0; 0, 1]
def Pe2 : Matrix (Fin 3) (Fin 2) K := !![1, 0; 0, 1; 0, 0]
/-- Basis of `nu^perp` for `nu = (1,2,0)` (isotropic for `A = 1`: `Q* = 1 + 4 = 0`). -/
def Piso : Matrix (Fin 3) (Fin 2) K := !![3, 0; 1, 0; 0, 1]

theorem Pe0_basis : IsPerpBasis (fun i : Fin 3 => (Pi.single 0 (1 : K) : Fin 3 → K) i) Pe0 := by
  unfold IsPerpBasis Pe0; decide +kernel
theorem Pe1_basis : IsPerpBasis (fun i : Fin 3 => (Pi.single 1 (1 : K) : Fin 3 → K) i) Pe1 := by
  unfold IsPerpBasis Pe1; decide +kernel
theorem Pe2_basis : IsPerpBasis (fun i : Fin 3 => (Pi.single 2 (1 : K) : Fin 3 → K) i) Pe2 := by
  unfold IsPerpBasis Pe2; decide +kernel
theorem Piso_basis : IsPerpBasis (![1, 2, 0] : Fin 3 → K) Piso := by
  unfold IsPerpBasis Piso; decide +kernel

/-- Non-vacuity of (a): both cases occur (`Q* != 0` with invertible Gram matrix, `Q* = 0` with a
singular Gram matrix), for `A = 1` over `ZMod 5`. -/
theorem perp_gram_content :
    (IsUnit (Pe0ᵀ * (1 : Matrix (Fin 3) (Fin 3) K) * Pe0) ∧
      Qstar (1 : Matrix (Fin 3) (Fin 3) K) (Pi.single 0 1) ≠ 0) ∧
    (¬ IsUnit (Pisoᵀ * (1 : Matrix (Fin 3) (Fin 3) K) * Piso) ∧
      Qstar (1 : Matrix (Fin 3) (Fin 3) K) (![1, 2, 0]) = 0) := by
  have h1 : Qstar (1 : Matrix (Fin 3) (Fin 3) K) (Pi.single 0 1) ≠ 0 := by
    unfold Qstar; simp
  have h2 : Qstar (1 : Matrix (Fin 3) (Fin 3) K) (![1, 2, 0]) = 0 := by
    unfold Qstar; simp [dotProduct, Fin.sum_univ_three]; decide
  have hν1 : (Pi.single 0 1 : Fin 3 → K) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hν2 : (![1, 2, 0] : Fin 3 → K) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  refine ⟨⟨(perp_gram_invertible_iff (by simp) (by simp) hν1 Pe0_basis).2 h1, h1⟩,
    ⟨?_, h2⟩⟩
  intro hu
  exact ((perp_gram_invertible_iff (by simp) (by simp) hν2 Piso_basis).1 hu) h2

/-- Non-vacuity of (b): `c_H` lies on `H` when `Q* != 0`, and the conclusion fails when `Q* = 0`
(`nu = (1,2,0)`, `s = 0`, `beta = 1`: `nu . c_H = 0 != 1`). -/
theorem centre_content :
    ((Pi.single 0 1 : Fin 3 → K) ⬝ᵥ cH (1 : Matrix (Fin 3) (Fin 3) K) 0 (Pi.single 0 1) 1 = 1 ∧
      Qstar (1 : Matrix (Fin 3) (Fin 3) K) (Pi.single 0 1) ≠ 0) ∧
    (Qstar (1 : Matrix (Fin 3) (Fin 3) K) (![1, 2, 0]) = 0 ∧
      (![1, 2, 0] : Fin 3 → K) ⬝ᵥ cH (1 : Matrix (Fin 3) (Fin 3) K) 0 (![1, 2, 0]) 1 ≠ 1) := by
  have h1 : Qstar (1 : Matrix (Fin 3) (Fin 3) K) (Pi.single 0 1) ≠ 0 := by
    unfold Qstar; simp
  have h2 : Qstar (1 : Matrix (Fin 3) (Fin 3) K) (![1, 2, 0]) = 0 := by
    unfold Qstar; simp [dotProduct, Fin.sum_univ_three]; decide
  refine ⟨⟨cH_mem _ _ _ h1, h1⟩, h2, ?_⟩
  unfold cH mu
  rw [h2]
  simp

/-- Non-vacuity of (c): two independent normals (`e_0`, `e_1`) exist. -/
theorem lines_content : LinearIndependent K ![(Pi.single 0 1 : Fin 3 → K), Pi.single 1 1] := by
  have := (Pi.basisFun K (Fin 3)).linearIndependent
  have h := this.comp ![0, 1] (by decide)
  convert h using 1
  ext i; fin_cases i <;> simp

/-- Non-vacuity of (d): the hypotheses hold for `nu_i = e_i`, `C = C'`. -/
theorem three_normals_content :
    ∃ (ν : Fin 3 → Fin 3 → K) (P : Fin 3 → Matrix (Fin 3) (Fin 2) K),
      LinearIndependent K ν ∧ (∀ i, IsPerpBasis (ν i) (P i)) := by
  refine ⟨fun i => Pi.single i 1, ![Pe0, Pe1, Pe2], ?_, ?_⟩
  · have h := (Pi.basisFun K (Fin 3)).linearIndependent
    convert h using 1
    ext i j; simp
  · intro i; fin_cases i
    · exact Pe0_basis
    · exact Pe1_basis
    · exact Pe2_basis

/-- Without independence the conclusion of (d) fails: three equal normals `e_0` do not see the entry
`C 0 0`. -/
theorem three_normals_fail :
    ∃ (C C' : Matrix (Fin 3) (Fin 3) K),
      (∀ i : Fin 3, Pe0ᵀ * C * Pe0 = Pe0ᵀ * C' * Pe0) ∧ C ≠ C' := by
  refine ⟨0, Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0, fun _ => ?_, ?_⟩
  · unfold Pe0; decide +kernel
  · intro h; have := congrFun (congrFun h 0) 0; revert this; simp

end Content

end

#print axioms perp_gram_invertible_iff
#print axioms perp_gram_det_iff
#print axioms restriction_at_centre
#print axioms stationary_point_unique
#print axioms restriction_nondegenerate_iff
#print axioms centre_shift
#print axioms centre_ne_of_ne
#print axioms lines_meet_in_neg_s
#print axioms through_neg_s
#print axioms restriction_through_neg_s
#print axioms three_normals_determine
#print axioms perp_gram_content
#print axioms centre_content
#print axioms three_normals_content
#print axioms three_normals_fail

end LegE
