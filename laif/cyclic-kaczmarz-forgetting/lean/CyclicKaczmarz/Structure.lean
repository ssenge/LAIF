import Mathlib
import CyclicKaczmarz.Basic

/-!
# The triangular structure of one cycle

One cycle of projections is the matrix `1 - Aᵀ * L⁻¹ * A`, where `A` has the vectors as rows and `L` is the
lower triangular part of `A * Aᵀ` with ones on the diagonal. The file proves the algebraic identities
of this matrix, the trace bound for `1 - (1 + z • L)⁻¹`, and the key bound for products through `L`.
-/

namespace CyclicKaczmarz

open Matrix
open scoped InnerProductSpace

/-! ### One cycle as a matrix -/

/-- If `e` solves the triangular system for the vectors `x`, then one cycle subtracts `∑ i, e i • x i`. -/
theorem foldl_eq {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (e : Fin T → ℝ)
    (h : ∀ j, ⟪x j, w⟫_ℝ = e j + ∑ i, if i < j then ⟪x j, x i⟫_ℝ * e i else 0) :
    cycle x w = w - ∑ i, e i • x i := by
  induction T with
  | zero =>
    have h0 : cycle x w = w := rfl
    rw [h0, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  | succ T ih =>
    have h1 : cycle (fun i : Fin T => x i.castSucc) w
        = w - ∑ i : Fin T, e i.castSucc • x i.castSucc := by
      refine ih (fun i : Fin T => x i.castSucc) (fun i : Fin T => e i.castSucc) fun j => ?_
      have hj := h j.castSucc
      rw [Fin.sum_univ_castSucc, ite_eq_right (not_lt.mpr (Fin.le_last j.castSucc)), add_zero] at hj
      refine hj.trans ?_
      refine congrArg (fun s => e j.castSucc + s) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij, ite_eq_left (Fin.castSucc_lt_castSucc_iff.mpr hij)]
      · rw [ite_eq_right hij, ite_eq_right fun h' => hij (Fin.castSucc_lt_castSucc_iff.mp h')]
    have h2 : cycle x w = cycle (fun i : Fin T => x i.castSucc) w
        - ⟪x (Fin.last T), cycle (fun i : Fin T => x i.castSucc) w⟫_ℝ • x (Fin.last T) :=
      Fin.foldl_succ_last
        (fun (w : EuclideanSpace ℝ (Fin d)) (j : Fin (T + 1)) => w - ⟪x j, w⟫_ℝ • x j) w
    have hl := h (Fin.last T)
    rw [Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl (Fin.last T)), add_zero] at hl
    have hs : ∑ i : Fin T, ⟪x (Fin.last T), e i.castSucc • x i.castSucc⟫_ℝ
        = ∑ i : Fin T, if i.castSucc < Fin.last T then
            ⟪x (Fin.last T), x i.castSucc⟫_ℝ * e i.castSucc else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (Fin.castSucc_lt_last i), real_inner_smul_right]
      exact mul_comm _ _
    have h3 : ⟪x (Fin.last T), cycle (fun i : Fin T => x i.castSucc) w⟫_ℝ = e (Fin.last T) := by
      rw [h1, inner_sub_right, inner_sum, hs, hl]
      exact add_sub_cancel_right _ _
    rw [h2, h3, h1, Fin.sum_univ_castSucc, sub_sub]

/-- The matrix with the vectors as rows. -/
def rows {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin T) (Fin d) ℝ :=
  Matrix.of fun j k => (x j).ofLp k

/-- The lower triangular matrix of the inner products, with ones on the diagonal. -/
noncomputable def low {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun j i => if i < j then ⟪x j, x i⟫_ℝ else if i = j then 1 else 0

theorem inner_eq_dot {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

section Rows

variable {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))

theorem rows_mulVec (y : EuclideanSpace ℝ (Fin d)) (j : Fin T) :
    (rows x *ᵥ y.ofLp) j = ⟪x j, y⟫_ℝ :=
  (inner_eq_dot (x j) y).symm

theorem rows_mul_transpose (i j : Fin T) : (rows x * (rows x)ᵀ) i j = ⟪x i, x j⟫_ℝ :=
  (inner_eq_dot (x i) (x j)).symm

theorem low_apply (j i : Fin T) :
    low x j i = if i < j then ⟪x j, x i⟫_ℝ else if i = j then 1 else 0 := rfl

theorem low_of_lt {j i : Fin T} (h : i < j) : low x j i = ⟪x j, x i⟫_ℝ := by
  rw [low_apply, ite_eq_left h]

theorem low_diag (i : Fin T) : low x i i = 1 := by
  rw [low_apply, ite_eq_right (lt_irrefl i), ite_eq_left (rfl : i = i)]

theorem low_of_gt {j i : Fin T} (h : j < i) : low x j i = 0 := by
  rw [low_apply, ite_eq_right (lt_asymm h), ite_eq_right h.ne']

theorem low_lower : (low x).IsLowerTriangular := by
  intro i j hij
  exact low_of_gt x (OrderDual.toDual_lt_toDual.mp hij)

theorem low_inv : low x * (low x)⁻¹ = 1 := by
  have hdet : (low x).det = 1 :=
    (Matrix.det_of_isLowerTriangular (low x) (low_lower x)).trans
      (Finset.prod_eq_one fun i _ => low_diag x i)
  apply Matrix.mul_nonsing_inv
  rw [hdet]
  exact isUnit_one

theorem low_sym (hx : ∀ j, ‖x j‖ = 1) :
    low x + (low x)ᵀ = 1 + rows x * (rows x)ᵀ := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.transpose_apply, rows_mul_transpose]
  rcases lt_trichotomy i j with h | h | h
  · rw [low_of_gt x h, low_of_lt x h, Matrix.one_apply_ne h.ne, real_inner_comm]
  · rw [h, low_diag, Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hx, one_pow]
  · rw [low_of_gt x h, low_of_lt x h, Matrix.one_apply_ne h.ne', add_comm]

theorem low_abs_le (hx : ∀ j, ‖x j‖ = 1) (i j : Fin T) : |low x i j| ≤ 1 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [low_of_gt x h, abs_zero]
    exact zero_le_one
  · rw [h, low_diag, abs_one]
  · rw [low_of_lt x h]
    have h1 := abs_real_inner_le_norm (x i) (x j)
    rw [hx, hx, mul_one] at h1
    exact h1

/-- The matrix `1 + z • low x` is invertible, and every diagonal entry of its inverse is `1 / (1 + z)`. -/
theorem low_resolvent {z : ℝ} (hz : 0 < z) : ∃ Q : Matrix (Fin T) (Fin T) ℝ,
    (1 + z • low x) * Q = 1 ∧ ∀ i, Q i i = 1 / (1 + z) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin T) (Fin T) ℝ, S = 1 + z • low x := ⟨_, rfl⟩
  have hz1 : (1 + z) ≠ 0 := by positivity
  have hdiag : ∀ i, S i i = 1 + z := by
    intro i
    rw [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, low_diag, smul_eq_mul, mul_one]
  have hup : ∀ i j, i < j → S i j = 0 := by
    intro i j h
    rw [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h.ne, low_of_gt x h,
      smul_eq_mul, mul_zero, add_zero]
  have hlow : S.IsLowerTriangular := by
    intro i j hij
    exact hup i j (OrderDual.toDual_lt_toDual.mp hij)
  have hu : IsUnit S.det := by
    rw [Matrix.det_of_isLowerTriangular S hlow]
    exact isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => by rw [hdiag i]; exact hz1)
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  letI : Invertible S := Matrix.invertibleOfIsUnitDet S hu
  have hinv : (S⁻¹).IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hlow
  have hinv0 : ∀ i j, i < j → S⁻¹ i j = 0 := fun i j h =>
    hinv (OrderDual.toDual_lt_toDual.mpr h)
  refine ⟨S⁻¹, (by rw [← hS]; exact hmul), fun i => ?_⟩
  have h1 : (S * S⁻¹) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  have h2 : (S * S⁻¹) i i = S i i * S⁻¹ i i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i ?_ ?_
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hinv0 k i h, mul_zero]
      · rw [hup i k h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h2, hdiag] at h1
  rw [eq_div_iff hz1, mul_comm]
  exact h1

theorem tri_of_unit (hx : ∀ j, ‖x j‖ = 1) : Tri (rows x) (low x) (low x)⁻¹ where
  inv := low_inv x
  sym := low_sym x hx
  tr := by
    intro z hz
    obtain ⟨Q, hQ, hd⟩ := low_resolvent x hz
    refine ⟨Q, hQ, ?_⟩
    have h : Q.trace = ∑ _i : Fin T, 1 / (1 + z) := Finset.sum_congr rfl fun i _ => hd i
    rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  ent := low_abs_le x hx

/-- A row of the triangular system. -/
theorem low_mulVec (e : Fin T → ℝ) (j : Fin T) :
    (low x *ᵥ e) j = e j + ∑ i, if i < j then ⟪x j, x i⟫_ℝ * e i else 0 := by
  have h1 : (low x *ᵥ e) j = ∑ i, low x j i * e i := rfl
  have h2 : ∀ i, low x j i * e i
      = (if i = j then e i else 0) + (if i < j then ⟪x j, x i⟫_ℝ * e i else 0) := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · rw [low_of_lt x h, ite_eq_right h.ne, ite_eq_left h, zero_add]
    · rw [h, low_diag, ite_eq_left (rfl : j = j), ite_eq_right (lt_irrefl j), one_mul, add_zero]
    · rw [low_of_gt x h, ite_eq_right h.ne', ite_eq_right (lt_asymm h), zero_mul, add_zero]
  rw [h1]
  refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ j)]

/-- One cycle is multiplication by `cyc (rows x) (low x)⁻¹`. -/
theorem cycle_eq (w : EuclideanSpace ℝ (Fin d)) :
    (cycle x w).ofLp = cyc (rows x) (low x)⁻¹ *ᵥ w.ofLp := by
  obtain ⟨e, he⟩ : ∃ e, e = (low x)⁻¹ *ᵥ (rows x *ᵥ w.ofLp) := ⟨_, rfl⟩
  have hLe : low x *ᵥ e = rows x *ᵥ w.ofLp := by
    rw [he, Matrix.mulVec_mulVec, low_inv, Matrix.one_mulVec]
  have hf := foldl_eq x w e fun j => by
    rw [← low_mulVec x e j, hLe, rows_mulVec]
  have hR : cyc (rows x) (low x)⁻¹ *ᵥ w.ofLp = w.ofLp - (rows x)ᵀ *ᵥ e := by
    rw [cyc, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← he]
  rw [hf, hR, WithLp.ofLp_sub, WithLp.ofLp_sum]
  refine congrArg (fun s => w.ofLp - s) ?_
  funext k
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm (e i) ((x i).ofLp k)

end Rows

/-! ### Identities for the cycle matrix -/

variable {m n p q ι : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype ι]
  [DecidableEq ι]

theorem Tri.transpose {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} (h : Tri A L K) :
    Tri A Lᵀ Kᵀ where
  inv := by
    rw [← Matrix.transpose_mul, mul_eq_one_comm.mp h.inv, Matrix.transpose_one]
  sym := by
    rw [Matrix.transpose_transpose, add_comm Lᵀ L]
    exact h.sym
  tr := by
    intro z hz
    obtain ⟨Q, hQ, ht⟩ := h.tr z hz
    refine ⟨Qᵀ, ?_, ?_⟩
    · have h1 : (1 + z • Lᵀ : Matrix ι ι ℝ) = (1 + z • L)ᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
      rw [h1, ← Matrix.transpose_mul, mul_eq_one_comm.mp hQ, Matrix.transpose_one]
    · rw [Matrix.trace_transpose]
      exact ht
  ent := fun i j => h.ent j i

theorem cyc_transpose [DecidableEq n] (A : Matrix ι n ℝ) (K : Matrix ι ι ℝ) :
    cyc A Kᵀ = (cyc A K)ᵀ := by
  rw [cyc, cyc, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `L * (K * A) = A`. -/
theorem Tri.mul_KA {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} (h : Tri A L K) : L * (K * A) = A := by
  rw [← Matrix.mul_assoc, h.inv, Matrix.one_mul]

theorem EtE [DecidableEq n] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} (h : Tri A L K) :
    (K * A)ᵀ * (K * A) = 1 - (cyc A K)ᵀ * cyc A K := by
  have h1 : L * (K * A) = A := h.mul_KA
  have hM : cyc A K = 1 - Aᵀ * (K * A) := by rw [cyc, Matrix.mul_assoc]
  obtain ⟨E, hE⟩ : ∃ E, E = K * A := ⟨_, rfl⟩
  rw [← hE] at h1 hM ⊢
  have h2 : Eᵀ * Lᵀ = Aᵀ := by rw [← Matrix.transpose_mul, h1]
  have hAA : A * Aᵀ = L + Lᵀ - 1 := by rw [h.sym, add_sub_cancel_left]
  have h3 : Eᵀ * A * (Aᵀ * E) = Eᵀ * A + Aᵀ * E - Eᵀ * E := by
    calc Eᵀ * A * (Aᵀ * E) = Eᵀ * (A * Aᵀ) * E := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * A + Aᵀ * E - Eᵀ * E := by
        rw [hAA, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, h2, Matrix.sub_mul, Matrix.add_mul,
          Matrix.mul_assoc Eᵀ L E, h1]
  have h4 : (cyc A K)ᵀ = 1 - Eᵀ * A := by
    rw [hM, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h4, hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h3]
  abel

theorem D_eq [DecidableEq n] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} (h : Tri A L K) :
    1 - cyc A K = (Kᵀ * A)ᵀ * L * (K * A) := by
  rw [cyc, sub_sub_cancel, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc (Aᵀ * K) L (K * A), h.mul_KA]

theorem contr_M [DecidableEq n] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} (h : Tri A L K) :
    Contr (cyc A K) := by
  intro v
  have h1 : ((K * A) *ᵥ v) ⬝ᵥ ((K * A) *ᵥ v)
      = v ⬝ᵥ v - (cyc A K *ᵥ v) ⬝ᵥ (cyc A K *ᵥ v) := by
    rw [dot_gram (K * A) v, dot_gram (cyc A K) v, EtE h, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub]
  have h2 := dot_self_nonneg ((K * A) *ᵥ v)
  linarith

/-! ### The trace bound -/

/-- The symmetric part of `1 + z • L`, compressed by its inverse, traced in two ways. -/
theorem trace_identity {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} {z : ℝ} {Q : Matrix ι ι ℝ}
    (h : Tri A L K) (hQ : (1 + z • L) * Q = 1) :
    (2 + z) * fs Q + z * fs (Aᵀ * Q) = 2 * Q.trace := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix ι ι ℝ, S = 1 + z • L := ⟨_, rfl⟩
  rw [← hS] at hQ
  have hsum : S + Sᵀ = (2 + z) • (1 : Matrix ι ι ℝ) + z • (A * Aᵀ) := by
    rw [hS, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    ext i j
    have e := congrFun (congrFun h.sym i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
    linear_combination z * e
  have t1 : Qᵀ * (S + Sᵀ) * Q = Qᵀ + Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Qᵀ S Q, hQ, Matrix.mul_one,
      ← Matrix.transpose_mul, hQ, Matrix.transpose_one, Matrix.one_mul]
  have t2 : Qᵀ * (S + Sᵀ) * Q = (2 + z) • (Qᵀ * Q) + z • ((Aᵀ * Q)ᵀ * (Aᵀ * Q)) := by
    rw [hsum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have t3 := congrArg Matrix.trace (t2.symm.trans t1)
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_transpose, smul_eq_mul, smul_eq_mul, ← fs_eq_trace, ← fs_eq_trace] at t3
  linarith

theorem fs_one_sub (Q : Matrix ι ι ℝ) :
    fs (1 - Q) = (Fintype.card ι : ℝ) - 2 * Q.trace + fs Q := by
  have h : (1 - Q)ᵀ * (1 - Q) = 1 - Q - (Qᵀ - Qᵀ * Q) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one]
  rw [fs_eq_trace, h, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_transpose, ← fs_eq_trace]
  ring

/-- The scalar computation behind `fs_P`. -/
theorem fs_P_scalar {z N t f g : ℝ} (hz : 0 < z) (hN : 0 ≤ N) (hg : 0 ≤ g)
    (hq : t * (1 + z) = N) (h : (2 + z) * f + z * g = 2 * t) : N - 2 * t + f ≤ z * N / 2 := by
  have hzg : 0 ≤ z * g := mul_nonneg hz.le hg
  have hN2 : 0 ≤ z ^ 2 * N := mul_nonneg (sq_nonneg z) hN
  have h2 : (2 + z) * (N - 2 * t + f) ≤ (2 + z) * (z * N / 2) := by
    have e1 : (2 + z) * (N - 2 * t + f)
        = 2 * N + z * N - 2 * (t * (1 + z)) - 2 * t + (2 + z) * f := by ring
    have e2 : (2 + z) * (z * N / 2) = z * N + z ^ 2 * N / 2 := by ring
    rw [e1, e2, hq]
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem fs_P {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} {z : ℝ} {Q : Matrix ι ι ℝ}
    (h : Tri A L K) (hz : 0 < z) (hQ : (1 + z • L) * Q = 1)
    (hT : Q.trace = (Fintype.card ι : ℝ) / (1 + z)) :
    fs (1 - Q) ≤ z * (Fintype.card ι : ℝ) / 2 := by
  have hz1 : 1 + z ≠ 0 := by positivity
  rw [fs_one_sub]
  exact fs_P_scalar hz (Nat.cast_nonneg _) (fs_nonneg _) ((eq_div_iff hz1).mp hT)
    (trace_identity h hQ)

/-! ### Directions that are not slow -/

theorem half_le (w v : ι → ℝ) (h : 4 * (v ⬝ᵥ v) ≤ w ⬝ᵥ w) : v ⬝ᵥ v ≤ (w - v) ⬝ᵥ (w - v) := by
  have h0 := dot_self_nonneg (w - (2 : ℝ) • v)
  have e0 : (w - (2 : ℝ) • v) ⬝ᵥ (w - (2 : ℝ) • v)
      = w ⬝ᵥ w - 4 * (w ⬝ᵥ v) + 4 * (v ⬝ᵥ v) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_comm v w]
    simp only [smul_eq_mul]
    ring
  have e1 : (w - v) ⬝ᵥ (w - v) = w ⬝ᵥ w - 2 * (w ⬝ᵥ v) + v ⬝ᵥ v := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v w]
    ring
  rw [e0] at h0
  rw [e1]
  linarith

theorem slow_vec {L Q : Matrix ι ι ℝ} {z : ℝ} (hQ : Q * (1 + z • L) = 1) (v : ι → ℝ)
    (hs : 4 * (((1 - Q) *ᵥ ((1 + z • L) *ᵥ v)) ⬝ᵥ ((1 - Q) *ᵥ ((1 + z • L) *ᵥ v)))
      ≤ ((1 + z • L) *ᵥ v) ⬝ᵥ ((1 + z • L) *ᵥ v)) :
    z ^ 2 * ((L *ᵥ v) ⬝ᵥ (L *ᵥ v)) ≤ v ⬝ᵥ v := by
  have hw : (1 + z • L) *ᵥ v = v + z • (L *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hp : (1 - Q) *ᵥ ((1 + z • L) *ᵥ v) = z • (L *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, hw,
      add_sub_cancel_left]
  rw [hp, hw] at hs
  have h := half_le _ _ hs
  rw [add_sub_cancel_right] at h
  have e : (z • (L *ᵥ v)) ⬝ᵥ (z • (L *ᵥ v)) = z ^ 2 * ((L *ᵥ v) ⬝ᵥ (L *ᵥ v)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rwa [e] at h

theorem slow [DecidableEq p] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} {z : ℝ} (h : Tri A L K)
    (hz : 0 < z) (Y : Matrix ι p ℝ) :
    ∃ P : Matrix p p ℝ, Pᵀ = P ∧ P * P = P ∧
      (1 - P).trace ≤ 2 * z * (Fintype.card ι : ℝ) ∧ z ^ 2 * fs (L * Y * P) ≤ fs Y := by
  obtain ⟨Q, hQ, hT⟩ := h.tr z hz
  have hfs := fs_P h hz hQ hT
  have hQ' : Q * (1 + z • L) = 1 := mul_eq_one_comm.mp hQ
  obtain ⟨e, B, hB, hw⟩ := exists_large (1 - Q)
  obtain ⟨P, hPT, hPI, hk, htr⟩ := exists_proj (fun i => ((1 + z • L) * Y)ᵀ *ᵥ e i) B
  refine ⟨P, hPT, hPI, by linarith, ?_⟩
  have hcol : ∀ j, z ^ 2 * ((L *ᵥ (Y * P).col j) ⬝ᵥ (L *ᵥ (Y * P).col j))
      ≤ (Y * P).col j ⬝ᵥ (Y * P).col j := by
    intro j
    refine slow_vec hQ' _ (hw _ fun i hi => ?_)
    have hc : (Y * P).col j = Y *ᵥ P.col j := rfl
    have hz0 : (Pᵀ *ᵥ (((1 + z • L) * Y)ᵀ *ᵥ e i)) j = 0 := by
      rw [hPT]
      exact congrFun (hk i hi) j
    rw [hc, Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dot]
    exact hz0
  calc z ^ 2 * fs (L * Y * P)
      = ∑ j, z ^ 2 * ((L *ᵥ (Y * P).col j) ⬝ᵥ (L *ᵥ (Y * P).col j)) := by
        rw [Matrix.mul_assoc, fs_mul_sum, Finset.mul_sum]
    _ ≤ ∑ j, (Y * P).col j ⬝ᵥ (Y * P).col j := Finset.sum_le_sum fun j _ => hcol j
    _ = fs (Y * P) := (fs_eq_col _).symm
    _ ≤ fs Y := fs_mul_le_left (contr_proj hPT hPI) Y

/-! ### The key bound -/

theorem fs_mul_proj {P : Matrix p p ℝ} (hT : Pᵀ = P) (hI : P * P = P) (W : Matrix m p ℝ) :
    fs (W * P) = (W * P * Wᵀ).trace := by
  have h : W * P * (W * P)ᵀ = W * P * Wᵀ := by
    rw [Matrix.transpose_mul, hT, ← Matrix.mul_assoc, Matrix.mul_assoc W P P, hI]
  rw [← fs_transpose (W * P), fs_eq_trace, Matrix.transpose_transpose, h]

/-- The sum of squares splits along a projection and its complement. -/
theorem fs_split [DecidableEq p] {P : Matrix p p ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (W : Matrix m p ℝ) : fs W = fs (W * P) + fs (W * (1 - P)) ∧ fs (1 - P) = (1 - P).trace := by
  have hT' : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hT]
  have hI' : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hI, sub_self, sub_zero]
  constructor
  · rw [fs_mul_proj hT hI, fs_mul_proj hT' hI', ← Matrix.trace_add, ← Matrix.add_mul,
      ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, ← fs_transpose W, fs_eq_trace,
      Matrix.transpose_transpose]
  · rw [fs_eq_trace, hT', hI']

theorem key [DecidableEq p] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ} {l z : ℝ} {G : Matrix m q ℝ}
    {W : Matrix m p ℝ} {X : Matrix ι q ℝ} {Y : Matrix ι p ℝ} (h : Tri A L K) (hl : 0 < l)
    (hz : 0 < z) (hG : Contr G) (hW : Contr W) (e : l • W = G * Xᵀ * L * Y) :
    fs W ≤ 2 * z * (Fintype.card ι : ℝ) + √(fs X) * √(fs Y) / (l * z) := by
  obtain ⟨P, hT, hI, htr, hs⟩ := slow h hz Y
  obtain ⟨hsplit, h1P⟩ := fs_split hT hI W
  have h2 : fs (W * (1 - P)) ≤ 2 * z * (Fintype.card ι : ℝ) := by
    have h3 := fs_mul_le_right hW (1 - P)
    rw [h1P] at h3
    exact h3.trans htr
  have hprod : (X * (Gᵀ * W * P))ᵀ * (L * Y * P) = l • ((W * P)ᵀ * (W * P)) := by
    calc (X * (Gᵀ * W * P))ᵀ * (L * Y * P) = (W * P)ᵀ * (G * Xᵀ * L * Y) * P := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = l • ((W * P)ᵀ * (W * P)) := by
          rw [← e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h4 : l * fs (W * P) ≤ √(fs X) * √(fs (L * Y * P)) := by
    have h5 := trace_mul_le (X * (Gᵀ * W * P)) (L * Y * P)
    rw [hprod, Matrix.trace_smul, smul_eq_mul, ← fs_eq_trace] at h5
    have h6 : fs (X * (Gᵀ * W * P)) ≤ fs X :=
      fs_mul_le_left ((hG.transpose.mul hW).mul (contr_proj hT hI)) X
    exact h5.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h6) (Real.sqrt_nonneg _))
  have h7 : z * √(fs (L * Y * P)) ≤ √(fs Y) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (fs_nonneg _)]
    exact hs
  have h8 : fs (W * P) ≤ √(fs X) * √(fs Y) / (l * z) := by
    rw [le_div_iff₀ (mul_pos hl hz)]
    calc fs (W * P) * (l * z) = z * (l * fs (W * P)) := by ring
      _ ≤ z * (√(fs X) * √(fs (L * Y * P))) := mul_le_mul_of_nonneg_left h4 hz.le
      _ = √(fs X) * (z * √(fs (L * Y * P))) := by ring
      _ ≤ √(fs X) * √(fs Y) := mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _)
  rw [hsplit]
  linarith

end CyclicKaczmarz
