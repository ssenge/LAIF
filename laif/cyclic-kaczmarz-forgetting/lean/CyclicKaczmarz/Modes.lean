import Mathlib
import CyclicKaczmarz.Structure

/-!
# Resolvents of the cycle matrix and the count of its slow modes

For a contraction `M` and `l > 0` the matrix `1 - M + l • 1` is invertible. With its inverse `Res M l`, the matrices
`Jm M l = (1 - M) * Res M l` and `Gm M l = l • Res M l` are contractions with sum `1`. The main result of the file is
`modes`: for the matrix `M` of one cycle of `T` projections and `0 < l ≤ 1`, the sum of the squared entries of
`M ^ n * Jm M l` is at most `23328 * T / (l * (n + 1))`.
-/

namespace CyclicKaczmarz

/-! ### Identities in a ring -/

section Ring

variable {S : Type*} [Ring S]

/-- What commutes with an element commutes with its inverse. -/
theorem comm_inv {X Y R : S} (h1 : Y * R = 1) (h2 : R * Y = 1) (h : Commute X Y) : Commute X R := by
  have e : X * R = R * X := by
    calc X * R = R * Y * X * R := by rw [h2, one_mul]
      _ = R * (Y * X) * R := by simp only [mul_assoc]
      _ = R * (X * Y) * R := by rw [h.eq]
      _ = R * X * (Y * R) := by simp only [mul_assoc]
      _ = R * X := by rw [h1, mul_one]
  exact e

theorem alg_pow_right {M B : S} (h : M * B = B * M) (t : ℕ) : M ^ (t + 1) * B = M ^ t * B * M := by
  rw [pow_succ, mul_assoc, h, mul_assoc]

theorem alg_pow_left (M B : S) (t : ℕ) : M ^ (t + 1) * B = M * (M ^ t * B) := by
  rw [pow_succ', mul_assoc]

theorem alg_pow_add (M B : S) (u t : ℕ) : M ^ (u + t) * B = M ^ t * (M ^ u * B) := by
  rw [add_comm u t, pow_add, mul_assoc]

theorem alg_pow_comm {M J : S} (h : Commute J M) (a b : ℕ) :
    J * M ^ (a + b) = M ^ b * (M ^ a * J) := by
  rw [(h.pow_right (a + b)).eq, alg_pow_add]

theorem alg_split {V J G : S} (h : J + G = 1) : V = V * J * J + (V * G * J + V * G) := by
  have h1 : V = V * J + V * G := by rw [← mul_add, h, mul_one]
  have h2 : V * J = V * J * J + V * G * J := by rw [← add_mul, ← h1]
  calc V = V * J + V * G := h1
    _ = (V * J * J + V * G * J) + V * G := congrArg (fun x => x + V * G) h2
    _ = V * J * J + (V * G * J + V * G) := add_assoc _ _ _

theorem alg_square {P J K : S} (h1 : Commute K P) (h2 : Commute J P) :
    P * P * J * K * K = J * (P * K * (P * K)) := by
  calc P * P * J * K * K = P * (P * J) * K * K := by simp only [mul_assoc]
    _ = P * (J * P) * K * K := by rw [h2.eq]
    _ = (P * J) * P * K * K := by simp only [mul_assoc]
    _ = (J * P) * P * K * K := by rw [h2.eq]
    _ = J * P * (P * K) * K := by simp only [mul_assoc]
    _ = J * P * (K * P) * K := by rw [h1.eq]
    _ = J * (P * K * (P * K)) := by simp only [mul_assoc]

variable [Algebra ℝ S]

/-- What commutes with `M` commutes with `1 - M + l • 1`. -/
theorem comm_shift {X M : S} (l : ℝ) (h : Commute X M) : Commute X (1 - M + l • (1 : S)) :=
  ((Commute.one_right X).sub_right h).add_right ((Commute.one_right X).smul_right l)

theorem alg_key {D R U : S} (l : ℝ) (h1 : Commute U D) (h2 : Commute R D) :
    l • (D * R * (U * U)) = (l • R) * (U * D * U) := by
  have e : D * R * (U * U) = R * (U * D * U) := by
    calc D * R * (U * U) = R * D * (U * U) := by rw [h2.eq]
      _ = R * (D * U) * U := by simp only [mul_assoc]
      _ = R * (U * D) * U := by rw [h1.eq]
      _ = R * (U * D * U) := by simp only [mul_assoc]
  rw [smul_mul_assoc, e]

theorem alg_scale {P D R Q : S} {a l : ℝ} (hal : l = 36 * a) (h1 : Commute R D) (h2 : Commute R P) :
    P * (D * R) * (a • Q) = (1 / 36 : ℝ) • ((l • R) * (P * (D * Q))) := by
  have e : P * (D * R) * Q = R * (P * (D * Q)) := by
    calc P * (D * R) * Q = P * (R * D) * Q := by rw [h1.eq]
      _ = P * R * (D * Q) := by simp only [mul_assoc]
      _ = R * P * (D * Q) := by rw [h2.eq]
      _ = R * (P * (D * Q)) := by simp only [mul_assoc]
  have h : (1 / 36 : ℝ) * l = a := by rw [hal]; ring
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, e, h]

end Ring

open Matrix

variable {n p ι : Type*} [Fintype n] [Fintype p] [Fintype ι]

/-! ### Dot products of combinations -/

theorem dot_lin (a b : n → ℝ) (s t : ℝ) : (s • a + t • b) ⬝ᵥ (s • a + t • b)
    = s ^ 2 * (a ⬝ᵥ a) + 2 * (s * t) * (a ⬝ᵥ b) + t ^ 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dot_add_smul (a b : n → ℝ) (l : ℝ) : (a + l • b) ⬝ᵥ (a + l • b)
    = a ⬝ᵥ a + 2 * l * (a ⬝ᵥ b) + l ^ 2 * (b ⬝ᵥ b) := by
  have h := dot_lin a b 1 l
  rw [one_smul] at h
  rw [h]
  ring

theorem dot_add_le (a b : n → ℝ) : (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have h1 := dot_add_smul a b 1
  have h2 := dot_add_smul a b (-1)
  have h3 := dot_self_nonneg (a + (-1 : ℝ) • b)
  rw [one_smul] at h1
  rw [h2] at h3
  rw [h1]
  linarith

/-- For a contraction `M` the quadratic form of `1 - M` is nonnegative. -/
theorem accretive {M : Matrix n n ℝ} (hM : Contr M) (u : n → ℝ) : 0 ≤ (u - M *ᵥ u) ⬝ᵥ u := by
  have h1 := dot_self_nonneg (u - M *ᵥ u)
  have h2 := hM u
  have e1 : (u - M *ᵥ u) ⬝ᵥ (u - M *ᵥ u)
      = u ⬝ᵥ u - 2 * ((M *ᵥ u) ⬝ᵥ u) + (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u (M *ᵥ u)]
    ring
  rw [e1] at h1
  rw [sub_dotProduct]
  linarith

/-! ### The resolvent -/

section Resolvent

variable [DecidableEq n]

/-- The inverse of `1 - M + l • 1`. -/
noncomputable def Res (M : Matrix n n ℝ) (l : ℝ) : Matrix n n ℝ :=
  (1 - M + l • (1 : Matrix n n ℝ))⁻¹

/-- `(1 - M) * (1 - M + l • 1)⁻¹`. -/
noncomputable def Jm (M : Matrix n n ℝ) (l : ℝ) : Matrix n n ℝ := (1 - M) * Res M l

/-- `l • (1 - M + l • 1)⁻¹`. -/
noncomputable def Gm (M : Matrix n n ℝ) (l : ℝ) : Matrix n n ℝ := l • Res M l

theorem shift_mulVec (M : Matrix n n ℝ) (l : ℝ) (u : n → ℝ) :
    (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ u = (u - M *ᵥ u) + l • u := by
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

variable {M : Matrix n n ℝ} {l : ℝ}

theorem shift_ge (hM : Contr M) (hl : 0 < l) (u : n → ℝ) :
    (u - M *ᵥ u) ⬝ᵥ (u - M *ᵥ u) + l ^ 2 * (u ⬝ᵥ u)
      ≤ ((1 - M + l • (1 : Matrix n n ℝ)) *ᵥ u) ⬝ᵥ ((1 - M + l • (1 : Matrix n n ℝ)) *ᵥ u) := by
  have h := mul_nonneg hl.le (accretive hM u)
  rw [shift_mulVec, dot_add_smul]
  linarith

theorem shift_isUnit (hM : Contr M) (hl : 0 < l) : IsUnit (1 - M + l • (1 : Matrix n n ℝ)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  have hab' : (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ a = (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ b := hab
  have h0 : (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab', sub_self]
  have h := shift_ge hM hl (a - b)
  rw [h0, dotProduct_zero] at h
  have h1 := dot_self_nonneg ((a - b) - M *ᵥ (a - b))
  have h2 := dot_self_nonneg (a - b)
  have h3 : (a - b) ⬝ᵥ (a - b) ≤ 0 := by
    by_contra hc
    have h4 := mul_pos (pow_pos hl 2) (not_le.mp hc)
    linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm h3 h2))

theorem res_right (hM : Contr M) (hl : 0 < l) :
    (1 - M + l • (1 : Matrix n n ℝ)) * Res M l = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (shift_isUnit hM hl))

theorem res_left (hM : Contr M) (hl : 0 < l) :
    Res M l * (1 - M + l • (1 : Matrix n n ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (shift_isUnit hM hl))

/-- What commutes with `M` commutes with the resolvent. -/
theorem comm_res (hM : Contr M) (hl : 0 < l) {X : Matrix n n ℝ} (h : Commute X M) :
    Commute X (Res M l) :=
  comm_inv (res_right hM hl) (res_left hM hl) (comm_shift l h)

theorem comm_sub {X : Matrix n n ℝ} (h : Commute X M) : Commute X (1 - M) :=
  (Commute.one_right X).sub_right h

theorem comm_J (hM : Contr M) (hl : 0 < l) {X : Matrix n n ℝ} (h : Commute X M) :
    Commute X (Jm M l) :=
  (comm_sub h).mul_right (comm_res hM hl h)

theorem J_add_G (hM : Contr M) (hl : 0 < l) : Jm M l + Gm M l = 1 := by
  have h := res_right hM hl
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

theorem shift_res_mulVec (hM : Contr M) (hl : 0 < l) (v : n → ℝ) :
    (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ (Res M l *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, res_right hM hl, Matrix.one_mulVec]

theorem contr_J (hM : Contr M) (hl : 0 < l) : Contr (Jm M l) := by
  intro v
  have h := shift_ge hM hl (Res M l *ᵥ v)
  rw [shift_res_mulVec hM hl v] at h
  have e : Jm M l *ᵥ v = Res M l *ᵥ v - M *ᵥ (Res M l *ᵥ v) := by
    rw [Jm, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h1 := mul_nonneg (sq_nonneg l) (dot_self_nonneg (Res M l *ᵥ v))
  rw [e]
  linarith

theorem contr_G (hM : Contr M) (hl : 0 < l) : Contr (Gm M l) := by
  intro v
  have h := shift_ge hM hl (Res M l *ᵥ v)
  rw [shift_res_mulVec hM hl v] at h
  have e : (Gm M l *ᵥ v) ⬝ᵥ (Gm M l *ᵥ v) = l ^ 2 * ((Res M l *ᵥ v) ⬝ᵥ (Res M l *ᵥ v)) := by
    rw [Gm, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h1 := dot_self_nonneg (Res M l *ᵥ v - M *ᵥ (Res M l *ᵥ v))
  rw [e]
  linarith

/-! ### Matrices `E` with `Eᵀ * E = 1 - Mᵀ * M` -/

theorem dot_E {E : Matrix ι n ℝ} (hE : Eᵀ * E = 1 - Mᵀ * M) (v : n → ℝ) :
    (E *ᵥ v) ⬝ᵥ (E *ᵥ v) = v ⬝ᵥ v - (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [dot_gram E v, dot_gram M v, hE, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

/-- The scalar computation behind `E_G`. -/
theorem E_G_scalar {l a b c : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (h : 0 ≤ (2 + l) ^ 2 * a + 2 * ((2 + l) * (-(1 + l))) * b + (-(1 + l)) ^ 2 * c) :
    a - ((1 + l) ^ 2 * a + 2 * ((1 + l) * (-l)) * b + (-l) ^ 2 * c) ≤ l / 2 * c := by
  have h1 := mul_nonneg hl.le h
  have h2 : 0 ≤ l ^ 2 * c := mul_nonneg (sq_nonneg l) hc
  have h3 : (2 + l) * (a - ((1 + l) ^ 2 * a + 2 * ((1 + l) * (-l)) * b + (-l) ^ 2 * c))
      = l * c - l * ((2 + l) ^ 2 * a + 2 * ((2 + l) * (-(1 + l))) * b + (-(1 + l)) ^ 2 * c) := by
    ring
  have h4 : (2 + l) * (l / 2 * c) = l * c + l ^ 2 * c / 2 := by ring
  have h5 : (0 : ℝ) < 2 + l := by linarith
  refine le_of_mul_le_mul_left ?_ h5
  rw [h3, h4]
  linarith

theorem E_G {E : Matrix ι n ℝ} (hE : Eᵀ * E = 1 - Mᵀ * M) (hM : Contr M) (hl : 0 < l)
    (w : n → ℝ) :
    (E *ᵥ (Gm M l *ᵥ w)) ⬝ᵥ (E *ᵥ (Gm M l *ᵥ w)) ≤ l / 2 * (w ⬝ᵥ w) := by
  obtain ⟨v, hv⟩ : ∃ v, v = Gm M l *ᵥ w := ⟨_, rfl⟩
  have h1 : (1 - M + l • (1 : Matrix n n ℝ)) *ᵥ v = l • w := by
    rw [hv, Gm, Matrix.smul_mulVec, Matrix.mulVec_smul, shift_res_mulVec hM hl w]
  rw [shift_mulVec] at h1
  have h2 : M *ᵥ v = (1 + l) • v + (-l) • w := by
    funext i
    have h3 := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    linarith
  have h4 := dot_self_nonneg ((2 + l) • v + (-(1 + l)) • w)
  rw [dot_lin] at h4
  rw [← hv, dot_E hE v, h2, dot_lin]
  exact E_G_scalar hl (dot_self_nonneg w) h4

theorem fs_E {E : Matrix ι n ℝ} (hE : Eᵀ * E = 1 - Mᵀ * M) (X : Matrix n p ℝ) :
    fs (E * X) = fs X - fs (M * X) := by
  have h : (E * X)ᵀ * (E * X) = Xᵀ * X - (M * X)ᵀ * (M * X) := by
    calc (E * X)ᵀ * (E * X) = Xᵀ * (Eᵀ * E) * X := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Xᵀ * X - Xᵀ * (Mᵀ * M) * X := by
          rw [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Xᵀ * X - (M * X)ᵀ * (M * X) := by
          rw [Matrix.transpose_mul M X]; simp only [Matrix.mul_assoc]
  rw [fs_eq_trace (E * X), h, Matrix.trace_sub, ← fs_eq_trace X, ← fs_eq_trace (M * X)]

/-- The sums of squares `fs (E * M ^ t * B)` are nonincreasing in `t` and telescope. -/
theorem decay {E : Matrix ι n ℝ} {B : Matrix n n ℝ} (hE : Eᵀ * E = 1 - Mᵀ * M) (hM : Contr M)
    (hB : M * B = B * M) (t : ℕ) : ((t : ℝ) + 1) * fs (E * (M ^ t * B)) ≤ fs B := by
  have key' : ∀ t : ℕ, ((t : ℝ) + 1) * fs (E * (M ^ t * B)) ≤ fs B - fs (M ^ (t + 1) * B) := by
    intro t
    induction t with
    | zero =>
      have e1 : M ^ 0 * B = B := by rw [pow_zero, Matrix.one_mul]
      have e2 : M ^ (0 + 1) * B = M * B := by rw [zero_add, pow_one]
      have e3 := fs_E hE B
      rw [e1, e2, Nat.cast_zero]
      linarith
    | succ t ih =>
      have e1 : M ^ (t + 1) * B = M ^ t * B * M := alg_pow_right hB t
      have e2 : M ^ (t + 1 + 1) * B = M * (M ^ (t + 1) * B) := alg_pow_left M B (t + 1)
      have h1 : fs (E * (M ^ (t + 1) * B)) ≤ fs (E * (M ^ t * B)) := by
        rw [e1, ← Matrix.mul_assoc E (M ^ t * B) M]
        exact fs_mul_le_left hM _
      have h2 := fs_E hE (M ^ (t + 1) * B)
      have h3 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h3
      have h5 : ((t : ℝ) + 1 + 1) * fs (E * (M ^ (t + 1) * B))
          = ((t : ℝ) + 1) * fs (E * (M ^ (t + 1) * B)) + fs (E * (M ^ (t + 1) * B)) := by ring
      rw [e2, Nat.cast_add, Nat.cast_one, h5]
      linarith
  have h := key' t
  have h1 := fs_nonneg (M ^ (t + 1) * B)
  linarith

theorem decay_div {E : Matrix ι n ℝ} {B : Matrix n n ℝ} {N : ℝ} (hE : Eᵀ * E = 1 - Mᵀ * M)
    (hM : Contr M) (hB : M * B = B * M) (hN : fs B ≤ N) (t : ℕ) :
    fs (E * (M ^ t * B)) ≤ N / ((t : ℝ) + 1) := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h := (decay hE hM hB t).trans hN
  rw [le_div_iff₀ ht]
  linarith

end Resolvent

/-! ### The number of slow modes -/

/-- A bound that improves by a factor of three at the scale `l / 36` holds without the remainder. -/
theorem absorb (f : ℝ → ℝ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ l, 0 < l → l ≤ 1 → f l ≤ C)
    (h : ∀ l, 0 < l → l ≤ 1 → f l ≤ c + f (l / 36) / 3) :
    ∀ l, 0 < l → l ≤ 1 → f l ≤ 3 / 2 * c := by
  have key' : ∀ k : ℕ, ∀ l, 0 < l → l ≤ 1 → f l ≤ 3 / 2 * c + C * (1 / 3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro l h0 h1
      have h2 := hb l h0 h1
      rw [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro l h0 h1
      have h2 := h l h0 h1
      have h3 := ih (l / 36) (by linarith) (by linarith)
      have h4 : C * (1 / 3 : ℝ) ^ (k + 1) = C * (1 / 3 : ℝ) ^ k / 3 := by
        rw [pow_succ]; ring
      rw [h4]
      linarith
  intro l h0 h1
  by_contra hlt
  have hlt' : 0 < f l - 3 / 2 * c := by linarith [not_le.mp hlt]
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hlt' hC1) (by norm_num : (1 / 3 : ℝ) < 1)
  have h2 := (lt_div_iff₀ hC1).mp hk
  have h3 := key' k l h0 h1
  have h4 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  have h5 : (1 / 3 : ℝ) ^ k * (C + 1) = C * (1 / 3 : ℝ) ^ k + (1 / 3 : ℝ) ^ k := by ring
  rw [h5] at h2
  linarith

/-- An index of at least one splits into two pairs of nearly equal parts. -/
theorem exists_quarters (n : ℕ) (hn : 1 ≤ n) :
    ∃ u t : ℕ, u < n ∧ (u + t) + (u + t) ≤ n ∧ (n + 1) ^ 2 ≤ 16 * ((u + 1) * (t + 1)) := by
  obtain ⟨u, t, h1, h2, h3, h4⟩ : ∃ u t : ℕ, u < n ∧ (u + t) + (u + t) ≤ n ∧
      n + 1 ≤ 2 * (u + t + 1) ∧ (t = u ∨ t = u + 1) :=
    ⟨n / 2 / 2, n / 2 - n / 2 / 2, by omega, by omega, by omega, by omega⟩
  refine ⟨u, t, h1, h2, (Nat.pow_le_pow_left h3 2).trans ?_⟩
  rcases h4 with h4 | h4
  · rw [h4]
    nlinarith
  · rw [h4]
    nlinarith

theorem exists_halves (m : ℕ) : ∃ a b : ℕ, a + b = m ∧ (m + 1) ^ 2 ≤ 4 * ((a + 1) * (b + 1)) := by
  obtain ⟨a, b, h1, h2⟩ : ∃ a b : ℕ, a + b = m ∧ (b = a ∨ b = a + 1) :=
    ⟨m / 2, m - m / 2, by omega, by omega⟩
  refine ⟨a, b, h1, ?_⟩
  rw [← h1]
  rcases h2 with h2 | h2
  · rw [h2]
    nlinarith
  · rw [h2]
    nlinarith

section Modes

variable [DecidableEq n] [DecidableEq ι] {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ}

/-- The matrix `Jm M l` of one cycle vanishes on the kernel of `A`, so it has at most `T` modes. -/
theorem fs_J_le (h : Tri A L K) {l : ℝ} (hl : 0 < l) :
    fs (Jm (cyc A K) l) ≤ (Fintype.card ι : ℝ) := by
  have hM := contr_M h
  obtain ⟨P, hT, hI, hk, htr⟩ := exists_proj (fun (i : ι) (j : n) => A i j) Finset.univ
  rw [Finset.card_univ] at htr
  have hAP : A * P = 0 := by
    ext i k
    have h1 : ∑ j, P k j * A i j = 0 := congrFun (hk i (Finset.mem_univ i)) k
    rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : P j k = P k j := congrFun (congrFun hT k) j
    rw [h2, mul_comm]
  have hc : Jm (cyc A K) l = Res (cyc A K) l * (1 - cyc A K) :=
    (comm_sub (comm_res hM hl (Commute.refl (cyc A K))).symm).eq.symm
  have h1M : 1 - cyc A K = Aᵀ * K * A := by rw [cyc, sub_sub_cancel]
  have hJP : Jm (cyc A K) l * P = 0 := by
    rw [hc, h1M, Matrix.mul_assoc (Res (cyc A K) l) (Aᵀ * K * A) P, Matrix.mul_assoc (Aᵀ * K) A P,
      hAP, Matrix.mul_zero, Matrix.mul_zero]
  have hJ : Jm (cyc A K) l = Jm (cyc A K) l * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hJP, sub_zero]
  have h1P := (fs_split hT hI (Jm (cyc A K) l)).2
  calc fs (Jm (cyc A K) l) = fs (Jm (cyc A K) l * (1 - P)) := congrArg fs hJ
    _ ≤ fs (1 - P) := fs_mul_le_right (contr_J hM hl) _
    _ = (1 - P).trace := h1P
    _ ≤ (Fintype.card ι : ℝ) := htr

theorem fs_pow_J_le (h : Tri A L K) {l : ℝ} (hl : 0 < l) (k : ℕ) :
    fs (cyc A K ^ k * Jm (cyc A K) l) ≤ (Fintype.card ι : ℝ) :=
  (fs_mul_le_right ((contr_M h).pow k) _).trans (fs_J_le h hl)

/-- The key bound for `Jm M l` between two copies of `M ^ (u + t) * Jm M a`. -/
theorem W_bound (h : Tri A L K) {l a z N : ℝ} (hl : 0 < l) (ha : 0 < a) (hz : 0 < z) (u t : ℕ)
    (hN : fs (cyc A K ^ u * Jm (cyc A K) a) ≤ N) :
    fs (Jm (cyc A K) l * ((cyc A K ^ (u + t) * Jm (cyc A K) a) *
      (cyc A K ^ (u + t) * Jm (cyc A K) a)))
      ≤ 2 * z * (Fintype.card ι : ℝ) + N / ((t : ℝ) + 1) / (l * z) := by
  have hMc := contr_M h
  have hE := EtE h
  have hE' := EtE h.transpose
  have hD := D_eq h
  rw [cyc_transpose] at hE'
  obtain ⟨M, hM⟩ : ∃ M, M = cyc A K := ⟨_, rfl⟩
  rw [← hM] at hMc hE hE' hD hN ⊢
  obtain ⟨B, hBd⟩ : ∃ B, B = M ^ u * Jm M a := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = M ^ (u + t) * Jm M a := ⟨_, rfl⟩
  rw [← hBd] at hN
  rw [← hUd]
  have cMJ : Commute M (Jm M a) := comm_J hMc ha (Commute.refl M)
  have cMB : Commute M B := by
    rw [hBd]
    exact ((Commute.refl M).pow_right u).mul_right cMJ
  have cMU : Commute M U := by
    rw [hUd]
    exact ((Commute.refl M).pow_right (u + t)).mul_right cMJ
  have cR : Commute (Res M l) M := (comm_res hMc hl (Commute.refl M)).symm
  have hB : M * B = B * M := cMB.eq
  have hU : U = M ^ t * B := by
    rw [hUd, hBd]
    exact alg_pow_add M (Jm M a) u t
  have hU' : U = B * M ^ t := hU.trans (cMB.pow_left t).eq
  have hUT : Uᵀ = Mᵀ ^ t * Bᵀ := by
    rw [hU', Matrix.transpose_mul, Matrix.transpose_pow]
  have hBT : Mᵀ * Bᵀ = Bᵀ * Mᵀ := by
    rw [← Matrix.transpose_mul B M, ← Matrix.transpose_mul M B, hB]
  have hY : fs (K * A * U) ≤ N / ((t : ℝ) + 1) := by
    rw [hU]
    exact decay_div hE hMc hB hN t
  have hX : fs (Kᵀ * A * Uᵀ) ≤ N / ((t : ℝ) + 1) := by
    rw [hUT]
    exact decay_div hE' hMc.transpose hBT (by rw [fs_transpose]; exact hN) t
  have hcU : Contr U := by
    rw [hUd]
    exact (hMc.pow (u + t)).mul (contr_J hMc ha)
  have e : l • (Jm M l * (U * U)) = Gm M l * (Kᵀ * A * Uᵀ)ᵀ * L * (K * A * U) := by
    calc l • (Jm M l * (U * U)) = Gm M l * (U * (1 - M) * U) :=
          alg_key l (comm_sub cMU.symm) (comm_sub cR)
      _ = Gm M l * (U * ((Kᵀ * A)ᵀ * L * (K * A)) * U) := by rw [hD]
      _ = Gm M l * (Kᵀ * A * Uᵀ)ᵀ * L * (K * A * U) := by
          rw [Matrix.transpose_mul (Kᵀ * A) Uᵀ, Matrix.transpose_transpose U]
          simp only [Matrix.mul_assoc]
  have hk := key h hl hz (contr_G hMc hl) ((contr_J hMc hl).mul (hcU.mul hcU)) e
  have hc0 : 0 ≤ N / ((t : ℝ) + 1) := (fs_nonneg _).trans hY
  have hprod : √(fs (Kᵀ * A * Uᵀ)) * √(fs (K * A * U)) ≤ N / ((t : ℝ) + 1) := by
    calc √(fs (Kᵀ * A * Uᵀ)) * √(fs (K * A * U))
        ≤ √(N / ((t : ℝ) + 1)) * √(N / ((t : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = N / ((t : ℝ) + 1) := Real.mul_self_sqrt hc0
  exact hk.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hprod (mul_pos hl hz).le))

/-- Passing from the scale `l = 36 * a` to the scale `a` costs a factor of three. -/
theorem split_bound {M : Matrix n n ℝ} (hM : Contr M) {l a : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hal : l = 36 * a) (v : ℕ) :
    √(l * fs (M ^ (v + v) * Jm M l))
      ≤ √(l * fs (Jm M l * ((M ^ v * Jm M a) * (M ^ v * Jm M a))))
        + √(a * fs (M ^ (v + v) * Jm M a)) / 3 := by
  have cR : Commute (Res M l) M := (comm_res hM hl (Commute.refl M)).symm
  have cJl : Commute (Jm M l) M := (comm_J hM hl (Commute.refl M)).symm
  have cJa : Commute (Jm M a) M := (comm_J hM ha (Commute.refl M)).symm
  obtain ⟨V, hV⟩ : ∃ V, V = M ^ (v + v) * Jm M l := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Jm M l * ((M ^ v * Jm M a) * (M ^ v * Jm M a)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fs (M ^ (v + v) * Jm M a) := ⟨_, rfl⟩
  have e1 : V = V * Jm M a * Jm M a + (V * Gm M a * Jm M a + V * Gm M a) :=
    alg_split (J_add_G hM ha)
  have e2 : V * Jm M a * Jm M a = W := by
    rw [hV, hW, pow_add]
    exact alg_square (cJa.pow_right v) (cJl.pow_right v)
  have e3 : V * Gm M a = (1 / 36 : ℝ) • (Gm M l * (M ^ (v + v) * Jm M a)) := by
    rw [hV]
    exact alg_scale hal (comm_sub cR) (cR.pow_right (v + v))
  rw [← hV, ← hW, ← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact fs_nonneg _
  have h3 : fs (V * Gm M a) ≤ (1 / 36 : ℝ) ^ 2 * q := by
    rw [e3, fs_smul, hq]
    exact mul_le_mul_of_nonneg_left (fs_mul_le_right (contr_G hM hl) _) (sq_nonneg _)
  have h4 : fs (V * Gm M a * Jm M a) ≤ (1 / 36 : ℝ) ^ 2 * q :=
    (fs_mul_le_left (contr_J hM ha) _).trans h3
  have hs : ∀ x, x ≤ (1 / 36 : ℝ) ^ 2 * q → √x ≤ 1 / 36 * √q := by
    intro x hx
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hq0]
    exact hx
  have h5 : √(fs V) ≤ √(fs W) + (1 / 36 * √q + 1 / 36 * √q) := by
    have i1 := sqrt_fs_add (V * Jm M a * Jm M a) (V * Gm M a * Jm M a + V * Gm M a)
    have i2 := sqrt_fs_add (V * Gm M a * Jm M a) (V * Gm M a)
    rw [← e1, e2] at i1
    have i3 := hs _ h3
    have i4 := hs _ h4
    linarith
  have h6 : √l = 6 * √a := by
    have h7 : l = (6 * √a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le, hal]
      norm_num
    calc √l = √((6 * √a) ^ 2) := congrArg Real.sqrt h7
      _ = 6 * √a := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul hl.le, Real.sqrt_mul hl.le, Real.sqrt_mul ha.le]
  have h8 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg l)
  have h9 : √l * (√(fs W) + (1 / 36 * √q + 1 / 36 * √q)) = √l * √(fs W) + √a * √q / 3 := by
    rw [mul_add, h6]
    ring
  rw [h9] at h8
  exact h8

/-- The scalar computation behind `modes`. -/
theorem W_scalar {l T a b s F : ℝ} (hl : 0 < l) (hT : 0 ≤ T) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : s ^ 2 ≤ 16 * (a * b))
    (hF : F ≤ 2 * (2592 / (s * l)) * T
      + 36 * 23328 * T / (l * a) / b / (l * (2592 / (s * l)))) :
    l * F ≤ 10368 * T / s := by
  have hl' := hl.ne'
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hs' := hs.ne'
  have e1 : l * (2 * (2592 / (s * l)) * T) = 5184 * T / s := by
    field_simp <;> ring
  have e2 : l * (36 * 23328 * T / (l * a) / b / (l * (2592 / (s * l))))
      = 324 * T * s / (a * b) := by
    have e3 : l * (2592 / (s * l)) = 2592 / s := by field_simp <;> ring
    rw [e3]
    field_simp <;> ring
  have h1 := mul_le_mul_of_nonneg_left hF hl.le
  rw [mul_add, e1, e2] at h1
  have h2 : 324 * T * s / (a * b) ≤ 5184 * T / s := by
    rw [div_le_div_iff₀ (mul_pos ha hb) hs]
    have h3 := mul_le_mul_of_nonneg_left h hT
    have e4 : 324 * T * s * s = 324 * (T * s ^ 2) := by ring
    have e5 : 5184 * T * (a * b) = 324 * (T * (16 * (a * b))) := by ring
    rw [e4, e5]
    linarith
  have e6 : 10368 * T / s = 5184 * T / s + 5184 * T / s := by ring
  rw [e6]
  linarith

/-- The number of slow modes: for `0 < l ≤ 1` the sum of the squared entries of `M ^ k * Jm M l` is at most
`23328 * T / (l * (k + 1))`. -/
theorem modes (h : Tri A L K) (k : ℕ) : ∀ l : ℝ, 0 < l → l ≤ 1 →
    l * fs (cyc A K ^ k * Jm (cyc A K) l) ≤ 23328 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1) := by
  have hT : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hbase : ∀ (k : ℕ) (l : ℝ), 0 < l → l ≤ 1 →
      l * fs (cyc A K ^ k * Jm (cyc A K) l) ≤ (Fintype.card ι : ℝ) := by
    intro k l h0 h1
    have h2 := mul_le_mul_of_nonneg_right h1 (fs_nonneg (cyc A K ^ k * Jm (cyc A K) l))
    rw [one_mul] at h2
    exact h2.trans (fs_pow_J_le h h0 k)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · intro l h0 h1
      have h2 := hbase k l h0 h1
      have e : 23328 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1) = 23328 * (Fintype.card ι : ℝ) := by
        rw [hk0, Nat.cast_zero, zero_add, div_one]
      rw [e]
      linarith
    · obtain ⟨u, t, huk, hvk, hq⟩ := exists_quarters k hk0
      have hq' : ((k : ℝ) + 1) ^ 2 ≤ 16 * (((u : ℝ) + 1) * ((t : ℝ) + 1)) := by
        exact_mod_cast hq
      have hu : (0 : ℝ) < (u : ℝ) + 1 := by positivity
      have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hMc := contr_M h
      have hc0 : 0 ≤ 10368 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1) := by positivity
      have hstep : ∀ l : ℝ, 0 < l → l ≤ 1 →
          l * fs (Jm (cyc A K) l * ((cyc A K ^ (u + t) * Jm (cyc A K) (l / 36)) *
            (cyc A K ^ (u + t) * Jm (cyc A K) (l / 36))))
            ≤ 10368 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1) := by
        intro l h0 h1
        have ha : 0 < l / 36 := by linarith
        have hN : fs (cyc A K ^ u * Jm (cyc A K) (l / 36))
            ≤ 36 * 23328 * (Fintype.card ι : ℝ) / (l * ((u : ℝ) + 1)) := by
          have h2 := (le_div_iff₀ hu).mp (ih u huk (l / 36) ha (by linarith))
          have h3 : l / 36 * fs (cyc A K ^ u * Jm (cyc A K) (l / 36)) * ((u : ℝ) + 1)
              = fs (cyc A K ^ u * Jm (cyc A K) (l / 36)) * (l * ((u : ℝ) + 1)) / 36 := by ring
          rw [h3] at h2
          rw [le_div_iff₀ (mul_pos h0 hu)]
          linarith
        have hz : 0 < 2592 / (((k : ℝ) + 1) * l) := div_pos (by norm_num) (mul_pos hk h0)
        exact W_scalar h0 hT hu ht hk hq' (W_bound h h0 ha hz u t hN)
      have hfin := absorb (fun l => √(l * fs (cyc A K ^ ((u + t) + (u + t)) * Jm (cyc A K) l)))
        (Real.sqrt_nonneg (Fintype.card ι : ℝ))
        (Real.sqrt_nonneg (10368 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1)))
        (fun l h0 h1 => Real.sqrt_le_sqrt (hbase _ l h0 h1))
        (fun l h0 h1 => (split_bound hMc h0 (by linarith : 0 < l / 36) (by ring) (u + t)).trans
          (add_le_add (Real.sqrt_le_sqrt (hstep l h0 h1)) le_rfl))
      intro l h0 h1
      have h2 := (Real.sqrt_le_iff.mp (hfin l h0 h1)).2
      rw [mul_pow, Real.sq_sqrt hc0] at h2
      have e1 : (3 / 2 : ℝ) ^ 2 * (10368 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1))
          = 23328 * (Fintype.card ι : ℝ) / ((k : ℝ) + 1) := by ring
      rw [e1] at h2
      have e2 : cyc A K ^ k * Jm (cyc A K) l = cyc A K ^ (k - ((u + t) + (u + t))) *
          (cyc A K ^ ((u + t) + (u + t)) * Jm (cyc A K) l) := by
        have e3 := alg_pow_add (cyc A K) (Jm (cyc A K) l) ((u + t) + (u + t))
          (k - ((u + t) + (u + t)))
        rw [Nat.add_sub_of_le hvk] at e3
        exact e3
      have h3 : fs (cyc A K ^ k * Jm (cyc A K) l)
          ≤ fs (cyc A K ^ ((u + t) + (u + t)) * Jm (cyc A K) l) := by
        rw [e2]
        exact fs_mul_le_right (hMc.pow _) _
      exact (mul_le_mul_of_nonneg_left h3 h0.le).trans h2

end Modes

end CyclicKaczmarz
