import Mathlib
import CyclicKaczmarz.Modes

/-!
# Forgetting of cyclic projections and cyclic coordinate descent

For `T` unit vectors, `m` cycles of projections started in the unit ball leave a mean squared residual of at most
`432 * T ^ (3 / 2) / (m + 1)`. By duality, `k` cycles of exact coordinate descent on a quadratic form in `n` variables
with unit diagonal leave a value of at most `216 * n ^ (5 / 2) / k` times the squared length of the start.
-/

namespace CyclicKaczmarz

open Matrix
open scoped InnerProductSpace

/-! ### The loss after `m` cycles -/

section Loss

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
  {A : Matrix ι n ℝ} {L K : Matrix ι ι ℝ}

/-- The scalar computation behind `loss`. -/
theorem loss_scalar {l T a b s f g : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hls : (l * s) ^ 2 = 186624 * T) (h : s ^ 2 ≤ 4 * (a * b)) (h1 : l * f ≤ 23328 * T / a)
    (h2 : b * g ≤ f) : g ≤ l / 2 := by
  have h3 := (le_div_iff₀ ha).mp h1
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos hl ha).le
  have h5 := mul_le_mul_of_nonneg_left h (sq_nonneg l)
  refine le_of_mul_le_mul_left ?_ (mul_pos hl (mul_pos ha hb))
  calc l * (a * b) * g = l * a * (b * g) := by ring
    _ ≤ l * a * f := h4
    _ = l * f * a := by ring
    _ ≤ 23328 * T := h3
    _ = (l * s) ^ 2 / 8 := by rw [hls]; ring
    _ = l ^ 2 * s ^ 2 / 8 := by rw [mul_pow]
    _ ≤ l ^ 2 * (4 * (a * b)) / 8 := by linarith
    _ = l * (a * b) * (l / 2) := by ring

/-- The squared length removed in the cycle after the first `m` cycles. -/
theorem loss (h : Tri A L K) (hT : 0 < (Fintype.card ι : ℝ)) (w : n → ℝ) (m : ℕ) :
    ((K * A) *ᵥ (cyc A K ^ m *ᵥ w)) ⬝ᵥ ((K * A) *ᵥ (cyc A K ^ m *ᵥ w))
      ≤ 864 * √(Fintype.card ι : ℝ) / ((m : ℝ) + 1) * (w ⬝ᵥ w) := by
  have hMc := contr_M h
  have hE := EtE h
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsT : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hT
  have hw := dot_self_nonneg w
  obtain ⟨l, hl⟩ : ∃ l, l = 432 * √(Fintype.card ι : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    exact div_pos (mul_pos (by norm_num) hsT) hm
  have e2l : 864 * √(Fintype.card ι : ℝ) / ((m : ℝ) + 1) = 2 * l := by rw [hl]; ring
  obtain ⟨y, hy⟩ : ∃ y, y = cyc A K ^ m *ᵥ w := ⟨_, rfl⟩
  have hyw : y ⬝ᵥ y ≤ w ⬝ᵥ w := by
    rw [hy]
    exact hMc.pow m w
  rw [e2l, ← hy]
  rcases le_or_gt l 1 with hl1 | hl1
  · obtain ⟨a, b, hab, hq⟩ := exists_halves m
    have hq' : ((m : ℝ) + 1) ^ 2 ≤ 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
      exact_mod_cast hq
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hls : (l * ((m : ℝ) + 1)) ^ 2 = 186624 * (Fintype.card ι : ℝ) := by
      rw [hl, div_mul_cancel₀ _ hm.ne', mul_pow, Real.sq_sqrt hT.le]
      norm_num
    have cMJ : Commute (cyc A K) (Jm (cyc A K) l) := comm_J hMc hl0 (Commute.refl (cyc A K))
    have cMB : Commute (cyc A K) (cyc A K ^ a * Jm (cyc A K) l) :=
      ((Commute.refl (cyc A K)).pow_right a).mul_right cMJ
    have hg := loss_scalar hl0 ha hb hls hq' (modes h a l hl0 hl1) (decay hE hMc cMB.eq b)
    have hy1 : y = Jm (cyc A K) l *ᵥ y + Gm (cyc A K) l *ᵥ y := by
      have h1 : (Jm (cyc A K) l + Gm (cyc A K) l) *ᵥ y = y := by
        rw [J_add_G hMc hl0, Matrix.one_mulVec]
      rw [Matrix.add_mulVec] at h1
      exact h1.symm
    have hE1 : (K * A) *ᵥ y
        = (K * A) *ᵥ (Jm (cyc A K) l *ᵥ y) + (K * A) *ᵥ (Gm (cyc A K) l *ᵥ y) := by
      rw [← Matrix.mulVec_add]
      exact congrArg (fun v => (K * A) *ᵥ v) hy1
    have hcomm : Jm (cyc A K) l * cyc A K ^ m
        = cyc A K ^ b * (cyc A K ^ a * Jm (cyc A K) l) := by
      rw [← hab]
      exact alg_pow_comm cMJ.symm a b
    have hJ : (K * A) *ᵥ (Jm (cyc A K) l *ᵥ y)
        = ((K * A) * (cyc A K ^ b * (cyc A K ^ a * Jm (cyc A K) l))) *ᵥ w := by
      rw [hy, Matrix.mulVec_mulVec w (Jm (cyc A K) l) (cyc A K ^ m), hcomm, Matrix.mulVec_mulVec]
    have h1 : ((K * A) *ᵥ (Jm (cyc A K) l *ᵥ y)) ⬝ᵥ ((K * A) *ᵥ (Jm (cyc A K) l *ᵥ y))
        ≤ l / 2 * (w ⬝ᵥ w) := by
      rw [hJ]
      exact (mulVec_le_fs _ w).trans (mul_le_mul_of_nonneg_right hg hw)
    have h2 := (E_G hE hMc hl0 y).trans (mul_le_mul_of_nonneg_left hyw (half_pos hl0).le)
    have h3 := dot_add_le ((K * A) *ᵥ (Jm (cyc A K) l *ᵥ y)) ((K * A) *ᵥ (Gm (cyc A K) l *ᵥ y))
    rw [← hE1] at h3
    linarith
  · have h1 := dot_E hE y
    have h2 := dot_self_nonneg (cyc A K *ᵥ y)
    have h3 := mul_le_mul_of_nonneg_right hl1.le hw
    have h4 := mul_nonneg hl0.le hw
    rw [one_mul] at h3
    rw [h1]
    linarith

/-- After one more cycle the residuals are a strictly triangular matrix times the removed components. -/
theorem A_mul_cyc (h : Tri A L K) : A * cyc A K = (1 - Lᵀ) * (K * A) := by
  have hAA : A * Aᵀ = L + Lᵀ - 1 := by rw [h.sym, add_sub_cancel_left]
  have h1 : A * cyc A K = A - A * Aᵀ * (K * A) := by
    rw [cyc, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h1, hAA]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, h.mul_KA]
  abel

theorem fs_one_sub_transpose (L : Matrix ι ι ℝ) : fs (1 - Lᵀ) = fs (1 - L) := by
  rw [← fs_transpose (1 - L), Matrix.transpose_sub, Matrix.transpose_one]

/-- The sum of the squared residuals after `k` cycles. -/
theorem rate (h : Tri A L K) (hT : 0 < (Fintype.card ι : ℝ)) {S : ℝ} (hS : fs (1 - L) ≤ S)
    (w : n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (A *ᵥ (cyc A K ^ k *ᵥ w)) ⬝ᵥ (A *ᵥ (cyc A K ^ k *ᵥ w))
      ≤ S * (864 * √(Fintype.card ι : ℝ) / (k : ℝ) * (w ⬝ᵥ w)) := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : cyc A K ^ (j + 1) = cyc A K * cyc A K ^ j := pow_succ' _ _
  have e1 : A *ᵥ (cyc A K ^ (j + 1) *ᵥ w) = (1 - Lᵀ) *ᵥ ((K * A) *ᵥ (cyc A K ^ j *ᵥ w)) := by
    rw [e, ← Matrix.mulVec_mulVec w (cyc A K) (cyc A K ^ j),
      Matrix.mulVec_mulVec (cyc A K ^ j *ᵥ w) A (cyc A K), A_mul_cyc h,
      ← Matrix.mulVec_mulVec (cyc A K ^ j *ᵥ w) (1 - Lᵀ) (K * A)]
  have h1 := mulVec_le_fs (1 - Lᵀ) ((K * A) *ᵥ (cyc A K ^ j *ᵥ w))
  rw [fs_one_sub_transpose] at h1
  have h2 := loss h hT w j
  rw [hj, e1, Nat.cast_add, Nat.cast_one]
  exact h1.trans (mul_le_mul hS h2 (dot_self_nonneg _) ((fs_nonneg _).trans hS))

/-- The bound for the transposed product, which describes coordinate descent. -/
theorem rate_dual (h : Tri A L K) (hT : 0 < (Fintype.card ι : ℝ)) {S : ℝ} (hS : fs (1 - L) ≤ S)
    (y : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (cyc A K ^ k *ᵥ (Aᵀ *ᵥ y)) ⬝ᵥ (cyc A K ^ k *ᵥ (Aᵀ *ᵥ y))
      ≤ S * (864 * √(Fintype.card ι : ℝ) / (k : ℝ)) * (y ⬝ᵥ y) := by
  obtain ⟨u, hu⟩ : ∃ u, u = cyc A K ^ k *ᵥ (Aᵀ *ᵥ y) := ⟨_, rfl⟩
  have e1 := mulVec_dot (cyc A K ^ k) (Aᵀ *ᵥ y) u
  have e3 : (cyc A K ^ k)ᵀ = cyc A Kᵀ ^ k := by rw [cyc_transpose, Matrix.transpose_pow]
  rw [e3, ← hu] at e1
  have e2 := mulVec_dot Aᵀ y (cyc A Kᵀ ^ k *ᵥ u)
  rw [Matrix.transpose_transpose] at e2
  have h1 := dot_le y (A *ᵥ (cyc A Kᵀ ^ k *ᵥ u))
  rw [← e2, ← e1] at h1
  have hS' : fs (1 - Lᵀ) ≤ S := by
    rw [fs_one_sub_transpose]
    exact hS
  have h2 := rate h.transpose hT hS' u hk
  have h3 := mul_le_mul_of_nonneg_left h2 (dot_self_nonneg y)
  have hS0 : 0 ≤ S := (fs_nonneg _).trans hS
  have hC : 0 ≤ 864 * √(Fintype.card ι : ℝ) / (k : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Nat.cast_nonneg k)
  have e4 : (y ⬝ᵥ y) * (S * (864 * √(Fintype.card ι : ℝ) / (k : ℝ) * (u ⬝ᵥ u)))
      = S * (864 * √(Fintype.card ι : ℝ) / (k : ℝ)) * (y ⬝ᵥ y) * (u ⬝ᵥ u) := by ring
  rw [e4] at h3
  rw [← hu]
  exact le_of_sq_le_mul (dot_self_nonneg u)
    (mul_nonneg (mul_nonneg hS0 hC) (dot_self_nonneg y)) (h1.trans h3)

end Loss

/-! ### Unit vectors -/

theorem sum_range_cast (T : ℕ) : ∑ i ∈ Finset.range T, (i : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero =>
    rw [Finset.sum_range_zero, Nat.cast_zero]
    ring
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

section Unit

variable {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))

/-- The strictly triangular part has at most `T * (T - 1) / 2` entries, each of absolute value at most one. -/
theorem fs_one_sub_low (hx : ∀ j, ‖x j‖ = 1) :
    fs (1 - low x) ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have hentry : ∀ j i : Fin T, (1 - low x) j i ^ 2 ≤ if i < j then (1 : ℝ) else 0 := by
    intro j i
    rw [Matrix.sub_apply]
    rcases lt_trichotomy i j with h | h | h
    · have h1 := (sq_le_one_iff_abs_le_one (low x j i)).mpr (low_abs_le x hx j i)
      rw [Matrix.one_apply_ne h.ne', ite_eq_left h, zero_sub, neg_sq]
      exact h1
    · rw [h, Matrix.one_apply_eq, low_diag, ite_eq_right (lt_irrefl j)]
      norm_num
    · rw [Matrix.one_apply_ne h.ne, low_of_gt x h, ite_eq_right (lt_asymm h)]
      norm_num
  have hcount : ∀ j : Fin T, (∑ i : Fin T, if i < j then (1 : ℝ) else 0) = ((j : ℕ) : ℝ) := by
    intro j
    have e : Finset.univ.filter (fun i : Fin T => i < j) = Finset.Iio j := by
      ext i
      simp
    rw [Finset.sum_boole, e, Fin.card_Iio]
  calc fs (1 - low x) = ∑ j, ∑ i, (1 - low x) j i ^ 2 := rfl
    _ ≤ ∑ j : Fin T, ∑ i : Fin T, (if i < j then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hentry j i
    _ = ∑ j : Fin T, ((j : ℕ) : ℝ) := Finset.sum_congr rfl fun j _ => hcount j
    _ = ∑ i ∈ Finset.range T, (i : ℝ) := (Finset.sum_range (fun i : ℕ => (i : ℝ))).symm
    _ = (T : ℝ) * ((T : ℝ) - 1) / 2 := sum_range_cast T

theorem cycle_iterate (w : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ((cycle x)^[m] w).ofLp = cyc (rows x) (low x)⁻¹ ^ m *ᵥ w.ofLp := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
    have e : cyc (rows x) (low x)⁻¹ ^ (m + 1)
        = cyc (rows x) (low x)⁻¹ * cyc (rows x) (low x)⁻¹ ^ m := pow_succ' _ _
    rw [Function.iterate_succ_apply', cycle_eq, ih, Matrix.mulVec_mulVec, e]

theorem sum_inner_sq (y : EuclideanSpace ℝ (Fin d)) :
    ∑ j, ⟪x j, y⟫_ℝ ^ 2 = (rows x *ᵥ y.ofLp) ⬝ᵥ (rows x *ᵥ y.ofLp) := by
  have h : (rows x *ᵥ y.ofLp) ⬝ᵥ (rows x *ᵥ y.ofLp)
      = ∑ j, (rows x *ᵥ y.ofLp) j * (rows x *ᵥ y.ofLp) j := rfl
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rows_mulVec, pow_two]

theorem dot_ofLp_self (w : EuclideanSpace ℝ (Fin d)) : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq]

variable {x}

/-- The forgetting never exceeds one. -/
theorem forgetting_le_one (hT : 1 ≤ T) (hx : ∀ j, ‖x j‖ = 1) (w : EuclideanSpace ℝ (Fin d))
    (hw : ‖w‖ ≤ 1) (m : ℕ) : (1 / (T : ℝ)) * ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2 ≤ 1 := by
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hy : ((cycle x)^[m] w).ofLp ⬝ᵥ ((cycle x)^[m] w).ofLp ≤ 1 := by
    have h1 := (contr_M (tri_of_unit x hx)).pow m w.ofLp
    rw [← cycle_iterate, dot_ofLp_self w] at h1
    exact h1.trans (pow_le_one₀ (norm_nonneg w) hw)
  have hj : ∀ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2 ≤ 1 := by
    intro j
    have h1 := dot_le (x j).ofLp ((cycle x)^[m] w).ofLp
    rw [dot_ofLp_self (x j), hx j, one_pow, one_mul, ← inner_eq_dot (x j)] at h1
    exact h1.trans hy
  have hsum : ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2 ≤ (T : ℝ) := by
    calc ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2 ≤ ∑ _j : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = (T : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc (1 / (T : ℝ)) * ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2 ≤ (1 / (T : ℝ)) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hT').le
    _ = 1 := one_div_mul_cancel hT'.ne'

/-- The forgetting after `m ≥ 1` cycles is at most `432 * (T - 1) * √T / m`. -/
theorem forgetting_le_div (hT : 1 ≤ T) (hx : ∀ j, ‖x j‖ = 1) (w : EuclideanSpace ℝ (Fin d))
    (hw : ‖w‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (1 / (T : ℝ)) * ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2
      ≤ 432 * ((T : ℝ) - 1) * √(T : ℝ) / (m : ℝ) := by
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hc : (0 : ℝ) < (Fintype.card (Fin T) : ℝ) := by
    rw [Fintype.card_fin]
    exact hT'
  have h1 := rate (tri_of_unit x hx) hc (fs_one_sub_low x hx) w.ofLp hm
  rw [Fintype.card_fin, ← cycle_iterate, ← sum_inner_sq, dot_ofLp_self w] at h1
  have hC : 0 ≤ 864 * √(T : ℝ) / (m : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Nat.cast_nonneg m)
  have hS : 0 ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg hT'.le (sub_nonneg.mpr hT1)) (by norm_num)
  have h2 : 864 * √(T : ℝ) / (m : ℝ) * ‖w‖ ^ 2 ≤ 864 * √(T : ℝ) / (m : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) hC
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hS)
  calc (1 / (T : ℝ)) * ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2
      ≤ (1 / (T : ℝ)) * ((T : ℝ) * ((T : ℝ) - 1) / 2 * (864 * √(T : ℝ) / (m : ℝ) * 1)) :=
        mul_le_mul_of_nonneg_left h3 (one_div_pos.mpr hT').le
    _ = (1 / (T : ℝ) * (T : ℝ)) * (432 * ((T : ℝ) - 1) * √(T : ℝ) / (m : ℝ)) := by ring
    _ = 432 * ((T : ℝ) - 1) * √(T : ℝ) / (m : ℝ) := by
        rw [one_div_mul_cancel hT'.ne', one_mul]

end Unit

theorem rpow_three_halves {t : ℝ} (ht : 0 < t) : t ^ (3 / 2 : ℝ) = t * √t := by
  have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [e, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem rpow_five_halves {t : ℝ} (ht : 0 < t) : t ^ (5 / 2 : ℝ) = t * (t * √t) := by
  have e : (5 / 2 : ℝ) = 1 + 3 / 2 := by norm_num
  rw [e, Real.rpow_add ht, Real.rpow_one, rpow_three_halves ht]

/-- **Forgetting of cyclic projections.** For `T ≥ 1` unit vectors in any dimension, a start `w` in the unit ball and
`m` full cycles of projections, the mean squared residual is at most `432 * T ^ (3 / 2) / (m + 1)`. -/
theorem forgetting_le {T d : ℕ} (hT : 1 ≤ T) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j, ‖x j‖ = 1) (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    (1 / (T : ℝ)) * ∑ j, ⟪x j, (cycle x)^[m] w⟫_ℝ ^ 2
      ≤ 432 * (T : ℝ) ^ (3 / 2 : ℝ) / ((m : ℝ) + 1) := by
  have hT' : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [rpow_three_halves hT']
  rcases le_or_gt ((m : ℝ) + 1) (432 * ((T : ℝ) * √(T : ℝ))) with h | h
  · exact (forgetting_le_one hT hx w hw m).trans ((one_le_div hm1).mpr h)
  · have hs : 1 ≤ √(T : ℝ) := Real.one_le_sqrt.mpr hT1
    have h1 : (T : ℝ) * 1 ≤ (T : ℝ) * √(T : ℝ) := mul_le_mul_of_nonneg_left hs hT'.le
    have hTm : (T : ℝ) ≤ (m : ℝ) := by linarith
    have hm : 1 ≤ m := by
      have h2 : (1 : ℝ) ≤ (m : ℝ) := hT1.trans hTm
      exact_mod_cast h2
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine (forgetting_le_div hT hx w hw hm).trans ?_
    rw [div_le_div_iff₀ hm0 hm1]
    have h3 : 0 ≤ √(T : ℝ) * ((m : ℝ) + 1 - (T : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have e : 432 * ((T : ℝ) * √(T : ℝ)) * (m : ℝ)
        = 432 * ((T : ℝ) - 1) * √(T : ℝ) * ((m : ℝ) + 1)
          + 432 * (√(T : ℝ) * ((m : ℝ) + 1 - (T : ℝ))) := by ring
    rw [e]
    linarith

/-! ### A concrete instance -/

theorem inner_two (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), (!₂[c, d] : EuclideanSpace ℝ (Fin 2))⟫_ℝ
      = a * c + b * d :=
  (inner_eq_dot _ _).trans Matrix.vec2_dotProduct'

/-- The hypotheses of `forgetting_le` hold for the vectors `(1, 0)` and `(3/5, 4/5)` and the start `(0, 1)`, and the
forgetting after one cycle is positive. -/
theorem forgetting_pos : ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
    (∀ j, ‖x j‖ = 1) ∧ ‖w‖ ≤ 1 ∧
      0 < (1 / ((2 : ℕ) : ℝ)) * ∑ j, ⟪x j, (cycle x)^[1] w⟫_ℝ ^ 2 := by
  obtain ⟨x, w, h00, h11, hww, h10, h0w, h1w⟩ :
      ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        ⟪x 0, x 0⟫_ℝ = 1 ∧ ⟪x 1, x 1⟫_ℝ = 1 ∧ ⟪w, w⟫_ℝ = 1 ∧ ⟪x 1, x 0⟫_ℝ = 3 / 5 ∧
          ⟪x 0, w⟫_ℝ = 0 ∧ ⟪x 1, w⟫_ℝ = 4 / 5 := by
    refine ⟨![!₂[1, 0], !₂[3 / 5, 4 / 5]], !₂[0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (inner_two 1 0 1 0).trans (by norm_num)
    · exact (inner_two (3 / 5) (4 / 5) (3 / 5) (4 / 5)).trans (by norm_num)
    · exact (inner_two 0 1 0 1).trans (by norm_num)
    · exact (inner_two (3 / 5) (4 / 5) 1 0).trans (by norm_num)
    · exact (inner_two 1 0 0 1).trans (by norm_num)
    · exact (inner_two (3 / 5) (4 / 5) 0 1).trans (by norm_num)
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪v, v⟫_ℝ = 1 → ‖v‖ = 1 := by
    intro v hv
    rw [real_inner_self_eq_norm_sq] at hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp hv
  obtain ⟨e, he0, he1⟩ : ∃ e : Fin 2 → ℝ, e 0 = 0 ∧ e 1 = 4 / 5 := ⟨![0, 4 / 5], rfl, rfl⟩
  have hc : cycle x w = w - ∑ i, e i • x i := by
    refine foldl_eq x w e (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [Fin.sum_univ_two, h0w, he0, ite_eq_right (lt_irrefl (0 : Fin 2)),
        ite_eq_right (by decide : ¬ (1 : Fin 2) < 0)]
      norm_num
    · rw [Fin.sum_univ_two, h1w, he0, he1, ite_eq_left (by decide : (0 : Fin 2) < 1),
        ite_eq_right (lt_irrefl (1 : Fin 2))]
      norm_num
  have h01 : ⟪x 0, x 1⟫_ℝ = 3 / 5 := by
    rw [real_inner_comm]
    exact h10
  have h0 : ⟪x 0, cycle x w⟫_ℝ = -(12 / 25) := by
    rw [hc, Fin.sum_univ_two, he0, he1, zero_smul, zero_add, inner_sub_right,
      real_inner_smul_right, h0w, h01]
    norm_num
  refine ⟨x, w, Fin.forall_fin_two.mpr ⟨hnorm _ h00, hnorm _ h11⟩, (hnorm w hww).le, ?_⟩
  rw [Function.iterate_one, Fin.sum_univ_two, h0]
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _))

/-! ### Cyclic coordinate descent -/

/-- One cycle of exact coordinate descent on `y ↦ (y ⬝ᵥ (H *ᵥ y)) / 2` for a symmetric `H` with unit diagonal: the
coordinates `0, 1, …, n - 1` are set in this order to the minimizer of the function in that coordinate. -/
noncomputable def sweep {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  Fin.foldl n (fun y j => y - Pi.single j ((H *ᵥ y) j)) y

theorem foldl_map {α β : Type*} (φ : α → β) {T : ℕ} (g : α → Fin T → α) (g' : β → Fin T → β)
    (h : ∀ a j, φ (g a j) = g' (φ a) j) (a : α) :
    φ (Fin.foldl T g a) = Fin.foldl T g' (φ a) := by
  induction T generalizing a with
  | zero => rfl
  | succ T ih =>
    have h1 := ih (fun a i => g a i.succ) (fun b i => g' b i.succ) (fun a i => h a i.succ) (g a 0)
    rw [Fin.foldl_succ, Fin.foldl_succ, ← h a 0]
    exact h1

section Descent

variable {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))

/-- A coordinate step in `y` is a projection step in `∑ i, y i • x i`. -/
theorem coord_step (y : Fin n → ℝ) (j : Fin n) :
    (WithLp.toLp 2 ((rows x)ᵀ *ᵥ (y - Pi.single j (((rows x * (rows x)ᵀ) *ᵥ y) j))) :
        EuclideanSpace ℝ (Fin d))
      = WithLp.toLp 2 ((rows x)ᵀ *ᵥ y)
        - ⟪x j, (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y) : EuclideanSpace ℝ (Fin d))⟫_ℝ • x j := by
  have e1 : ⟪x j, (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y) : EuclideanSpace ℝ (Fin d))⟫_ℝ
      = ((rows x * (rows x)ᵀ) *ᵥ y) j := by
    have h1 := rows_mulVec x (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y)) j
    have h2 : (rows x *ᵥ ((rows x)ᵀ *ᵥ y)) j = ((rows x * (rows x)ᵀ) *ᵥ y) j := by
      rw [Matrix.mulVec_mulVec]
    exact h1.symm.trans h2
  rw [e1]
  obtain ⟨c, hc⟩ : ∃ c, c = ((rows x * (rows x)ᵀ) *ᵥ y) j := ⟨_, rfl⟩
  rw [← hc]
  apply WithLp.ofLp_injective 2
  funext k
  have e2 : ((rows x)ᵀ *ᵥ (Pi.single j c : Fin n → ℝ)) k = (x j).ofLp k * c := by
    change (fun i => (rows x)ᵀ k i) ⬝ᵥ (Pi.single j c : Fin n → ℝ) = (rows x)ᵀ k j * c
    rw [dotProduct_single]
  change ((rows x)ᵀ *ᵥ (y - Pi.single j c)) k = ((rows x)ᵀ *ᵥ y) k - c * (x j).ofLp k
  rw [Matrix.mulVec_sub, Pi.sub_apply, e2, mul_comm]

theorem sweep_map (y : Fin n → ℝ) :
    (WithLp.toLp 2 ((rows x)ᵀ *ᵥ sweep (rows x * (rows x)ᵀ) y) : EuclideanSpace ℝ (Fin d))
      = cycle x (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y)) := by
  have h := @foldl_map (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))
    (fun y : Fin n → ℝ => (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y) : EuclideanSpace ℝ (Fin d))) n
    (fun (y : Fin n → ℝ) (j : Fin n) => y - Pi.single j (((rows x * (rows x)ᵀ) *ᵥ y) j))
    (fun (w : EuclideanSpace ℝ (Fin d)) (j : Fin n) => w - ⟪x j, w⟫_ℝ • x j)
    (fun a j => coord_step x a j) y
  unfold sweep cycle
  exact h

/-- **Cyclic coordinate descent.** Let `H` be the matrix of the inner products of `n ≥ 1` unit vectors and
`f y = (y ⬝ᵥ (H *ᵥ y)) / 2`, with minimum `0` at the origin. After `k ≥ 1` cycles from `y` the value of `f` is at most
`216 * n ^ (5 / 2) / k * (y ⬝ᵥ y)`. -/
theorem cd_unit (hn : 1 ≤ n) (hx : ∀ j, ‖x j‖ = 1) (y : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    1 / 2 * ((sweep (rows x * (rows x)ᵀ))^[k] y ⬝ᵥ
        ((rows x * (rows x)ᵀ) *ᵥ (sweep (rows x * (rows x)ᵀ))^[k] y))
      ≤ 216 * (n : ℝ) ^ (5 / 2 : ℝ) / (k : ℝ) * (y ⬝ᵥ y) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    exact hn'
  have hs : Function.Semiconj
      (fun y : Fin n → ℝ => (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y) : EuclideanSpace ℝ (Fin d)))
      (sweep (rows x * (rows x)ᵀ)) (cycle x) := fun y => sweep_map x y
  obtain ⟨z, hz⟩ : ∃ z, z = (sweep (rows x * (rows x)ᵀ))^[k] y := ⟨_, rfl⟩
  have h1 : (WithLp.toLp 2 ((rows x)ᵀ *ᵥ z) : EuclideanSpace ℝ (Fin d))
      = (cycle x)^[k] (WithLp.toLp 2 ((rows x)ᵀ *ᵥ y)) := by
    rw [hz]
    exact (hs.iterate_right k) y
  have h2 : (rows x)ᵀ *ᵥ z = cyc (rows x) (low x)⁻¹ ^ k *ᵥ ((rows x)ᵀ *ᵥ y) :=
    (congrArg WithLp.ofLp h1).trans (cycle_iterate x _ k)
  have h3 := mulVec_dot (rows x)ᵀ z ((rows x)ᵀ *ᵥ z)
  rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec z (rows x) (rows x)ᵀ] at h3
  have h4 := rate_dual (tri_of_unit x hx) hc (fs_one_sub_low x hx) y hk
  rw [← h2, h3, Fintype.card_fin] at h4
  rw [← hz, rpow_five_halves hn']
  have h5 : 0 ≤ (n : ℝ) * (√(n : ℝ) / (k : ℝ) * (y ⬝ᵥ y)) :=
    mul_nonneg hn'.le (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg k))
      (dot_self_nonneg y))
  have e1 : 216 * ((n : ℝ) * ((n : ℝ) * √(n : ℝ))) / (k : ℝ) * (y ⬝ᵥ y)
      = 1 / 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2 * (864 * √(n : ℝ) / (k : ℝ)) * (y ⬝ᵥ y))
        + 216 * ((n : ℝ) * (√(n : ℝ) / (k : ℝ) * (y ⬝ᵥ y))) := by ring
  rw [e1]
  linarith

end Descent

end CyclicKaczmarz
