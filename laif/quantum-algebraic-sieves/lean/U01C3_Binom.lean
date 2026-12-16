import Mathlib

/-!
# Binomial estimates for the k-path probability

For `t ≥ 1` the central estimate `27^t ≤ (3t+1) 4^t C(3t,t)`, the relation
`3 C(3t-1,t) = 2 C(3t,t)`, monotonicity of binomial coefficients under shifts, and the
resulting bound on `4^L 2^k / Q` for the parameters `k = 6t + ρ`, `k1 = 3t + ⌈ρ/2⌉`,
`l2 = t`.
-/

open Nat Finset

namespace U01C3

theorem choose_le_succ_same (n b : ℕ) : n.choose b ≤ (n + 1).choose b := by
  cases b with
  | zero => simp
  | succ b => rw [Nat.choose_succ_succ']; omega

theorem choose_le_succ_succ (n b : ℕ) : n.choose b ≤ (n + 1).choose (b + 1) := by
  rw [Nat.choose_succ_succ']; omega

/-- Shifting both entries of a binomial coefficient does not decrease it:
`C(A + d, B + e) ≥ C(A, B)` for `0 ≤ e ≤ d`. -/
theorem choose_shift_ge (A B : ℕ) : ∀ d e : ℕ, e ≤ d → A.choose B ≤ (A + d).choose (B + e) := by
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this; simp
  | succ d ih =>
    intro e he
    cases e with
    | zero => exact (ih 0 (Nat.zero_le _)).trans (by
        have := choose_le_succ_same (A + d) (B + 0)
        simpa [Nat.add_assoc] using this)
    | succ e =>
      refine (ih e (by omega)).trans ?_
      have := choose_le_succ_succ (A + d) (B + e)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this


/-- The weighted term `C(n,j) 2^(n-j)`. -/
def wt (n j : ℕ) : ℕ := n.choose j * 2 ^ (n - j)

theorem wt_succ_mul (n j : ℕ) (hj : j < n) :
    wt n (j + 1) * (j + 1) = n.choose j * (n - j) * 2 ^ (n - j - 1) := by
  unfold wt
  have := Nat.choose_succ_right_eq n j
  have e : n - (j + 1) = n - j - 1 := by omega
  rw [e]
  calc n.choose (j + 1) * 2 ^ (n - j - 1) * (j + 1)
      = (n.choose (j + 1) * (j + 1)) * 2 ^ (n - j - 1) := by ring
    _ = _ := by rw [this]

theorem wt_mul (n j : ℕ) (hj : j < n) :
    wt n j * (j + 1) = n.choose j * (2 * (j + 1)) * 2 ^ (n - j - 1) := by
  unfold wt
  have : 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]; ring

theorem wt_le_next_of_le (n j : ℕ) (hj : j < n) (h : n - j ≥ 2 * (j + 1)) :
    wt n j ≤ wt n (j + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  rw [wt_mul n j hj, wt_succ_mul n j hj]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem wt_next_le_of_le (n j : ℕ) (hj : j < n) (h : n - j ≤ 2 * (j + 1)) :
    wt n (j + 1) ≤ wt n j := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  rw [wt_mul n j hj, wt_succ_mul n j hj]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem wt_up (t : ℕ) : ∀ i, t + i ≤ 3 * t → wt (3 * t) (t + i) ≤ wt (3 * t) t := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have h1 := wt_next_le_of_le (3 * t) (t + i) (by omega) (by omega)
    exact (by simpa [Nat.add_assoc] using h1 : wt (3 * t) (t + (i + 1)) ≤ _).trans (ih (by omega))

theorem wt_down (t : ℕ) : ∀ i, i ≤ t → wt (3 * t) (t - i) ≤ wt (3 * t) t := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have h1 := wt_le_next_of_le (3 * t) (t - (i + 1)) (by omega) (by omega)
    have e : t - (i + 1) + 1 = t - i := by omega
    rw [e] at h1
    exact h1.trans (ih (by omega))

theorem wt_le_max (t j : ℕ) (hj : j ≤ 3 * t) : wt (3 * t) j ≤ wt (3 * t) t := by
  rcases le_total j t with h | h
  · have := wt_down t (t - j) (by omega)
    rwa [Nat.sub_sub_self h] at this
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact wt_up t i hj

/-- Central estimate: `27^t ≤ (3t+1) 4^t C(3t,t)`. -/
theorem central_bound (t : ℕ) : 27 ^ t ≤ (3 * t + 1) * (4 ^ t * (3 * t).choose t) := by
  have h1 : (1 + 2) ^ (3 * t) = ∑ j ∈ range (3 * t + 1), wt (3 * t) j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [wt]; ring
  have h2 : ∑ j ∈ range (3 * t + 1), wt (3 * t) j ≤ (3 * t + 1) * wt (3 * t) t := by
    calc _ ≤ ∑ _j ∈ range (3 * t + 1), wt (3 * t) t :=
          Finset.sum_le_sum fun j hj => wt_le_max t j (by simp at hj; omega)
      _ = _ := by simp
  have h3 : (1 + 2 : ℕ) ^ (3 * t) = 27 ^ t := by
    rw [pow_mul]; norm_num
  have h4 : wt (3 * t) t = 4 ^ t * (3 * t).choose t := by
    unfold wt
    have : 2 ^ (3 * t - t) = 4 ^ t := by
      rw [show 3 * t - t = 2 * t by omega, pow_mul]; norm_num
    rw [this]; ring
  rw [← h3, h1]; rw [h4] at h2; exact h2

/-- `3 C(3t-1,t) = 2 C(3t,t)` for `t ≥ 1`. -/
theorem choose_pred_rel (t : ℕ) (ht : 1 ≤ t) :
    3 * (3 * t - 1).choose t = 2 * (3 * t).choose t := by
  have := Nat.choose_mul_succ_eq (3 * t - 1) t
  have e : 3 * t - 1 + 1 = 3 * t := by omega
  rw [e] at this
  have e2 : 3 * t - t = 2 * t := by omega
  rw [e2] at this
  have : t * (3 * (3 * t - 1).choose t) = t * (2 * (3 * t).choose t) := by
    calc _ = (3 * t - 1).choose t * (3 * t) := by ring
      _ = _ := this
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) this


/-- Parameters for `k = 6t + ρ`: `a = ⌈ρ/2⌉`. -/
def aOf (ρ : ℕ) : ℕ := (ρ + 1) / 2
/-- Parameters for `k = 6t + ρ`: `c = ⌊ρ/2⌋`. -/
def cOf (ρ : ℕ) : ℕ := ρ / 2

/-- The number `Q = C(k1+1, r) C(k2-1, l2)` with `k1 = 3t+a`, `k2 = 3t+c`, `l2 = t`,
`r = k2 - l2`. -/
def Qnum (t ρ : ℕ) : ℕ := (3 * t + aOf ρ + 1).choose (2 * t + cOf ρ) * (3 * t + cOf ρ - 1).choose t

theorem Q_lower (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) :
    (3 * t).choose t * (3 * t - 1).choose t ≤ Qnum t ρ := by
  have hac : cOf ρ ≤ aOf ρ := by unfold cOf aOf; omega
  have h1 : (3 * t + 1).choose (2 * t) ≤ (3 * t + 1 + aOf ρ).choose (2 * t + cOf ρ) :=
    choose_shift_ge (3 * t + 1) (2 * t) (aOf ρ) (cOf ρ) hac
  have h2 : (3 * t).choose t ≤ (3 * t + 1).choose (2 * t) := by
    have := choose_shift_ge (3 * t) t 1 1 le_rfl
    rw [show (3 * t + 1).choose (2 * t) = (3 * t + 1).choose (t + 1) by
      rw [← Nat.choose_symm_of_eq_add]; ring]
    simpa using this
  have h3 : (3 * t - 1).choose t ≤ (3 * t - 1 + cOf ρ).choose (t + 0) :=
    choose_shift_ge (3 * t - 1) t (cOf ρ) 0 (Nat.zero_le _)
  unfold Qnum
  have e1 : 3 * t + aOf ρ + 1 = 3 * t + 1 + aOf ρ := by ring
  have e2 : 3 * t + cOf ρ - 1 = 3 * t - 1 + cOf ρ := by omega
  rw [e1, e2]
  exact Nat.mul_le_mul (h2.trans h1) (by simpa using h3)

theorem small_ineq (ρ : ℕ) (hρ : ρ < 6) :
    3 * (2 ^ (2 * aOf ρ + ρ) * 3 ^ ρ) ≤ 50 * 2 ^ (3 * ρ) := by
  unfold aOf; interval_cases ρ <;> norm_num

/-- The cost estimate in integers: `4^L 2^k 3^k ≤ 25 (3t+1)^2 8^k Q`,
where `L = 4t + a`, `k = 6t + ρ`. Equivalently `(2^L)^2 / P ≤ 25 (3t+1)^2 (8/3)^k`
with `P = Q / 2^k`. -/
theorem cost_sq (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t) :
    4 ^ (4 * t + aOf ρ) * 2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ) ≤
      25 * (3 * t + 1) ^ 2 * 8 ^ (6 * t + ρ) * Qnum t ρ := by
  set C := (3 * t).choose t with hC
  have hQ := Q_lower t ρ hρ ht
  have hrel := choose_pred_rel t ht
  have hcen := central_bound t
  -- 2 * 729^t ≤ (3t+1)^2 16^t 3Q
  have hsq : 729 ^ t ≤ (3 * t + 1) ^ 2 * 16 ^ t * C ^ 2 := by
    have := Nat.mul_le_mul hcen hcen
    calc 729 ^ t = 27 ^ t * 27 ^ t := by rw [← mul_pow]; norm_num
      _ ≤ _ := this
      _ = _ := by rw [show (16:ℕ) ^ t = 4 ^ t * 4 ^ t by rw [← mul_pow]; norm_num]; ring
  have h3Q : 2 * C ^ 2 ≤ 3 * Qnum t ρ := by
    calc 2 * C ^ 2 = C * (2 * C) := by ring
      _ = C * (3 * (3 * t - 1).choose t) := by rw [hrel]
      _ = 3 * (C * (3 * t - 1).choose t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hQ
  have key : 3 * 16 ^ t * (4 ^ (4 * t + aOf ρ) * 2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ)) ≤
      50 * 8 ^ (6 * t + ρ) * 729 ^ t := by
    have h1 : (16:ℕ) ^ t = 2 ^ (4 * t) := by rw [pow_mul]; norm_num
    have h2 : (4:ℕ) ^ (4 * t + aOf ρ) = 2 ^ (8 * t + 2 * aOf ρ) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have h3 : (8:ℕ) ^ (6 * t + ρ) = 2 ^ (18 * t + 3 * ρ) := by
      rw [show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
    have h4 : (729:ℕ) ^ t = 3 ^ (6 * t) := by rw [pow_mul]; norm_num
    rw [h1, h2, h3, h4]
    have hs := small_ineq ρ hρ
    have eL : 3 * 2 ^ (4 * t) * (2 ^ (8 * t + 2 * aOf ρ) * 2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ))
        = (2 ^ (18 * t) * 3 ^ (6 * t)) * (3 * (2 ^ (2 * aOf ρ + ρ) * 3 ^ ρ)) := by
      have : (2:ℕ) ^ (4 * t) * 2 ^ (8 * t + 2 * aOf ρ) * 2 ^ (6 * t + ρ)
          = 2 ^ (18 * t) * 2 ^ (2 * aOf ρ + ρ) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      calc _ = 3 * (2 ^ (4 * t) * 2 ^ (8 * t + 2 * aOf ρ) * 2 ^ (6 * t + ρ)) * 3 ^ (6 * t + ρ) := by ring
        _ = _ := by rw [this, pow_add 3 (6 * t) ρ]; ring
    have eR : 50 * 2 ^ (18 * t + 3 * ρ) * 3 ^ (6 * t)
        = (2 ^ (18 * t) * 3 ^ (6 * t)) * (50 * 2 ^ (3 * ρ)) := by
      rw [pow_add]; ring
    rw [eL, eR]
    exact Nat.mul_le_mul_left _ hs
  have hpos : 0 < 3 * 16 ^ t := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 3 * 16 ^ t * (4 ^ (4 * t + aOf ρ) * 2 ^ (6 * t + ρ) * 3 ^ (6 * t + ρ))
      ≤ 50 * 8 ^ (6 * t + ρ) * 729 ^ t := key
    _ = 25 * 8 ^ (6 * t + ρ) * (2 * 729 ^ t) := by ring
    _ ≤ 25 * 8 ^ (6 * t + ρ) * ((3 * t + 1) ^ 2 * 16 ^ t * (2 * C ^ 2)) := by
        refine Nat.mul_le_mul_left _ ?_
        nlinarith [hsq]
    _ ≤ 25 * 8 ^ (6 * t + ρ) * ((3 * t + 1) ^ 2 * 16 ^ t * (3 * Qnum t ρ)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3Q)
    _ = _ := by ring

end U01C3
