import Mathlib

/-!
Exponent of the amplified run cost for the Hamiltonian cycle sieve with edge weights.

For `n ≥ 6` put `n₁ = ⌈n/2⌉`, `n₂ = ⌊n/2⌋`, `m = ⌊n/6⌋`, `r = n₁ - m` and `ℓ = n₂ + m`.
The probability that a fixed cyclic order is admissible for a uniformly random subset of size `n₁`
is at least `P n = C(n₁-1, r-1) C(n₂-1, r-1) / C(n, n₁)`.  We prove
`4^ℓ / P n ≤ (2187/64) (3t+1)^2 (8/3)^n` with `t = ⌊n/6⌋`, hence
`2^ℓ / √(P n) ≤ 6 (n/2+1) (8/3)^(n/2)`.
-/

open Finset

namespace U01C2

/-- `C(a+u, b+v) ≥ C(a, b)` for `v ≤ u`. -/
theorem choose_mono_shift (a b u v : ℕ) (hv : v ≤ u) :
    a.choose b ≤ (a + u).choose (b + v) := by
  have h1 : ∀ v, a.choose b ≤ (a + v).choose (b + v) := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      calc a.choose b ≤ (a + v).choose (b + v) := ih
        _ ≤ (a + v + 1).choose (b + v + 1) := by
          rw [Nat.choose_succ_succ]; omega
        _ = _ := by ring_nf
  calc a.choose b ≤ (a + v).choose (b + v) := h1 v
    _ ≤ (a + v + (u - v)).choose (b + v) := Nat.choose_le_choose _ (by omega)
    _ = _ := by congr 1; omega

/-- Unimodality of `C(3t, i) 2^(3t-i)`: the maximum is at `i = t`. -/
theorem term_le (t i : ℕ) :
    (3 * t).choose i * 2 ^ (3 * t - i) ≤ (3 * t).choose t * 2 ^ (2 * t) := by
  -- ratio step: 2 (i+1) τ_{i+1} = (3t-i) τ_i  for i < 3t
  have step : ∀ i, i < 3 * t →
      2 * (i + 1) * ((3 * t).choose (i + 1) * 2 ^ (3 * t - (i + 1))) =
        (3 * t - i) * ((3 * t).choose i * 2 ^ (3 * t - i)) := by
    intro i hi
    have h1 : (3 * t).choose (i + 1) * (i + 1) = (3 * t).choose i * (3 * t - i) :=
      Nat.choose_succ_right_eq (3 * t) i
    have h2 : 2 ^ (3 * t - i) = 2 * 2 ^ (3 * t - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]
    calc 2 * (i + 1) * ((3 * t).choose (i + 1) * 2 ^ (3 * t - (i + 1)))
        = 2 ^ (3 * t - (i + 1)) * 2 * ((3 * t).choose (i + 1) * (i + 1)) := by ring
      _ = _ := by rw [h1]; ring
  -- increasing up to t
  have up : ∀ k, k ≤ t →
      (3 * t).choose k * 2 ^ (3 * t - k) ≤ (3 * t).choose t * 2 ^ (2 * t) := by
    intro k hk
    have : ∀ d, d ≤ t → (3 * t).choose (t - d) * 2 ^ (3 * t - (t - d)) ≤
        (3 * t).choose t * 2 ^ (2 * t) := by
      intro d
      induction d with
      | zero => intro _; simp; rw [show 3 * t - t = 2 * t by omega]
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have hs := step (t - (d + 1)) (by omega)
        have e : t - (d + 1) + 1 = t - d := by omega
        rw [e] at hs
        have hpos : 0 < 2 * (t - d) := by omega
        have hle : (3 * t - (t - (d + 1))) ≥ 2 * (t - d) := by omega
        refine le_trans ?_ ih'
        refine le_of_mul_le_mul_left ?_ hpos
        calc 2 * (t - d) * ((3 * t).choose (t - (d + 1)) * 2 ^ (3 * t - (t - (d + 1))))
            ≤ (3 * t - (t - (d + 1))) * ((3 * t).choose (t - (d + 1)) * 2 ^ (3 * t - (t - (d + 1)))) :=
              Nat.mul_le_mul_right _ hle
          _ = 2 * (t - d) * ((3 * t).choose (t - d) * 2 ^ (3 * t - (t - d))) := hs.symm
    have := this (t - k) (by omega)
    rwa [show t - (t - k) = k by omega] at this
  have down : ∀ d, (3 * t).choose (t + d) * 2 ^ (3 * t - (t + d)) ≤
      (3 * t).choose t * 2 ^ (2 * t) := by
    intro d
    induction d with
    | zero => simp; rw [show 3 * t - t = 2 * t by omega]
    | succ d ih =>
      by_cases hd : t + d < 3 * t
      · have hs := step (t + d) hd
        have hpos : 0 < 2 * (t + d + 1) := by omega
        refine le_trans ?_ ih
        refine le_of_mul_le_mul_left ?_ hpos
        have hle : 3 * t - (t + d) ≤ 2 * (t + d + 1) := by omega
        calc 2 * (t + d + 1) * ((3 * t).choose (t + (d + 1)) * 2 ^ (3 * t - (t + (d + 1))))
            = (3 * t - (t + d)) * ((3 * t).choose (t + d) * 2 ^ (3 * t - (t + d))) := by
              rw [← add_assoc]; exact hs
          _ ≤ _ := Nat.mul_le_mul_right _ hle
      · have : (3 * t).choose (t + (d + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [this]; simp
  by_cases hi : i ≤ t
  · exact up i hi
  · have := down (i - t)
    rwa [show t + (i - t) = i by omega] at this

/-- `C(3t, t) (3t+1) 4^t ≥ 27^t`. -/
theorem choose_three_lower (t : ℕ) : 27 ^ t ≤ (3 * t).choose t * (3 * t + 1) * 4 ^ t := by
  have h : (1 + 2 : ℕ) ^ (3 * t) = ∑ i ∈ range (3 * t + 1), 1 ^ i * 2 ^ (3 * t - i) * (3 * t).choose i :=
    add_pow 1 2 (3 * t)
  have h27 : (27 : ℕ) ^ t = (1 + 2) ^ (3 * t) := by rw [pow_mul]; norm_num
  rw [h27, h]
  calc ∑ i ∈ range (3 * t + 1), 1 ^ i * 2 ^ (3 * t - i) * (3 * t).choose i
      ≤ ∑ _i ∈ range (3 * t + 1), (3 * t).choose t * 2 ^ (2 * t) := by
        apply sum_le_sum
        intro i _
        have := term_le t i
        calc 1 ^ i * 2 ^ (3 * t - i) * (3 * t).choose i
            = (3 * t).choose i * 2 ^ (3 * t - i) := by ring
          _ ≤ _ := this
    _ = (3 * t).choose t * (3 * t + 1) * 4 ^ t := by
        simp only [sum_const, card_range, smul_eq_mul]
        rw [show (4:ℕ) ^ t = 2 ^ (2 * t) by rw [pow_mul]; norm_num]
        ring

/-- Pure real inequality in `t` and `j`. -/
theorem pow_core (t j : ℕ) (hj : j < 6) :
    (4 : ℝ) ^ (4 * t + j / 2) * 2 ^ (6 * t + j) ≤
      81 / 16 * (8 / 3) ^ (6 * t + j) * (729 / 16) ^ t := by
  have key : (4 : ℝ) ^ (4 * t) * 2 ^ (6 * t) = (8 / 3) ^ (6 * t) * (729 / 16) ^ t := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have e1 : (4 : ℝ) ^ (4 * t + j / 2) * 2 ^ (6 * t + j) =
      (4 : ℝ) ^ (j / 2) * 2 ^ j * ((4 : ℝ) ^ (4 * t) * 2 ^ (6 * t)) := by
    rw [pow_add, pow_add]; ring
  have e2 : 81 / 16 * (8 / 3 : ℝ) ^ (6 * t + j) * (729 / 16) ^ t =
      81 / 16 * (8 / 3) ^ j * ((8 / 3) ^ (6 * t) * (729 / 16) ^ t) := by
    rw [pow_add]; ring
  rw [e1, e2, key]
  have hpos : (0 : ℝ) < (8 / 3) ^ (6 * t) * (729 / 16) ^ t := by positivity
  apply mul_le_mul_of_nonneg_right _ hpos.le
  interval_cases j <;> norm_num

/-- `3 C(3t-1, 2t-1) = 2 C(3t, t)` for `t ≥ 1`. -/
theorem c3_eq (t : ℕ) (ht : 1 ≤ t) : 3 * (3 * t - 1).choose (2 * t - 1) = 2 * (3 * t).choose t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (3 * (s + 1) - 1) (2 * (s + 1) - 1)
  have e1 : 3 * (s + 1) - 1 + 1 = 3 * (s + 1) := by omega
  have e2 : 2 * (s + 1) - 1 + 1 = 2 * (s + 1) := by omega
  rw [e1, e2] at h
  have h3 : (3 * (s + 1)).choose (2 * (s + 1)) = (3 * (s + 1)).choose (s + 1) := by
    rw [← Nat.choose_symm (by omega : 2 * (s + 1) ≤ 3 * (s + 1))]
    congr 1; omega
  rw [h3] at h
  have : 3 * (s + 1) * (3 * (s + 1) - 1).choose (2 * (s + 1) - 1) =
      (3 * (s + 1)).choose (s + 1) * (2 * (s + 1)) := h
  have hpos : 0 < s + 1 := by omega
  nlinarith

/-- `C(3t-1, 2t-1) ≤ 3 C(3t-2, 2t-1)` for `t ≥ 1`. -/
theorem c3_le_three_B (t : ℕ) (ht : 1 ≤ t) :
    (3 * t - 1).choose (2 * t - 1) ≤ 3 * (3 * t - 2).choose (2 * t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h := Nat.choose_mul_succ_eq (3 * (s + 1) - 2) (2 * (s + 1) - 1)
  have e1 : 3 * (s + 1) - 2 + 1 = 3 * (s + 1) - 1 := by omega
  have e2 : 3 * (s + 1) - 2 + 1 - (2 * (s + 1) - 1) = s + 1 := by omega
  rw [e1] at h
  rw [e1] at e2
  rw [e2] at h
  -- C(3t-2,2t-1) * (3t-1) = C(3t-1,2t-1) * t
  have hp : 0 < 3 * (s + 1) - 1 := by omega
  refine le_of_mul_le_mul_right ?_ hp
  calc (3 * (s + 1) - 1).choose (2 * (s + 1) - 1) * (3 * (s + 1) - 1)
      ≤ (3 * (s + 1) - 1).choose (2 * (s + 1) - 1) * (3 * (s + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 3 * ((3 * (s + 1) - 1).choose (2 * (s + 1) - 1) * (s + 1)) := by ring
    _ = 3 * ((3 * (s + 1) - 2).choose (2 * (s + 1) - 1) * (3 * (s + 1) - 1)) := by rw [h]
    _ = _ := by ring

/-- Size of the first part of the partition. -/
def nOne (n : ℕ) : ℕ := (n + 1) / 2
/-- Size of the second part of the partition. -/
def nTwo (n : ℕ) : ℕ := n / 2
/-- Number of inside arcs required. -/
def mLab (n : ℕ) : ℕ := n / 6
/-- Number of maximal blocks of the first part. -/
def rr (n : ℕ) : ℕ := nOne n - mLab n
/-- Number of labels. -/
def ell (n : ℕ) : ℕ := nTwo n + mLab n

/-- The lower bound for the probability that a fixed tour is admissible. -/
noncomputable def Pn (n : ℕ) : ℝ :=
  (((nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) : ℕ) : ℝ) /
    ((n.choose (nOne n) : ℕ) : ℝ)

theorem param_eq (n : ℕ) (hn : 6 ≤ n) :
    ∃ t j : ℕ, 1 ≤ t ∧ j < 6 ∧ n = 6 * t + j ∧ t = n / 6 ∧
      nOne n = 3 * t + (j + 1) / 2 ∧ nTwo n = 3 * t + j / 2 ∧ mLab n = t ∧
      rr n = 2 * t + (j + 1) / 2 ∧ ell n = 4 * t + j / 2 := by
  refine ⟨n / 6, n % 6, by omega, by omega, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [nOne, nTwo, mLab, rr, ell] <;> omega

/-- The binomial bounds on the two factors. -/
theorem AB_bounds (t j : ℕ) (ht : 1 ≤ t) (hj : j < 6) :
    (3 * t - 1).choose (2 * t - 1) ≤
        (3 * t + (j + 1) / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) ∧
      (3 * t - 1).choose (2 * t - 1) ≤
        3 * (3 * t + j / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) := by
  constructor
  · have := choose_mono_shift (3 * t - 1) (2 * t - 1) ((j + 1) / 2) ((j + 1) / 2) le_rfl
    convert this using 2 <;> omega
  · have h1 := choose_mono_shift (3 * t - 2) (2 * t - 1) (j / 2 + 1) ((j + 1) / 2) (by omega)
    have h2 := c3_le_three_B t ht
    have : (3 * t - 2 + (j / 2 + 1)).choose (2 * t - 1 + (j + 1) / 2) =
        (3 * t + j / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) := by
      congr 1 <;> omega
    rw [this] at h1
    exact h2.trans (Nat.mul_le_mul_left _ h1)

theorem Pn_pos (n : ℕ) (hn : 6 ≤ n) : 0 < Pn n := by
  obtain ⟨t, j, ht, hj, hnj, -, h1, h2, hm, hr, hl⟩ := param_eq n hn
  unfold Pn
  rw [h1, h2, hr]
  have a1 : 0 < (3 * t + (j + 1) / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) :=
    Nat.choose_pos (by omega)
  have a2 : 0 < (3 * t + j / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) :=
    Nat.choose_pos (by omega)
  have a3 : 0 < n.choose (3 * t + (j + 1) / 2) := Nat.choose_pos (by omega)
  positivity

/-- The squared amplification cost. -/
theorem exponent_bound (n : ℕ) (hn : 6 ≤ n) :
    (4 : ℝ) ^ ell n / Pn n ≤ 2187 / 64 * (3 * ((n / 6 : ℕ) : ℝ) + 1) ^ 2 * (8 / 3) ^ n := by
  obtain ⟨t, j, ht, hj, hnj, htt, h1, h2, hm, hr, hl⟩ := param_eq n hn
  have hP := Pn_pos n hn
  obtain ⟨hA, hB⟩ := AB_bounds t j ht hj
  have h3 := c3_eq t ht
  have hX := choose_three_lower t
  have hCn : n.choose (nOne n) ≤ 2 ^ n := Nat.choose_le_two_pow _ _
  set A : ℕ := (3 * t + (j + 1) / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) with hAdef
  set B : ℕ := (3 * t + j / 2 - 1).choose (2 * t + (j + 1) / 2 - 1) with hBdef
  set C3 : ℕ := (3 * t - 1).choose (2 * t - 1) with hC3
  set X : ℕ := (3 * t).choose t with hXdef
  have hPn : Pn n = ((A * B : ℕ) : ℝ) / ((n.choose (nOne n) : ℕ) : ℝ) := by
    unfold Pn; rw [h1, h2, hr]
  have hApos : (0 : ℝ) < A := by
    have : 0 < A := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hBpos : (0 : ℝ) < B := by
    have : 0 < B := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hCnpos : (0 : ℝ) < ((n.choose (nOne n) : ℕ) : ℝ) := by
    have : 0 < n.choose (nOne n) := Nat.choose_pos (by simp only [nOne]; omega)
    exact_mod_cast this
  rw [hPn, div_div_eq_mul_div, div_le_iff₀ (by push_cast; positivity)]
  -- real versions
  have rA : (C3 : ℝ) ≤ A := by exact_mod_cast hA
  have rB : (C3 : ℝ) ≤ 3 * B := by exact_mod_cast hB
  have r3 : 3 * (C3 : ℝ) = 2 * X := by exact_mod_cast h3
  have rX : (27 : ℝ) ^ t ≤ X * (3 * t + 1) * 4 ^ t := by exact_mod_cast hX
  have rCn : (((n.choose (nOne n) : ℕ)) : ℝ) ≤ 2 ^ n := by exact_mod_cast hCn
  have hC3pos : (0 : ℝ) ≤ C3 := by positivity
  -- S bound
  have hS0 : (27 / 4 : ℝ) ^ t ≤ (3 * t + 1) * X := by
    have h4 : (0 : ℝ) < 4 ^ t := by positivity
    rw [div_pow, div_le_iff₀ h4]
    nlinarith [rX]
  have hS : (729 / 16 : ℝ) ^ t ≤ ((3 * t + 1) * X) ^ 2 := by
    have : (729 / 16 : ℝ) ^ t = ((27 / 4 : ℝ) ^ t) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hS0 2
  have hcore := pow_core t j hj
  have ell_eq : ell n = 4 * t + j / 2 := hl
  rw [ell_eq]
  have hn' : (8 / 3 : ℝ) ^ n = (8 / 3) ^ (6 * t + j) := by rw [hnj]
  have hAB : (C3 : ℝ) * C3 ≤ 3 * ((A : ℝ) * B) := by
    nlinarith [mul_le_mul rA rB hC3pos (by positivity)]
  have hq : (0 : ℝ) < (8 / 3) ^ n := by positivity
  push_cast
  have htt' : ((n / 6 : ℕ) : ℝ) = t := by rw [← htt]
  rw [htt']
  calc (4 : ℝ) ^ (4 * t + j / 2) * ((n.choose (nOne n) : ℕ) : ℝ)
      ≤ 4 ^ (4 * t + j / 2) * 2 ^ n := by gcongr
    _ = 4 ^ (4 * t + j / 2) * 2 ^ (6 * t + j) := by rw [hnj]
    _ ≤ 81 / 16 * (8 / 3) ^ (6 * t + j) * (729 / 16) ^ t := hcore
    _ ≤ 81 / 16 * (8 / 3) ^ n * ((3 * t + 1) * X) ^ 2 := by
        rw [hn']; gcongr
    _ = 2187 / 64 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ n * (4 * X ^ 2 / 27) := by ring
    _ = 2187 / 64 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ n * ((2 * X) ^ 2 / 27) := by ring
    _ = 2187 / 64 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ n * (3 * (C3 : ℝ) * (3 * C3) / 27) := by
        rw [r3]; ring
    _ ≤ _ := by
        have hb : (0 : ℝ) ≤ 2187 / 64 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ n := by positivity
        have : 3 * (C3 : ℝ) * (3 * C3) / 27 ≤ (A : ℝ) * B := by nlinarith [hAB]
        calc _ ≤ 2187 / 64 * (3 * (t : ℝ) + 1) ^ 2 * (8 / 3) ^ n * ((A : ℝ) * B) :=
              mul_le_mul_of_nonneg_left this hb
          _ = _ := by push_cast; ring

/-- The amplification cost `2^ℓ / √P` is at most `6 (n/2+1) (8/3)^(n/2)`. -/
theorem amplified_cost (n : ℕ) (hn : 6 ≤ n) :
    (2 : ℝ) ^ ell n / Real.sqrt (Pn n) ≤ 6 * ((n : ℝ) / 2 + 1) * Real.sqrt (8 / 3) ^ n := by
  have hP := Pn_pos n hn
  have hb := exponent_bound n hn
  have e : (2 : ℝ) ^ ell n / Real.sqrt (Pn n) = Real.sqrt ((4 : ℝ) ^ ell n / Pn n) := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) ^ ell n = (2 ^ ell n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rw [e]
  have h3 : ((n / 6 : ℕ) : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
  have hrhs : (2187 / 64 * (3 * ((n / 6 : ℕ) : ℝ) + 1) ^ 2 * (8 / 3) ^ n) ≤
      (6 * ((n : ℝ) / 2 + 1) * Real.sqrt (8 / 3) ^ n) ^ 2 := by
    have : (Real.sqrt (8 / 3) ^ n) ^ 2 = (8 / 3) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, this]
    have h4 : (3 * ((n / 6 : ℕ) : ℝ) + 1) ≤ (n : ℝ) / 2 + 1 := by linarith
    have h5 : (0 : ℝ) ≤ 3 * ((n / 6 : ℕ) : ℝ) + 1 := by positivity
    have h6 : (3 * ((n / 6 : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) / 2 + 1) ^ 2 := pow_le_pow_left₀ h5 h4 2
    have h7 : (0 : ℝ) < (8 / 3) ^ n := by positivity
    calc 2187 / 64 * (3 * ((n / 6 : ℕ) : ℝ) + 1) ^ 2 * (8 / 3) ^ n
        ≤ 2187 / 64 * ((n : ℝ) / 2 + 1) ^ 2 * (8 / 3) ^ n := by gcongr
      _ ≤ 6 ^ 2 * ((n : ℝ) / 2 + 1) ^ 2 * (8 / 3) ^ n := by
          gcongr; norm_num
      _ = (6 * ((n : ℝ) / 2 + 1)) ^ 2 * (8 / 3) ^ n := by ring
  calc Real.sqrt ((4 : ℝ) ^ ell n / Pn n)
      ≤ Real.sqrt ((6 * ((n : ℝ) / 2 + 1) * Real.sqrt (8 / 3) ^ n) ^ 2) :=
        Real.sqrt_le_sqrt (hb.trans hrhs)
    _ = _ := Real.sqrt_sq (by positivity)

theorem choose_96_48' : (96 : ℕ).choose 48 = 6435067013866298908421603100 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl
theorem choose_47_31' : (47 : ℕ).choose 31 = 1503232609098 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

/-- Concrete instance: for `n = 6` the probability bound is `1/5`. -/
theorem Pn_six : Pn 6 = 1 / 5 := by
  have h1 : nOne 6 = 3 := by decide
  have h2 : nTwo 6 = 3 := by decide
  have h3 : rr 6 = 2 := by decide
  simp only [Pn, h1, h2, h3]
  norm_num [Nat.choose]

/-- Non-vacuity for `n = 6`: the bound of `exponent_bound` holds with the actual value `1280`. -/
theorem exponent_bound_six :
    (4 : ℝ) ^ ell 6 / Pn 6 = 1280 ∧
      (4 : ℝ) ^ ell 6 / Pn 6 ≤ 2187 / 64 * (3 * ((6 / 6 : ℕ) : ℝ) + 1) ^ 2 * (8 / 3) ^ 6 := by
  have h : ell 6 = 4 := by decide
  rw [h, Pn_six]
  constructor <;> norm_num

/-- The base `8/3` cannot be replaced by `2` in `exponent_bound`: it fails at `n = 96`. -/
theorem exponent_bound_base_two_fails :
    ¬ ((4 : ℝ) ^ ell 96 / Pn 96 ≤ 2187 / 64 * (3 * ((96 / 6 : ℕ) : ℝ) + 1) ^ 2 * 2 ^ 96) := by
  have h1 : nOne 96 = 48 := by decide
  have h2 : nTwo 96 = 48 := by decide
  have h3 : rr 96 = 32 := by decide
  have h4 : ell 96 = 64 := by decide
  rw [h4]
  simp only [Pn, h1, h2, h3]
  norm_num [choose_96_48', choose_47_31']

end U01C2
