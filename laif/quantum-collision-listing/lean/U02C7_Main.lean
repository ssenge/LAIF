import U02C7_Kernel

/-!
# Phase-estimation level bounds, main Fejer theorem, non-vacuity, and failing cases

Bounds on one level of the phase-estimation search at precision `2^{-i}` and marked fraction
`ε ∈ (0, 1/2]` with `θ = arcsin (√ε) ∈ (0, π / 4]` and `(1 / 2)^i < θ / 4` [8, Theorem 11 and
Theorem 12]:

* Zero-outcome probability bound:
  `P0 = ‖amp ω (2^i) 0‖² ≤ 1 / (2^i sin θ)² ≤ θ² / (16 sin² θ)` and `P0 ≤ 36 / 529 ≤ 7 / 100`.
* Cross-branch overlap bound:
  `‖c‖ ≤ 1 / (2^i sin(2 θ)) ≤ 3 / 20`.
* Main bound (`fejer_ok : I_Fejer`):
  `levelNone ε i ≤ 2 / 3 - 1 / 20` (`37 / 60`), equivalently `levelFound ε i ≥ 1 / 3 + 1 / 20`.
* Sharpness relative to `2 / 3 - 1 / 10`:
  `levelNone (3 / 8) 3 = 2460319 / 4194304 > 2 / 3 - 1 / 10`, proving `¬ I_Fejer_bound (2 / 3 - 1 / 10)`.
* Non-vacuity instances: `(ε, i) = (1 / 2, 3)` (`levelNone = 1 / 2`) and `(ε, i) = (1 / 100, 6)`.
* Failing cases: precision hypothesis dropped at `(1 / 100, 1)` (`levelNone = 9901 / 10000 > 2 / 3`),
  and range hypothesis dropped at `ε = 1` (`levelNone 1 i = 1 > 2 / 3`).
-/

namespace U02C7

open Finset

/-- For `0 < ε ≤ 1 / 2`, the angle `θ = arcsin (√ε)` lies in `(0, π / 4]`. -/
theorem theta_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < Real.arcsin (Real.sqrt ε) ∧ Real.arcsin (Real.sqrt ε) ≤ Real.pi / 4 := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le : Real.sqrt ε ≤ Real.sqrt 2 / 2 := by
    have h12 : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    rw [← h12]
    exact Real.sqrt_le_sqrt hε1
  have hsq_le_one : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  refine ⟨Real.arcsin_pos.mpr hsq_pos, ?_⟩
  rw [Real.arcsin_le_iff_le_sin ⟨by linarith, hsq_le_one⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_four]
  exact hsq_le

/-- The precision hypothesis `(1 / 2)^i < θ / 4` is equivalent to `4 < 2^i · θ`. -/
theorem mul_theta_gt_four {θ : ℝ} {i : ℕ} (hi : (1 / 2 : ℝ) ^ i < θ / 4) :
    4 < (2 ^ i : ℝ) * θ := by
  have hpow : (1 / 2 : ℝ) ^ i = 1 / (2 ^ i : ℝ) := by rw [one_div_pow]
  rw [hpow, div_lt_div_iff₀ (by positivity) (by norm_num)] at hi
  rw [mul_comm] at hi
  linarith

/-- For `0 < θ ≤ π / 4` and `(1 / 2)^i < θ / 4`, the register size satisfies `8 ≤ 2^i`. -/
theorem pow_two_ge_eight {θ : ℝ} {i : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 4)
    (hi : (1 / 2 : ℝ) ^ i < θ / 4) : 8 ≤ 2 ^ i := by
  have h4 : 4 < (2 ^ i : ℝ) * θ := mul_theta_gt_four hi
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hgt5 : (5 : ℝ) < (2 ^ i : ℝ) := by
    have h1 : (2 ^ i : ℝ) * θ ≤ (2 ^ i : ℝ) * (Real.pi / 4) :=
      mul_le_mul_of_nonneg_left hθ1 (by positivity)
    have h2 : (2 ^ i : ℝ) * (Real.pi / 4) < (2 ^ i : ℝ) * (3.15 / 4) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have h5 : 5 < 2 ^ i := Nat.cast_lt (α := ℝ).mp (by push_cast; exact hgt5)
  have hi3 : 3 ≤ i := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hi3)

/-- Lower bound `23 / 6 ≤ 2^i sin θ` for `θ ∈ (0, π / 4]` and `(1 / 2)^i < θ / 4`. -/
theorem M_sin_theta_ge {θ : ℝ} {i : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 4)
    (hi : (1 / 2 : ℝ) ^ i < θ / 4) :
    23 / 6 ≤ (2 ^ i : ℝ) * Real.sin θ := by
  have h4 : 4 < (2 ^ i : ℝ) * θ := mul_theta_gt_four hi
  rcases le_or_gt θ (1 / 2) with hle | hgt
  · have hcube : θ - θ ^ 3 / 6 ≤ Real.sin θ := Real.sin_ge_sub_cube hθ0.le
    have hsq : θ ^ 2 ≤ 1 / 4 := by nlinarith
    have hlin : (23 / 24 : ℝ) * θ ≤ Real.sin θ := by
      have h3 : θ * θ ^ 2 ≤ θ * (1 / 4) := mul_le_mul_of_nonneg_left hsq hθ0.le
      have hpow : θ ^ 3 = θ * θ ^ 2 := by ring
      linarith
    have hmul : (23 / 24 : ℝ) * ((2 ^ i : ℝ) * θ) ≤ (2 ^ i : ℝ) * Real.sin θ := by
      have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ (2 ^ i : ℝ))
      linarith [show (2 ^ i : ℝ) * ((23 / 24 : ℝ) * θ) = (23 / 24 : ℝ) * ((2 ^ i : ℝ) * θ) by ring]
    linarith
  · have hM8 : (8 : ℝ) ≤ (2 ^ i : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (pow_two_ge_eight hθ0 hθ1 hi)
      push_cast at h
      exact h
    have hsin_mono : Real.sin (1 / 2 : ℝ) ≤ Real.sin θ :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hgt.le
    have hcube : (23 / 48 : ℝ) ≤ Real.sin (1 / 2 : ℝ) := by
      have := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    nlinarith

/-- Lower bound `20 / 3 ≤ 2^i sin(2 θ)` for `θ ∈ (0, π / 4]` and `(1 / 2)^i < θ / 4`. -/
theorem M_sin_two_theta_ge {θ : ℝ} {i : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 4)
    (hi : (1 / 2 : ℝ) ^ i < θ / 4) :
    20 / 3 ≤ (2 ^ i : ℝ) * Real.sin (2 * θ) := by
  have h4 : 4 < (2 ^ i : ℝ) * θ := mul_theta_gt_four hi
  rcases le_or_gt θ (1 / 2) with hle | hgt
  · have hcube : 2 * θ - (2 * θ) ^ 3 / 6 ≤ Real.sin (2 * θ) :=
      Real.sin_ge_sub_cube (by linarith)
    have hsq : (2 * θ) ^ 2 ≤ 1 := by nlinarith
    have hlin : (5 / 3 : ℝ) * θ ≤ Real.sin (2 * θ) := by
      have h3 : (2 * θ) * (2 * θ) ^ 2 ≤ (2 * θ) * 1 := mul_le_mul_of_nonneg_left hsq (by linarith)
      have hpow : (2 * θ) ^ 3 = (2 * θ) * (2 * θ) ^ 2 := by ring
      linarith
    have hmul : (5 / 3 : ℝ) * ((2 ^ i : ℝ) * θ) ≤ (2 ^ i : ℝ) * Real.sin (2 * θ) := by
      have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ (2 ^ i : ℝ))
      linarith [show (2 ^ i : ℝ) * ((5 / 3 : ℝ) * θ) = (5 / 3 : ℝ) * ((2 ^ i : ℝ) * θ) by ring]
    linarith
  · have hM8 : (8 : ℝ) ≤ (2 ^ i : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (pow_two_ge_eight hθ0 hθ1 hi)
      push_cast at h
      exact h
    have hsin_mono : Real.sin (1 : ℝ) ≤ Real.sin (2 * θ) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith)
    have hcube : (5 / 6 : ℝ) ≤ Real.sin (1 : ℝ) := by
      have := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    nlinarith

/-- Zero-outcome probability bound `‖amp ω (2^i) 0‖² ≤ 1 / (2^i sin θ)²` for `ε ∈ (0, 1/2]`. -/
theorem P0_le_inv_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (i : ℕ) :
    let θ := Real.arcsin (Real.sqrt ε)
    ‖amp (θ / Real.pi) (2 ^ i) 0‖ ^ 2 ≤ 1 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 := by
  intro θ
  have ⟨hθ0, hθ1⟩ := theta_mem hε0 hε1
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have harg : Real.pi * (θ / Real.pi - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ)) = θ := by
    simp only [Nat.cast_zero, zero_div, sub_zero]
    exact mul_div_cancel₀ θ Real.pi_ne_zero
  have hsin_ne : Real.sin (Real.pi * (θ / Real.pi - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ))) ≠ 0 := by
    rw [harg]; exact hsin_pos.ne'
  rw [amp_sq_of_sin_ne_zero (θ / Real.pi) (2 ^ i) 0 hsin_ne]
  have hargM : ((2 ^ i : ℕ) : ℝ) * Real.pi * (θ / Real.pi - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ)) =
      (2 ^ i : ℝ) * θ := by
    simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [Real.pi_ne_zero]
  rw [harg, hargM]
  have hden : (((2 ^ i : ℕ) : ℝ) ^ 2 * Real.sin θ ^ 2) = ((2 ^ i : ℝ) * Real.sin θ) ^ 2 := by
    push_cast; ring
  rw [hden]
  have hsin_sq_le : Real.sin ((2 ^ i : ℝ) * θ) ^ 2 ≤ 1 := by
    have h := Real.abs_sin_le_one ((2 ^ i : ℝ) * θ)
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin ((2 ^ i : ℝ) * θ))]
  exact div_le_div_of_nonneg_right hsin_sq_le (by positivity)

/-- Elementary comparison `1 / (2^i sin θ)² ≤ θ² / (16 sin² θ)` from `(1 / 2)^i < θ / 4`. -/
theorem inv_M_sin_sq_le_theta_sq {θ : ℝ} {i : ℕ} (_hθ0 : 0 < θ) (hsin : 0 < Real.sin θ)
    (hi : (1 / 2 : ℝ) ^ i < θ / 4) :
    1 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 ≤ θ ^ 2 / (16 * Real.sin θ ^ 2) := by
  have h4 : 4 < (2 ^ i : ℝ) * θ := mul_theta_gt_four hi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h16 : (16 : ℝ) ≤ ((2 ^ i : ℝ) * θ) ^ 2 := by nlinarith
  have hmul : (16 : ℝ) * Real.sin θ ^ 2 ≤ ((2 ^ i : ℝ) * θ) ^ 2 * Real.sin θ ^ 2 :=
    mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
  have heq : ((2 ^ i : ℝ) * θ) ^ 2 * Real.sin θ ^ 2 =
      θ ^ 2 * ((2 ^ i : ℝ) * Real.sin θ) ^ 2 := by ring
  linarith

/-- Numeric zero-outcome bound `‖amp ω (2^i) 0‖² ≤ 36 / 529` (in particular `≤ 7 / 100`). -/
theorem P0_le_num {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    let θ := Real.arcsin (Real.sqrt ε)
    ‖amp (θ / Real.pi) (2 ^ i) 0‖ ^ 2 ≤ 36 / 529 := by
  intro θ
  have ⟨hθ0, hθ1⟩ := theta_mem hε0 hε1
  have hge := M_sin_theta_ge hθ0 hθ1 hi
  have hpos : 0 < (2 ^ i : ℝ) * Real.sin θ := by linarith
  refine (P0_le_inv_sq hε0 hε1 i).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Numeric zero-outcome bound `‖amp ω (2^i) 0‖² ≤ 7 / 100`. -/
theorem P0_le_seven_hundredths {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    let θ := Real.arcsin (Real.sqrt ε)
    ‖amp (θ / Real.pi) (2 ^ i) 0‖ ^ 2 ≤ 7 / 100 := by
  intro θ
  exact (P0_le_num hε0 hε1 hi).trans (by norm_num)

/-- Overlap bound `‖∑_{y < 2^i} amp ω (2^i) y · conj (amp (1 - ω) (2^i) y)‖ ≤ 1 / (2^i sin(2 θ))`
for `ε ∈ (0, 1/2]`. -/
theorem overlap_le_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (i : ℕ) :
    let θ := Real.arcsin (Real.sqrt ε)
    let ω := θ / Real.pi
    ‖∑ y ∈ Finset.range (2 ^ i), amp ω (2 ^ i) y * starRingEnd ℂ (amp (1 - ω) (2 ^ i) y)‖ ≤
      1 / ((2 ^ i : ℝ) * Real.sin (2 * θ)) := by
  intro θ ω
  have hM : 0 < 2 ^ i := by positivity
  rw [amp_overlap_eq hM ω]
  have ⟨hθ0, hθ1⟩ := theta_mem hε0 hε1
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have harg : Real.pi * (2 * ω - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ)) = 2 * θ := by
    simp only [Nat.cast_zero, zero_div, sub_zero, ω]
    calc Real.pi * (2 * (θ / Real.pi)) = 2 * (Real.pi * (θ / Real.pi)) := by ring
      _ = 2 * θ := by rw [mul_div_cancel₀ θ Real.pi_ne_zero]
  have hsin_ne : Real.sin (Real.pi * (2 * ω - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ))) ≠ 0 := by
    rw [harg]; exact hsin2_pos.ne'
  rw [amp_eq_of_sin_ne_zero (2 * ω) (2 ^ i) 0 hsin_ne, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hargM : ((2 ^ i : ℕ) : ℝ) * Real.pi * (2 * ω - (0 : ℕ) / ((2 ^ i : ℕ) : ℝ)) =
      2 * (2 ^ i : ℝ) * θ := by
    simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_pow, Nat.cast_ofNat, ω]
    calc (2 ^ i : ℝ) * Real.pi * (2 * (θ / Real.pi))
        = 2 * (2 ^ i : ℝ) * (Real.pi * (θ / Real.pi)) := by ring
      _ = 2 * (2 ^ i : ℝ) * θ := by rw [mul_div_cancel₀ θ Real.pi_ne_zero]
  rw [harg, hargM]
  have hden_eq : ((2 ^ i : ℕ) : ℝ) * Real.sin (2 * θ) = (2 ^ i : ℝ) * Real.sin (2 * θ) := by
    push_cast; rfl
  have hden_pos : 0 < (2 ^ i : ℝ) * Real.sin (2 * θ) := mul_pos (by positivity) hsin2_pos
  rw [hden_eq, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le

/-- Numeric overlap bound `‖c‖ ≤ 3 / 20` (`= 1 / 8 + 1 / 40`). -/
theorem overlap_le_num {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    let θ := Real.arcsin (Real.sqrt ε)
    let ω := θ / Real.pi
    ‖∑ y ∈ Finset.range (2 ^ i), amp ω (2 ^ i) y * starRingEnd ℂ (amp (1 - ω) (2 ^ i) y)‖ ≤
      3 / 20 := by
  intro θ ω
  have ⟨hθ0, hθ1⟩ := theta_mem hε0 hε1
  have hge := M_sin_two_theta_ge hθ0 hθ1 hi
  have hpos : 0 < (2 ^ i : ℝ) * Real.sin (2 * θ) := by linarith
  refine (overlap_le_inv hε0 hε1 i).trans ?_
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- Uncoupled lower bound on `levelFound ε i`: `1 / 3 + 1 / 50 ≤ levelFound ε i`. -/
theorem levelFound_ge_uncoupled {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    1 / 3 + 1 / 50 ≤ levelFound ε i := by
  have hge := levelFound_ge_overlap_P0 ε i
  have hc := overlap_le_num hε0 hε1 hi
  have hp := P0_le_num hε0 hε1 hi
  dsimp only at hge hc hp
  linarith

/-- Coupled upper bound `levelNone ε i ≤ 2 / 3 - 1 / 20` (`37 / 60`) obtained by pairing
`sin(2 M θ) = 2 sin(M θ) cos(M θ)` in `Re(amp (2 ω) M 0)` with `sin²(M θ)` in
`(Im(amp ω M 0))²`. -/
theorem levelNone_le_coupled {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    levelNone ε i ≤ 2 / 3 - 1 / 20 := by
  set θ := Real.arcsin (Real.sqrt ε) with hθ_def
  set ω := θ / Real.pi with hω_def
  have ⟨hθ0, hθ1⟩ := theta_mem hε0 hε1
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hMsin : 23 / 6 ≤ (2 ^ i : ℝ) * Real.sin θ := M_sin_theta_ge hθ0 hθ1 hi
  have hMsin2 : 20 / 3 ≤ (2 ^ i : ℝ) * Real.sin (2 * θ) := M_sin_two_theta_ge hθ0 hθ1 hi
  have hpiω : Real.pi * ω = θ := mul_div_cancel₀ θ Real.pi_ne_zero
  have hpi2ω : Real.pi * (2 * ω) = 2 * θ := by
    rw [← mul_assoc, mul_comm Real.pi 2, mul_assoc, hpiω]
  have hre : (amp (2 * ω) (2 ^ i) 0).re =
      Real.sin (2 * ((2 ^ i : ℝ) * θ)) * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ)) /
        ((2 ^ i : ℝ) * Real.sin (2 * θ)) := by
    rw [amp_zero_re (2 * ω) (2 ^ i) (by rw [hpi2ω]; exact hsin2_pos.ne')]
    have h1 : ((2 ^ i : ℕ) : ℝ) * Real.pi * (2 * ω) = 2 * ((2 ^ i : ℝ) * θ) := by
      push_cast; rw [mul_assoc, hpi2ω]; ring
    have h2 : (((2 ^ i : ℕ) : ℝ) - 1) * Real.pi * (2 * ω) =
        2 * (((2 ^ i : ℝ) - 1) * θ) := by
      push_cast; rw [mul_assoc, hpi2ω]; ring
    rw [h1, h2, hpi2ω]
    push_cast
    rfl
  have him : (amp ω (2 ^ i) 0).im =
      Real.sin ((2 ^ i : ℝ) * θ) * Real.sin (((2 ^ i : ℝ) - 1) * θ) /
        ((2 ^ i : ℝ) * Real.sin θ) := by
    rw [amp_zero_im ω (2 ^ i) (by rw [hpiω]; exact hsin_pos.ne')]
    have h1 : ((2 ^ i : ℕ) : ℝ) * Real.pi * ω = (2 ^ i : ℝ) * θ := by
      push_cast; rw [mul_assoc, hpiω]
    have h2 : (((2 ^ i : ℕ) : ℝ) - 1) * Real.pi * ω = ((2 ^ i : ℝ) - 1) * θ := by
      push_cast; rw [mul_assoc, hpiω]
    rw [h1, h2, hpiω]
    push_cast
    rfl
  set s := Real.sin ((2 ^ i : ℝ) * θ)
  set c := Real.cos ((2 ^ i : ℝ) * θ)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hre_le : (amp (2 * ω) (2 ^ i) 0).re / 2 ≤ (3 / 20 : ℝ) * |s| * |c| := by
    rw [hre, Real.sin_two_mul]
    have hden_pos : 0 < (2 ^ i : ℝ) * Real.sin (2 * θ) := by positivity
    have hnum_le : 2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ)) ≤ 2 * |s| * |c| := by
      have h1 : 2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ)) ≤
          |2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ))| := le_abs_self _
      have h2 : |2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ))| =
          2 * |s| * |c| * |Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ))| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : 2 * |s| * |c| * |Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ))| ≤ 2 * |s| * |c| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      linarith
    have hdiv1 :
        2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ)) /
            ((2 ^ i : ℝ) * Real.sin (2 * θ)) / 2 ≤
          |s| * |c| / ((2 ^ i : ℝ) * Real.sin (2 * θ)) := by
      have : 2 * s * c * Real.cos (2 * (((2 ^ i : ℝ) - 1) * θ)) /
          ((2 ^ i : ℝ) * Real.sin (2 * θ)) / 2 ≤
        (2 * |s| * |c|) / ((2 ^ i : ℝ) * Real.sin (2 * θ)) / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum_le hden_pos.le) (by norm_num)
      linarith [show (2 * |s| * |c|) / ((2 ^ i : ℝ) * Real.sin (2 * θ)) / 2 =
          |s| * |c| / ((2 ^ i : ℝ) * Real.sin (2 * θ)) by ring]
    have hinv : 1 / ((2 ^ i : ℝ) * Real.sin (2 * θ)) ≤ 3 / 20 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    have hdiv2 : |s| * |c| / ((2 ^ i : ℝ) * Real.sin (2 * θ)) ≤ (3 / 20 : ℝ) * |s| * |c| := by
      calc |s| * |c| / ((2 ^ i : ℝ) * Real.sin (2 * θ))
          = (|s| * |c|) * (1 / ((2 ^ i : ℝ) * Real.sin (2 * θ))) := by ring
        _ ≤ (|s| * |c|) * (3 / 20 : ℝ) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (3 / 20 : ℝ) * |s| * |c| := by ring
    exact hdiv1.trans hdiv2
  have him_le : (amp ω (2 ^ i) 0).im ^ 2 ≤ (36 / 529 : ℝ) * s ^ 2 := by
    rw [him, div_pow, mul_pow]
    have hden_pos : 0 < ((2 ^ i : ℝ) * Real.sin θ) ^ 2 := by positivity
    have hsin_sq_le : Real.sin (((2 ^ i : ℝ) - 1) * θ) ^ 2 ≤ 1 := by
      have h := Real.abs_sin_le_one (((2 ^ i : ℝ) - 1) * θ)
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (((2 ^ i : ℝ) - 1) * θ))]
    have h1 : s ^ 2 * Real.sin (((2 ^ i : ℝ) - 1) * θ) ^ 2 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 ≤
        s ^ 2 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 := by
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s]) hden_pos.le
    have hinv : 1 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 ≤ 36 / 529 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    have h2 : s ^ 2 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2 ≤ (36 / 529 : ℝ) * s ^ 2 := by
      calc s ^ 2 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2
          = s ^ 2 * (1 / ((2 ^ i : ℝ) * Real.sin θ) ^ 2) := by ring
        _ ≤ s ^ 2 * (36 / 529 : ℝ) := mul_le_mul_of_nonneg_left hinv (sq_nonneg s)
        _ = (36 / 529 : ℝ) * s ^ 2 := by ring
    exact h1.trans h2
  have hclosed := levelNone_eq_closed ε i
  dsimp only at hclosed
  rw [hclosed, ← hθ_def, ← hω_def]
  have hquad : (3 / 20 : ℝ) * |s| * |c| + (36 / 529 : ℝ) * s ^ 2 ≤ 7 / 60 := by
    have h1 : 0 ≤ (9 * |s| - 14 * |c|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ s ^ 2 := sq_nonneg _
    have hid :
        7 / 60 * (|s| ^ 2 + |c| ^ 2) - ((3 / 20 : ℝ) * |s| * |c| + (36 / 529 : ℝ) * |s| ^ 2) =
          (9 * |s| - 14 * |c|) ^ 2 / 1680 + (71 / 177744 : ℝ) * |s| ^ 2 := by ring
    rw [sq_abs, sq_abs, hsc] at hid
    linarith
  linarith

/-- Coupled lower bound on `levelFound ε i`: `1 / 3 + 1 / 20 ≤ levelFound ε i`. -/
theorem levelFound_ge {ε : ℝ} {i : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4) :
    1 / 3 + 1 / 20 ≤ levelFound ε i := by
  have h := levelNone_le_coupled hε0 hε1 hi
  rw [levelNone_eq_one_sub_levelFound] at h
  linarith

/-- Main Fejer bound: `levelNone ε i ≤ 2 / 3 - 1 / 20` for all `0 < ε ≤ 1 / 2` and
`(1 / 2)^i < arcsin (√ε) / 4`. -/
theorem fejer_ok : I_Fejer := fun _ _ hε0 hε1 hi => levelNone_le_coupled hε0 hε1 hi

/-- Exact evaluation at `ε = 3 / 8` and `i = 3`:
`levelNone (3 / 8) 3 = 2460319 / 4194304`. -/
theorem levelNone_three_eighths_three :
    levelNone (3 / 8) 3 = 2460319 / 4194304 := by
  set θ := Real.arcsin (Real.sqrt (3 / 8 : ℝ)) with hθ_def
  set ω := θ / Real.pi with hω_def
  have hsq_le : Real.sqrt (3 / 8 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  have hsin_eq : Real.sin θ = Real.sqrt (3 / 8 : ℝ) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (3 / 8 : ℝ)]) hsq_le
  have hsin_sq : Real.sin θ ^ 2 = 3 / 8 := by
    rw [hsin_eq, Real.sq_sqrt (by norm_num)]
  have hcos_sq : Real.cos θ ^ 2 = 5 / 8 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have ⟨hθ0, hθ1⟩ := theta_mem (ε := 3 / 8) (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc2 : Real.cos (2 * θ) = 1 / 4 := by
    rw [Real.cos_two_mul, hcos_sq]; norm_num
  have hs2_sq : Real.sin (2 * θ) ^ 2 = 15 / 16 := by
    have := Real.sin_sq_add_cos_sq (2 * θ)
    rw [hc2] at this
    linarith
  have hc4 : Real.cos (4 * θ) = -7 / 8 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, hc2]; norm_num
  have hc8 : Real.cos (8 * θ) = 17 / 32 := by
    rw [show (8 : ℝ) * θ = 2 * (4 * θ) by ring, Real.cos_two_mul, hc4]; norm_num
  have hc16 : Real.cos (16 * θ) = -223 / 512 := by
    rw [show (16 : ℝ) * θ = 2 * (8 * θ) by ring, Real.cos_two_mul, hc8]; norm_num
  have hs4 : Real.sin (4 * θ) = (1 / 2 : ℝ) * Real.sin (2 * θ) := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, hc2]; ring
  have hs8 : Real.sin (8 * θ) = (-7 / 8 : ℝ) * Real.sin (2 * θ) := by
    rw [show (8 : ℝ) * θ = 2 * (4 * θ) by ring, Real.sin_two_mul, hs4, hc4]; ring
  have hs16 : Real.sin (16 * θ) = (-119 / 128 : ℝ) * Real.sin (2 * θ) := by
    rw [show (16 : ℝ) * θ = 2 * (8 * θ) by ring, Real.sin_two_mul, hs8, hc8]; ring
  have hc14 : Real.cos (14 * θ) = -251 / 256 := by
    rw [show (14 : ℝ) * θ = 16 * θ - 2 * θ by ring, Real.cos_sub, hc16, hc2, hs16]
    rw [mul_assoc, ← sq, hs2_sq]
    norm_num
  have hs7 : Real.sin (7 * θ) = (-13 / 8 : ℝ) * Real.sin θ := by
    rw [show (7 : ℝ) * θ = 8 * θ - θ by ring, Real.sin_sub, hs8, Real.sin_two_mul, hc8]
    have h1 : (-7 / 8 : ℝ) * (2 * Real.sin θ * Real.cos θ) * Real.cos θ =
        (-7 / 4 : ℝ) * Real.sin θ * Real.cos θ ^ 2 := by ring
    rw [h1, hcos_sq]
    ring
  have hpiω : Real.pi * ω = θ := mul_div_cancel₀ θ Real.pi_ne_zero
  have hpi2ω : Real.pi * (2 * ω) = 2 * θ := by
    rw [← mul_assoc, mul_comm Real.pi 2, mul_assoc, hpiω]
  have hre : (amp (2 * ω) (2 ^ 3) 0).re = 29869 / 262144 := by
    rw [amp_zero_re (2 * ω) (2 ^ 3) (by rw [hpi2ω]; exact hsin2_pos.ne')]
    have h1 : (((2 ^ 3 : ℕ) : ℝ) * Real.pi * (2 * ω)) = 16 * θ := by
      norm_num; rw [mul_assoc, hpi2ω]; ring
    have h2 : ((((2 ^ 3 : ℕ) : ℝ) - 1) * Real.pi * (2 * ω)) = 14 * θ := by
      norm_num; rw [mul_assoc, hpi2ω]; ring
    rw [h1, h2, hpi2ω, hs16, hc14]
    have h8 : ((2 ^ 3 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8]
    field_simp [hsin2_pos.ne']; ring
  have him_sq : (amp ω (2 ^ 3) 0).im ^ 2 = 124215 / 4194304 := by
    rw [amp_zero_im ω (2 ^ 3) (by rw [hpiω]; exact hsin_pos.ne')]
    have h1 : (((2 ^ 3 : ℕ) : ℝ) * Real.pi * ω) = 8 * θ := by
      norm_num; rw [mul_assoc, hpiω]
    have h2 : ((((2 ^ 3 : ℕ) : ℝ) - 1) * Real.pi * ω) = 7 * θ := by
      norm_num; rw [mul_assoc, hpiω]
    rw [h1, h2, hpiω, hs8, hs7]
    have h8 : ((2 ^ 3 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8]
    have hcancel :
        (-7 / 8 : ℝ) * Real.sin (2 * θ) * ((-13 / 8 : ℝ) * Real.sin θ) / (8 * Real.sin θ) =
          (91 / 512 : ℝ) * Real.sin (2 * θ) := by
      field_simp [hsin_pos.ne']; ring
    rw [hcancel, mul_pow, hs2_sq]
    norm_num
  have hclosed := levelNone_eq_closed (3 / 8) 3
  dsimp only at hclosed
  rw [hclosed, ← hθ_def, ← hω_def, hre, him_sq]
  norm_num

/-- The stricter bound `levelNone ε i ≤ 2 / 3 - 1 / 10` is false on the stated domain,
witnessed by `ε = 3 / 8` and `i = 3`. -/
theorem not_I_Fejer_tenth : ¬ I_Fejer_bound (2 / 3 - 1 / 10) := by
  intro h
  have hsq : (1 / 2 : ℝ) < Real.sqrt (3 / 8 : ℝ) := by
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsin_le : Real.sqrt (3 / 8 : ℝ) ≤ Real.arcsin (Real.sqrt (3 / 8 : ℝ)) := by
    have hθ_pos : 0 ≤ Real.arcsin (Real.sqrt (3 / 8 : ℝ)) :=
      (Real.arcsin_pos.mpr (by positivity)).le
    have := Real.sin_le hθ_pos
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (3 / 8 : ℝ)])
      (by rw [Real.sqrt_le_one]; norm_num)] at this
  have hi : (1 / 2 : ℝ) ^ 3 < Real.arcsin (Real.sqrt (3 / 8 : ℝ)) / 4 := by
    linarith
  have hle := h (3 / 8) 3 (by norm_num) (by norm_num) hi
  rw [levelNone_three_eighths_three] at hle
  norm_num at hle

/-- Exact evaluation at `ε = 1 / 2` and `i = 3`: `levelNone (1 / 2) 3 = 1 / 2`. -/
theorem levelNone_half_three : levelNone (1 / 2) 3 = 1 / 2 := by
  have harcsin : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) = Real.pi / 4 := by
    apply Real.arcsin_eq_of_sin_eq
    · rw [Real.sin_pi_div_four]
      symm
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hω : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) / Real.pi = 1 / 4 := by
    rw [harcsin]
    field_simp [Real.pi_ne_zero]
  have hre : (amp (2 * (1 / 4 : ℝ)) (2 ^ 3) 0).re = 0 := by
    have hsin_ne : Real.sin (Real.pi * (2 * (1 / 4 : ℝ))) ≠ 0 := by
      have : Real.pi * (2 * (1 / 4 : ℝ)) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]; norm_num
    rw [amp_zero_re (2 * (1 / 4 : ℝ)) (2 ^ 3) hsin_ne]
    have h4pi : ((2 ^ 3 : ℕ) : ℝ) * Real.pi * (2 * (1 / 4 : ℝ)) = ((4 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h4pi, Real.sin_int_mul_pi]
    simp
  have him : (amp (1 / 4 : ℝ) (2 ^ 3) 0).im = 0 := by
    have hsin_ne : Real.sin (Real.pi * (1 / 4 : ℝ)) ≠ 0 := by
      have : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
      rw [this, Real.sin_pi_div_four]
      positivity
    rw [amp_zero_im (1 / 4 : ℝ) (2 ^ 3) hsin_ne]
    have h2pi : ((2 ^ 3 : ℕ) : ℝ) * Real.pi * (1 / 4 : ℝ) = ((2 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h2pi, Real.sin_int_mul_pi]
    simp
  have hclosed := levelNone_eq_closed (1 / 2) 3
  dsimp only at hclosed
  rw [hclosed, hω, hre, him]
  norm_num

/-- Non-vacuity instance at `ε = 1 / 2`, `i = 3`: all hypotheses of `I_Fejer` hold and
`levelNone (1 / 2) 3 = 1 / 2 ≤ 2 / 3 - 1 / 10`. -/
theorem fejer_nonvac_half :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ^ 3 < Real.arcsin (Real.sqrt (1 / 2 : ℝ)) / 4 ∧
      levelNone (1 / 2) 3 ≤ 2 / 3 - 1 / 10 := by
  have harcsin : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) = Real.pi / 4 := by
    apply Real.arcsin_eq_of_sin_eq
    · rw [Real.sin_pi_div_four]
      symm
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨by norm_num, le_rfl, ?_, ?_⟩
  · rw [harcsin]
    linarith [Real.pi_gt_three]
  · rw [levelNone_half_three]
    norm_num

/-- Non-vacuity and numeric sanity instance at `ε = 1 / 100`, `i = 6`: all hypotheses of
`I_Fejer` hold and `levelNone (1 / 100) 6 ≤ 2 / 3 - 1 / 10`. -/
theorem fejer_nonvac_small :
    0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ^ 6 < Real.arcsin (Real.sqrt (1 / 100 : ℝ)) / 4 ∧
      levelNone (1 / 100) 6 ≤ 2 / 3 - 1 / 10 := by
  have hsq : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set θ := Real.arcsin (1 / 10 : ℝ) with hθ_def
  set ω := θ / Real.pi with hω_def
  have hθ_ge : (1 / 10 : ℝ) ≤ θ := by
    have hθ_nonneg : 0 ≤ θ := (Real.arcsin_pos.mpr (by norm_num)).le
    have := Real.sin_le hθ_nonneg
    rwa [hθ_def, Real.sin_arcsin (by norm_num) (by norm_num)] at this
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hsq, ← hθ_def]; linarith
  · have hsin_eq : Real.sin θ = 1 / 10 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_eq : Real.cos θ = Real.sqrt (99 / 100 : ℝ) := by
      rw [hθ_def, Real.cos_arcsin]
      congr 1
      norm_num
    have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos θ := by
      rw [hcos_eq]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hsin2_ge : (99 / 500 : ℝ) ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsin_eq]
      linarith
    have hsin2_pos : 0 < Real.sin (2 * θ) := by linarith
    have hre_le : (amp (2 * ω) (2 ^ 6) 0).re / 2 ≤ 125 / 3168 := by
      have hM : 0 < 2 ^ 6 := by positivity
      have hov := overlap_le_inv (ε := 1 / 100) (by norm_num) (by norm_num) 6
      dsimp only at hov
      rw [amp_overlap_eq hM, hsq, ← hθ_def, ← hω_def] at hov
      have hre_norm : (amp (2 * ω) (2 ^ 6) 0).re ≤ ‖amp (2 * ω) (2 ^ 6) 0‖ :=
        Complex.re_le_norm _
      have h1 : 1 / ((2 ^ 6 : ℝ) * Real.sin (2 * θ)) ≤ 125 / 1584 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hre_norm.trans (hov.trans h1)]
    have him_le : (amp ω (2 ^ 6) 0).im ^ 2 ≤ 25 / 1024 := by
      have hp0 := P0_le_inv_sq (ε := 1 / 100) (by norm_num) (by norm_num) 6
      dsimp only at hp0
      rw [hsq, ← hθ_def, ← hω_def, hsin_eq] at hp0
      have him_norm : (amp ω (2 ^ 6) 0).im ^ 2 ≤ ‖amp ω (2 ^ 6) 0‖ ^ 2 := by
        have hsqn := Complex.sq_norm_sub_sq_re (amp ω (2 ^ 6) 0)
        nlinarith [sq_nonneg (amp ω (2 ^ 6) 0).re]
      have hval : 1 / ((2 ^ 6 : ℝ) * (1 / 10 : ℝ)) ^ 2 = 25 / 1024 := by norm_num
      linarith [him_norm.trans hp0, hval]
    have hclosed := levelNone_eq_closed (1 / 100) 6
    dsimp only at hclosed
    rw [hclosed, hsq, ← hθ_def, ← hω_def]
    linarith

/-- Exact formula at `i = 1` (`M = 2`): `levelNone ε 1 = 1 - ε (1 - ε)` for `ε ∈ [0, 1]`. -/
theorem levelNone_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    levelNone ε 1 = 1 - ε * (1 - ε) := by
  set θ := Real.arcsin (Real.sqrt ε) with hθ_def
  set ω := θ / Real.pi with hω_def
  have hpiω : Real.pi * ω = θ := mul_div_cancel₀ θ Real.pi_ne_zero
  have herase : (Finset.range (2 ^ 1)).erase 0 = {1} := by decide
  unfold levelNone
  dsimp only
  rw [herase, Finset.sum_singleton]
  have hamp1 :
      amp ω (2 ^ 1) 1 - amp (1 - ω) (2 ^ 1) 1 =
        ((1 / 2 : ℝ) : ℂ) * (Complex.exp ((-(2 * θ) : ℝ) * Complex.I) -
          Complex.exp ((2 * θ : ℝ) * Complex.I)) := by
    unfold amp
    have hrange : Finset.range (2 ^ 1) = {0, 1} := by decide
    rw [hrange]
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, Nat.cast_one, mul_one, pow_one, Nat.cast_ofNat]
    have hpiωC : (Real.pi : ℂ) * (ω : ℂ) = (θ : ℂ) := by
      have h := congrArg Complex.ofReal hpiω
      push_cast at h
      exact h
    have he1 :
        Complex.exp (2 * Real.pi * Complex.I * ((ω : ℂ) - 1 / 2)) =
          -Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      have harg : 2 * Real.pi * Complex.I * ((ω : ℂ) - 1 / 2) =
          ((2 * θ : ℝ) : ℂ) * Complex.I + -(Real.pi * Complex.I) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * ((ω : ℂ) - 1 / 2)
            = 2 * ((Real.pi : ℂ) * (ω : ℂ)) * Complex.I + -(Real.pi * Complex.I) := by ring
          _ = ((2 * θ : ℝ) : ℂ) * Complex.I + -(Real.pi * Complex.I) := by
            rw [hpiωC]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    have he2 :
        Complex.exp (2 * Real.pi * Complex.I * (((1 - ω : ℝ) : ℂ) - 1 / 2)) =
          -Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
      have harg : 2 * Real.pi * Complex.I * (((1 - ω : ℝ) : ℂ) - 1 / 2) =
          ((-(2 * θ) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
        calc 2 * (Real.pi : ℂ) * Complex.I * (((1 - ω : ℝ) : ℂ) - 1 / 2)
            = -2 * ((Real.pi : ℂ) * (ω : ℂ)) * Complex.I + Real.pi * Complex.I := by
              push_cast; ring
          _ = ((-(2 * θ) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
              rw [hpiωC]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [he1, he2]
    push_cast
    ring
  rw [← hθ_def, ← hω_def, hamp1, Complex.sq_norm]
  have hnormSq :
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * (Complex.exp ((-(2 * θ) : ℝ) * Complex.I) -
        Complex.exp ((2 * θ : ℝ) * Complex.I))) = Real.sin (2 * θ) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hnormSq, Real.sin_two_mul]
  have hsq_le : Real.sqrt ε ≤ 1 := by rw [Real.sqrt_le_one]; exact hε1
  have hsin_eq : Real.sin θ = Real.sqrt ε :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsq_le
  have hsin_sq : Real.sin θ ^ 2 = ε := by rw [hsin_eq, Real.sq_sqrt hε0]
  have hcos_sq : Real.cos θ ^ 2 = 1 - ε := by linarith [Real.sin_sq_add_cos_sq θ]
  have h4 : (2 * Real.sin θ * Real.cos θ) ^ 2 / 4 = Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
  rw [h4, hsin_sq, hcos_sq]

/-- Failing case when the precision hypothesis is dropped: at `ε = 1 / 100` and `i = 1`,
`levelNone (1 / 100) 1 = 9901 / 10000 > 2 / 3`. -/
theorem failing_no_precision :
    levelNone (1 / 100) 1 = 9901 / 10000 ∧ 2 / 3 < levelNone (1 / 100) 1 := by
  have h := levelNone_one (ε := 1 / 100) (by norm_num) (by norm_num)
  constructor
  · linarith
  · linarith

/-- Degeneracy outside the range `ε ≤ 1 / 2`: at `ε = 1`, `ω = 1 / 2 = 1 - ω`, so
`levelNone 1 i = 1` for every `i`. -/
theorem levelNone_at_one (i : ℕ) : levelNone 1 i = 1 := by
  unfold levelNone
  have harcsin : Real.arcsin (Real.sqrt (1 : ℝ)) = Real.pi / 2 := by
    rw [Real.sqrt_one, Real.arcsin_one]
  have hω : Real.arcsin (Real.sqrt (1 : ℝ)) / Real.pi = 1 / 2 := by
    rw [harcsin]
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [hω]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12]
  simp

/-- Failing case when `ε ≤ 1 / 2` is dropped: at `ε = 1` and `i = 3`, the precision
hypothesis `(1 / 2)^3 < arcsin (√1) / 4` holds, yet `levelNone 1 3 = 1 > 2 / 3`. -/
theorem failing_out_of_range :
    0 < (1 : ℝ) ∧ (1 / 2 : ℝ) ^ 3 < Real.arcsin (Real.sqrt (1 : ℝ)) / 4 ∧
      levelNone 1 3 = 1 ∧ 2 / 3 < levelNone 1 3 := by
  have harcsin : Real.arcsin (Real.sqrt (1 : ℝ)) = Real.pi / 2 := by
    rw [Real.sqrt_one, Real.arcsin_one]
  refine ⟨by norm_num, ?_, levelNone_at_one 3, ?_⟩
  · rw [harcsin]; linarith [Real.pi_gt_three]
  · rw [levelNone_at_one 3]; norm_num

end U02C7
