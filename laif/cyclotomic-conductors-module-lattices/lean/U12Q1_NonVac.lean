import Mathlib
import U12Q1_Main
/-! Non-vacuity of the numerical part: numbers for `n = 2` and `n = 16`, an instance of the
hypotheses, and cases where the conclusions fail when a constant or a hypothesis is changed. -/

namespace U12Q1
open Matrix Finset Real

/-- Numbers for `n = 2`: one dilation, the product bound, and the counting inequality. -/
theorem numbers_n2 :
    (3 * (0.15 / 2 : ℝ) ^ 2 ≤ 0.07 / 2 ^ 2) ∧
    ((1 + 0.07 / (2 : ℝ) ^ 2) ^ (3 * 2 ^ 2) ≤ 1.2 ^ 2) ∧
    (2 * hC 2 * Real.sqrt (2 : ℕ) = 8) ∧
    ((2 : ℝ) * Real.log 8 ≤ 2 * 2 ^ 2 * Real.log 1.97) ∧
    (2 * 2 ^ 2 + 1 ≤ 3 * 2 ^ 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · have h : hC 2 = 2 * Real.sqrt 2 := by
      unfold hC
      rw [show (((2 : ℕ) : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h]
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    nlinarith
  · have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := log_two_le
    have := log_197_ge
    rw [h8]; nlinarith

/-- Numbers for `n = 16`. -/
theorem numbers_n16 :
    (3 * (0.15 / 16 : ℝ) ^ 2 ≤ 0.07 / 16 ^ 2) ∧
    (16 * Real.log (2 * hC 16 * Real.sqrt (16 : ℕ)) = 184 * Real.log 2) ∧
    ((184 : ℝ) * Real.log 2 ≤ 2 * 16 ^ 2 * Real.log 1.97) ∧
    (2 * 16 ^ 2 + 1 ≤ 3 * 16 ^ 2) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · rw [log_two_h_sqrt 16 (by norm_num)]
    have h16 : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
      rw [show (((16 : ℕ)) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [h16]; push_cast; ring
  · have := log_two_le
    have := log_197_ge
    nlinarith

/-- The factor `1.2` replaced by `1.02`: the bound of the product fails already for `n = 2`,
`J = 12`: `(1 + 0.07/4)^12 > 1.02²`. -/
theorem product_fails_with_102 : ¬ ((1 + 0.07 / (2 : ℝ) ^ 2) ^ (3 * 2 ^ 2) ≤ 1.02 ^ 2) := by
  norm_num

/-- The same for every `n ≥ 1`: `(1 + 0.07/n²)^{3 n²} ≥ 1.21 > 1.02²`. -/
theorem product_fails_with_102_all (n : ℕ) (hn : 1 ≤ n) :
    ¬ ((1 + 0.07 / (n : ℝ) ^ 2) ^ (3 * n ^ 2) ≤ 1.02 ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (-2 : ℝ) ≤ 0.07 / (n : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ 0.07 / (n : ℝ) ^ 2 := by positivity
    linarith
  have h := one_add_mul_le_pow hx (3 * n ^ 2)
  have e : ((3 * n ^ 2 : ℕ) : ℝ) * (0.07 / (n : ℝ) ^ 2) = 0.21 := by
    push_cast; field_simp; norm_num
  rw [e] at h
  intro hc
  nlinarith

/-- The constant `1.97` replaced by `1.2`: the counting inequality fails for `n = 2`:
`2 log 8 > 2 · 2² · log 1.2`. -/
theorem count_fails_with_12_n2 : ¬ ((2 : ℝ) * Real.log 8 ≤ 2 * 2 ^ 2 * Real.log 1.2) := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have h12 : Real.log 1.2 ≤ 1.2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [h8]; intro h; nlinarith

/-- The same for `n = 16`: `184 log 2 > 2 · 16² · log 1.2`. -/
theorem count_fails_with_12_n16 : ¬ ((184 : ℝ) * Real.log 2 ≤ 2 * 16 ^ 2 * Real.log 1.2) := by
  have h2 := Real.log_two_gt_d9
  have h12 : Real.log 1.2 ≤ 1.2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  intro h; nlinarith

/-- Instance of the hypotheses of one dilation: the rotation by a right angle in the first plane of
`ℝ⁴` fixing the second plane, `a = e₀`, and the invariant set `W` of vectors of the second plane:
all hypotheses hold, `W` has a nonzero vector, and the bound of one dilation follows. -/
theorem dilation_instance :
    ∃ (ζ : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) (W : Set (Fin 4 → ℝ)),
      ζᵀ * ζ = 1 ∧ ζ ^ 4 = 1 ∧ a ≠ 0 ∧ (∀ w ∈ W, ζ *ᵥ w ∈ W) ∧
      (∀ w ∈ W, (a ⬝ᵥ w) ^ 2 ≤ (0.15 / (4 : ℝ)) ^ 2 * CycF.nsq a * CycF.nsq w) ∧
      (∃ w ∈ W, w ≠ 0) ∧
      (∀ w ∈ W, CycF.nsq (CycF.Dil 4 ζ a *ᵥ w) ≤ (1 + 0.07 / (4 : ℝ) ^ 2) * CycF.nsq w) := by
  let ζ : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let a : Fin 4 → ℝ := ![1, 0, 0, 0]
  let W : Set (Fin 4 → ℝ) := {w | w 0 = 0 ∧ w 1 = 0}
  have hζ : ζᵀ * ζ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ζ, Matrix.mul_apply, Fin.sum_univ_four]
  have hpow : ζ ^ 4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ζ, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have ha : a ≠ 0 := by intro h; have := congrFun h 0; simp [a] at this
  have hW : ∀ w ∈ W, ζ *ᵥ w ∈ W := by
    rintro w ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;>
      simp [ζ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1]
  have hNO : ∀ w ∈ W, (a ⬝ᵥ w) ^ 2 ≤ (0.15 / (4 : ℝ)) ^ 2 * CycF.nsq a * CycF.nsq w := by
    rintro w ⟨h0, h1⟩
    have : a ⬝ᵥ w = 0 := by simp [a, dotProduct, Fin.sum_univ_four, h0]
    rw [this]
    have h2 : 0 ≤ CycF.nsq w := by unfold CycF.nsq; exact dot_self_nonneg' w
    have h3 : 0 ≤ CycF.nsq a := by unfold CycF.nsq; exact dot_self_nonneg' a
    have := mul_nonneg (mul_nonneg (sq_nonneg (0.15 / (4 : ℝ))) h3) h2
    simpa using this
  refine ⟨ζ, a, W, hζ, hpow, ha, hW, hNO, ⟨![0, 0, 1, 0], by simp [W], ?_⟩, ?_⟩
  · intro h; have := congrFun h 2; simp at this
  · intro w hw
    have h1 := (CycF.lemma23 (c := 4) hζ hpow (by norm_num) ha).2.2.2.2 W (0.15 / 4) hW hNO w hw
    have h2 : 0 ≤ CycF.nsq w := by unfold CycF.nsq; exact dot_self_nonneg' w
    have h3 := one_add_three_theta_sq_le 4 (by norm_num)
    push_cast at h3
    nlinarith

/-- Dropping the near-orthogonality hypothesis: for the rotation by a right angle of the plane and
`a = e₀`, the dilation along `a` multiplies `‖a‖²` by `9/4`, which exceeds `1 + 0.07/2²`. -/
theorem dilation_fails_without_orthogonality :
    ∃ (ζ : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ), ζᵀ * ζ = 1 ∧ ζ ^ 4 = 1 ∧ a ≠ 0 ∧
      ¬ (CycF.nsq (CycF.Dil 4 ζ a *ᵥ a) ≤ (1 + 0.07 / (2 : ℝ) ^ 2) * CycF.nsq a) := by
  obtain ⟨ζ, a, h1, h2, h3, h4⟩ := CycF.lemma23_nonvacuous
  refine ⟨ζ, a, h1, h2, h3, ?_⟩
  have hp := CycF.nsq_pos h3
  rw [h4]; intro h; nlinarith

/-- Instance of the counting hypotheses for `n = 2`, `n₁ = 2`, `r₀ = 1`, no events:
all hypotheses hold and `J = 0 ≤ 8`. -/
theorem count_instance : nDil ([] : List Ev) ≤ 2 * 2 ^ 2 ∧ 2 * 2 ^ 2 + 1 ≤ 3 * 2 ^ 2 := by
  refine run_count (n := 2) (n₁ := 2) (r₀ := 1) (d := 1) (D₁ := 1) (DLs := 1) (DΛ := 1)
    le_rfl (by norm_num) le_rfl one_pos one_pos one_pos zero_le_one [] trivial (by simp [nCut])
    (by norm_num) ?_ ?_
  · unfold Lemma22Quotient
    simp only [detAfter, one_mul]
    have : (1 : ℝ) ≤ hC 2 * 1 := by
      have := hC_pos 2
      unfold hC; rw [mul_one]; exact Real.one_le_rpow (by norm_num) (by norm_num)
    exact one_le_pow₀ this
  · unfold Lemma37bLower
    have h : (1 : ℝ) / Real.sqrt (2 : ℕ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have h0 : 0 ≤ (1 : ℝ) / Real.sqrt (2 : ℕ) := by positivity
    calc (1 : ℝ) * (1 / Real.sqrt (2 : ℕ)) ^ (2 - 1) ≤ 1 := by
          simpa using h
      _ ≤ 1 := le_rfl

end U12Q1
