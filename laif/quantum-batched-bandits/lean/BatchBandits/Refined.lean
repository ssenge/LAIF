import BatchBandits.Steps

/-!
# Steps of the fidelity lower bound and of the r-round elimination for linear bandits

Lower bound `Ω(K^{1−1/r} T^{1/r}/r^{3/2})`: the choice of the planted arm with thresholds `2S/K` and
`4P/K`, the composition of overlap angles over rounds, the step from a fidelity bound to the
probability of an event, and the final arithmetic.

Upper bound for linear bandits: the call budget of the geometric grid `s_j = A x^j` with
`x = (T/A)^{1/r} ≥ 2`, the cost of one round, and the total regret bound `4 r A x + r`.
-/

namespace BatchBanditsRefined

open Finset Real

/-- Markov counting with threshold `2S/K`: at most half of the indices exceed it. -/
theorem card_bad_le_two {ι : Type*} (s : Finset ι) (w : ι → ℝ) (S : ℝ) (hs : 0 < s.card)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hS : ∑ a ∈ s, w a ≤ S) :
    2 * ((s.filter (fun a => 2 * S / s.card < w a)).card : ℝ) ≤ s.card := by
  have hK : (0 : ℝ) < s.card := by exact_mod_cast hs
  rcases le_or_gt S 0 with h0 | h0
  · have : s.filter (fun a => 2 * S / s.card < w a) = ∅ := by
      refine filter_eq_empty_iff.2 fun a ha => not_lt.2 ?_
      have h1 : w a ≤ 0 := (single_le_sum hw ha).trans (hS.trans h0)
      have h2 : 2 * S / s.card ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
      have h3 : 0 ≤ S := (sum_nonneg hw).trans hS
      have h4 : S = 0 := le_antisymm h0 h3
      rw [h4] at h2 ⊢; simp; linarith
    rw [this]; simp
  · have h := BatchBandits.card_mul_le s w (2 * S / s.card) hw
    have hpos : 0 < 2 * S / s.card := by positivity
    have : ((s.filter (fun a => 2 * S / s.card < w a)).card : ℝ) * (2 * S / s.card) ≤ S :=
      h.trans hS
    rw [mul_div_assoc'] at this
    rw [div_le_iff₀ hK] at this
    nlinarith

/-- The planted arm: if the counts sum to at most `S` and the probabilities to at most `P`, some
arm has count at most `2S/K` and probability at most `4P/K`. -/
theorem exists_good_arm_two {K : ℕ} (hK : 0 < K) (x y : Fin K → ℝ) (S P : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) (hxS : ∑ a, x a ≤ S) (hyP : ∑ a, y a ≤ P) :
    ∃ a, x a ≤ 2 * S / K ∧ y a ≤ 4 * P / K := by
  by_contra hcon
  push_neg at hcon
  have hc : (univ : Finset (Fin K)).card = K := card_fin K
  have hx' := card_bad_le_two univ x S (by simpa [hc] using hK) (fun a _ => hx a) hxS
  have hy' := BatchBandits.card_bad_le univ y P (by simpa [hc] using hK) (fun a _ => hy a) hyP
  rw [hc] at hx' hy'
  have hcover : (univ : Finset (Fin K)) ⊆ univ.filter (fun a => 2 * S / K < x a) ∪
      univ.filter (fun a => 4 * P / K < y a) := by
    intro a _
    by_cases h : x a ≤ 2 * S / K
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ a, hcon a h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ a, not_le.1 h⟩)
  have hcard := (card_le_card hcover).trans (card_union_le _ _)
  rw [hc] at hcard
  have hcR : (K : ℝ) ≤ ((univ.filter (fun a => 2 * S / K < x a)).card : ℝ) +
      ((univ.filter (fun a => 4 * P / K < y a)).card : ℝ) := by exact_mod_cast hcard
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  linarith

/-- The planted arm for `0 ≤ Δ ≤ 1/4`: `sin²(π/4 + δ) = 1/2 + Δ` for `δ = arcsin(2Δ)/2`, and
`δ ≤ 1.05 Δ`. -/
theorem angle_shift_wide {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 4) :
    Real.sin (Real.pi / 4 + Real.arcsin (2 * Δ) / 2) ^ 2 = 1 / 2 + Δ ∧
      Real.arcsin (2 * Δ) / 2 ≤ 1.05 * Δ := by
  refine ⟨?_, (BestArmOne.offset_bounds h0 h1).2⟩
  have h2 : Real.sin (Real.arcsin (2 * Δ)) = 2 * Δ :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hsq : Real.sin (Real.pi / 4 + Real.arcsin (2 * Δ) / 2) ^ 2 =
      (1 - Real.cos (2 * (Real.pi / 4 + Real.arcsin (2 * Δ) / 2))) / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [hsq, show 2 * (Real.pi / 4 + Real.arcsin (2 * Δ) / 2) = Real.arcsin (2 * Δ) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, h2]
  ring

/-- Overlap angles compose over rounds: `cos (a + b) ≤ cos a · cos b` for `a, b ≥ 0` with
`a + b ≤ π/2`. -/
theorem cos_add_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ π / 2) :
    Real.cos (a + b) ≤ Real.cos a * Real.cos b := by
  rw [Real.cos_add]
  have h1 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have h2 : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos])
  nlinarith [mul_nonneg h1 h2]

/-- From angles to probabilities: if `|α − β| ≤ γ` then `sin α − γ ≤ sin β`, so the square root of
the probability of an event drops by at most the overlap angle. -/
theorem sin_drop {α β γ : ℝ} (h : |α - β| ≤ γ) : Real.sin α - γ ≤ Real.sin β := by
  have := Real.abs_sin_sub_sin_le α β
  have h2 : Real.sin α - Real.sin β ≤ |Real.sin α - Real.sin β| := le_abs_self _
  linarith

/-- Coarse graining to one event: for `p = sin² α` and `p' = sin² β` with `α, β ∈ [0, π/2]`,
`√(p p') + √((1 − p)(1 − p')) = cos (α − β)`. -/
theorem binary_affinity {α β : ℝ} (ha0 : 0 ≤ α) (ha1 : α ≤ π / 2) (hb0 : 0 ≤ β) (hb1 : β ≤ π / 2) :
    √(Real.sin α ^ 2 * Real.sin β ^ 2) + √((1 - Real.sin α ^ 2) * (1 - Real.sin β ^ 2)) =
      Real.cos (α - β) := by
  have sa : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have sb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
  have ca : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha1⟩
  have cb : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb1⟩
  rw [show 1 - Real.sin α ^ 2 = Real.cos α ^ 2 by rw [← Real.cos_sq_add_sin_sq α]; ring,
    show 1 - Real.sin β ^ 2 = Real.cos β ^ 2 by rw [← Real.cos_sq_add_sin_sq β]; ring,
    ← mul_pow, ← mul_pow, Real.sqrt_sq (mul_nonneg sa sb), Real.sqrt_sq (mul_nonneg ca cb),
    Real.cos_sub]
  ring

/-- Final arithmetic of the lower bound. With `K ≥ 64`, `x ≥ 2`, the event probability
`p ≥ (0.63 − 4/K)/r` and `c = 0.37 √p_0/6.3` for `p_0 = (0.63 − 4/K)/r`, the regret
`c K (x − 1)/2 · (4/9) p_0` is at least `K x/(365 r^{3/2})`. -/
theorem regret_arith_fid {r K x : ℝ} (hr : 1 ≤ r) (hK : 64 ≤ K) (hx : 2 ≤ x) :
    K * x / (365 * (r * √r)) ≤
      0.37 * √((0.63 - 4 / K) / r) / 6.3 * K * (x - 1) / 2 * (4 / 9) * ((0.63 - 4 / K) / r) := by
  have hr0 : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have hx0 : 0 < x := by linarith
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have hrs : 0 < r * √r := mul_pos hr0 hsr
  have h4K : 4 / K ≤ 0.0625 := by rw [div_le_iff₀ hK0]; linarith
  set p0 := (0.63 - 4 / K) / r with hp0
  have hp0l : 0.5675 / r ≤ p0 := by
    rw [hp0]; exact div_le_div_of_nonneg_right (by linarith) hr0.le
  have hp0nn : 0 ≤ p0 := le_trans (div_nonneg (by norm_num) hr0.le) hp0l
  have hsq : 0.75 / √r ≤ √p0 := by
    rw [div_le_iff₀ hsr, ← Real.sqrt_mul hp0nn]
    calc (0.75 : ℝ) = √(0.5625) := by
            rw [show (0.5625 : ℝ) = 0.75 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √(p0 * r) := Real.sqrt_le_sqrt (by
            have := mul_le_mul_of_nonneg_right hp0l hr0.le
            rw [div_mul_cancel₀ _ hr0.ne'] at this; linarith)
  have hprod : 0.75 / √r * (0.5675 / r) ≤ √p0 * p0 :=
    mul_le_mul hsq hp0l (div_nonneg (by norm_num) hr0.le) (Real.sqrt_nonneg _)
  have he : 0.75 / √r * (0.5675 / r) = 0.75 * 0.5675 / (r * √r) := by
    rw [div_mul_div_comm, mul_comm (√r) r]
  rw [he] at hprod
  have hxm : x / 2 ≤ x - 1 := by linarith
  have hcK : 0 ≤ 0.37 / 6.3 * (4 / 9) / 2 * K := mul_nonneg (by norm_num) hK0.le
  have hKx : 0 < K * x := mul_pos hK0 hx0
  have key : K * x / (365 * (r * √r)) ≤
      0.37 / 6.3 * (4 / 9) / 2 * K * (x / 2) * (0.75 * 0.5675 / (r * √r)) := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hrs)]
    have hh : 0.37 / 6.3 * (4 / 9) / 2 * K * (x / 2) * (0.75 * 0.5675 / (r * √r)) *
        (365 * (r * √r)) = 0.37 / 6.3 * (4 / 9) / 2 * (0.75 * 0.5675) * 365 / 2 * (K * x) := by
      field_simp
    rw [hh]
    nlinarith
  calc K * x / (365 * (r * √r)) ≤
        0.37 / 6.3 * (4 / 9) / 2 * K * (x / 2) * (0.75 * 0.5675 / (r * √r)) := key
    _ ≤ 0.37 / 6.3 * (4 / 9) / 2 * K * (x - 1) * (√p0 * p0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxm hcK) hprod
          (div_nonneg (by norm_num) hrs.le) (mul_nonneg hcK (by linarith))
    _ = _ := by ring

/-- Content: the arm condition of `exists_good_arm_two` can fail. With `K = 4` and counts
`(4, 0, 0, 0)` summing to `S = 4`, arm 0 has count `4 > 2S/K = 2`. -/
theorem exists_good_arm_two_content :
    ¬ ((![4, 0, 0, 0] : Fin 4 → ℝ) 0 ≤ 2 * 4 / (4 : ℕ)) := by
  simp; norm_num

/-- Content: the bound of `regret_arith_fid` is positive, for `r = 1`, `K = 64`, `x = 2`. -/
theorem regret_arith_fid_content : (0 : ℝ) < 64 * 2 / (365 * (1 * √1)) := by
  simp

/-- Theorem 5, the quadratic step: if `R (D + R) ≥ K` with `D > 0` and `R, K ≥ 0`, then
`R ≥ min (√(K/2)) (K/(2D))`. -/
theorem cap_quadratic {R D K : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (hK : 0 ≤ K)
    (h : K ≤ R * (D + R)) : min (√(K / 2)) (K / (2 * D)) ≤ R := by
  rcases le_or_gt D R with hDR | hDR
  · refine min_le_of_left_le ?_
    calc √(K / 2) ≤ √(R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = R := Real.sqrt_sq hR
  · refine min_le_of_right_le ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Theorem 5, the exponent: `D · √((T/D)^{1/r}) = D^{1 − 1/(2r)} T^{1/(2r)}` for `D, T > 0`. -/
theorem cap_exponent {D T r : ℝ} (hD : 0 < D) (hT : 0 < T) :
    D * √((T / D) ^ (1 / r)) = D ^ (1 - 1 / (2 * r)) * T ^ (1 / (2 * r)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hT hD).le, Real.div_rpow hT.le hD.le,
    Real.rpow_sub hD, Real.rpow_one]
  have h1 : 1 / r * (1 / 2) = 1 / (2 * r) := by ring
  rw [h1]
  field_simp

/-- Content: the hypothesis of `cap_quadratic` can fail, so the step is not automatic: with
`D = 1`, `K = 8` and `R = 1`, `R (D + R) = 2 < 8`. -/
theorem cap_quadratic_content : ¬ ((8 : ℝ) ≤ 1 * (1 + 1)) := by norm_num

/-- Theorem 5, last step: if `R (D + R) ≥ κ R*² / (2 r³)` with `0 < D ≤ R*`, `0 < κ ≤ 1` and `r ≥ 1`,
then `R ≥ κ R* / (4 r³)`. -/
theorem cap_rate {R D Rs κ r : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (hDR : D ≤ Rs) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hr : 1 ≤ r) (h : κ * Rs ^ 2 / (2 * r ^ 3) ≤ R * (D + R)) :
    κ * Rs / (4 * r ^ 3) ≤ R := by
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have hr3p : 0 < r ^ 3 := by linarith
  have hRs : 0 < Rs := by linarith
  set m := κ * Rs / (4 * r ^ 3) with hm
  have hm0 : 0 < m := by positivity
  have hmRs : m ≤ Rs := by
    rw [hm, div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right hκ1 hRs.le]
  have hkey : κ * Rs ^ 2 / (2 * r ^ 3) = 2 * m * Rs := by rw [hm]; field_simp; ring
  by_contra hlt
  push_neg at hlt
  have h1 : R * (D + R) < m * (D + m) := by nlinarith
  have h2 : m * (D + m) ≤ 2 * m * Rs := by nlinarith
  linarith

/-- Theorem 5, the grid: `(D (T/D)^{1/n})^n = D^n (T/D)` for `D, T > 0` and `n > 0`, so the last grid point
`R*^{2r−1} / D^{2r−2}` equals `T` for `n = 2r − 1`. -/
theorem cap_grid_end {D T n : ℝ} (hD : 0 < D) (hT : 0 < T) (hn : 0 < n) :
    (D * (T / D) ^ (1 / n)) ^ n = D ^ n * (T / D) := by
  rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul (div_pos hT hD).le,
    one_div_mul_cancel hn.ne', Real.rpow_one]

/-- Content: `cap_rate` is not automatic: with `D = R* = κ = r = 1` and `R = 0` its hypothesis fails. -/
theorem cap_rate_content : ¬ ((1 : ℝ) * 1 ^ 2 / (2 * 1 ^ 3) ≤ 0 * (1 + 0)) := by norm_num

/-- Rounds `1, …, r − 1` fit into the horizon `T = A x^r`: their budgets `A x^j` sum to at most
`A x^r`, for `x ≥ 2`. -/
theorem budget_fits {A x : ℝ} (hA : 0 ≤ A) (hx : 2 ≤ x) (r : ℕ) :
    ∑ j ∈ Ico 1 r, A * x ^ j ≤ A * x ^ r := by
  induction r with
  | zero => simp [hA]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_add, Finset.Ico_self, Finset.sum_empty, pow_one]
      exact mul_nonneg hA (by linarith)
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), pow_succ]
      have hxn : 0 ≤ A * x ^ n := mul_nonneg hA (pow_nonneg (by linarith) n)
      nlinarith [mul_nonneg hxn (by linarith : (0 : ℝ) ≤ x - 2)]

/-- Cost of round `j ≥ 2`: `s_j` calls with gap at most `4 ε_{j−1}`, where `ε_{j−1} = A/s_{j−1}`,
cost `4 A x`. -/
theorem round_cost {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (j : ℕ) :
    A * x ^ (j + 1) * (4 * (A / (A * x ^ j))) = 4 * A * x := by
  have : (0 : ℝ) < x ^ j := pow_pos hx j
  field_simp
  ring

/-- Total regret: round 1 costs at most `A x`, each of the rounds `2, …, r` at most `4 A x`, and
the failure event at most `r`; the sum is at most `4 r A x + r`. -/
theorem regret_total {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    A * x + ((r : ℝ) - 1) * (4 * A * x) + r ≤ 4 * r * A * x + r := by
  have hAx : 0 ≤ A * x := mul_nonneg hA hx
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-- Content: the condition `x ≥ 2` of `budget_fits` is needed. With `A = 1`, `x = 1` and `r = 3`
the budgets of rounds 1 and 2 sum to `2 > 1 = A x^r`. -/
theorem budget_fits_content :
    ¬ (∑ j ∈ Ico 1 3, (1 : ℝ) * 1 ^ j ≤ 1 * 1 ^ 3) := by
  simp

/-- Content: the bound of `regret_total` is below the trivial bound `T = A x^r`. With `A = 1`,
`x = 16` and `r = 2` it gives `130 < 256 = T`. -/
theorem regret_total_content :
    4 * ((2 : ℕ) : ℝ) * 1 * 16 + ((2 : ℕ) : ℝ) < 1 * 16 ^ 2 := by
  norm_num

end BatchBanditsRefined
