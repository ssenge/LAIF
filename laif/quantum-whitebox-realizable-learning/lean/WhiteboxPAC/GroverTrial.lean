import Mathlib

/-!
# Success probability of a randomized amplitude-amplification trial

After `t` Grover iterations on a state whose marked part has weight `sin²θ`, a measurement finds a marked element
with probability `sin²((2t + 1)θ)`. A randomized trial with budget `B` uses `t` uniform in `{0, ..., B - 1}`, so it
succeeds with probability `trialProb B θ = (1/B) Σ_{t<B} sin²((2t + 1)θ)`.

* `trial_quarter`: `trialProb B θ ≥ 1/4` if `B sin 2θ ≥ 1` or `π/6 ≤ θ ≤ π/2`.
* `trial_le`: `trialProb B θ ≤ 4 B² sin²θ` for `0 ≤ θ ≤ π/2`.
-/

namespace GroverTrial

open Real Finset

/-- Success probability of a randomized trial with budget `B`. -/
noncomputable def trialProb (B : ℕ) (θ : ℝ) : ℝ := (∑ t ∈ range B, sin ((2 * t + 1) * θ) ^ 2) / B

theorem sum_cos (B : ℕ) (θ : ℝ) :
    2 * sin (2 * θ) * ∑ t ∈ range B, cos ((4 * t + 2) * θ) = sin (4 * B * θ) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, mul_add, ih]
    have h : 2 * sin (2 * θ) * cos ((4 * (B : ℝ) + 2) * θ) =
        sin ((4 * (B : ℝ) + 4) * θ) - sin (4 * B * θ) := by
      have e1 : (4 * (B : ℝ) + 4) * θ = (4 * B + 2) * θ + 2 * θ := by ring
      have e2 : 4 * (B : ℝ) * θ = (4 * B + 2) * θ - 2 * θ := by ring
      rw [e1, e2, sin_add, sin_sub]; ring
    push_cast
    rw [h]; ring_nf

theorem sum_sin_sq (B : ℕ) (θ : ℝ) :
    ∑ t ∈ range B, sin ((2 * t + 1) * θ) ^ 2 = B / 2 - (∑ t ∈ range B, cos ((4 * t + 2) * θ)) / 2 := by
  have h : ∀ t : ℕ, sin ((2 * t + 1) * θ) ^ 2 = 1 / 2 - cos ((4 * t + 2) * θ) / 2 := by
    intro t
    have : (4 * (t : ℝ) + 2) * θ = 2 * ((2 * t + 1) * θ) := by ring
    rw [this, cos_two_mul, sin_sq]; ring
  rw [sum_congr rfl fun t _ => h t, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  ring

theorem trialProb_eq {B : ℕ} (hB : 1 ≤ B) (θ : ℝ) :
    trialProb B θ = 1 / 2 - (∑ t ∈ range B, cos ((4 * t + 2) * θ)) / (2 * B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [trialProb, sum_sin_sq]
  generalize (∑ t ∈ range B, cos ((4 * t + 2) * θ)) = S
  field_simp

/-- A trial succeeds with probability at least `1/4` once `B sin 2θ ≥ 1`, and whenever `sin²θ ≥ 1/4`. -/
theorem trial_quarter {B : ℕ} (hB : 1 ≤ B) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2)
    (h : 1 ≤ B * sin (2 * θ) ∨ 1 / 4 ≤ sin θ ^ 2) : 1 / 4 ≤ trialProb B θ := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [trialProb_eq hB]
  have hid := sum_cos B θ
  set Sc := ∑ t ∈ range B, cos ((4 * t + 2) * θ) with hSc
  suffices hS : Sc ≤ B / 2 by
    have : Sc / (2 * B) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hs0 : 0 ≤ sin (2 * θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  by_cases hA : 1 ≤ B * sin (2 * θ)
  · have hs : 0 < sin (2 * θ) := by
      rcases hs0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hA; linarith
    have : sin (2 * θ) * (2 * Sc) ≤ sin (2 * θ) * B := by
      nlinarith [sin_le_one (4 * B * θ)]
    have := (mul_le_mul_iff_of_pos_left hs).1 this
    linarith
  have hq : 1 / 4 ≤ sin θ ^ 2 := h.resolve_left hA
  rcases Nat.lt_or_ge B 2 with hB2 | hB2
  · obtain rfl : B = 1 := by omega
    simp only [hSc, range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one]
    nlinarith [cos_two_mul θ, sin_sq_add_cos_sq θ]
  have hB2' : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hsin : 1 / 2 ≤ sin θ := by
    have := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    nlinarith
  have hθ3 : π / 3 < θ := by
    by_contra hθ
    push_neg at hθ
    have hc : 1 / 2 ≤ cos θ := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) hθ
    have : sin (2 * θ) = 2 * sin θ * cos θ := sin_two_mul θ
    nlinarith
  -- `x = π - 2θ` lies in `[0, π/3)`
  set x := π - 2 * θ with hx
  have hx0 : 0 ≤ x := by linarith
  have hsx : sin (2 * θ) = sin x := by rw [hx, sin_pi_sub]
  have hj : 2 / π * x ≤ sin x := mul_le_sin hx0 (by linarith)
  have h2Bx : 2 * B * x / π < 1 := by
    calc 2 * B * x / π = B * (2 / π * x) := by ring
      _ ≤ B * sin x := mul_le_mul_of_nonneg_left hj hB'.le
      _ < 1 := by rw [← hsx]; linarith
  have h2Bx' : 2 * B * x < π := (div_lt_one pi_pos).1 h2Bx
  have hsin4 : sin (4 * B * θ) = - sin (2 * B * x) := by
    rw [show 4 * (B : ℝ) * θ = -(2 * B * x) + (B : ℕ) * (2 * π) by rw [hx]; ring,
      sin_add_nat_mul_two_pi, sin_neg]
  have hpos : 0 ≤ sin (2 * B * x) := sin_nonneg_of_nonneg_of_le_pi (by positivity) h2Bx'.le
  rcases hs0.lt_or_eq with hs | hs
  · have : sin (2 * θ) * Sc ≤ 0 := by nlinarith
    have : Sc ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    linarith
  · -- `sin 2θ = 0` forces `θ = π/2`
    have hx00 : x = 0 := by
      have : 2 / π * x ≤ 0 := by rw [← hs] at hsx; linarith
      have : x ≤ 0 := by
        by_contra hc; push_neg at hc
        have : 0 < 2 / π * x := by positivity
        linarith
      linarith
    have hθ : θ = π / 2 := by linarith
    have hc : ∀ t : ℕ, cos ((4 * t + 2) * (π / 2)) = -1 := fun t => by
      rw [show (4 * (t : ℝ) + 2) * (π / 2) = π + t * (2 * π) by ring, cos_add_nat_mul_two_pi, cos_pi]
    rw [hSc, hθ]
    simp only [hc, sum_const, card_range, nsmul_eq_mul]
    linarith

theorem sum_odd_sq (B : ℕ) : 3 * ∑ t ∈ range B, (2 * (t : ℝ) + 1) ^ 2 = (B : ℝ) * (4 * (B : ℝ) ^ 2 - 1) := by
  induction B with
  | zero => simp
  | succ B ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- A trial succeeds with probability at most `4 B² sin²θ`. -/
theorem trial_le (B : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : trialProb B θ ≤ 4 * B ^ 2 * sin θ ^ 2 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [trialProb]
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hp := pi_pos
  have hj : θ ≤ π / 2 * sin θ := by
    have := mul_le_sin h0 h1
    calc θ = π / 2 * (2 / π * θ) := by field_simp
      _ ≤ π / 2 * sin θ := by gcongr
  have hθ2 : θ ^ 2 ≤ π ^ 2 / 4 * sin θ ^ 2 := by
    have : θ ^ 2 ≤ (π / 2 * sin θ) ^ 2 := pow_le_pow_left₀ h0 hj 2
    linarith [show (π / 2 * sin θ) ^ 2 = π ^ 2 / 4 * sin θ ^ 2 by ring]
  have hsum : ∑ t ∈ range B, sin ((2 * t + 1) * θ) ^ 2 ≤ ∑ t ∈ range B, (2 * (t : ℝ) + 1) ^ 2 * θ ^ 2 :=
    sum_le_sum fun t _ => by rw [← mul_pow]; exact sin_sq_le_sq
  rw [← sum_mul] at hsum
  have hodd := sum_odd_sq B
  have hO : ∑ t ∈ range B, (2 * (t : ℝ) + 1) ^ 2 ≤ 4 * (B : ℝ) ^ 3 / 3 := by
    have : (B : ℝ) * (4 * B ^ 2 - 1) = 4 * B ^ 3 - B := by ring
    linarith
  have hpi : π ^ 2 < 12 := by nlinarith [pi_lt_d2]
  have hX : 0 ≤ (B : ℝ) ^ 3 * sin θ ^ 2 := by positivity
  unfold trialProb
  rw [div_le_iff₀ hB']
  calc ∑ t ∈ range B, sin ((2 * t + 1) * θ) ^ 2
      ≤ (∑ t ∈ range B, (2 * (t : ℝ) + 1) ^ 2) * θ ^ 2 := hsum
    _ ≤ (4 * (B : ℝ) ^ 3 / 3) * (π ^ 2 / 4 * sin θ ^ 2) := mul_le_mul hO hθ2 (sq_nonneg _) (by positivity)
    _ ≤ 4 * B ^ 2 * sin θ ^ 2 * B := by nlinarith [mul_le_mul_of_nonneg_right hpi.le hX]

/-! ### The same bounds in terms of the marked weight `e = sin²θ` -/

/-- The angle with `sin² = e`. -/
noncomputable def angle (e : ℝ) : ℝ := arcsin (√e)

theorem angle_nonneg (e : ℝ) : 0 ≤ angle e := arcsin_nonneg.2 (sqrt_nonneg e)

theorem angle_le (e : ℝ) : angle e ≤ π / 2 := arcsin_le_pi_div_two _

theorem sin_angle {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : sin (angle e) = √e :=
  sin_arcsin (by linarith [sqrt_nonneg e]) ((sqrt_le_sqrt h1).trans_eq sqrt_one)

theorem sin_sq_angle {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : sin (angle e) ^ 2 = e := by
  rw [sin_angle h0 h1, sq_sqrt h0]

/-- **Trial lower bound.** For marked weight `e`, a trial with budget `B ≥ 1` succeeds with probability at least
`1/4` if `e ≥ 1/4` or `3 e B² ≥ 1`. -/
theorem trial_quarter_e {B : ℕ} (hB : 1 ≤ B) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (h : 1 / 4 ≤ e ∨ 1 ≤ 3 * e * B ^ 2) : 1 / 4 ≤ trialProb B (angle e) := by
  apply trial_quarter hB (angle_nonneg e) (angle_le e)
  by_cases he : 1 / 4 ≤ e
  · exact Or.inr (by rw [sin_sq_angle h0 h1]; exact he)
  left
  push_neg at he
  have h3 := h.resolve_left (not_le.2 he)
  have hs2 : sin (2 * angle e) = 2 * √e * √(1 - e) := by
    rw [sin_two_mul, sin_angle h0 h1, angle, cos_arcsin, sq_sqrt h0]
  rw [hs2]
  have hsq : ((B : ℝ) * (2 * √e * √(1 - e))) ^ 2 = 4 * B ^ 2 * e * (1 - e) := by
    rw [show ((B : ℝ) * (2 * √e * √(1 - e))) ^ 2 = 4 * B ^ 2 * (√e) ^ 2 * (√(1 - e)) ^ 2 by ring,
      sq_sqrt h0, sq_sqrt (by linarith)]
  have hnn : 0 ≤ (B : ℝ) * (2 * √e * √(1 - e)) := by positivity
  have hBe : 0 ≤ (B : ℝ) ^ 2 * e := by positivity
  have : 1 ≤ ((B : ℝ) * (2 * √e * √(1 - e))) ^ 2 := by rw [hsq]; nlinarith
  nlinarith

/-- **Trial upper bound.** For marked weight `e`, a trial with budget `B` succeeds with probability at most
`4 B² e`. -/
theorem trial_le_e (B : ℕ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : trialProb B (angle e) ≤ 4 * B ^ 2 * e := by
  have := trial_le B (angle_nonneg e) (angle_le e)
  rwa [sin_sq_angle h0 h1] at this

/-- Non-vacuity: without marked weight a trial never succeeds, so the condition of `trial_quarter_e` is needed. -/
theorem trial_zero (B : ℕ) : trialProb B (angle 0) = 0 := by
  have := trial_le_e B le_rfl zero_le_one
  have h0 : 0 ≤ trialProb B (angle 0) := by unfold trialProb; positivity
  linarith [show 4 * (B : ℝ) ^ 2 * 0 = 0 by ring]

end GroverTrial
