import Mathlib

/-!
# Scalar and counting steps of the closeness tester with learned buckets

Notation of the README of `t-copy-closeness-testing`: `d` is the dimension, `s = √n₀` with
`n₀ = min(t, d²)`, `μ` are the eigenvalues of the estimate `σ̂`, a bucket collects the eigenvalues in
`(λ/2, λ]`, and the last bucket the eigenvalues in `[0, λ_J]`.

* `bucket_card`, `bucket_sq`, `bucket_frob`: a bucket of level `λ` has at most `2 m/λ` elements
  (`m` its mass), and `r ‖σ̂_aa‖_F ≤ D_a^{3/2} λ ≤ 2 √D_a m` for `r ≤ D_a`.
* `last_bucket_frob`: the last bucket gives `D_J^{3/2} λ_J`.
* `pair_bound`, `pair_bound_final`: the purity inequality of Step 3 and its final form
  `√D_U · r · ‖P_U σ P_U‖_F ≤ (3 + √C) d²/s` when `e² s² ≤ C d`, `λ_J ≤ 1/s` and `s ≤ d`.
* `rank_frob`: `‖X‖_1² ≤ r ‖X‖_F²` for `r` singular values.
* `inner_le_purity`: `⟪ρ, σ⟫ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖)` (the step of Lemma A).
* `geo_mean_le_max`: the extra term of Lemma A is below the two others.
* `weights_witness`, `weights_ratio`, `not_skipped`: the weight test of Step 2.
* `regimes`: either the learning cost is within the target, or `t ≥ d/ε²`.
* `small_t`: for `t ≤ d` the purity term `d^{3/2}/ε²` is within `d²/(√t ε²)`.
-/

open Real Finset

namespace CloseTest

variable {ι : Type*}

/-- A bucket of level `λ`: every eigenvalue lies in `(λ/2, λ]`. Then `|S| λ ≤ 2 Σ μ`. -/
theorem bucket_card (S : Finset ι) (μ : ι → ℝ) (lam : ℝ)
    (h : ∀ i ∈ S, lam / 2 < μ i ∧ μ i ≤ lam) :
    (S.card : ℝ) * lam ≤ 2 * ∑ i ∈ S, μ i := by
  have : ∑ i ∈ S, lam / 2 ≤ ∑ i ∈ S, μ i := sum_le_sum fun i hi => (h i hi).1.le
  rw [sum_const, nsmul_eq_mul] at this
  linarith

theorem bucket_sq (S : Finset ι) (μ : ι → ℝ) (lam : ℝ)
    (h : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam) :
    ∑ i ∈ S, μ i ^ 2 ≤ lam * ∑ i ∈ S, μ i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := h i hi
  nlinarith

/-- `r ‖σ̂_aa‖_F ≤ 2 √D_a m_a` for a bucket of level `λ` and `r ≤ D_a`. -/
theorem bucket_frob (S : Finset ι) (μ : ι → ℝ) (lam r : ℝ) (hl : 0 < lam)
    (h : ∀ i ∈ S, lam / 2 < μ i ∧ μ i ≤ lam) (hr0 : 0 ≤ r) (hr : r ≤ S.card) :
    r * √(∑ i ∈ S, μ i ^ 2) ≤ 2 * √(S.card : ℝ) * ∑ i ∈ S, μ i := by
  set D : ℝ := (S.card : ℝ)
  set m := ∑ i ∈ S, μ i
  have hpos : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam := fun i hi =>
    ⟨by linarith [(h i hi).1], (h i hi).2⟩
  have hc := bucket_card S μ lam h
  have hq := bucket_sq S μ lam hpos
  have hm : 0 ≤ m := sum_nonneg fun i hi => (hpos i hi).1
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsq : 0 ≤ ∑ i ∈ S, μ i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  -- (r √q)² ≤ D² λ m ≤ 4 D m², since D λ ≤ 2 m
  have key : (r * √(∑ i ∈ S, μ i ^ 2)) ^ 2 ≤ (2 * √D * m) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hsq, sq_sqrt hD]
    have h1 : r ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have h2 : r ^ 2 * ∑ i ∈ S, μ i ^ 2 ≤ D ^ 2 * (lam * m) :=
      mul_le_mul h1 hq hsq (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hD hm)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

/-- The last bucket: eigenvalues in `[0, λ_J]` give `r ‖σ̂_JJ‖_F ≤ D_J √D_J λ_J`. -/
theorem last_bucket_frob (S : Finset ι) (μ : ι → ℝ) (lam r : ℝ) (hl : 0 ≤ lam)
    (h : ∀ i ∈ S, 0 ≤ μ i ∧ μ i ≤ lam) (hr : r ≤ S.card) :
    r * √(∑ i ∈ S, μ i ^ 2) ≤ S.card * √(S.card : ℝ) * lam := by
  have hq : ∑ i ∈ S, μ i ^ 2 ≤ (S.card : ℝ) * lam ^ 2 := by
    have : ∑ i ∈ S, μ i ^ 2 ≤ ∑ i ∈ S, lam ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (h i hi).1 (h i hi).2 2
    calc ∑ i ∈ S, μ i ^ 2 ≤ ∑ i ∈ S, lam ^ 2 := this
      _ = (S.card : ℝ) * lam ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hs : √(∑ i ∈ S, μ i ^ 2) ≤ √(S.card : ℝ) * lam := by
    calc √(∑ i ∈ S, μ i ^ 2) ≤ √((S.card : ℝ) * lam ^ 2) := sqrt_le_sqrt hq
      _ = √(S.card : ℝ) * lam := by rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq hl]
  calc r * √(∑ i ∈ S, μ i ^ 2) ≤ S.card * (√(S.card : ℝ) * lam) :=
        mul_le_mul hr hs (sqrt_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Combination step of the purity inequality: from `F ≤ F_a + F_b + e`, `r F_a ≤ A`, `r F_b ≤ B`,
`D_U ≤ d` and `r ≤ d`, one gets `√D_U r F ≤ √d (A + B) + d √d e`. -/
theorem pair_bound {d Du r F Fa Fb A B e : ℝ} (hDu : Du ≤ d) (hr0 : 0 ≤ r)
    (hr : r ≤ d) (he : 0 ≤ e) (hF : F ≤ Fa + Fb + e) (hA : r * Fa ≤ A) (hB : r * Fb ≤ B)
    (hAB : 0 ≤ A + B) :
    √Du * r * F ≤ √d * (A + B) + d * √d * e := by
  have hs : √Du ≤ √d := sqrt_le_sqrt hDu
  have h0 : 0 ≤ √Du := sqrt_nonneg _
  have : r * F ≤ (A + B) + d * e := by
    nlinarith [mul_le_mul_of_nonneg_left hF hr0, mul_le_mul_of_nonneg_right hr he]
  calc √Du * r * F = √Du * (r * F) := by ring
    _ ≤ √Du * ((A + B) + d * e) := mul_le_mul_of_nonneg_left this h0
    _ ≤ √d * ((A + B) + d * e) :=
        mul_le_mul_of_nonneg_right hs (by nlinarith [mul_nonneg (hr0.trans hr) he])
    _ = _ := by ring

/-- The final form of Step 3 for a pair `(a, J)` (the worst case; a pair of two ordinary buckets
has `B ≤ 2 √d m_b` instead and the same bound). Inputs: `r F_a ≤ 2 √d m_a`, `r F_b ≤ d √d λ_J`,
`m_a ≤ 1`, `λ_J ≤ 1/s`, `e² s² ≤ C d` and `1 ≤ s ≤ d`. -/
theorem pair_bound_final {d s C Du r F Fa Fb ma lamJ e : ℝ} (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hC : 0 ≤ C) (hDu : Du ≤ d) (hr0 : 0 ≤ r) (hr : r ≤ d) (he : 0 ≤ e)
    (hF : F ≤ Fa + Fb + e) (hA : r * Fa ≤ 2 * √d * ma) (hB : r * Fb ≤ d * √d * lamJ)
    (hma0 : 0 ≤ ma) (hma : ma ≤ 1) (hl0 : 0 ≤ lamJ) (hl : lamJ ≤ 1 / s)
    (herr : e ^ 2 * s ^ 2 ≤ C * d) :
    √Du * r * F ≤ (3 + √C) * (d ^ 2 / s) := by
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (hs1.trans hsd)
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hsqd : √d * √d = d := mul_self_sqrt hd0.le
  have hpb := pair_bound hDu hr0 hr he hF hA hB (by positivity)
  -- the three pieces
  have h1 : √d * (2 * √d * ma) ≤ 2 * (d ^ 2 / s) := by
    have : √d * (2 * √d * ma) = 2 * d * ma := by linear_combination (2 * ma) * hsqd
    rw [this, mul_div_assoc', le_div_iff₀ hs0]
    nlinarith [mul_le_mul hma hsd hs0.le zero_le_one]
  have h2 : √d * (d * √d * lamJ) ≤ d ^ 2 / s := by
    have : √d * (d * √d * lamJ) = d ^ 2 * lamJ := by linear_combination (d * lamJ) * hsqd
    rw [this, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have h3 : d * √d * e ≤ √C * (d ^ 2 / s) := by
    have hes : e * s ≤ √C * √d := by
      rw [← sqrt_mul hC, ← sqrt_sq (mul_nonneg he hs0.le)]
      exact sqrt_le_sqrt (by rw [mul_pow]; exact herr)
    have : d * √d * e * s ≤ √C * d ^ 2 := by
      calc d * √d * e * s = d * √d * (e * s) := by ring
        _ ≤ d * √d * (√C * √d) := mul_le_mul_of_nonneg_left hes (by positivity)
        _ = √C * d ^ 2 := by linear_combination (√C * d) * hsqd
    rw [mul_div_assoc', le_div_iff₀ hs0]; linarith
  nlinarith [hpb, h1, h2, h3]

/-- Cauchy-Schwarz for singular values: `‖X‖_1² ≤ r ‖X‖_F²`. -/
theorem rank_frob (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i) ^ 2 ≤ S.card * ∑ i ∈ S, x i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- The step of Lemma A: in any real inner product space (Hermitian matrices with the trace inner
product are one), `⟪ρ, σ⟫ ≤ ‖σ‖ (‖σ‖ + ‖ρ − σ‖)`. -/
theorem inner_le_purity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ σ : E) :
    inner ℝ ρ σ ≤ ‖σ‖ * (‖σ‖ + ‖ρ - σ‖) := by
  have h1 : inner ℝ ρ σ = inner ℝ σ σ + inner ℝ (ρ - σ) σ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : inner ℝ (ρ - σ) σ ≤ ‖ρ - σ‖ * ‖σ‖ := real_inner_le_norm _ _
  rw [h1, real_inner_self_eq_norm_sq]
  nlinarith

/-- The extra term `√(xy)` of Lemma A (with `x = √D ‖σ‖/η²`, `y = √D/η`) is at most `max x y`. -/
theorem geo_mean_le_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ max x y := by
  rw [sqrt_le_iff]
  refine ⟨le_max_of_le_left hx, ?_⟩
  nlinarith [le_max_left x y, le_max_right x y, mul_le_mul (le_max_left x y) (le_max_right x y) hy
    (le_max_of_le_left hx)]

/-- Weight test, witness pair: `δ ≤ w_ρ + w_σ` and `|w_ρ − w_σ| < δ/4` give `w_σ ≥ 3δ/8`. -/
theorem weights_witness {δ wr ws : ℝ} (h : δ ≤ wr + ws) (hw : |wr - ws| < δ / 4) :
    3 * δ / 8 ≤ ws := by
  have := (abs_lt.mp hw).2
  linarith

/-- On a pair that is not skipped the two weights agree up to a factor `3`:
`|w_ρ − w_σ| < δ₀/4` and `w_σ ≥ 3δ₀/16`. -/
theorem weights_ratio {δ₀ wr ws : ℝ} (hd : 0 < δ₀) (hw : |wr - ws| < δ₀ / 4)
    (hs : 3 * δ₀ / 16 ≤ ws) : wr ≤ 3 * ws := by
  have := (abs_lt.mp hw).2
  linarith

/-- The witness pair is never skipped: with `δ ≥ δ₀`, `w_σ ≥ 3δ/8` and an estimate within `δ₀/16`,
the estimate exceeds the threshold `δ₀/4`. -/
theorem not_skipped {δ δ₀ ws wh : ℝ} (hd : δ₀ ≤ δ) (hd0 : 0 < δ₀) (hws : 3 * δ / 8 ≤ ws)
    (hwh : |wh - ws| ≤ δ₀ / 16) : δ₀ / 4 < wh := by
  have := (abs_le.mp hwh).1
  linarith

/-- The case split: with `s = √t`, either the learning cost `min(t, d²)` is within the target
`max(d²/(√t ε²), d/ε²)`, or `t ≥ d/ε²` (the case of the one-measurement tester). -/
theorem regimes {d s ε : ℝ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hε : 0 < ε) :
    min (s ^ 2) (d ^ 2) ≤ max (d ^ 2 / (s * ε ^ 2)) (d / ε ^ 2) ∨ d / ε ^ 2 ≤ s ^ 2 := by
  have he2 : 0 < ε ^ 2 := by positivity
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by linarith
  by_cases hsd : s ≤ d
  · by_cases h3 : s ^ 3 * ε ^ 2 ≤ d ^ 2
    · left
      apply (min_le_left _ _).trans (le_max_of_le_left _)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · right
      push Not at h3
      rw [div_le_iff₀ he2]
      -- s³ ε² > d² and s ≤ d give s² ε² ≥ d
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hs0, mul_le_mul_of_nonneg_left hsd hd0.le]
  · push Not at hsd
    by_cases hde : d * ε ^ 2 ≤ 1
    · left
      apply (min_le_right _ _).trans (le_max_of_le_right _)
      rw [le_div_iff₀ he2]; nlinarith [mul_le_mul_of_nonneg_left hde hd0.le]
    · right
      push Not at hde
      rw [div_le_iff₀ he2]
      nlinarith [mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hsd hd0.le two_ne_zero) he2,
        mul_lt_mul_of_pos_left hde hd0]

/-- For `t ≤ d` (that is `s ≤ √d`) the purity term `d √d/ε²` is within `d²/(s ε²)`. -/
theorem small_t {d s ε : ℝ} (hd : 0 < d) (hs : 0 < s) (hε : 0 < ε) (hsd : s ≤ √d) :
    d * √d / ε ^ 2 ≤ d ^ 2 / (s * ε ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : √d * s ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_left hsd (sqrt_nonneg d), mul_self_sqrt hd.le]
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ d * ε ^ 2)]

/-! ## Non-vacuity -/

/-- The hypotheses of `pair_bound_final` can hold, with a left side close to the right side:
`d = s = 4`, `C = 1`, a single full bucket. -/
theorem pair_bound_final_sat : ∃ d s C Du r F Fa Fb ma lamJ e : ℝ,
    1 ≤ s ∧ s ≤ d ∧ 0 ≤ C ∧ 0 ≤ Du ∧ Du ≤ d ∧ 0 ≤ r ∧ r ≤ d ∧ 0 ≤ e ∧ F ≤ Fa + Fb + e ∧
    r * Fa ≤ 2 * √d * ma ∧ r * Fb ≤ d * √d * lamJ ∧ 0 ≤ ma ∧ ma ≤ 1 ∧ 0 ≤ lamJ ∧
    lamJ ≤ 1 / s ∧ e ^ 2 * s ^ 2 ≤ C * d ∧ (3 + √C) * (d ^ 2 / s) / 8 ≤ √Du * r * F := by
  refine ⟨4, 4, 1, 4, 4, 1, 1, 0, 1, 0, 0, by norm_num, le_refl _, by norm_num, by norm_num,
    le_refl _, by norm_num, le_refl _, le_refl _, by norm_num, ?_, by norm_num, by norm_num,
    le_refl _, le_refl _, by norm_num, by norm_num, ?_⟩
  · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this]; norm_num
  · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this, sqrt_one]; norm_num

/-- Both cases of `regimes` occur: `d = 4, t = 16, ε = 1/4` needs the learned buckets
(`t < d/ε²`), and `d = 4, t = 16, ε = 1` is a case of the one-measurement tester. -/
theorem regimes_both :
    (min ((4 : ℝ) ^ 2) (4 ^ 2) ≤ max (4 ^ 2 / (4 * (1 / 4) ^ 2)) (4 / (1 / 4) ^ 2) ∧
      ¬ ((4 : ℝ) / (1 / 4) ^ 2 ≤ 4 ^ 2)) ∧
    (¬ (min ((4 : ℝ) ^ 2) (4 ^ 2) ≤ max (4 ^ 2 / (4 * 1 ^ 2)) (4 / 1 ^ 2)) ∧
      (4 : ℝ) / 1 ^ 2 ≤ 4 ^ 2) := by
  norm_num

/-- The weight conditions are satisfiable together. -/
theorem weights_sat : ∃ δ δ₀ wr ws wh : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ ∧ δ ≤ wr + ws ∧ |wr - ws| < δ / 4 ∧
    |wh - ws| ≤ δ₀ / 16 ∧ δ₀ / 4 < wh := by
  refine ⟨1, 1, 1 / 2, 1 / 2, 1 / 2, by norm_num, le_refl _, by norm_num, ?_, ?_, by norm_num⟩ <;>
    norm_num

end CloseTest
