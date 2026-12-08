import Mathlib

/-!
# Multiplicative noise and the growth rate when rare

For a stage-structured population with projection matrices `B_t = Bbar ∘ exp (s Z_t)` (log-mean-zero noise,
independent in time), the stochastic growth rate `γ s` is convex in the noise scale `s`, has derivative `0` at
`s = 0`, and has second derivative `E[Var_w Z]` there, a variance of the noise across the entries of `Bbar` with
the stationary weights `w_ij = v_i Bbar_ij u_j / λ`. This module proves the two finite steps of the argument:

* a convex function with quadratic growth near `0` lies strictly above its value at `0` everywhere else;
* the weighted variance `∑ w z² - (∑ w z)²` is nonnegative, and it vanishes only if `z` is constant on the
  entries of positive weight (scalar noise).
-/

namespace NoiseGrowth

open Set Finset

/-- A convex function on `ℝ` that grows at least quadratically near `0` lies strictly above `φ 0` at every
`s ≠ 0`. -/
theorem lt_of_convex_of_quadratic {φ : ℝ → ℝ} (hc : ConvexOn ℝ univ φ) {δ c : ℝ} (hδ : 0 < δ)
    (hc0 : 0 < c) (hloc : ∀ s, |s| ≤ δ → φ 0 + c * s ^ 2 ≤ φ s) {s : ℝ} (hs : s ≠ 0) : φ 0 < φ s := by
  have habs : 0 < |s| := abs_pos.mpr hs
  by_cases h : |s| ≤ δ
  · have := hloc s h
    have : 0 < c * s ^ 2 := mul_pos hc0 (by positivity)
    linarith
  · replace h := not_le.mp h
    set θ := δ / |s| with hθ
    have hθ0 : 0 < θ := div_pos hδ habs
    have hθ1 : θ < 1 := (div_lt_one habs).mpr h
    have hp : |θ * s| = δ := by
      rw [abs_mul, abs_of_pos hθ0, hθ, div_mul_cancel₀ _ habs.ne']
    have hpl := hloc (θ * s) hp.le
    have hconv := hc.2 (mem_univ 0) (mem_univ s) (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0.le
      (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    have hq : 0 < c * (θ * s) ^ 2 := mul_pos hc0 (by
      have : θ * s ≠ 0 := mul_ne_zero hθ0.ne' hs
      positivity)
    nlinarith

/-- The weighted variance identity: with weights summing to one, `∑ w z² - (∑ w z)² = ∑ w (z - m)²` for the
weighted mean `m`. -/
theorem weighted_variance_eq {ι : Type*} (S : Finset ι) (w z : ι → ℝ) (hw1 : ∑ i ∈ S, w i = 1) :
    ∑ i ∈ S, w i * z i ^ 2 - (∑ i ∈ S, w i * z i) ^ 2 =
      ∑ i ∈ S, w i * (z i - ∑ j ∈ S, w j * z j) ^ 2 := by
  set m := ∑ j ∈ S, w j * z j
  have h : ∀ i, w i * (z i - m) ^ 2 = w i * z i ^ 2 - 2 * m * (w i * z i) + m ^ 2 * w i := fun i => by ring
  rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw1]; ring

/-- The second-order coefficient is nonnegative, and it vanishes only for noise that is constant on the entries
of positive weight. -/
theorem weighted_variance_nonneg_and_eq_zero {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) :
    0 ≤ ∑ i ∈ S, w i * z i ^ 2 - (∑ i ∈ S, w i * z i) ^ 2 ∧
    (∑ i ∈ S, w i * z i ^ 2 - (∑ i ∈ S, w i * z i) ^ 2 = 0 →
      ∀ i ∈ S, 0 < w i → z i = ∑ j ∈ S, w j * z j) := by
  rw [weighted_variance_eq S w z hw1]
  have hnn : ∀ i ∈ S, 0 ≤ w i * (z i - ∑ j ∈ S, w j * z j) ^ 2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  refine ⟨sum_nonneg hnn, fun h0 i hi hwi => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg hnn).mp h0 i hi
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hwi.ne'
  · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

/-- Non-vacuity of `lt_of_convex_of_quadratic`: `φ s = s ^ 2` satisfies the hypotheses with `δ = c = 1`. -/
theorem lt_of_convex_of_quadratic_nonvacuous :
    ConvexOn ℝ univ (fun s : ℝ => s ^ 2) ∧ (∀ s : ℝ, |s| ≤ 1 → (0 : ℝ) ^ 2 + 1 * s ^ 2 ≤ s ^ 2) ∧
    (0 : ℝ) ^ 2 < (3 : ℝ) ^ 2 :=
  ⟨Even.convexOn_pow (by decide : Even 2), fun s _ => by simp, by norm_num⟩

/-- Content of `weighted_variance_nonneg_and_eq_zero`: two entries of weight `1/2` with noise `0` and `2` give
second-order coefficient `1 > 0`. -/
theorem weighted_variance_pos_example :
    ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1/2 : ℝ)) i * (![0, 2] i) ^ 2 -
      (∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1/2 : ℝ)) i * ![0, 2] i) ^ 2 = 1 := by
  simp [Fin.sum_univ_two]; norm_num

end NoiseGrowth
