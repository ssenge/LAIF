import Mathlib

/-!
# Curvature of compute scaling curves: sums of power laws against a saturating rollout error

Write `s = ln C`. A power law `c C^{-a}` is `c e^{-a s}`.

* `powerSum_hasDerivAt`, `powerSum_deriv_hasDerivAt`, `powerSum_logConvex`: a nonnegative sum of power laws
  `F(s) = Σ cᵢ e^{-aᵢ s}` satisfies `F F'' ≥ F'²`, so `ln F` is convex in `s`: its log-log slope never steepens.
* `shrink_hasDerivAt`, `shrink_elasticity`, `shrink_elasticity_strictAnti`: a mode with persistence `ρ` and a
  predictor shrunk to `ρ (1 - y)` has `t`-step error `ρᵗ (1 - (1 - y)ᵗ)`. The elasticity `y g'(y) / g(y)` of
  `g(y) = 1 - (1 - y)ᵗ` equals `t wᵗ⁻¹ / Σ_{j<t} wʲ` with `w = 1 - y`, and it is strictly decreasing in `y` for
  `t ≥ 2`. With `y` a decreasing power of compute, the log-log slope of the error steepens with compute.
* `over_elasticity`, `over_elasticity_strictMono`: for an overshooting predictor `ρ (1 + y)` the elasticity of
  `(1 + y)ᵗ - 1` is `t (1 + y)ᵗ⁻¹ / Σ_{j<t} (1 + y)ʲ`, strictly increasing in `y`: the slope flattens instead.
-/

open Finset Real

namespace WMScale

/-- A sum of power laws in `s = ln C`. -/
noncomputable def powerSum {ι : Type*} (S : Finset ι) (c a : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, c i * exp (-(a i) * s)

/-- Its first derivative in `s`. -/
noncomputable def powerSum' {ι : Type*} (S : Finset ι) (c a : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, -(a i) * (c i * exp (-(a i) * s))

/-- Its second derivative in `s`. -/
noncomputable def powerSum'' {ι : Type*} (S : Finset ι) (c a : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, (a i) ^ 2 * (c i * exp (-(a i) * s))

theorem term_hasDerivAt (k b : ℝ) (s : ℝ) :
    HasDerivAt (fun s => k * exp (-b * s)) (-b * (k * exp (-b * s))) s := by
  have h := ((hasDerivAt_id s).const_mul (-b)).exp.const_mul k
  convert h using 1 <;> simp [mul_comm, mul_left_comm]

theorem powerSum_hasDerivAt {ι : Type*} (S : Finset ι) (c a : ι → ℝ) (s : ℝ) :
    HasDerivAt (powerSum S c a) (powerSum' S c a s) s := by
  unfold powerSum powerSum'
  have := HasDerivAt.sum (u := S) (fun i _ => term_hasDerivAt (c i) (a i) s)
  convert this using 1; ext x; simp

theorem powerSum_deriv_hasDerivAt {ι : Type*} (S : Finset ι) (c a : ι → ℝ) (s : ℝ) :
    HasDerivAt (powerSum' S c a) (powerSum'' S c a s) s := by
  unfold powerSum' powerSum''
  have := HasDerivAt.sum (u := S) (fun i _ => (term_hasDerivAt (c i) (a i) s).const_mul (-(a i)))
  convert this using 1
  · ext x; simp
  · refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Sums of power laws are log-convex in `ln C`.** `F F'' - F'² ≥ 0`, which is the numerator of
`(ln F)''`. -/
theorem powerSum_logConvex {ι : Type*} (S : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ S, 0 ≤ c i) (a : ι → ℝ)
    (s : ℝ) : powerSum' S c a s ^ 2 ≤ powerSum S c a s * powerSum'' S c a s := by
  unfold powerSum powerSum' powerSum''
  set w : ι → ℝ := fun i => c i * exp (-(a i) * s)
  have hw : ∀ i ∈ S, 0 ≤ w i := fun i hi => mul_nonneg (hc i hi) (exp_pos _).le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)) (fun i => a i * Real.sqrt (w i))
  have e1 : ∀ i ∈ S, Real.sqrt (w i) * (a i * Real.sqrt (w i)) = a i * w i := fun i hi => by
    rw [mul_left_comm, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ S, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ S, (a i * Real.sqrt (w i)) ^ 2 = a i ^ 2 * w i := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at cs
  have : (∑ i ∈ S, -(a i) * w i) ^ 2 = (∑ i ∈ S, a i * w i) ^ 2 := by
    rw [show (∑ i ∈ S, -(a i) * w i) = -∑ i ∈ S, a i * w i by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring, neg_sq]
  simpa [w, this] using cs

/-! ### A shrunk mode -/

/-- `g(y) = 1 - (1 - y)ᵗ`, the `t`-step rollout error of a shrunk mode divided by `ρᵗ`. -/
noncomputable def g (t : ℕ) (y : ℝ) : ℝ := 1 - (1 - y) ^ t

theorem shrink_hasDerivAt (t : ℕ) (y : ℝ) : HasDerivAt (g t) (t * (1 - y) ^ (t - 1)) y := by
  have h := (((hasDerivAt_id y).const_sub 1).pow t).const_sub 1
  convert h using 1
  · funext x; simp [g]
  · simp

/-- The elasticity of `g` at `y = 1 - w` equals `t wᵗ⁻¹ / Σ_{j<t} wʲ`. -/
theorem shrink_elasticity (t : ℕ) {w : ℝ} (_hw0 : 0 < w) (hw1 : w < 1) :
    (1 - w) * (t * w ^ (t - 1)) / g t (1 - w) = t * w ^ (t - 1) / ∑ j ∈ range t, w ^ j := by
  have hg : g t (1 - w) = (1 - w) * ∑ j ∈ range t, w ^ j := by
    unfold g; rw [sub_sub_cancel]; have := geom_sum_mul w t; linarith [this]
  have h1 : (0 : ℝ) < 1 - w := by linarith
  rw [hg, mul_div_mul_left _ _ h1.ne']

/-- `h(y) = (1 + y)ᵗ - 1`, the `t`-step rollout error of an overshooting mode divided by `ρᵗ`. -/
noncomputable def h (t : ℕ) (y : ℝ) : ℝ := (1 + y) ^ t - 1

theorem over_hasDerivAt (t : ℕ) (y : ℝ) : HasDerivAt (h t) (t * (1 + y) ^ (t - 1)) y := by
  have e := (((hasDerivAt_id y).const_add 1).pow t).sub_const 1
  convert e using 1
  · funext x; simp [h]
  · simp

/-- The elasticity of `h` at `y = v - 1 > 0` equals `t vᵗ⁻¹ / Σ_{j<t} vʲ`. -/
theorem over_elasticity (t : ℕ) {v : ℝ} (hv : 1 < v) :
    (v - 1) * (t * v ^ (t - 1)) / h t (v - 1) = t * v ^ (t - 1) / ∑ j ∈ range t, v ^ j := by
  have hh : h t (v - 1) = (v - 1) * ∑ j ∈ range t, v ^ j := by
    unfold h; rw [add_sub_cancel]; have := geom_sum_mul v t; linarith [this]
  have h1 : (0 : ℝ) < v - 1 := by linarith
  rw [hh, mul_div_mul_left _ _ h1.ne']

/-- The reciprocal of the ratio `w^{t-1} / Σ_{j<t} wʲ` is `Σ_{k<t} (1/w)ᵏ`. -/
theorem ratio_inv {t : ℕ} (ht : 1 ≤ t) {w : ℝ} (hw0 : 0 < w) :
    (∑ j ∈ range t, w ^ j) / w ^ (t - 1) = ∑ k ∈ range t, (1 / w) ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n + 1 := Finset.mem_range.1 hj
  rw [div_pow, one_pow, div_eq_div_iff (pow_pos hw0 _).ne' (pow_pos hw0 _).ne', one_mul, ← pow_add]
  congr 1; omega

/-- **The ratio `w^{t-1} / Σ_{j<t} wʲ` is strictly increasing in `w > 0`** for `t ≥ 2`. With `w = 1 - y` the
elasticity of a shrunk mode falls as the shrinkage `y` grows; with `w = 1 + y` the elasticity of an overshooting
mode rises with `y`. -/
theorem ratio_strictMono {t : ℕ} (ht : 2 ≤ t) {w₁ w₂ : ℝ} (h0 : 0 < w₁) (h12 : w₁ < w₂) :
    w₁ ^ (t - 1) / ∑ j ∈ range t, w₁ ^ j < w₂ ^ (t - 1) / ∑ j ∈ range t, w₂ ^ j := by
  have h0' : 0 < w₂ := h0.trans h12
  have key : ∀ w : ℝ, 0 < w → w ^ (t - 1) / ∑ j ∈ range t, w ^ j = 1 / ∑ k ∈ range t, (1 / w) ^ k :=
    fun w hw => by rw [← ratio_inv (by omega) hw, one_div_div]
  rw [key _ h0, key _ h0']
  have hlt : 1 / w₂ < 1 / w₁ := one_div_lt_one_div_of_lt h0 h12
  have pos2 : 0 < ∑ k ∈ range t, (1 / w₂) ^ k :=
    Finset.sum_pos (fun k _ => pow_pos (by positivity) k) ⟨0, Finset.mem_range.2 (by omega)⟩
  apply one_div_lt_one_div_of_lt pos2
  apply Finset.sum_lt_sum
  · exact fun k _ => pow_le_pow_left₀ (by positivity) hlt.le k
  · exact ⟨1, Finset.mem_range.2 (by omega), by simpa using hlt⟩

/-! ### Non-vacuity -/

/-- **Content of `powerSum_logConvex`.** For `F(s) = 1 + e^{-s}` at `s = 0` the inequality is strict
(`F'² = 1 < 2 = F F''`), so it is not an identity. -/
theorem powerSum_logConvex_content :
    powerSum' (range 2) (fun _ => 1) (fun i => (i : ℝ)) 0 ^ 2 = 1 ∧
      powerSum (range 2) (fun _ => 1) (fun i => (i : ℝ)) 0 * powerSum'' (range 2) (fun _ => 1) (fun i => (i : ℝ)) 0 = 2 := by
  simp [powerSum, powerSum', powerSum'', Finset.sum_range_succ]

/-- **Content of `ratio_strictMono`.** For `t = 2`, the ratio is `w / (1 + w)`: `1/3` at `w = 1/2` and `3/7`
at `w = 3/4`; and a shrunk mode with `w = 1/2` has elasticity `2/3 < 1`, the small-shrinkage limit. -/
theorem ratio_content :
    (1 / 2 : ℝ) ^ (2 - 1) / ∑ j ∈ range 2, (1 / 2 : ℝ) ^ j = 1 / 3 ∧
      (3 / 4 : ℝ) ^ (2 - 1) / ∑ j ∈ range 2, (3 / 4 : ℝ) ^ j = 3 / 7 ∧
      (1 - 1 / 2 : ℝ) * ((2 : ℕ) * (1 / 2 : ℝ) ^ (2 - 1)) / g 2 (1 - 1 / 2) = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ]; norm_num
  · simp [Finset.sum_range_succ]; norm_num
  · rw [shrink_elasticity 2 (by norm_num) (by norm_num)]; simp [Finset.sum_range_succ]; norm_num

end WMScale
