import Mathlib

/-!
# Scalar steps of the tail-content closeness tester

Notation of the README of `instance-dependent-closeness-testing`, Theorem 2: `g` is the spectral gap of `σ` at
`K`, `l` its largest light eigenvalue, `t = ‖Δ_LL‖_F`, `η` the threshold of the Hilbert-Schmidt test, `s` the
squared Frobenius norm of the light part of the top `K` eigenvectors of `ρ`.

* `block_scalar`: `-g s + 2 b √s ≤ b²/g` (block lemma: the top `K` eigenvalues exceed `tr A` by at most `‖B‖²/g`).
* `parallelogram_half`: `‖x‖² + ‖y‖² − 2 ‖(x+y)/2‖² = ‖x − y‖²/2` (Jensen gap of a fixed compression).
* `cs_three`, `trace_budget`: `a + 2b ≤ √3 √(a² + 2b²)` and `ε − √3 ε/6 ≥ ε/2` (the light block keeps trace norm `ε/2`).
* `jensen_absorb`: the heavy-light term `2 (l + t) ‖Δ_HL‖²/g'` is at most `t²/4` under the choice of `η`.
* `lis_ratio`: the ratio in the first-moment bound for long increasing subsequences is at most `1/4`.
* `binom_var`: `Var(N(N−1))` for `N ~ Bin(m, p)` is at most `4 m³ p³ + 2 m² p²`.
* `flat_extra`, `gap_regime`: the simplification of the extra term for two-level spectra, and the range in which it is
  below the main term.
-/

open Real

namespace InstClose

/-- Block lemma, scalar step: for `g > 0`, `s ≥ 0`, `-g s + 2 b √s ≤ b²/g`. -/
theorem block_scalar {g b s : ℝ} (hg : 0 < g) (hs : 0 ≤ s) :
    -g * s + 2 * b * Real.sqrt s ≤ b ^ 2 / g := by
  have hr := Real.sq_sqrt hs
  set r := Real.sqrt s
  rw [← hr, le_div_iff₀ hg]
  nlinarith [sq_nonneg (g * r - b)]

/-- Equality in `block_scalar` at `√s = b/g`. -/
theorem block_scalar_tight : -(1 : ℝ) * 1 + 2 * 1 * Real.sqrt 1 = (1 : ℝ) ^ 2 / 1 := by
  simp; norm_num

/-- Parallelogram identity for the midpoint. -/
theorem parallelogram_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖x - y‖ ^ 2 / 2 := by
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real]
  norm_num
  ring

/-- `parallelogram_half` has content: for `x = 1`, `y = 0` in `ℝ` both sides equal `1/2`. -/
theorem parallelogram_content :
    ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 - 2 * ‖(1 / 2 : ℝ) • ((1 : ℝ) + 0)‖ ^ 2 = 1 / 2 := by
  norm_num

theorem cs_three {a b : ℝ} : a + 2 * b ≤ Real.sqrt 3 * Real.sqrt (a ^ 2 + 2 * b ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

theorem trace_budget {ε : ℝ} (hε : 0 ≤ ε) : ε / 2 ≤ ε - Real.sqrt 3 * ε / 6 := by
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- The heavy-light correction is absorbed: with `g' ≥ 3g/4`, `‖Δ_HL‖² ≤ η²` and the two conditions on `η`,
`2 (l + t) ‖Δ_HL‖²/g' ≤ t²/4`. -/
theorem jensen_absorb {g g' l t h2 η : ℝ} (hg : 0 < g) (hg' : 3 * g / 4 ≤ g') (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hh : h2 ≤ η ^ 2) (c1 : 8 / 3 * l * η ^ 2 / g ≤ t ^ 2 / 8)
    (c2 : 8 / 3 * t * η ^ 2 / g ≤ t ^ 2 / 8) :
    2 * (l + t) * h2 / g' ≤ t ^ 2 / 4 := by
  have hg'0 : 0 < g' := by linarith
  have step1 : 2 * (l + t) * h2 / g' ≤ 2 * (l + t) * η ^ 2 / (3 * g / 4) := by
    apply div_le_div₀ (by positivity) (by nlinarith) (by positivity) hg'
  have step2 : 2 * (l + t) * η ^ 2 / (3 * g / 4) = 8 / 3 * l * η ^ 2 / g + 8 / 3 * t * η ^ 2 / g := by
    field_simp; ring
  linarith

/-- The hypotheses of `jensen_absorb` hold with a positive light block (`t = 1`), and the bound is attained. -/
theorem jensen_absorb_sat :
    ∃ g g' l t h2 η : ℝ, 0 < g ∧ 3 * g / 4 ≤ g' ∧ 0 ≤ l ∧ 0 < t ∧ 0 ≤ h2 ∧ h2 ≤ η ^ 2 ∧
      8 / 3 * l * η ^ 2 / g ≤ t ^ 2 / 8 ∧ 8 / 3 * t * η ^ 2 / g ≤ t ^ 2 / 8 ∧
      2 * (l + t) * h2 / g' = t ^ 2 / 4 := by
  refine ⟨64 / 3, 16, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- First-moment bound for increasing subsequences: with `B² ≥ 8e²NDq` and `B ≥ 8e²Nq`,
`e² N (D + B) q / B² ≤ 1/4`. -/
theorem lis_ratio {e N D q B : ℝ} (hB : 0 < B) (h1 : 8 * e ^ 2 * N * D * q ≤ B ^ 2)
    (h2 : 8 * e ^ 2 * N * q ≤ B) : e ^ 2 * N * (D + B) * q / B ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem lis_ratio_sat : ∃ e N D q B : ℝ, 0 < B ∧ 8 * e ^ 2 * N * D * q ≤ B ^ 2 ∧
    8 * e ^ 2 * N * q ≤ B ∧ e ^ 2 * N * (D + B) * q / B ^ 2 = 1 / 4 := by
  refine ⟨1, 1, 8, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Variance of `N(N−1)` for `N ~ Bin(m, p)`: with the falling-factorial moments
`E (N)_k = (m)_k p^k`, `E[(N)_2²] = E(N)_4 + 4 E(N)_3 + 2 E(N)_2`, the variance is at most `4 m³ p³ + 2 m² p²`. -/
theorem binom_var {m p : ℝ} (hm : 3 ≤ m) (hp0 : 0 ≤ p) :
    m * (m - 1) * (m - 2) * (m - 3) * p ^ 4 + 4 * (m * (m - 1) * (m - 2)) * p ^ 3 + 2 * (m * (m - 1)) * p ^ 2
      - (m * (m - 1)) ^ 2 * p ^ 4 ≤ 4 * m ^ 3 * p ^ 3 + 2 * m ^ 2 * p ^ 2 := by
  have h4 : m * (m - 1) * (m - 2) * (m - 3) ≤ (m * (m - 1)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m - 1))
      (by linarith : (0 : ℝ) ≤ 4 * m - 6)]
  have h3 : m * (m - 1) * (m - 2) ≤ m ^ 3 := by nlinarith
  have h2 : m * (m - 1) ≤ m ^ 2 := by nlinarith
  have p4 : 0 ≤ p ^ 4 := by positivity
  have p3 : 0 ≤ p ^ 3 := by positivity
  have p2 : 0 ≤ p ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h4 p4, mul_le_mul_of_nonneg_right h3 p3, mul_le_mul_of_nonneg_right h2 p2]

/-- Two-level spectra: with `1/g ≤ 4K` and `μ + ε ≤ 2μ`, `√(K (μ+ε)/g) ≤ 2√2 K √μ`. -/
theorem flat_extra {K G μ ε : ℝ} (hK : 0 ≤ K) (hG0 : 0 ≤ G) (hG : G ≤ 4 * K) (hμ : 0 ≤ μ)
    (hme : μ + ε ≤ 2 * μ) :
    Real.sqrt (K * (μ + ε) * G) ≤ 2 * Real.sqrt 2 * K * Real.sqrt μ := by
  have hr : 2 * Real.sqrt 2 * K * Real.sqrt μ = Real.sqrt (8 * K ^ 2 * μ) := by
    rw [show 8 * K ^ 2 * μ = (2 * K) ^ 2 * 2 * μ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [hr]
  apply Real.sqrt_le_sqrt
  have : K * (μ + ε) * G ≤ K * (2 * μ) * (4 * K) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hme hK) hG hG0 (by positivity)
  nlinarith

/-- `flat_extra` is attained at `ε = μ`, `G = 4K`. -/
theorem flat_extra_tight : Real.sqrt (1 * (1 + 1) * 4) = 2 * Real.sqrt 2 * 1 * Real.sqrt 1 := by
  rw [show (1 : ℝ) * (1 + 1) * 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  simp

/-- The extra term `D K √μ/ε` is at most the main term `D μ/ε²` when `K ε ≤ √μ`. -/
theorem gap_regime {D K μ ε : ℝ} (hD : 0 ≤ D) (hμ : 0 ≤ μ) (hε : 0 < ε)
    (h : K * ε ≤ Real.sqrt μ) : D * K * Real.sqrt μ / ε ≤ D * μ / ε ^ 2 := by
  rw [div_le_div_iff₀ hε (by positivity)]
  have hs := Real.sq_sqrt hμ
  have : K * Real.sqrt μ * ε ≤ μ := by nlinarith [Real.sqrt_nonneg μ]
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hD hε.le)]

/-- `gap_regime` is attained at `K ε = √μ`. -/
theorem gap_regime_tight : (1 : ℝ) * 1 * Real.sqrt 1 / 1 = 1 * 1 / 1 ^ 2 := by simp

end InstClose
