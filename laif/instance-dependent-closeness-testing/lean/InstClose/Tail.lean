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
* `gap_argmax`, `self_norm_power`: the cut estimate and the power of the self-normalized tests of Theorem 4.
* `batch_union`: the arithmetic of the union bound over all cuts in Theorem 5.
* `flat_defect`, `choose_shift`: the variance identity and the count error of the corrected statistic of Theorem 6.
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

/-- Cut estimate of Theorem 4: for a non-increasing sequence of row lengths `Λ` with `Λ i ≥ 0`, if the top row is
at most `ν₁ + A`, row `K` is at least `ν_K`, `ν₁ − ν_K ≤ F`, row `K + 1` is at most `B`, and the margin
`ν_K − B` exceeds both `F + A` and `B`, then the largest gap between consecutive rows is at `K` (rows from 1). -/
theorem gap_argmax (Λ : ℕ → ℝ) (K : ℕ) {ν1 νK A F B : ℝ} (hmono : Antitone Λ)
    (hnn : ∀ i, 0 ≤ Λ i) (htop : Λ 1 ≤ ν1 + A) (hrowK : νK ≤ Λ K) (hF : ν1 - νK ≤ F) (hB : Λ (K + 1) ≤ B)
    (h1 : F + A < νK - B) (h2 : B < νK - B) :
    ∀ i, 1 ≤ i → i ≠ K → Λ i - Λ (i + 1) < Λ K - Λ (K + 1) := by
  intro i hi hiK
  have hgapK : νK - B ≤ Λ K - Λ (K + 1) := by linarith
  rcases lt_or_gt_of_ne hiK with hlt | hgt
  · have a1 : Λ i ≤ Λ 1 := hmono hi
    have a2 : Λ K ≤ Λ (i + 1) := hmono (by omega)
    linarith
  · have a1 : Λ i ≤ Λ (K + 1) := hmono (by omega)
    have a2 := hnn (i + 1)
    linarith

/-- `gap_argmax` has content: rows `10, 10, 1, 1, …` with `K = 1` satisfy all hypotheses. -/
theorem gap_argmax_sat :
    ∃ Λ : ℕ → ℝ, Antitone Λ ∧ (∀ i, 0 ≤ Λ i) ∧ Λ 1 ≤ 10 + 0 ∧ (10 : ℝ) ≤ Λ 1 ∧ (10 : ℝ) - 10 ≤ 0 ∧
      Λ (1 + 1) ≤ 1 ∧ (0 : ℝ) + 0 < 10 - 1 ∧ (1 : ℝ) < 10 - 1 := by
  refine ⟨fun i => if i ≤ 1 then 10 else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro i; simp only; split_ifs <;> norm_num
  all_goals norm_num

/-- Power of the self-normalized test of Theorem 4: if `S ≥ R s/2`, `V ≤ c₁ R s² + R² s²/100`, `s > 0` and
`R ≥ 100 c₁`, then `S² > 12 V`, so the test rejects. -/
theorem self_norm_power {R s c1 S V : ℝ} (hs : 0 < s) (hc1 : 0 ≤ c1) (hR : 100 * c1 ≤ R) (hR0 : 0 < R)
    (hS : R * s / 2 ≤ S) (hV : V ≤ c1 * R * s ^ 2 + R ^ 2 * s ^ 2 / 100) : 12 * V < S ^ 2 := by
  have hS0 : 0 ≤ R * s / 2 := by positivity
  have hSq : (R * s / 2) ^ 2 ≤ S ^ 2 := by nlinarith
  have hc : c1 * R * s ^ 2 ≤ R ^ 2 * s ^ 2 / 100 := by
    have : c1 * R ≤ R ^ 2 / 100 := by nlinarith
    nlinarith [sq_nonneg s]
  nlinarith [sq_pos_of_pos hs, sq_pos_of_pos hR0, mul_pos (sq_pos_of_pos hR0) (sq_pos_of_pos hs)]

/-- `self_norm_power` has content: `R = 100`, `s = 1`, `c₁ = 1`, `S = 50`, `V = 200` satisfy all hypotheses. -/
theorem self_norm_power_sat :
    ∃ R s c1 S V : ℝ, 0 < s ∧ 0 ≤ c1 ∧ 100 * c1 ≤ R ∧ 0 < R ∧ R * s / 2 ≤ S ∧
      V ≤ c1 * R * s ^ 2 + R ^ 2 * s ^ 2 / 100 ∧ 12 * V < S ^ 2 :=
  ⟨100, 1, 1, 50, 200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Union bound of Theorem 5: with `B ≥ 18 log(12 d)` batches, `d` cuts that each fire with probability at most
`exp(−B/18)` (Hoeffding at margin `1/3 − 1/6`) fire together with probability at most `1/12`. -/
theorem batch_union {d B : ℝ} (hd : 0 < d) (hB : 18 * Real.log (12 * d) ≤ B) :
    d * Real.exp (-(B / 18)) ≤ 1 / 12 := by
  have h2 : Real.exp (-(B / 18)) ≤ Real.exp (-Real.log (12 * d)) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg (Real.log (12 * d)), Real.exp_log (by positivity)] at h2
  calc d * Real.exp (-(B / 18)) ≤ d * (12 * d)⁻¹ := mul_le_mul_of_nonneg_left h2 hd.le
    _ = 1 / 12 := by field_simp

/-- `batch_union` is tight: at `B = 18 log(12 d)` the bound holds with equality, and the Hoeffding exponent
`2 (1/3 − 1/6)²` equals `1/18`. -/
theorem batch_union_tight {d : ℝ} (hd : 0 < d) :
    d * Real.exp (-(18 * Real.log (12 * d) / 18)) = 1 / 12 ∧ 2 * ((1 : ℝ) / 3 - 1 / 6) ^ 2 = 1 / 18 := by
  refine ⟨?_, by norm_num⟩
  rw [show 18 * Real.log (12 * d) / 18 = Real.log (12 * d) by ring, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Variance identity of Theorem 6: for light eigenvalues `lam i` (`i ∈ s`, `D = |s|`, mass `μ`) and
`u i = lam i − μ/D`, the heterogeneity term plus the count term equals `(μ/D) Σ u² + Σ u³`. -/
theorem flat_defect {ι : Type*} (s : Finset ι) (lam : ι → ℝ) {D μ : ℝ} (hD : (s.card : ℝ) = D) (hD0 : D ≠ 0)
    (hμ : ∑ i ∈ s, lam i = μ) (hμ0 : μ ≠ 0) :
    ∑ i ∈ s, lam i ^ 3 - (∑ i ∈ s, lam i ^ 2) ^ 2 / μ + (∑ i ∈ s, lam i ^ 2 - μ ^ 2 / D) ^ 2 / μ
      = μ / D * ∑ i ∈ s, (lam i - μ / D) ^ 2 + ∑ i ∈ s, (lam i - μ / D) ^ 3 := by
  set c := μ / D with hc
  have e2 : ∑ i ∈ s, (lam i - c) ^ 2 = ∑ i ∈ s, lam i ^ 2 - 2 * c * ∑ i ∈ s, lam i + D * c ^ 2 := by
    rw [show ∑ i ∈ s, (lam i - c) ^ 2 = ∑ i ∈ s, (lam i ^ 2 - 2 * c * lam i + c ^ 2) from
      Finset.sum_congr rfl (fun i _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
  have e3 : ∑ i ∈ s, (lam i - c) ^ 3
      = ∑ i ∈ s, lam i ^ 3 - 3 * c * ∑ i ∈ s, lam i ^ 2 + 3 * c ^ 2 * ∑ i ∈ s, lam i - D * c ^ 3 := by
    rw [show ∑ i ∈ s, (lam i - c) ^ 3 = ∑ i ∈ s, (lam i ^ 3 - 3 * c * lam i ^ 2 + 3 * c ^ 2 * lam i - c ^ 3) from
      Finset.sum_congr rfl (fun i _ => by ring)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
  rw [e2, e3, hμ, hc]
  field_simp
  ring

/-- `flat_defect` has content: for a flat light part (`lam i = μ/D` on `s`) both sides vanish. -/
theorem flat_defect_zero {ι : Type*} (s : Finset ι) (lam : ι → ℝ) {D μ : ℝ} (hflat : ∀ i ∈ s, lam i = μ / D) :
    μ / D * ∑ i ∈ s, (lam i - μ / D) ^ 2 + ∑ i ∈ s, (lam i - μ / D) ^ 3 = 0 := by
  rw [Finset.sum_eq_zero (fun i hi => by rw [hflat i hi]; ring),
    Finset.sum_eq_zero (fun i hi => by rw [hflat i hi]; ring)]
  ring

/-- `flat_defect` is not degenerate: for light eigenvalues `3/10, 1/10` (`D = 2`, `μ = 2/5`) its left side is `1/250`. -/
theorem flat_defect_nonflat :
    let lam : Fin 2 → ℝ := ![3 / 10, 1 / 10]
    ∑ i, lam i ^ 3 - (∑ i, lam i ^ 2) ^ 2 / (2 / 5) + (∑ i, lam i ^ 2 - (2 / 5) ^ 2 / 2) ^ 2 / (2 / 5) = 1 / 250 := by
  simp [Fin.sum_univ_two]
  norm_num

/-- Count error of Theorem 6: removing `A` of `N` boxes changes `C(N, 2)` by at most `A N`. -/
theorem choose_shift {N A : ℝ} (hA : 0 ≤ A) :
    N * (N - 1) / 2 - (N - A) * (N - A - 1) / 2 ≤ A * N := by
  nlinarith [mul_nonneg hA hA]

/-- `choose_shift` has content: for `A = 1` the change is exactly `N − 1`, so the bound `A N` is attained up to `1`. -/
theorem choose_shift_tight (N : ℝ) : N * (N - 1) / 2 - (N - 1) * (N - 1 - 1) / 2 = N - 1 := by ring

end InstClose
