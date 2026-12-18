import U12Q5_Chain
import U12Q5_Integral
import U12Q5_Numbers

/-!
# Orthogonality: the arithmetic of the proof

Let `w ∈ W` and `v` be unit vectors.  The quantity `w^T E[R] v` is `(1/2)(T₁ + T₀)`, where

* `T₁ = ∫_0^Υ w^T G(e^λ s) v dλ` and `w^T G v = 2π (E[χ w^T X X^T v] - P(χ=1) E[w^T X X^T v])`;
* `T₀ = (1.6/n) Σ_z E[1_{A_z} (2π ⟨w, X z⟩⟨v, X z⟩ - ⟨w, Σ_z v⟩)/‖z‖²]`, with `⟨w, X z⟩ = ⟨f_z, X⟩`,
  `⟨v, X z⟩ = ⟨f'_z, X⟩`, `⟨w, Σ_z v⟩ = ⟨f_z, f'_z⟩` and `‖f_z‖², ‖f'_z‖² ≤ S ‖z‖²` with `S ≤ n`.

Under the dual-mass bounds `ε'^{exp(2λ)}` at the widths `e^λ s` (and `ε'` at `s`), the approximate Stein identity
gives `|T₁| ≤ 18 m ∫_0^∞ ε'^{exp(2λ)} dλ ≤ 1.8 m ε'` and `|T₀| ≤ 14.4 n m ε'`; for
`ε' ≤ (δ/(n m))^20`, `|w^T E[R] v| ≤ 10^{-4} δ / n^2`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace U12Q5

variable {Ω : Type*} [MeasurableSpace Ω]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma eps_le_exp (n m δ ε : ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : ε ≤ (δ / (n * m)) ^ 20) : ε ≤ Real.exp (-5) := by
  have hx : δ / (n * m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hx0 : 0 ≤ δ / (n * m) := by positivity
  have h1 : (δ / (n * m)) ^ 20 ≤ (1 / 2) ^ 20 := pow_le_pow_left₀ hx0 hx 20
  have h2 : (1:ℝ) / 200 ≤ Real.exp (-5) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos 5)
    have := Real.exp_one_lt_d9
    have h : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have h0 := Real.exp_pos 1
    have : (Real.exp 1) ^ 5 ≤ (2.7182818286) ^ 5 := pow_le_pow_left₀ h0.le this.le 5
    linarith [show ((2.7182818286:ℝ)) ^ 5 ≤ 200 by norm_num]
  have h3 : ((1:ℝ) / 2) ^ 20 ≤ 1 / 200 := by norm_num
  linarith

/-- **Orthogonality, arithmetic of the proof.**  Under the approximate Stein identity `Lemma55` and the
second-moment bounds of the Gaussian samples, with `ε' ≤ (δ/(n m))^20`, the quantity `w^T E[R] v` is at most
`10^{-4} δ / n^2` in absolute value. -/
theorem orthogonality_arith {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Mix : (Ω → V) → Set Ω → Submodule ℝ V → ℝ → Prop} (h55 : Lemma55 μ Mix)
    {ι Z : Type*} [Fintype ι] [Fintype Z]
    (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε : ε ≤ (δ / ((n : ℝ) * m)) ^ 20)
    (W : Submodule ℝ V) (hcard : Fintype.card ι = m)
    -- the vectors `w ⊗ e_i`, `v ⊗ e_i`
    (p p' : ι → V) (hp : ∀ i, p i ∈ W) (hp1 : ∀ i, ‖p i‖ = 1) (hp'1 : ∀ i, ‖p' i‖ = 1)
    (c0 : ℝ) (hsum : ∑ i, ⟪p i, p' i⟫ = (m : ℝ) * c0)
    -- case `b = 1`: the Gaussian samples at the widths `e^λ s`, `0 < λ ≤ Υ`
    (Υ : ℝ) (g : ℝ → Ω → V) (A : ℝ → Set Ω) (Q : ℝ → Ω → ℝ)
    (hQ : ∀ l ω, Q l ω = ∑ i, ⟪p i, g l ω⟫ * ⟪p' i, g l ω⟫)
    (hg : ∀ l, Measurable (g l)) (hA : ∀ l, MeasurableSet (A l))
    (hg2 : ∀ l, Integrable (fun ω => ‖g l ω‖ ^ 2) μ)
    (hmixA : ∀ l ∈ Ioc 0 Υ, Mix (g l) (A l) W (ε ^ Real.exp (2 * l)))
    (hmixU : ∀ l ∈ Ioc 0 Υ, Mix (g l) Set.univ W (ε ^ Real.exp (2 * l)))
    (hmom : ∀ l ∈ Ioc 0 Υ, ∀ i, Integrable (fun ω => ⟪p' i, perp W (g l ω)⟫ ^ 2) μ)
    (hmom2 : ∀ l ∈ Ioc 0 Υ, ∀ i, ∫ ω, ⟪p' i, perp W (g l ω)⟫ ^ 2 ∂μ ≤ 1 / (2 * Real.pi))
    -- case `b = 0`: the sample at the width `s` and the answers `z`
    (g0 : Ω → V) (Az : Z → Set Ω) (f f' : Z → V) (nz : Z → ℝ) (S : ℝ)
    (wXz vXz : Z → Ω → ℝ) (wSv : Z → ℝ)
    (hwX : ∀ z ω, wXz z ω = ⟪f z, g0 ω⟫) (hvX : ∀ z ω, vXz z ω = ⟪f' z, g0 ω⟫)
    (hwS : ∀ z, wSv z = ⟪f z, f' z⟫)
    (hg0 : Measurable g0) (hAz : ∀ z, MeasurableSet (Az z))
    (hdisj : Pairwise (Function.onFun Disjoint Az))
    (hg02 : Integrable (fun ω => ‖g0 ω‖ ^ 2) μ)
    (hmix0 : ∀ z, Mix g0 (Az z) W ε) (hnz : ∀ z, 0 < nz z)
    (hfW : ∀ z, f z ∈ W) (hf : ∀ z, ‖f z‖ ^ 2 ≤ S * nz z) (hf' : ∀ z, ‖f' z‖ ^ 2 ≤ S * nz z)
    (hS0 : 0 ≤ S) (hSn : S ≤ n)
    (hD : ∫ ω, ‖g0 ω‖ ^ 2 ∂μ ≤ (n * m : ℝ) / (2 * Real.pi)) :
    |(1 / 2 : ℝ) * ((∫ l in Ioc 0 Υ, 2 * Real.pi *
          (∫ ω in A l, Q l ω ∂μ - μ.real (A l) * ∫ ω, Q l ω ∂μ))
        + (1.6 / n) * ∑ z, ∫ ω in Az z, (2 * Real.pi * wXz z ω * vXz z ω - wSv z) / nz z ∂μ)|
      ≤ 10 ^ (-4 : ℝ) * δ / (n : ℝ) ^ 2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hε5 := eps_le_exp n m δ ε hn' hm' hδ0 hδ1 hε
  have hε1 : ε < 1 := lt_of_le_of_lt hε5 (by
    have : Real.exp (-5) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using this)
  have hε2 : ε ≤ 1 / 2 := by
    have : ε ≤ (1 / 2) ^ 20 := by
      refine hε.trans (pow_le_pow_left₀ (by positivity) ?_ 20)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [show ((1:ℝ) / 2) ^ 20 ≤ 1 / 2 by norm_num]
  -- the pointwise bound for `b = 1`
  have hpt : ∀ l ∈ Ioc (0:ℝ) Υ,
      ‖2 * Real.pi * (∫ ω in A l, Q l ω ∂μ - μ.real (A l) * ∫ ω, Q l ω ∂μ)‖
        ≤ 18 * m * integrand ε l := by
    intro l hl
    have hlpos : 0 ≤ l := hl.1.le
    have hb0 : 0 ≤ ε ^ Real.exp (2 * l) := Real.rpow_nonneg hε0.le _
    have hb : ε ^ Real.exp (2 * l) ≤ 1 / 2 := by
      have : ε ^ Real.exp (2 * l) ≤ ε ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by
          have := Real.add_one_le_exp (2 * l); linarith)
      rw [Real.rpow_one] at this
      linarith
    have h := stein_deriv h55 (hg l) (hA l) (hg2 l) (hmixA l hl) (hmixU l hl) hb0 hb p p' hp hp1 hp'1
      (hmom l hl) (hmom2 l hl) c0 (by rw [hcard]; exact hsum)
    have hQint : ∀ ω, Q l ω = ∑ i, ⟪p i, g l ω⟫ * ⟪p' i, g l ω⟫ := hQ l
    simp only [hQint, hcard] at *
    rw [Real.norm_eq_abs]
    refine h.trans (le_of_eq ?_)
    unfold integrand; ring
  have hint_nn : 0 ≤ ∫ l in Ioi (0:ℝ), integrand ε l := by
    apply integral_nonneg; intro l; exact (integrand_pos hε0 l).le
  have hT1 : |∫ l in Ioc (0:ℝ) Υ, 2 * Real.pi *
          (∫ ω in A l, Q l ω ∂μ - μ.real (A l) * ∫ ω, Q l ω ∂μ)| ≤ 18 * m * (ε / 10) := by
    have hint : IntegrableOn (fun l => 18 * (m:ℝ) * integrand ε l) (Ioc 0 Υ) :=
      ((integrableOn_integrand hε0 hε1).mono_set Ioc_subset_Ioi_self).const_mul _
    have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc (0:ℝ) Υ)) hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ l in Ioc (0:ℝ) Υ, integrand ε l ≤ ∫ l in Ioi (0:ℝ), integrand ε l :=
      setIntegral_mono_set (integrableOn_integrand hε0 hε1)
        (ae_of_all _ fun l => (integrand_pos hε0 l).le) (ae_of_all _ Ioc_subset_Ioi_self)
    have h3 := integral_pow_exp_le_tenth hε0 hε5
    have : (0:ℝ) ≤ 18 * m := by positivity
    nlinarith
  -- the bound for `b = 0`
  have hT0 : |∑ z, ∫ ω in Az z, (2 * Real.pi * wXz z ω * vXz z ω - wSv z) / nz z ∂μ|
      ≤ 9 * n * (n * m) * ε := by
    have hD1 : (1:ℝ) ≤ n * m := by nlinarith
    have h := stein_answers h55 hg0 hAz hdisj hg02 hmix0 hε0.le hε2 f f' nz hnz S (n * m) hD1
      hfW hf hf' hS0 hD
    have e : ∀ z, ∫ ω in Az z, (2 * Real.pi * wXz z ω * vXz z ω - wSv z) / nz z ∂μ
        = ∫ ω in Az z, (2 * Real.pi / nz z) *
            (⟪f z, g0 ω⟫ * ⟪f' z, g0 ω⟫ - ⟪f z, f' z⟫ / (2 * Real.pi)) ∂μ := by
      intro z
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hwX, hvX, hwS]
      have : (2 * Real.pi) ≠ 0 := by positivity
      have := (hnz z).ne'
      field_simp
    simp_rw [e]
    refine h.trans ?_
    have : 9 * S * (n * m) * ε ≤ 9 * n * (n * m) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0.le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    exact this
  -- combine
  have hc : (1.6 / (n:ℝ)) * (9 * n * (n * m) * ε) = (1.6 / n) * (9 * n ^ 2 * m * ε) := by ring
  set T1 := ∫ l in Ioc (0:ℝ) Υ, 2 * Real.pi *
          (∫ ω in A l, Q l ω ∂μ - μ.real (A l) * ∫ ω, Q l ω ∂μ) with hT1def
  set T0 := ∑ z, ∫ ω in Az z, (2 * Real.pi * wXz z ω * vXz z ω - wSv z) / nz z ∂μ with hT0def
  have hn0 : (0:ℝ) < n := by linarith
  have hfac : |(1.6 / (n:ℝ)) * T0| ≤ (1.6 / n) * (9 * n * (n * m) * ε) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hT0 (by positivity)
  have hfin := final_module_pow n m δ ε hn' hm' hδ0 hδ1 hε0.le hε
  unfold averaged termOne termZeroModule at hfin
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
  calc 1 / 2 * |T1 + 1.6 / n * T0| ≤ 1 / 2 * (|T1| + |1.6 / n * T0|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 1 / 2 * (18 * m * (ε / 10) + (1.6 / n) * (9 * n ^ 2 * m * ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← hc]; exact add_le_add hT1 hfac
    _ ≤ _ := hfin

end U12Q5
