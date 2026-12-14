import FinIdent.Penalty

/-!
# Theorem 3: minimax lower bound, attainment and sample size

* `component_lower_bound`: if the error of the parameter estimate has risk at least `1/(n I)` (the local asymptotic
  minimax theorem, stated as the hypothesis `MinimaxBound`), then the component of the encoder error along `v`,
  which equals `-‖v‖` times the parameter error, has risk at least `‖v‖²/(n I)`.
* `attain_avar`: an estimator that is asymptotically linear with influence `‖v‖ s / I` (hypothesis
  `AsymptoticVariance`) has asymptotic variance `‖v‖²/I`, with `I = ∫ s²`.
* `sample_size_iff`: with `I = 2ρ²(1 - ρ^m)‖v‖²/(1 - ρ²)` (`m = k - 1` for a field of pure Hermite degree `k`), the
  bound `‖v‖²/(n I)` equals `ε²` iff `n = (1 - ρ²)/(2ρ²(1 - ρ^m) ε²)`.
* `sample_const_tendsto_one`: the constant `(1 - ρ²)/(2ρ²(1 - ρ^m))` tends to `1/m` as `ρ → 1`.
* `mixed_degree_ge`: for a field with parts of several degrees, the variance `c Σ ‖v_k‖²/(4 w_k) / ‖v‖²` of the
  per-degree estimator is at least `‖v‖² / I` with `I = Σ 4 w_k ‖v_k‖² / c` (Cauchy-Schwarz).
-/

namespace FinIdent

open MeasureTheory Filter Topology Finset

/-- The local asymptotic minimax theorem in the form used here (Asymptotic Statistics, Theorem 8.11, reference [2]
of the README): the scaled risk of every estimator of the parameter is at least the inverse Fisher information. -/
def MinimaxBound (n I risk : ℝ) : Prop := 1 / (n * I) ≤ risk

theorem component_lower_bound (n I nv riskθ : ℝ) (h : MinimaxBound n I riskθ) :
    nv ^ 2 / (n * I) ≤ nv ^ 2 * riskθ := by
  unfold MinimaxBound at h
  rw [show nv ^ 2 / (n * I) = nv ^ 2 * (1 / (n * I)) by ring]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg nv)

/-- The component error is `-‖v‖` times the parameter error, so its square is `‖v‖²` times the squared parameter
error, and the risk bound `1/(n I)` becomes `‖v‖²/(n I)`. -/
theorem component_sq (nv eθ : ℝ) : (-nv * eθ) ^ 2 = nv ^ 2 * eθ ^ 2 := by ring

theorem attain_avar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Ω → ℝ) (nv V : ℝ)
    (hI : 0 < ∫ ω, s ω ^ 2 ∂μ) (hV : AsymptoticVariance μ V fun ω => nv * s ω / ∫ ω, s ω ^ 2 ∂μ) :
    V = nv ^ 2 / ∫ ω, s ω ^ 2 ∂μ := by
  unfold AsymptoticVariance at hV
  set I := ∫ ω, s ω ^ 2 ∂μ
  have : (fun ω => (nv * s ω / I) ^ 2) = fun ω => (nv ^ 2 / I ^ 2) * s ω ^ 2 := by
    funext ω; field_simp
  rw [hV, this, integral_const_mul]
  field_simp
  rfl

theorem sample_size_iff (ρ nv n ε : ℝ) (m : ℕ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 1 ≤ m) (hnv : nv ≠ 0)
    (hn : 0 < n) (hε : 0 < ε) :
    nv ^ 2 / (n * (2 * ρ ^ 2 * (1 - ρ ^ m) * nv ^ 2 / (1 - ρ ^ 2))) = ε ^ 2 ↔
      n = (1 - ρ ^ 2) / (2 * ρ ^ 2 * (1 - ρ ^ m) * ε ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h2 : 0 < 1 - ρ ^ m := by
    have : ρ ^ m < 1 := pow_lt_one₀ hρ.le hρ1 (by omega)
    linarith
  have hnv2 : 0 < nv ^ 2 := by positivity
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

theorem one_sub_pow_eq (ρ : ℝ) (m : ℕ) : 1 - ρ ^ m = (1 - ρ) * ∑ i ∈ range m, ρ ^ i := by
  have := geom_sum_mul ρ m
  linarith [this]

theorem sample_const_tendsto_one (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun ρ : ℝ => (1 - ρ ^ 2) / (2 * ρ ^ 2 * (1 - ρ ^ m))) (𝓝[<] 1) (𝓝 (1 / (m : ℝ))) := by
  have hcont : ContinuousAt (fun ρ : ℝ => (1 + ρ) / (2 * ρ ^ 2 * ∑ i ∈ range m, ρ ^ i)) 1 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp; omega
  have hval : (1 + (1 : ℝ)) / (2 * 1 ^ 2 * ∑ i ∈ range m, (1 : ℝ) ^ i) = 1 / (m : ℝ) := by
    simp; field_simp; ring
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [hval] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ1 : ρ < 1 := hρ
  have h1 : (1 : ℝ) - ρ ≠ 0 := by linarith
  rw [one_sub_pow_eq ρ m, show (1 : ℝ) - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
  rw [show 2 * ρ ^ 2 * ((1 - ρ) * ∑ i ∈ range m, ρ ^ i) = (1 - ρ) * (2 * ρ ^ 2 * ∑ i ∈ range m, ρ ^ i) by ring]
  rw [mul_div_mul_left _ _ h1]

theorem mixed_degree_ge {ι : Type*} (S : Finset ι) (a w : ι → ℝ) (c : ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hw : ∀ i ∈ S, 0 < w i) (hc : 0 < c) (hA : 0 < ∑ i ∈ S, a i) :
    (∑ i ∈ S, a i) / (∑ i ∈ S, 4 * w i * a i / c) ≤ c * (∑ i ∈ S, a i / (4 * w i)) / ∑ i ∈ S, a i := by
  have hcs : (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, a i / (4 * w i)) * ∑ i ∈ S, 4 * w i * a i := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul S
    · intro i hi; have := hw i hi; have := ha i hi; positivity
    · intro i hi; have := hw i hi; have := ha i hi; positivity
    · intro i hi
      have := (hw i hi).ne'
      apply le_of_eq; field_simp
  have hB : 0 < ∑ i ∈ S, 4 * w i * a i := by
    obtain ⟨j, hj, hpos⟩ : ∃ j ∈ S, 0 < a j := by
      by_contra h; push Not at h
      have : ∑ i ∈ S, a i ≤ 0 := sum_nonpos fun i hi => h i hi
      linarith
    exact lt_of_lt_of_le (by have := hw j hj; positivity : 0 < 4 * w j * a j)
      (single_le_sum (f := fun i => 4 * w i * a i) (fun i hi => by have := hw i hi; have := ha i hi; positivity) hj)
  have hsplit : ∑ i ∈ S, 4 * w i * a i / c = (∑ i ∈ S, 4 * w i * a i) / c := by
    rw [sum_div]
  rw [hsplit, div_le_div_iff₀ (by positivity) hA]
  have := mul_le_mul_of_nonneg_left hcs hc.le
  field_simp
  nlinarith [this]

/-- Non-vacuity: at `ρ = 1/2`, `m = 1`, `‖v‖ = 1`, `ε = 1` the sample size is `n = 3`, and two degrees with weights
`1/4` and `1/2` give a strict inequality in `mixed_degree_ge` (`2/3 < 3/4`, with `c = 1`). -/
theorem minimax_nonvacuous :
    (1 : ℝ) ^ 2 / (3 * (2 * (1 / 2) ^ 2 * (1 - (1 / 2) ^ 1) * 1 ^ 2 / (1 - (1 / 2) ^ 2))) = 1 ^ 2 ∧
      (1 + 1 : ℝ) / ((4 * (1 / 4) * 1 / 1) + (4 * (1 / 2) * 1 / 1)) <
        1 * ((1 : ℝ) / (4 * (1 / 4)) + 1 / (4 * (1 / 2))) / (1 + 1) := by
  norm_num

end FinIdent
