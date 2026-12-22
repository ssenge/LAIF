import NoiseGrowth.Cone
import NoiseGrowth.Contraction
import NoiseGrowth.Expansion

/-!
# The growth rate when rare under multiplicative noise

Theorem 1: the stochastic growth rate is at least `log lam`, equals it for noise that is constant on the
positive entries, is strictly larger otherwise, and has the second-order expansion given by the variance of
the noise under the stationary entry weights.
-/

namespace NoiseGrowth
open MeasureTheory ProbabilityTheory Filter Topology
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- The average of the expected one-step gains tends to the growth rate minus `log lam`. -/
lemma tendsto_avg_gain (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s g : ℝ)
    (hg : Tendsto (growthAvg P B Z s) atTop (𝓝 g)) :
    Tendsto (fun t : ℕ => (∑ τ ∈ Finset.range t,
      ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P) / t) atTop
      (𝓝 (g - Real.log lam)) := by
  have h1 : Tendsto (fun t : ℕ => (∫ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) t)) ∂P) / t)
      atTop (𝓝 g) := by
    have := hg.sub (growthAvg_sub_mass P hB hZ hv s)
    simpa using this
  have h2 := (h1.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log (∑ i, v i)))).sub_const
    (Real.log lam)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht
  rw [log_mass_expansion P hB hZ hlam hv hvB s t]
  field_simp
  ring

/-- Theorem 1, parts 1 and 3. -/
theorem growth_main (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) :
    ∃ γ : ℝ → ℝ, (∀ s, Tendsto (growthAvg P B Z s) atTop (𝓝 (γ s))) ∧ γ 0 = Real.log lam ∧
      (∀ s, Real.log lam ≤ γ s) ∧ (IsScalarNoise P B Z → ∀ s, γ s = Real.log lam) ∧
      (¬ IsScalarNoise P B Z → ∀ s, s ≠ 0 → Real.log lam < γ s) := by
  classical
  choose γ hγ using fun s => exists_growth P hB hZ hlam hv hvB s
  set E : Finset (n × n) := Finset.univ.filter (fun e => 0 < B e.1 e.2) with hE
  have hmem : ∀ e, e ∈ E ↔ 0 < B e.1 e.2 := fun e => by simp [hE]
  have hmean : ∀ e ∈ E, ∫ ω, Z 0 ω e ∂P = 0 := fun e he => hZ.mean_zero e ((hmem e).1 he)
  have hq0 : ∀ (x : n → ℝ) e, e ∉ E → weight B lam v x e = 0 := fun x e he =>
    weight_eq_zero lam v x (le_antisymm (not_lt.1 (mt (hmem e).2 he)) (hB.nonneg _ _))
  have hqn : ∀ s ω τ e, 0 ≤ weight B lam v (pop B s (fun σ => Z σ ω) τ) e := fun s ω τ e =>
    weight_nonneg hB.nonneg hlam hv (fun i => pop_pos hB _ _ _ i) e
  have hq1 : ∀ s ω τ, ∑ e, weight B lam v (pop B s (fun σ => Z σ ω) τ) e = 1 := fun s ω τ =>
    weight_sum hlam hv hvB (fun i => pop_pos hB _ _ _ i)
  have hav := fun s => tendsto_avg_gain P hB hZ hlam hv hvB s (γ s) (hγ s)
  have hge : ∀ s, Real.log lam ≤ γ s := by
    intro s
    have : 0 ≤ γ s - Real.log lam := by
      refine ge_of_tendsto' (hav s) fun t => div_nonneg (Finset.sum_nonneg fun τ _ => ?_)
        (Nat.cast_nonneg _)
      exact integral_nonneg fun ω => gain_nonneg P (hZ.meas 0) (hZ.bound 0) E hmean s
        (hqn s ω τ) (hq0 _) (hq1 s ω τ)
    linarith
  have heq : ∀ s, (∀ ω τ, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) = 0) →
      γ s = Real.log lam := by
    intro s h
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (γ s - Real.log lam)) := by
      refine (hav s).congr fun t => ?_
      simp [h]
    have := tendsto_nhds_unique h0 tendsto_const_nhds
    linarith
  refine ⟨γ, hγ, ?_, hge, ?_, ?_⟩
  · refine heq 0 fun ω τ => ?_
    simp [gain, hq1 0 ω τ]
  · intro hsc s
    refine heq s fun ω τ => ?_
    obtain ⟨ζ, hζ⟩ := hsc
    refine gain_eq_zero_of_const P (hZ.meas 0) (hZ.bound 0) E hmean ⟨ζ, ?_⟩ s
      (hqn s ω τ) (hq0 _) (hq1 s ω τ)
    filter_upwards [hζ] with ω' h e he
    exact h e ((hmem e).1 he)
  · intro hsc s hs
    obtain ⟨k, c, hc, hlow⟩ := weight_lower hB hlam hv hvB s M
    have hne : ¬ ∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, ∀ e ∈ E, Z 0 ω e = ζ ω := by
      rintro ⟨ζ, hζ⟩
      refine hsc ⟨ζ, ?_⟩
      filter_upwards [hζ] with ω h e he
      exact h e ((hmem e).2 he)
    obtain ⟨κ, hκ, hgap⟩ := gain_gap P (hZ.meas 0) (hZ.bound 0) E hmean hne hs hc
    have ha : ∀ τ, k ≤ τ → κ ≤
        ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P := by
      intro τ hτ
      have h := integral_mono (μ := P) (integrable_const κ)
        (integrable_gain_weight P hB hZ hlam hv hvB s τ) (fun ω => hgap _
          (fun e he => hlow _ (fun t e => hZ.bound t ω e) τ hτ e ((hmem e).1 he)) (hq0 _)
          (hq1 s ω τ))
      simpa using h
    have ha0 : ∀ τ,
        0 ≤ ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P :=
      fun τ => integral_nonneg fun ω => gain_nonneg P (hZ.meas 0) (hZ.bound 0) E hmean s
        (hqn s ω τ) (hq0 _) (hq1 s ω τ)
    have hlim : Tendsto (fun t : ℕ => κ - (k * κ) / t) atTop (𝓝 (κ - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at hlim
    have : κ ≤ γ s - Real.log lam := by
      refine le_of_tendsto_of_tendsto hlim (hav s) ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with t ht
      have htk : k ≤ t := by omega
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      rw [le_div_iff₀ ht0, sub_mul, div_mul_cancel₀ _ ht0.ne']
      rw [← Finset.sum_range_add_sum_Ico _ htk]
      have h1 := Finset.sum_nonneg (s := Finset.range k) fun τ _ => ha0 τ
      have h2 := Finset.card_nsmul_le_sum (Finset.Ico k t) _ κ
        (fun τ hτ => ha τ (Finset.mem_Ico.1 hτ).1)
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub htk] at h2
      linarith
    linarith

/-- The weighted variance is Lipschitz in the probability weights, for bounded data. -/
lemma abs_wvar_sub_le {ι : Type*} [Fintype ι] (q w z : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {M : ℝ} (hz : ∀ i, |z i| ≤ M) :
    |wvar q z - wvar w z| ≤ 3 * |M| ^ 2 * ∑ i, |q i - w i| := by
  have hzM : ∀ i, |z i| ≤ |M| := fun i => (hz i).trans (le_abs_self M)
  have hdiff : ∀ (f : ι → ℝ) (a : ℝ), (∀ i, |f i| ≤ a) →
      |∑ i, q i * f i - ∑ i, w i * f i| ≤ a * ∑ i, |q i - w i| := by
    intro f a hf
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm a]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  have hmean : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → |∑ i, p i * z i| ≤ |M| := by
    intro p hp hp1
    calc |∑ i, p i * z i| ≤ ∑ i, |p i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * |M| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hp i)]; exact mul_le_mul_of_nonneg_left (hzM i) (hp i)
      _ = |M| := by rw [← Finset.sum_mul, hp1, one_mul]
  have h2 := hdiff (fun i => z i ^ 2) (|M| ^ 2) (fun i => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hzM i) 2)
  have h1 := hdiff z |M| hzM
  have h3 : |(∑ i, q i * z i) ^ 2 - (∑ i, w i * z i) ^ 2| ≤
      (2 * |M|) * (|M| * ∑ i, |q i - w i|) := by
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith [hmean q hq hq1, hmean w hw hw1])
  have e : wvar q z - wvar w z = (∑ i, q i * z i ^ 2 - ∑ i, w i * z i ^ 2) -
      ((∑ i, q i * z i) ^ 2 - (∑ i, w i * z i) ^ 2) := by
    unfold wvar; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h2 h3).trans (le_of_eq ?_))
  ring

/-- Theorem 1, part 2. -/
theorem growth_second_order (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v u : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (hu : ∀ i, 0 < u i)
    (hBu : B.mulVec u = lam • u) (hvu : mass v u = 1) :
    ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ g : ℝ, Tendsto (growthAvg P B Z s) atTop (𝓝 g) →
      |g - Real.log lam - s ^ 2 / 2 * ∫ ω, wvar (weight B lam v u) (Z 0 ω) ∂P| ≤ C * |s| ^ 3 := by
  classical
  obtain ⟨C1, hC1, h2nd⟩ := gain_second_order M
  obtain ⟨C2, r, hC2, hr0, hr1, hcon⟩ := weight_contraction hB hlam hv hvB hu hBu hvu M
  set w := weight B lam v u with hw
  set V := ∫ ω, wvar w (Z 0 ω) ∂P with hV
  set N : ℝ := (Fintype.card (n × n) : ℝ) with hN
  set K : ℝ := 3 * |M| ^ 2 * N * C2 / 2 with hK
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C1 + K, fun s hs g hg => ?_⟩
  set E : Finset (n × n) := Finset.univ.filter (fun e => 0 < B e.1 e.2) with hE
  have hmem : ∀ e, e ∈ E ↔ 0 < B e.1 e.2 := fun e => by simp [hE]
  have hmean : ∀ e ∈ E, ∫ ω, Z 0 ω e ∂P = 0 := fun e he => hZ.mean_zero e ((hmem e).1 he)
  have hq0 : ∀ (x : n → ℝ) e, e ∉ E → weight B lam v x e = 0 := fun x e he =>
    weight_eq_zero lam v x (le_antisymm (not_lt.1 (mt (hmem e).2 he)) (hB.nonneg _ _))
  have hwn : ∀ e, 0 ≤ w e := fun e => weight_nonneg hB.nonneg hlam hv hu e
  have hw1 : ∑ e, w e = 1 := weight_sum hlam hv hvB hu
  have hint : ∀ q : n × n → ℝ, (∀ e, 0 ≤ q e) → ∑ e, q e = 1 →
      Integrable (fun ω => wvar q (Z 0 ω)) P := by
    intro q hq hq1
    have hm : Measurable fun ω => wvar q (Z 0 ω) := by
      unfold wvar
      refine (Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((measurable_coord (hZ.meas 0) i).pow_const 2)).sub ?_
      exact (Finset.measurable_sum _ fun i _ => measurable_const.mul
        (measurable_coord (hZ.meas 0) i)).pow_const 2
    exact Integrable.of_bound hm.aestronglyMeasurable (|M| ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_wvar_le q (Z 0 ω) hq hq1 (hZ.bound 0 ω))
  set a : ℕ → ℝ := fun τ =>
    ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P with ha
  have hbound : ∀ τ, |a τ - s ^ 2 / 2 * V| ≤ (C1 + K) * |s| ^ 3 + K * s ^ 2 * r ^ τ := by
    intro τ
    have hpt : ∀ ω, |gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) - s ^ 2 / 2 * V|
        ≤ (C1 + K) * |s| ^ 3 + K * s ^ 2 * r ^ τ := by
      intro ω
      set q := weight B lam v (pop B s (fun σ => Z σ ω) τ) with hq
      have hqn : ∀ e, 0 ≤ q e := fun e =>
        weight_nonneg hB.nonneg hlam hv (fun i => pop_pos hB _ _ _ i) e
      have hq1 : ∑ e, q e = 1 := weight_sum hlam hv hvB (fun i => pop_pos hB _ _ _ i)
      have h1 := h2nd Ω (n × n) P (Z 0) (hZ.meas 0) (hZ.bound 0) E hmean q hqn (hq0 _) hq1 s hs
      have hsum : ∑ e, |q e - w e| ≤ N * (C2 * (|s| + r ^ τ)) := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun e => |q e - w e|) (C2 * (|s| + r ^ τ))
          (fun e _ => hcon s hs _ (fun t e => hZ.bound t ω e) τ e)
        simpa [hN] using this
      have h2 : |(∫ ω', wvar q (Z 0 ω') ∂P) - V| ≤ 3 * |M| ^ 2 * (N * (C2 * (|s| + r ^ τ))) := by
        rw [hV, ← integral_sub (hint q hqn hq1) (hint w hwn hw1)]
        have := norm_integral_le_of_norm_le_const (μ := P)
          (C := 3 * |M| ^ 2 * (N * (C2 * (|s| + r ^ τ))))
          (f := fun ω' => wvar q (Z 0 ω') - wvar w (Z 0 ω'))
          (ae_of_all _ fun ω' => by
            rw [Real.norm_eq_abs]
            exact (abs_wvar_sub_le q w (Z 0 ω') hqn hq1 hwn hw1 (hZ.bound 0 ω')).trans
              (mul_le_mul_of_nonneg_left hsum (by positivity)))
        simpa using this
      have h3 : |s ^ 2 / 2 * (∫ ω', wvar q (Z 0 ω') ∂P) - s ^ 2 / 2 * V|
          ≤ K * |s| ^ 3 + K * s ^ 2 * r ^ τ := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)]
        refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
        rw [hK, ← sq_abs s]; ring
      have := abs_sub_le (gain P (Z 0) s q) (s ^ 2 / 2 * ∫ ω', wvar q (Z 0 ω') ∂P) (s ^ 2 / 2 * V)
      linarith
    have hi := integrable_gain_weight P hB hZ hlam hv hvB s τ
    have := norm_integral_le_of_norm_le_const (μ := P)
      (C := (C1 + K) * |s| ^ 3 + K * s ^ 2 * r ^ τ)
      (f := fun ω => gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) - s ^ 2 / 2 * V)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    rw [integral_sub hi (integrable_const _)] at this
    simpa [ha] using this
  have hav := tendsto_avg_gain P hB hZ hlam hv hvB s g hg
  have hlhs := (hav.sub_const (s ^ 2 / 2 * V)).abs
  have hrhs : Tendsto (fun t : ℕ => (C1 + K) * |s| ^ 3 + (K * s ^ 2 * (1 - r)⁻¹) / t) atTop
      (𝓝 ((C1 + K) * |s| ^ 3 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hgeo : ∑ τ ∈ Finset.range t, r ^ τ ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0 i
  have hsum : |∑ τ ∈ Finset.range t, (a τ - s ^ 2 / 2 * V)|
      ≤ t * ((C1 + K) * |s| ^ 3) + K * s ^ 2 * (1 - r)⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun τ _ => hbound τ).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeo (by positivity))
  have e : (∑ τ ∈ Finset.range t, a τ) / t - s ^ 2 / 2 * V
      = (∑ τ ∈ Finset.range t, (a τ - s ^ 2 / 2 * V)) / t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  show |(∑ τ ∈ Finset.range t, a τ) / t - s ^ 2 / 2 * V| ≤ _
  rw [e, abs_div, abs_of_pos ht0, div_le_iff₀ ht0, add_mul, div_mul_cancel₀ _ ht0.ne', mul_comm _ (t : ℝ)]
  exact hsum

end NoiseGrowth
