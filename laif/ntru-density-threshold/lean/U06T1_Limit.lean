import Mathlib
import NtruMain
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

/-- The threshold constant `c* = sqrt (2 e^{γ-1})`. -/
noncomputable def cStar : ℝ := Real.sqrt (2 * Real.exp (Real.eulerMascheroniConstant - 1))

/-- The centre `ln (c² e^{1-γ} / 2)` of the concentration in Theorem 1. -/
noncomputable def centre (c : ℝ) : ℝ := Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)

lemma cStar_sq : cStar ^ 2 = 2 * Real.exp (Real.eulerMascheroniConstant - 1) := by
  unfold cStar; rw [Real.sq_sqrt (by positivity)]

lemma centre_neg_iff (c : ℝ) (hc : 0 < c) : centre c < 0 ↔ c < cStar := by
  unfold centre
  rw [Real.log_neg_iff (by positivity)]
  exact threshold_algebra c hc

lemma centre_pos_iff (c : ℝ) (hc : 0 < c) : 0 < centre c ↔ cStar < c := by
  have hs : 0 < cStar := by unfold cStar; positivity
  have h : Real.exp (1 - Real.eulerMascheroniConstant) * Real.exp (Real.eulerMascheroniConstant - 1) = 1 := by
    rw [← Real.exp_add]; simp
  have he := Real.exp_pos (1 - Real.eulerMascheroniConstant)
  have hs2 := cStar_sq
  unfold centre
  rw [Real.log_pos_iff (by positivity)]
  constructor
  · intro H
    by_contra hcon
    push_neg at hcon
    have : c ^ 2 ≤ cStar ^ 2 := by nlinarith
    rw [hs2] at this
    have := mul_le_mul_of_nonneg_right this he.le
    nlinarith
  · intro H
    have : cStar ^ 2 < c ^ 2 := by nlinarith
    rw [hs2] at this
    have := mul_lt_mul_of_pos_right this he
    nlinarith

lemma GM_nonneg (n : ℕ) (f g : Fin n → ℝ) : 0 ≤ GM n f g := by
  unfold GM Nm embNormSq
  apply Real.rpow_nonneg
  exact Finset.prod_nonneg (fun j _ => by positivity)

/-- Fixed `n`, `c < c*`: `P(GM ≥ q) ≤ (π²/3 - 2)/(n μ²)` with `μ = centre c`. -/
theorem ntru_fail_prob_below (hΓ : GammaLogMoments)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hcs : c < cStar)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) :
    (P {ω | q ≤ GM n (fun k => F k ω) (fun k => G k ω)}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * (centre c) ^ 2) := by
  have hμ : centre c < 0 := (centre_neg_iff c hc).2 hcs
  have h := ntru_density_threshold hΓ P n hn hpow c q hc hq F G hF hG hind hlaw (-centre c) (by linarith)
  have hsq : (-centre c) ^ 2 = (centre c) ^ 2 := by ring
  rw [hsq] at h
  refine le_trans ?_ h
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have h1 : 1 ≤ GM n (fun k => F k ω) (fun k => G k ω) / q := by
    rw [le_div_iff₀ hq]; linarith
  have h2 : 0 ≤ Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) := Real.log_nonneg h1
  unfold centre at *
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Fixed `n`, `c > c*`: `P(GM < q) ≤ (π²/3 - 2)/(n μ²)` with `μ = centre c`. -/
theorem ntru_success_prob_above (hΓ : GammaLogMoments)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hcs : cStar < c)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) :
    (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * (centre c) ^ 2) := by
  have hμ : 0 < centre c := (centre_pos_iff c hc).2 hcs
  have h := ntru_density_threshold hΓ P n hn hpow c q hc hq F G hF hG hind hlaw (centre c) hμ
  refine le_trans ?_ h
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hnn := GM_nonneg n (fun k => F k ω) (fun k => G k ω)
  have h1 : GM n (fun k => F k ω) (fun k => G k ω) / q < 1 := by
    rw [div_lt_one hq]; exact hω
  have h2 : Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) ≤ 0 := by
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact (Real.log_neg (by positivity) h1).le
  unfold centre at *
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma bound_tendsto (A μ : ℝ) :
    Tendsto (fun k : ℕ => A / (((2 ^ (k + 1) : ℕ) : ℝ) * μ ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (((2 ^ (k + 1) : ℕ) : ℝ))) atTop atTop := by
    have : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
    simpa using this
  by_cases hμ : μ = 0
  · simp [hμ]
  · have hμ2 : 0 < μ ^ 2 := by positivity
    have := (h1.atTop_mul_const hμ2)
    exact Tendsto.div_atTop tendsto_const_nhds this

/-- Theorem 1 (b), `c < c*`: along `n = 2, 4, 8, …`, `P(GM < q) → 1`.  The probability spaces and the
Gaussian coefficient families may be chosen freely for each `n`. -/
theorem ntru_threshold_below (hΓ : GammaLogMoments) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) (hcs : c < cStar)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (F G : ∀ k, Fin (2 ^ (k + 1)) → Ω k → ℝ) (hF : ∀ k i, Measurable (F k i)) (hG : ∀ k i, Measurable (G k i))
    (hind : ∀ k, iIndepFun (Sum.elim (F k) (G k)) (P k))
    (hlaw : ∀ k a, (P k).map (Sum.elim (F k) (G k) a)
      = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) :
    Tendsto (fun k => ((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      atTop (𝓝 1) := by
  have hb : ∀ k, (((P k) {ω | q ≤ GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω)}).toReal)
      ≤ (Real.pi ^ 2 / 3 - 2) / (((2 ^ (k + 1) : ℕ) : ℝ) * (centre c) ^ 2) := by
    intro k
    refine ntru_fail_prob_below hΓ (P k) (2 ^ (k + 1)) ?_ ⟨k + 1, rfl⟩ c q hc hq hcs (F k) (G k)
      (hF k) (hG k) (hind k) (hlaw k)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlow : ∀ k, 1 - (Real.pi ^ 2 / 3 - 2) / (((2 ^ (k + 1) : ℕ) : ℝ) * (centre c) ^ 2)
      ≤ (((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal) := by
    intro k
    set S := {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}
    set B := {ω | q ≤ GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω)}
    have hcov : (P k) Set.univ ≤ (P k) S + (P k) B := by
      refine (measure_mono ?_).trans (measure_union_le S B)
      intro ω _
      rcases lt_or_ge (GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω)) q with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [measure_univ] at hcov
    have hS : (P k) S ≠ ⊤ := measure_ne_top _ _
    have hB : (P k) B ≠ ⊤ := measure_ne_top _ _
    have := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hB⟩) hcov)
    rw [ENNReal.toReal_add hS hB, ENNReal.toReal_one] at this
    linarith [hb k]
  have hup : ∀ k, (((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal) ≤ 1 := by
    intro k
    have := prob_le_one (μ := P k) (s := {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q})
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hT := bound_tendsto (Real.pi ^ 2 / 3 - 2) (centre c)
  have hT' : Tendsto (fun k : ℕ => 1 - (Real.pi ^ 2 / 3 - 2) / (((2 ^ (k + 1) : ℕ) : ℝ) * (centre c) ^ 2))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT' tendsto_const_nhds hlow hup

/-- Theorem 1 (b), `c > c*`: along `n = 2, 4, 8, …`, `P(GM < q) → 0`. -/
theorem ntru_threshold_above (hΓ : GammaLogMoments) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) (hcs : cStar < c)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (F G : ∀ k, Fin (2 ^ (k + 1)) → Ω k → ℝ) (hF : ∀ k i, Measurable (F k i)) (hG : ∀ k i, Measurable (G k i))
    (hind : ∀ k, iIndepFun (Sum.elim (F k) (G k)) (P k))
    (hlaw : ∀ k a, (P k).map (Sum.elim (F k) (G k) a)
      = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) :
    Tendsto (fun k => ((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      atTop (𝓝 0) := by
  have hb : ∀ k, (((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      ≤ (Real.pi ^ 2 / 3 - 2) / (((2 ^ (k + 1) : ℕ) : ℝ) * (centre c) ^ 2) := by
    intro k
    refine ntru_success_prob_above hΓ (P k) (2 ^ (k + 1)) ?_ ⟨k + 1, rfl⟩ c q hc hq hcs (F k) (G k)
      (hF k) (hG k) (hind k) (hlaw k)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact squeeze_zero (fun k => ENNReal.toReal_nonneg) hb (bound_tendsto _ _)

/-- Non-vacuity: both regimes are nonempty (`c* ≈ 1.14` lies strictly between `1` and `2`),
and the centre is nonzero away from `c*`, so the bounds are informative. -/
theorem cStar_between : 1 < cStar ∧ cStar < 2 := by
  have h := cStar_sq
  have hs : 0 < cStar := by unfold cStar; positivity
  have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have e1 : Real.exp (Real.eulerMascheroniConstant - 1) < 1 := by
    exact Real.exp_lt_one_iff.2 (by linarith)
  have e2 : (1:ℝ) / 2 < Real.exp (Real.eulerMascheroniConstant - 1) := by
    have := Real.add_one_lt_exp (x := Real.eulerMascheroniConstant - 1) (by linarith)
    linarith
  constructor <;> nlinarith

/-- Non-vacuity of part (b): the hypotheses hold for the product Gaussian measure, so the limit
statements are instances (here for `c = 1 < c*`). -/
theorem ntru_threshold_below_nonvacuous (hΓ : GammaLogMoments) (q : ℝ) (hq : 0 < q) :
    Tendsto (fun k => ((Measure.pi (fun _ : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) =>
        gaussianReal 0 (Real.toNNReal (1 ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))))
      {ω | GM (2 ^ (k + 1)) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal)
      atTop (𝓝 1) := by
  have hc : (1:ℝ) < cStar := cStar_between.1
  refine ntru_threshold_below hΓ 1 q one_pos hq hc
    (Ω := fun k => Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) → ℝ)
    (fun k => Measure.pi (fun _ => gaussianReal 0 (Real.toNNReal (1 ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))))
    (fun k i ω => ω (Sum.inl i)) (fun k i ω => ω (Sum.inr i))
    (fun k i => measurable_pi_apply _) (fun k i => measurable_pi_apply _) ?_ ?_
  · intro k
    have := iIndepFun_pi (μ := fun _ : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) =>
      gaussianReal 0 (Real.toNNReal (1 ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    convert this using 1
    funext a ω; cases a <;> rfl
  · intro k a
    have e : Sum.elim (fun i (ω : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) → ℝ) => ω (Sum.inl i))
        (fun i (ω : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) → ℝ) => ω (Sum.inr i)) a = fun ω => ω a := by
      cases a <;> rfl
    rw [e]
    exact (measurePreserving_eval (fun _ : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) =>
      gaussianReal 0 (Real.toNNReal (1 ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) a).map_eq

end NtruThreshold
