import Mathlib
import U06Z_Main
import U06Z_FinalT1
import U06M1_Numerics

open scoped Real NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology NtruThreshold

namespace U06M1

/-- The model space of the concrete key sequence `n_i = 2^(i+1)`. -/
abbrev OmegaSeq (i : ℕ) := Fin (2 ^ (i + 1)) ⊕ Fin (2 ^ (i + 1)) → ℝ

/-- Existence of a key sequence of product Gaussian models, for every `c, q > 0`. -/
lemma keyseq_exists' (c q : ℝ) :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      (∀ i k, Measurable (fun ω : OmegaSeq i => ω (Sum.inl k))) ∧
      (∀ i k, Measurable (fun ω : OmegaSeq i => ω (Sum.inr k))) ∧
      (∀ i, iIndepFun (Sum.elim (fun k (ω : OmegaSeq i) => ω (Sum.inl k))
        (fun k (ω : OmegaSeq i) => ω (Sum.inr k))) (P i)) ∧
      ∀ i a, (P i).map (Sum.elim (fun k (ω : OmegaSeq i) => ω (Sum.inl k))
        (fun k (ω : OmegaSeq i) => ω (Sum.inr k)) a)
        = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * ((2 ^ (i + 1) : ℕ) : ℝ)))) := by
  have h := fun i => ntru_hyp_satisfiable (2 ^ (i + 1)) c q
  choose P hP hF hG hind hlaw using h
  exact ⟨P, hP, hF, hG, hind, hlaw⟩

/-- Signature parameters in the continuous Gaussian model: for `c = 117/100` the probability that
the geometric mean `GM` is below `q` is at most `1500 / n`. -/
theorem falcon_success_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (q : ℝ) (hq : 0 < q)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a)
      = gaussianReal 0 (Real.toNNReal ((117 / 100 : ℝ) ^ 2 * q / (2 * n)))) :
    (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal ≤ 1500 / n := by
  obtain ⟨c1, c2⟩ := falcon_centre_bounds
  set ε := centre (117 / 100) with hε
  have hεpos : 0 < ε := by linarith
  have h := ntru_density_threshold U06Z.GammaLogMoments_proved P n hn hpow (117 / 100) q
    (by norm_num) hq F G hF hG hind hlaw ε hεpos
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmono : (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal ≤
      (P {ω | ε ≤ |Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q)
        - Real.log ((117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal := by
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
    have hc : Real.log ((117 / 100 : ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2) = ε := rfl
    rw [hc, abs_of_nonpos (by linarith)]
    linarith
  refine hmono.trans (h.trans ?_)
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hnum : Real.pi ^ 2 / 3 - 2 < 13 / 10 := by nlinarith
  have hε2 : (9 / 10000 : ℝ) < ε ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) hnpos]
  have : (Real.pi ^ 2 / 3 - 2) * n ≤ 13 / 10 * n := by
    have : 0 ≤ Real.pi ^ 2 / 3 - 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  nlinarith

/-- Along key sequences with `c = 117/100`, the probability of `GM < q` tends to `0`. -/
theorem falcon_limit_zero (q : ℝ) (hq : 0 < q)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (F G : ∀ k, Fin (2 ^ (k + 1)) → Ω k → ℝ) (hF : ∀ k i, Measurable (F k i)) (hG : ∀ k i, Measurable (G k i))
    (hind : ∀ k, iIndepFun (Sum.elim (F k) (G k)) (P k))
    (hlaw : ∀ k a, (P k).map (Sum.elim (F k) (G k) a)
      = gaussianReal 0 (Real.toNNReal ((117 / 100 : ℝ) ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) :
    Tendsto (fun k => ((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      atTop (𝓝 0) :=
  ntru_threshold_above_of_proved (117 / 100) q (by norm_num) hq
    (lt_trans cStar_bounds.2 (by norm_num)) P F G hF hG hind hlaw

/-- Non-vacuity: the hypotheses of `falcon_success_le` hold on the product Gaussian space for
`n = 2048`, and the bound is obtained as a term. -/
theorem falcon_success_le_nonvacuous (q : ℝ) (hq : 0 < q) :
    ∃ P : Measure (Fin 2048 ⊕ Fin 2048 → ℝ), IsProbabilityMeasure P ∧
      (P {ω | GM 2048 (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal ≤ 1500 / (2048 : ℕ) := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable 2048 (117 / 100) q
  haveI := hP
  exact ⟨P, hP, falcon_success_le P 2048 (by norm_num) ⟨11, by norm_num⟩ q hq _ _ hF hG hind hlaw⟩

/-- Failing case: at `c = 1` the bound `1500 / n` is false for large `n`. -/
theorem falcon_bound_fails_c_one (q : ℝ) (hq : 0 < q) :
    ∃ (P : ∀ i, Measure (OmegaSeq i)), (∀ i, IsProbabilityMeasure (P i)) ∧
      ∀ᶠ k : ℕ in atTop, 1500 / ((2 ^ (k + 1) : ℕ) : ℝ) <
        ((P k) {ω | GM (2 ^ (k + 1)) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := keyseq_exists' 1 q
  haveI := hP
  have hcs : (1 : ℝ) < cStar := (lt_trans (by norm_num) cStar_bounds.1)
  have hT := ntru_threshold_below_of_proved 1 q one_pos hq hcs P
    (fun k i ω => ω (Sum.inl i)) (fun k i ω => ω (Sum.inr i)) hF hG hind hlaw
  refine ⟨P, hP, ?_⟩
  have h0 : Tendsto (fun k : ℕ => 1500 / ((2 ^ (k + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((2 ^ (k + 1) : ℕ) : ℝ))) atTop atTop := by
      have : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      simpa using this
    exact tendsto_const_nhds.div_atTop h1
  have := (h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).and
    (hT.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  exact this.mono (fun k hk => hk.1.trans hk.2)

end U06M1
