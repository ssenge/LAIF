import Mathlib
import NtruMain
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

/-- The critical width `c* = √(2 e^{γ-1})`. -/
noncomputable def cStar : ℝ := Real.sqrt (2 * Real.exp (Real.eulerMascheroniConstant - 1))

/-- The centre `ln(c² e^{1-γ}/2)` of the limiting law of `ln(GM/q)`. -/
noncomputable def centre (c : ℝ) : ℝ := Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)

/-- The data of a sequence of Gaussian key models: for each index `i`, a probability space `Ω i`
carrying independent `N(0, c² q_i / (2 n_i))` coefficient families `F i`, `G i` of length `n_i`, where
`n_i ≥ 2` is a power of two and `c, q_i > 0`. -/
structure KeySeqHyp {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (n : ℕ → ℕ) (c : ℝ) (q : ℕ → ℝ) (F G : ∀ i, Fin (n i) → Ω i → ℝ) : Prop where
  two_le : ∀ i, 2 ≤ n i
  pow : ∀ i, ∃ k : ℕ, n i = 2 ^ k
  c_pos : 0 < c
  q_pos : ∀ i, 0 < q i
  measF : ∀ i k, Measurable (F i k)
  measG : ∀ i k, Measurable (G i k)
  indep : ∀ i, iIndepFun (Sum.elim (F i) (G i)) (P i)
  law : ∀ i a, (P i).map (Sum.elim (F i) (G i) a)
    = gaussianReal 0 (Real.toNNReal (c ^ 2 * q i / (2 * n i)))

lemma cStar_sq : cStar ^ 2 = 2 * Real.exp (Real.eulerMascheroniConstant - 1) := by
  unfold cStar; rw [Real.sq_sqrt (by positivity)]

lemma cStar_pos : 0 < cStar := by unfold cStar; positivity

lemma centre_neg_iff (c : ℝ) (hc : 0 < c) : centre c < 0 ↔ c < cStar := by
  have hta := threshold_algebra c hc
  unfold cStar
  rw [← hta]
  unfold centre
  have : 0 < c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by positivity
  exact Real.log_neg_iff this

lemma centre_pos_iff (c : ℝ) (hc : 0 < c) : 0 < centre c ↔ cStar < c := by
  have h : Real.exp (1 - Real.eulerMascheroniConstant) * Real.exp (Real.eulerMascheroniConstant - 1) = 1 := by
    rw [← Real.exp_add]; simp
  have he := Real.exp_pos (1 - Real.eulerMascheroniConstant)
  have he' := Real.exp_pos (Real.eulerMascheroniConstant - 1)
  unfold centre
  have hp : 0 < c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by positivity
  rw [Real.log_pos_iff hp.le]
  have hs : cStar < c ↔ cStar ^ 2 < c ^ 2 := (pow_lt_pow_iff_left₀ cStar_pos.le hc.le (by norm_num)).symm
  rw [hs, cStar_sq]
  constructor
  · intro H
    have := mul_lt_mul_of_pos_right (show (1:ℝ) < c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 from H) he'
    nlinarith [h]
  · intro H
    have := mul_lt_mul_of_pos_right H he
    nlinarith [h]

lemma GM_nonneg (n : ℕ) (f g : Fin n → ℝ) : 0 ≤ GM n f g := by
  unfold GM Nm embNormSq
  exact Real.rpow_nonneg (Finset.prod_nonneg (fun j _ => by positivity)) _

section
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
  [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℝ} {q : ℕ → ℝ} {F G : ∀ i, Fin (n i) → Ω i → ℝ}

/-- The event `ε ≤ |ln(GM/q) - ln(c² e^{1-γ}/2)|` in model `i`. -/
def badSet (n : ℕ → ℕ) (c : ℝ) (q : ℕ → ℝ) (F G : ∀ i, Fin (n i) → Ω i → ℝ) (ε : ℝ) (i : ℕ) : Set (Ω i) :=
  {ω | ε ≤ |Real.log (GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i) - centre c|}

/-- The event that `(★)` holds in model `i`: `GM < q`. -/
def goodSet (n : ℕ → ℕ) (q : ℕ → ℝ) (F G : ∀ i, Fin (n i) → Ω i → ℝ) (i : ℕ) : Set (Ω i) :=
  {ω | GM (n i) (fun k => F i k ω) (fun k => G i k ω) < q i}

/-- Convergence in probability of `ln(GM/q)` to the centre `ln(c² e^{1-γ}/2)`. -/
theorem ntru_log_gm_tendsto (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P i (badSet n c q F G ε i)).toReal) atTop (𝓝 0) := by
  have hb : ∀ i, (P i (badSet n c q F G ε i)).toReal ≤ (Real.pi ^ 2 / 3 - 2) / (n i * ε ^ 2) := fun i =>
    ntru_density_threshold hΓ (P i) (n i) (H.two_le i) (H.pow i) c (q i) H.c_pos (H.q_pos i)
      (F i) (G i) (H.measF i) (H.measG i) (H.indep i) (H.law i) ε hε
  have hnR : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hden : Tendsto (fun i => (n i : ℝ) * ε ^ 2) atTop atTop :=
    hnR.atTop_mul_const (by positivity)
  have hup : Tendsto (fun i => (Real.pi ^ 2 / 3 - 2) / ((n i : ℝ) * ε ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun i => ENNReal.toReal_nonneg) hb

lemma toReal_ge_one_sub {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    1 - (μ Aᶜ).toReal ≤ (μ A).toReal := by
  have h : (1 : ℝ≥0∞) ≤ μ A + μ Aᶜ := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ A + μ Aᶜ := measure_union_le _ _
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  simpa using h2

/-- Below the threshold, `(★)` holds with probability tending to `1`. -/
theorem ntru_limit_one (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hlt : c < cStar) :
    Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1) := by
  have hμ : centre c < 0 := (centre_neg_iff c H.c_pos).2 hlt
  have hT := ntru_log_gm_tendsto P hΓ H hn (-centre c) (by linarith)
  have hsub : ∀ i, (goodSet n q F G i)ᶜ ⊆ badSet n c q F G (-centre c) i := by
    intro i ω hω
    simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    simp only [badSet, Set.mem_ofPred_eq]
    have hq := H.q_pos i
    have h1 : 1 ≤ GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i := by
      rw [le_div_iff₀ hq]; linarith
    have h0 : 0 ≤ Real.log (GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i) := Real.log_nonneg h1
    rw [abs_of_nonneg (by linarith)]; linarith
  have hlow : Tendsto (fun i => 1 - (P i (badSet n c q F G (-centre c) i)).toReal) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun i => ?_) (fun i => ?_)
  · have := toReal_ge_one_sub (P i) (goodSet n q F G i)
    have h2 : (P i (goodSet n q F G i)ᶜ).toReal ≤ (P i (badSet n c q F G (-centre c) i)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub i))
    linarith
  · have : P i (goodSet n q F G i) ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this

/-- Above the threshold, `(★)` holds with probability tending to `0`. -/
theorem ntru_limit_zero (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hgt : cStar < c) :
    Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0) := by
  have hμ : 0 < centre c := (centre_pos_iff c H.c_pos).2 hgt
  have hT := ntru_log_gm_tendsto P hΓ H hn (centre c) hμ
  have hsub : ∀ i, goodSet n q F G i ⊆ badSet n c q F G (centre c) i := by
    intro i ω hω
    simp only [goodSet, Set.mem_ofPred_eq] at hω
    simp only [badSet, Set.mem_ofPred_eq]
    have hq := H.q_pos i
    have h0 : 0 ≤ GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i :=
      div_nonneg (GM_nonneg _ _ _) hq.le
    have h1 : GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i ≤ 1 := by
      rw [div_le_iff₀ hq]; linarith
    have := Real.log_nonpos h0 h1
    rw [abs_of_nonpos (by linarith)]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun i => ENNReal.toReal_nonneg)
    (fun i => ?_)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub i))

/-- The two limit statements as an equivalence, away from the critical width:
`(★)` holds with probability tending to `1` exactly when `c < c*`, and with probability
tending to `0` exactly when `c > c*`. -/
theorem ntru_limit_iff (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hne : c ≠ cStar) :
    (Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1) ↔ c < cStar) ∧
    (Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0) ↔ cStar < c) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨fun _ => h, fun _ => ntru_limit_one P hΓ H hn h⟩, ⟨fun h0 => ?_, fun h' => absurd h (not_lt.2 h'.le)⟩⟩
    have := tendsto_nhds_unique h0 (ntru_limit_one P hΓ H hn h)
    norm_num at this
  · refine ⟨⟨fun h1 => ?_, fun h' => absurd h (not_lt.2 h'.le)⟩, ⟨fun _ => h, fun _ => ntru_limit_zero P hΓ H hn h⟩⟩
    have := tendsto_nhds_unique h1 (ntru_limit_zero P hΓ H hn h)
    norm_num at this
end

/-- The model space of the concrete sequence: `n_i = 2^(i+1)`. -/
abbrev OmegaSeq (i : ℕ) := Fin (2 ^ (i + 1)) ⊕ Fin (2 ^ (i + 1)) → ℝ

/-- Non-vacuity of the hypotheses: for all `c, q > 0` the sequence of product Gaussian models with
`n_i = 2^(i+1)` satisfies `KeySeqHyp` and `n_i → ∞`. -/
theorem keyseq_exists (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) c (fun _ => q)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      Tendsto (fun i => 2 ^ (i + 1)) atTop atTop := by
  have h := fun i => ntru_hyp_satisfiable (2 ^ (i + 1)) c q
  choose P hP hF hG hind hlaw using h
  refine ⟨P, hP, ?_, ?_⟩
  · exact ⟨fun i => by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega),
      fun i => ⟨i + 1, rfl⟩, hc, fun _ => hq, hF, hG, hind, hlaw⟩
  · refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    have : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    simp only [id]; omega

lemma one_lt_cStar : 1 < cStar := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have := (centre_neg_iff 1 one_pos).1 (by
    unfold centre
    have h2 : Real.exp (1 - Real.eulerMascheroniConstant) < 2 := by
      have h3 : Real.exp (1 - Real.eulerMascheroniConstant) ≤ Real.exp 1 := Real.exp_le_exp.2 (by
        have := Real.one_half_lt_eulerMascheroniConstant; linarith)
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp (1 - Real.eulerMascheroniConstant) < Real.exp (1 / 2) :=
        Real.exp_lt_exp.2 (by have := Real.one_half_lt_eulerMascheroniConstant; linarith)
      have h6 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hp : 0 < (1:ℝ) ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by positivity
    exact (Real.log_neg_iff hp).2 (by linarith))
  exact this

lemma cStar_lt_two : cStar < 2 := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have : (0:ℝ) < centre 2 := by
    refine (Real.log_pos_iff (by positivity)).2 ?_
    have : 1 < Real.exp (1 - Real.eulerMascheroniConstant) := Real.one_lt_exp_iff.2 (by linarith)
    nlinarith
  exact (centre_pos_iff 2 (by norm_num)).1 this

/-- Instance below the threshold: the sequence `c = 1 < c*`, `q = 1`, `n_i = 2^(i+1)`
satisfies all hypotheses, and `(★)` holds with probability tending to `1`. -/
theorem ntru_limit_one_instance (hΓ : GammaLogMoments) :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) 1 (fun _ => 1)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 1) := by
  obtain ⟨P, hP, H, hn⟩ := keyseq_exists 1 1 one_pos one_pos
  haveI := hP
  exact ⟨P, hP, H, ntru_limit_one P hΓ H hn one_lt_cStar⟩

/-- Wrong side: for `c = 2 > c*` the same sequence of models has `(★)` with probability tending
to `0`, so the conclusion `→ 1` of the lower side fails. -/
theorem ntru_limit_wrong_side (hΓ : GammaLogMoments) :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) 2 (fun _ => 1)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 0) ∧
      ¬ Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 1) := by
  obtain ⟨P, hP, H, hn⟩ := keyseq_exists 2 1 (by norm_num) one_pos
  haveI := hP
  have h0 := ntru_limit_zero P hΓ H hn cStar_lt_two
  refine ⟨P, hP, H, h0, fun h1 => ?_⟩
  have := tendsto_nhds_unique h0 h1
  norm_num at this

end NtruThreshold
