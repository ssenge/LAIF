import MlweH2b

/-!
# Lemma 8, estimation and costs

There are N + 1 hybrid estimates and Nkq residue estimates. The union bound
gives 1 − (N + 1 + Nkq)/(8Nkq), which is at least 3/4 exactly when
N + 1 ≤ Nkq. In particular kq ≥ 2 suffices. For k = q = 1 this lower
bound is strictly less than 3/4.

The statistical and truncation errors add to 0.0725 δ/N. Four such errors
cost 0.29 δ/N in hybrid selection, leaving 0.685 δ/N. Two more errors
leave a separation of 0.54 δ/N.

Lean: cost model with named primitive costs. One run of D consumes one
copy of its advice. One input sample is the second primitive. Each residue
run consumes m input samples and each hybrid run consumes zero input samples.
-/

open Real MeasureTheory ProbabilityTheory MlweD MlweH

noncomputable section

namespace U11H

/-- Two-sided bound from *Probability Inequalities for Sums of Bounded Random
Variables* (1963), Theorem 2, for independent runs in [0,1].
P(|average − mean| ≥ t) ≤ 2 exp(−2 T t²). -/
def Hoeffding : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ}, 0 < T → ∀ X : Fin T → Ω → ℝ,
    (∀ i, Measurable (X i)) → (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) →
    iIndepFun X μ → ∀ {t : ℝ}, 0 ≤ t →
    μ.real {ω | t ≤ |(∑ i, (X i ω - μ[X i])) / T|} ≤ 2 * exp (-2 * T * t ^ 2)

/-- Statistical error before truncation. -/
def eta0 (N : ℕ) (δ : ℝ) : ℝ := δ / (16 * N)

/-- The empirical average of a group of T runs. -/
def runAverage {Ω : Type} {T : ℕ} (X : Fin T → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / T

/-- The average of the T expectations. -/
def runMean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {T : ℕ}
    (X : Fin T → Ω → ℝ) : ℝ := (∑ i, μ[X i]) / T

/-- The probability of a deviation of at least η₀ in one group. -/
def PerEstimate (N k q : ℕ) (δ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin (T8 N k q δ) → Ω → ℝ), (∀ i, Measurable (X i)) →
    (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) → iIndepFun X μ →
    μ.real {ω | eta0 N δ ≤ |runAverage X ω - runMean μ X|} ≤ 1 / (8 * N * k * q)

variable {N k m q : ℕ} {δ : ℝ}

theorem exponential_bound (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q) (hδ : 0 < δ) :
    2 * exp (-2 * T8 N k q δ * eta0 N δ ^ 2) ≤ 1 / (8 * N * k * q) := by
  rw [neg_mul, neg_mul]
  exact MlweConstants.hoeffding_T (N := (N : ℝ)) (k := k) (q := q)
    (by exact_mod_cast hN) (by exact_mod_cast hk) (by exact_mod_cast hq) hδ

theorem single_estimate (H : Hoeffding) (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hδ : 0 < δ) : PerEstimate N k q δ := by
  intro Ω _ μ _ X hm hb hi
  have ht : 0 ≤ eta0 N δ := by unfold eta0; positivity
  have h := H (μ := μ) (T8_pos hN hk hq hδ) X hm hb hi ht
  simp only [Finset.sum_sub_distrib, sub_div] at h
  exact h.trans (exponential_bound hN hk hq hδ)

/-- The numerical observation of a binary outcome. -/
def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- The T independent binary observations have mean p, including p = 0 and p = 1. -/
def BinaryEstimate (N k q : ℕ) (δ : ℝ) : Prop :=
  ∀ p : unitInterval,
    (Measure.pi (fun _ : Fin (T8 N k q δ) => bernoulliMeasure true false p)).real
      {ω | eta0 N δ ≤ |(∑ i, bitValue (ω i)) / (T8 N k q δ : ℝ) - (p : ℝ)|} ≤
      1 / (8 * N * k * q)

theorem binary_estimate (hT : 0 < T8 N k q δ) (h : PerEstimate N k q δ) :
    BinaryEstimate N k q δ := by
  intro p
  let ν := bernoulliMeasure true false p
  let μ := Measure.pi (fun _ : Fin (T8 N k q δ) => ν)
  let X : Fin (T8 N k q δ) → (Fin (T8 N k q δ) → Bool) → ℝ :=
    fun i ω => bitValue (ω i)
  have hm : Measurable bitValue := Measurable.of_discrete
  have hb : ∀ b, bitValue b ∈ Set.Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp [bitValue]
  have hi : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin (T8 N k q δ) => ν) (X := fun _ => bitValue)
      (fun _ => hm.aemeasurable)
  have he : ∀ i, μ[X i] = (p : ℝ) := by
    intro i
    have hp := measurePreserving_eval (fun _ : Fin (T8 N k q δ) => ν) i
    calc
      μ[X i] = ∫ b, bitValue b ∂(Measure.map (Function.eval i) μ) :=
        (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ b, bitValue b ∂ν := by
        rw [show Measure.map (Function.eval i) μ = ν from hp.map_eq]
      _ = (p : ℝ) := by
        simpa [bitValue, smul_eq_mul] using integral_bernoulliMeasure true false p bitValue
  have hmean : runMean μ X = (p : ℝ) := by
    unfold runMean
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hT.ne')
  have hp := h μ X (fun i => hm.comp (measurable_pi_apply i)) (fun _ _ => hb _) hi
  rw [hmean] at hp
  exact hp

/-- The index of an estimate, before choosing a run within its group. -/
abbrev Batch (N k q : ℕ) := Fin (N + 1) ⊕ (Fin N × Fin k × Fin q)

/-- Uniform lower bound on the probability that every estimate is accurate. -/
def lowerBound (N k q : ℕ) : ℝ :=
  1 - ((N + 1 + N * k * q : ℕ) : ℝ) / (8 * N * k * q)

theorem batch_card (N k q : ℕ) : Fintype.card (Batch N k q) = N + 1 + N * k * q := by
  simp [Batch, Nat.mul_assoc]

theorem lowerBound_iff (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    3 / 4 ≤ lowerBound N k q ↔ N + 1 ≤ N * k * q := by
  have hd : (0 : ℝ) < 8 * N * k * q := by positivity
  unfold lowerBound
  rw [le_sub_comm, div_le_iff₀ hd]
  push_cast
  constructor
  · intro h
    have h' : (N : ℝ) + 1 ≤ (N : ℝ) * k * q := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (N : ℝ) + 1 ≤ (N : ℝ) * k * q := by exact_mod_cast h
    linarith

theorem lowerBound_three_quarters (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (h : 2 ≤ k * q) : 3 / 4 ≤ lowerBound N k q := by
  apply (lowerBound_iff hN hk hq).2
  have hmul := Nat.mul_le_mul_left N h
  rw [← Nat.mul_assoc] at hmul
  omega

/-- Targets may depend on earlier observations. Only the marginal tail
probabilities enter the union bound. -/
def JointEstimate (N k q : ℕ) (δ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a v : Batch N k q → Ω → ℝ),
    (∀ j, MeasurableSet {ω | eta1 N δ < |a j ω - v j ω|}) →
    (∀ j, μ.real {ω | eta1 N δ < |a j ω - v j ω|} ≤ 1 / (8 * N * k * q)) →
    lowerBound N k q ≤ μ.real {ω | ∀ j, |a j ω - v j ω| ≤ eta1 N δ}

theorem joint_estimate (N k q : ℕ) (δ : ℝ) : JointEstimate N k q δ := by
  intro Ω _ μ _ a v hm hb
  let bad (j : Batch N k q) := {ω | eta1 N δ < |a j ω - v j ω|}
  have hu : MeasurableSet (⋃ j, bad j) := MeasurableSet.iUnion hm
  have he : {ω | ∀ j, |a j ω - v j ω| ≤ eta1 N δ} = (⋃ j, bad j)ᶜ := by
    ext ω
    simp [bad]
  rw [he, measureReal_compl hu, probReal_univ]
  unfold lowerBound
  apply sub_le_sub_left
  calc
    μ.real (⋃ j, bad j) ≤ ∑ j, μ.real (bad j) :=
      measureReal_iUnion_fintype_le (μ := μ) bad
    _ ≤ ∑ _j : Batch N k q, 1 / (8 * (N : ℝ) * k * q) :=
      Finset.sum_le_sum fun j _ => hb j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, batch_card, nsmul_eq_mul, ← div_eq_mul_one_div]

/-- Joint accuracy for averages whose means have truncation error at most
δ/(100N). Independence is required only within each group. -/
def BatchEstimates (N k q : ℕ) (δ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Batch N k q → Fin (T8 N k q δ) → Ω → ℝ) (v : Batch N k q → ℝ),
    (∀ j i, Measurable (X j i)) → (∀ j i ω, X j i ω ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j, iIndepFun (X j) μ) → (∀ j, |runMean μ (X j) - v j| ≤ δ / (100 * N)) →
    lowerBound N k q ≤ μ.real {ω | ∀ j, |runAverage (X j) ω - v j| ≤ eta1 N δ}

theorem batch_estimates (h : PerEstimate N k q δ) : BatchEstimates N k q δ := by
  intro Ω _ μ _ X v hm hb hi ht
  refine joint_estimate N k q δ μ (fun j => runAverage (X j)) (fun j _ => v j) ?_ ?_
  · intro j
    have hs : Measurable (fun ω => ∑ i, X j i ω) :=
      Finset.measurable_fun_sum _ fun i _ => hm j i
    have ha : Measurable (runAverage (X j)) := hs.div_const _
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (ha.sub_const (v j)))
  · intro j
    refine (measureReal_mono ?_).trans (h μ (X j) (hm j) (hb j) (hi j))
    intro ω hω
    simp only [Set.mem_setOf_eq, eta0, eta1] at hω ⊢
    linarith only [hω, ht j, abs_sub_le (runAverage (X j) ω) (runMean μ (X j)) (v j)]

/-- The selected gap is the true difference at the largest empirical
difference. The endpoint assumptions give total variation at least 0.975 δ
along the chain. -/
def HybridBounds (N : ℕ) (δ : ℝ) : Prop :=
  ∀ (hn : 1 ≤ N) (v vh : ℕ → ℝ) (u : ℝ), δ ≤ |v 0 - u| → |v N - u| ≤ δ / 40 →
    (∀ i ≤ N, |vh i - v i| ≤ eta1 N δ) →
    let i : ℕ := idxOf hn vh
    let γ := |v i - v (i + 1)|
    0.975 * δ / N - 4 * eta1 N δ ≤ γ ∧
    0.685 * δ / N ≤ 0.975 * δ / N - 4 * eta1 N δ ∧
    2 * eta1 N δ ≤ 0.145 * δ / N ∧
    0.54 * δ / N ≤ γ - 2 * eta1 N δ

theorem hybrid_bounds (N : ℕ) (δ : ℝ) : HybridBounds N δ := by
  intro hn v vh u hd hc he
  let i : ℕ := idxOf hn vh
  have hi : i < N := (idxOf hn vh).isLt
  have hmax : ∀ j < N, |vh j - vh (j + 1)| ≤ |vh i - vh (i + 1)| :=
    fun j hj => idxOf_spec hn vh ⟨j, hj⟩
  have hg := choice_of_hybrid v vh u δ hn hd hc he hi hmax
  have hn' : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨h₁, h₂, h₃⟩ := MlweConstants.gap_constants (δ := δ) hn'
  exact ⟨h₁.le.trans hg, h₁.ge, h₂.le, h₃.ge.trans (sub_le_sub hg le_rfl)⟩

/-- Distances from a residue estimate to the two estimated hybrid values.
Here a is the target of the residue and b is the other hybrid value. -/
def ResidueBounds (N : ℕ) (δ : ℝ) : Prop :=
  ∀ a b ah bh ph : ℝ, 0.685 * δ / N ≤ |a - b| →
    |ah - a| ≤ eta1 N δ → |bh - b| ≤ eta1 N δ → |ph - a| ≤ eta1 N δ →
    |ph - ah| ≤ 2 * eta1 N δ ∧ |a - b| - 2 * eta1 N δ ≤ |ph - bh| ∧
    |ph - ah| ≤ 0.145 * δ / N ∧ 0.54 * δ / N ≤ |ph - bh| ∧ |ph - ah| < |ph - bh|

theorem residue_bounds (hN : 1 ≤ N) (hδ : 0 < δ) : ResidueBounds N δ := by
  intro a b ah bh ph hg ha hb hp
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnear : |ph - ah| ≤ 2 * eta1 N δ := by
    linarith only [ha, hp, abs_sub_le ph a ah, abs_sub_comm a ah]
  have hfar : |a - b| - 2 * eta1 N δ ≤ |ph - bh| := by
    linarith only [hb, hp, abs_sub_le a ph b, abs_sub_le ph bh b, abs_sub_comm a ph]
  obtain ⟨_, h₂, h₃⟩ := MlweConstants.gap_constants (δ := δ) hn.ne'
  have hn' : |ph - ah| ≤ 0.145 * δ / N := hnear.trans h₂.le
  have hf' : 0.54 * δ / N ≤ |ph - bh| :=
    h₃.ge.trans ((sub_le_sub hg le_rfl).trans hfar)
  have hlt : 0.145 * δ / N < 0.54 * δ / N := by
    apply (div_lt_div_iff_of_pos_right hn).2
    linarith
  exact ⟨hnear, hfar, hn', hf', hn'.trans_lt (hlt.trans_le hf')⟩

/-- Run indices are the disjoint sum of the two kinds of calls to D.
Each call has one advice slot and only residue calls have input slots. -/
def Costs (N k m q : ℕ) (δ : ℝ) : Prop :=
  let runs := JV N k q δ ⊕ JP N k q δ (Fin q)
  let inputs := JP N k q δ (Fin q)
  Fintype.card (Batch N k q) = N + 1 + N * k * q ∧
  Fintype.card runs = (N + 1 + N * k * q) * T8 N k q δ ∧
  Fintype.card (runs × Fin 1) = (N + 1 + N * k * q) * T8 N k q δ ∧
  Fintype.card inputs = N * k * q * T8 N k q δ ∧
  Fintype.card (inputs × Fin m) = M8 m N k q δ ∧
  M8 m N k q δ = m * N * k * q * T8 N k q δ

theorem costs (N k m q : ℕ) (δ : ℝ) : Costs N k m q δ := by
  obtain ⟨hs, hr⟩ := lemma8_resources m N k q δ
  have hi : Fintype.card (JP N k q δ (Fin q)) = N * k * q * T8 N k q δ := by
    simp [JP, Nat.mul_assoc]
  have hc : Fintype.card (JV N k q δ ⊕ JP N k q δ (Fin q)) =
      (N + 1 + N * k * q) * T8 N k q δ := by
    rw [Fintype.card_sum, hi, hr]
    simp [JV]
  exact ⟨batch_card N k q, hc, by rw [Fintype.card_prod, hc, Fintype.card_fin, Nat.mul_one],
    hi, by rw [Fintype.card_prod, hi, Fintype.card_fin, hs], rfl⟩

/-- Quantitative conclusions of Lemma 8 for positive parameters. The exact
threshold for the lower bound is independent of primality. -/
def Bookkeeping (N k m q : ℕ) (δ : ℝ) : Prop :=
  0 < T8 N k q δ ∧ 0 < M8 m N k q δ ∧
  2 * exp (-2 * T8 N k q δ * eta0 N δ ^ 2) ≤ 1 / (8 * N * k * q) ∧
  PerEstimate N k q δ ∧ BinaryEstimate N k q δ ∧
  0.975 * δ / N - 4 * eta1 N δ = 0.685 * δ / N ∧
  2 * eta1 N δ = 0.145 * δ / N ∧
  0.685 * δ / N - 2 * eta1 N δ = 0.54 * δ / N ∧
  HybridBounds N δ ∧ ResidueBounds N δ ∧
  JointEstimate N k q δ ∧ BatchEstimates N k q δ ∧
  (3 / 4 ≤ lowerBound N k q ↔ N + 1 ≤ N * k * q) ∧
  (2 ≤ k * q → 3 / 4 ≤ lowerBound N k q) ∧
  Costs N k m q δ

/-- Lemma 8. The T-run estimates, hybrid selection, residue distances,
simultaneous probability and primitive counts for W. -/
theorem lemma8_bookkeeping (H : Hoeffding) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hδ : 0 < δ) (_hδ₁ : δ ≤ 1) :
    Bookkeeping N k m q δ := by
  have hT := T8_pos hN hk hq hδ
  have hM : 0 < M8 m N k q δ := by unfold M8; positivity
  have he : PerEstimate N k q δ := @single_estimate N k q δ @H hN hk hq hδ
  obtain ⟨h₁, h₂, h₃⟩ :=
    MlweConstants.gap_constants (δ := δ) (show (N : ℝ) ≠ 0 by positivity)
  exact ⟨hT, hM, exponential_bound hN hk hq hδ, @he, binary_estimate hT @he,
    h₁, h₂, h₃, hybrid_bounds N δ, residue_bounds hN hδ, @joint_estimate N k q δ,
    @batch_estimates N k q δ @he, lowerBound_iff hN hk hq, lowerBound_three_quarters hN hk hq,
    costs N k m q δ⟩

/-- At δ = 1/2 the run count is the ceiling of 2048 log 160. -/
theorem concrete_T : T8 2 1 5 (1 / 2) = 10394 := by
  have hl : log 160 = 5 * log 2 + log 5 := by
    rw [show (160 : ℝ) = 2 ^ 5 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] <;> norm_num
  unfold T8
  rw [Nat.ceil_eq_iff (by norm_num)]
  constructor
  · norm_num
    linarith only [hl, Real.log_two_gt_d9, Real.log_five_gt_d9]
  · norm_num
    linarith only [hl, Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- With two slots, one coordinate, one sample per residue run and five
classes, the thirteen estimates have simultaneous lower bound 67/80. -/
theorem lemma8_bookkeeping_nonvacuous :
    Hoeffding ∧ 1 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ 1 ≤ (5 : ℕ) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1 ∧ 2 ≤ (1 : ℕ) * 5 ∧
    T8 2 1 5 (1 / 2) = 10394 ∧ M8 1 2 1 5 (1 / 2) = 103940 ∧
    lowerBound 2 1 5 = 67 / 80 ∧ Bookkeeping 2 1 1 5 (1 / 2) := by
  have H : Hoeffding := by
    intro Ω _ μ _ T hT X hm hb hi t ht
    exact hoeffding_avg_fin hT X hm hb hi ht
  refine ⟨H, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    concrete_T, ?_, ?_, lemma8_bookkeeping H (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · unfold M8
    rw [concrete_T] <;> norm_num
  · norm_num [lowerBound]

/-- With k = q = 1, the union bound falls short of 3/4 for every positive N. -/
theorem lemma8_bookkeeping_fails (hN : 1 ≤ N) : lowerBound N 1 1 < 3 / 4 := by
  apply lt_of_not_ge
  rw [lowerBound_iff hN (by decide : 1 ≤ (1 : ℕ)) (by decide : 1 ≤ (1 : ℕ))]
  simp

end U11H

end
