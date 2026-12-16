import U01C11_Numeric

/-!
# Expected cost of the unknown-count search

A run of the search with an unknown number of marked items performs rounds `1, 2, ...`; round `s`
uses the parameter `m_s = min (λ^(s-1), √N)` with `λ = 6/5`. `R` is the number of rounds of a run
and `G` the number of amplification iterations. The two cited properties of the search are stated
for the law `μ` of `(R, G)`:

* every round with `m_s ≥ m₀` ends the run with conditional probability at least `1/4`;
* the expected number of amplification iterations is at most `(9/2) m₀`.

From them the expected cost `E[R + G] ≤ 10 m₀` is proved.
-/

namespace U01C11

open MeasureTheory ENNReal

/-- The parameter `m_s` of round `s`. -/
noncomputable def mseq (N s : ℕ) : ℝ := min ((6 / 5 : ℝ) ^ (s - 1)) (Real.sqrt N)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Per round success: with `R` the number of rounds of a run, every round `s` with `m_s ≥ m₀`
is the last one with conditional probability at least `1/4`, i.e. `P[R ≥ s+1] ≤ (3/4) P[R ≥ s]`.
This is the content of Lemma 2 in Section 4 of the search paper cited as [3], applied to
round `s` given the earlier rounds. -/
def BBHT_L2 (N t : ℕ) (μ : Measure Ω) (R : Ω → ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → m0 N t ≤ mseq N s → μ {ω | s + 1 ≤ R ω} ≤ (3 / 4) * μ {ω | s ≤ R ω}

/-- Expected number of amplification iterations: for `1 ≤ t ≤ 3N/4` it is at most `(9/2) m₀`
(Theorem 3 of [3], Section 4, with the constant of its proof). -/
def BBHT_T3 (N t : ℕ) (μ : Measure Ω) (G : Ω → ℕ) : Prop :=
  ∫⁻ ω, (G ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (9 / 2 * m0 N t)

variable {N t : ℕ} {μ : Measure Ω} {R G : Ω → ℕ}

theorem tail_geom [IsProbabilityMeasure μ] (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N)
    (hL : BBHT_L2 N t μ R) (u : ℕ) :
    μ {ω | ⌈Real.logb (6 / 5) (m0 N t)⌉₊ + 1 + u ≤ R ω} ≤ (3 / 4) ^ u := by
  obtain ⟨hm1, _, hmN⟩ := m0_pos_bounds hN ht h34
  set n0 := ⌈Real.logb (6 / 5) (m0 N t)⌉₊ with hn0
  have hm0 : 0 < m0 N t := by linarith
  have hlam : m0 N t ≤ (6 / 5 : ℝ) ^ n0 := by
    have h1 : Real.logb (6 / 5) (m0 N t) ≤ n0 := Nat.le_ceil _
    calc m0 N t = (6 / 5 : ℝ) ^ (Real.logb (6 / 5) (m0 N t)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
      _ ≤ (6 / 5 : ℝ) ^ (n0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = _ := Real.rpow_natCast _ _
  induction u with
  | zero => simpa using prob_le_one
  | succ u ih =>
    have hms : m0 N t ≤ mseq N (n0 + 1 + u) := by
      unfold mseq
      refine le_min ?_ hmN
      calc m0 N t ≤ (6 / 5 : ℝ) ^ n0 := hlam
        _ ≤ (6 / 5 : ℝ) ^ (n0 + 1 + u - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    have := hL (n0 + 1 + u) (by omega) hms
    calc μ {ω | n0 + 1 + (u + 1) ≤ R ω} = μ {ω | n0 + 1 + u + 1 ≤ R ω} := rfl
      _ ≤ 3 / 4 * μ {ω | n0 + 1 + u ≤ R ω} := this
      _ ≤ 3 / 4 * (3 / 4) ^ u := by gcongr
      _ = (3 / 4) ^ (u + 1) := by rw [pow_succ]; ring

theorem lintegral_nat_eq_tsum (hR : Measurable R) :
    ∫⁻ ω, (R ω : ℝ≥0∞) ∂μ = ∑' s : ℕ, μ {ω | s + 1 ≤ R ω} := by
  have h : ∀ ω, (R ω : ℝ≥0∞) = ∑' s : ℕ, Set.indicator {ω | s + 1 ≤ R ω} (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [tsum_eq_sum (s := Finset.range (R ω))]
    · simp only [Set.indicator, Set.mem_setOf_eq]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro s hs
        rw [if_pos]; simpa using hs
    · intro s hs
      simp only [Finset.mem_range, not_lt] at hs
      have : ¬ (s + 1 ≤ R ω) := by omega
      simp only [Set.indicator, Set.mem_setOf_eq, if_neg this]
  simp_rw [h]
  rw [lintegral_tsum]
  · congr 1; ext s
    rw [lintegral_indicator_const (measurableSet_le measurable_const hR)]
    simp
  · intro s
    exact (measurable_const.indicator (measurableSet_le measurable_const hR)).aemeasurable

theorem expected_rounds [IsProbabilityMeasure μ] (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N)
    (hL : BBHT_L2 N t μ R) (hR : Measurable R) :
    ∫⁻ ω, (R ω : ℝ≥0∞) ∂μ ≤ ((⌈Real.logb (6 / 5) (m0 N t)⌉₊ : ℕ) : ℝ≥0∞) + 4 := by
  set n0 := ⌈Real.logb (6 / 5) (m0 N t)⌉₊ with hn0
  rw [lintegral_nat_eq_tsum hR]
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := n0)]
  have h1 : ∑ i ∈ Finset.range n0, μ {ω | i + 1 ≤ R ω} ≤ n0 := by
    calc _ ≤ ∑ i ∈ Finset.range n0, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum (fun i _ => prob_le_one)
      _ = n0 := by simp
  have h2 : ∑' i, μ {ω | i + n0 + 1 ≤ R ω} ≤ 4 := by
    calc _ ≤ ∑' i : ℕ, ((3 : ℝ≥0∞) / 4) ^ i := by
          refine ENNReal.tsum_le_tsum (fun i => ?_)
          have := tail_geom hN ht h34 hL i
          rwa [show i + n0 + 1 = n0 + 1 + i by omega]
      _ = 4 := by
          rw [ENNReal.tsum_geometric]
          have : (1 : ℝ≥0∞) - 3 / 4 = 1 / 4 := by
            apply ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by simp) (by norm_num))
            rw [ENNReal.div_add_div_same]
            norm_num
            exact (ENNReal.div_self (by norm_num) (by simp)).symm
          rw [this]; simp
  exact add_le_add h1 h2


theorem n0_le (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N) :
    ((⌈Real.logb (6 / 5) (m0 N t)⌉₊ : ℕ) : ℝ) ≤ 11 / 2 * (m0 N t - 1) + 1 := by
  obtain ⟨hm1, _, _⟩ := m0_pos_bounds hN ht h34
  have hm0 : 0 < m0 N t := by linarith
  have hlog : 0 < Real.log (6 / 5) := lt_of_lt_of_le (by norm_num) log_six_fifths_ge
  have h1 : 0 ≤ Real.logb (6 / 5) (m0 N t) := Real.logb_nonneg (by norm_num) hm1
  have h2 := Nat.ceil_lt_add_one h1
  have h3 : Real.logb (6 / 5) (m0 N t) ≤ 11 / 2 * (m0 N t - 1) := by
    rw [Real.logb, div_le_iff₀ hlog]
    have := Real.log_le_sub_one_of_pos hm0
    have := log_six_fifths_ge
    nlinarith
  linarith

/-- The expected number of rounds plus iterations is at most `10 m₀`. -/
theorem expected_cost [IsProbabilityMeasure μ] (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N)
    (hL : BBHT_L2 N t μ R) (hT : BBHT_T3 N t μ G) (hR : Measurable R) (hG : Measurable G) :
    ∫⁻ ω, ((G ω + R ω : ℕ) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (10 * m0 N t) := by
  obtain ⟨hm1, _, _⟩ := m0_pos_bounds hN ht h34
  have hsplit : ∫⁻ ω, ((G ω + R ω : ℕ) : ℝ≥0∞) ∂μ =
      ∫⁻ ω, (G ω : ℝ≥0∞) ∂μ + ∫⁻ ω, (R ω : ℝ≥0∞) ∂μ := by
    simp_rw [Nat.cast_add]
    exact lintegral_add_left (measurable_from_top.comp hG) _
  rw [hsplit]
  have h1 := hT
  have h2 := expected_rounds hN ht h34 hL hR
  have hn := n0_le hN ht h34
  calc _ ≤ ENNReal.ofReal (9 / 2 * m0 N t) +
        (((⌈Real.logb (6 / 5) (m0 N t)⌉₊ : ℕ) : ℝ≥0∞) + 4) := add_le_add h1 h2
    _ = ENNReal.ofReal (9 / 2 * m0 N t + (⌈Real.logb (6 / 5) (m0 N t)⌉₊ + 4)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
          (by positivity)]
        simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end U01C11
