import U01C11_Rounds

/-!
# Success probability of the cut-off search

One trial is a run of the unknown-count search stopped after `B = ⌈40 / √P⌉` units, where a unit
is one iteration or one round. By Markov's inequality with `E[R + G] ≤ 10 m₀` and
`m₀ ≤ √(N / t) ≤ 2 / √P`, a trial succeeds with probability at least `1/2`. Independent trials
fail together with probability at most `2^{-K}`.
-/

namespace U01C11

open MeasureTheory ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N t : ℕ} {μ : Measure Ω} {R G : Ω → ℕ}

theorem m0_le_two_div (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N) (P : ℝ) (hP : 0 < P)
    (hPt : P * N ≤ 4 * t) : m0 N t ≤ 2 / Real.sqrt P := by
  obtain ⟨_, h2, _⟩ := m0_pos_bounds hN ht h34
  refine h2.trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  rw [le_div_iff₀ hsP, ← Real.sqrt_mul (by positivity)]
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  rw [show (N : ℝ) / t * P = P * N / t by ring, div_le_iff₀ htr]
  linarith

/-- A trial of the cut-off search fails with probability at most `1/2`. -/
theorem trial_fail_le [IsProbabilityMeasure μ] (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N)
    (P : ℝ) (hP : 0 < P) (hP1 : P ≤ 1) (hPt : P * N ≤ 4 * t)
    (hL : BBHT_L2 N t μ R) (hT : BBHT_T3 N t μ G) (hR : Measurable R) (hG : Measurable G) :
    μ {ω | ⌈40 / Real.sqrt P⌉₊ < R ω + G ω} ≤ 1 / 2 := by
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hE := expected_cost hN ht h34 hL hT hR hG
  have hm := m0_le_two_div hN ht h34 P hP hPt
  obtain ⟨hm1, _, _⟩ := m0_pos_bounds hN ht h34
  set ε : ℝ := 40 / Real.sqrt P with hε
  have hεpos : 0 < ε := by positivity
  have hsub : {ω | ⌈ε⌉₊ < R ω + G ω} ⊆ {ω | ENNReal.ofReal ε ≤ (((R ω + G ω : ℕ)) : ℝ≥0∞)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have h1 : ε ≤ ((R ω + G ω : ℕ) : ℝ) := by
      have : (⌈ε⌉₊ + 1 : ℕ) ≤ R ω + G ω := hω
      have h2 : ε ≤ (⌈ε⌉₊ : ℝ) := Nat.le_ceil ε
      have h3 : ((⌈ε⌉₊ + 1 : ℕ) : ℝ) ≤ ((R ω + G ω : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h3 ⊢; linarith
    calc ENNReal.ofReal ε ≤ ENNReal.ofReal ((R ω + G ω : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal h1
      _ = _ := ENNReal.ofReal_natCast _
  have hmark := meas_ge_le_lintegral_div (μ := μ)
    (f := fun ω => (((R ω + G ω : ℕ)) : ℝ≥0∞))
    (measurable_from_top.comp (hR.add hG)).aemeasurable (ε := ENNReal.ofReal ε)
    (by simpa using hεpos) ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans (hmark.trans ?_)
  have hE' : ∫⁻ ω, (((R ω + G ω : ℕ)) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (10 * m0 N t) := by
    simpa [add_comm] using hE
  calc (∫⁻ ω, (((R ω + G ω : ℕ)) : ℝ≥0∞) ∂μ) / ENNReal.ofReal ε
      ≤ ENNReal.ofReal (10 * m0 N t) / ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal (10 * m0 N t / ε) := by
        rw [ENNReal.ofReal_div_of_pos hεpos]
    _ ≤ ENNReal.ofReal (1 / 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hεpos, hε]
        have : 2 / Real.sqrt P * 10 ≤ 1 / 2 * (40 / Real.sqrt P) := by
          rw [div_mul_eq_mul_div, mul_div_assoc']
          apply le_of_eq; ring
        calc 10 * m0 N t ≤ 10 * (2 / Real.sqrt P) := by linarith
          _ ≤ _ := by linarith
    _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp


section Algorithm

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Acceptance of the algorithm `A_δ`: some uniformly sampled item is marked, or some cut-off run
(of cost `U ≤ B`) ended with a marked item. -/
def Accept (K B : ℕ) (mk : X → Bool) (U : Ω → ℕ) (item : Ω → X) (x : Fin K → X)
    (w : Fin K → Ω) : Prop :=
  (∃ k, mk (x k) = true) ∨ ∃ k, mk (item (w k)) = true ∧ U (w k) ≤ B

/-- Soundness: with no marked item the algorithm never accepts. -/
theorem not_accept_of_no_marked (K B : ℕ) (mk : X → Bool) (U : Ω → ℕ) (item : Ω → X)
    (h : ∀ y, mk y = false) (x : Fin K → X) (w : Fin K → Ω) : ¬ Accept K B mk U item x w := by
  rintro (⟨k, hk⟩ | ⟨k, hk, _⟩) <;> simp [h] at hk

/-- The uniform law on the search space. -/
noncomputable def unifX (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  ((Fintype.card X : ℝ≥0∞))⁻¹ • Measure.count

theorem unifX_apply (X : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (s : Set X) : unifX X s = ((Fintype.card X : ℝ≥0∞))⁻¹ * s.ncard := by
  unfold unifX
  rw [Measure.smul_apply, Measure.count_apply_finite s (Set.toFinite s), smul_eq_mul,
    Set.ncard_eq_toFinset_card s (Set.toFinite s)]

instance unifX_prob (X : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nonempty X] :
    IsProbabilityMeasure (unifX X) := by
  refine ⟨?_⟩
  rw [unifX_apply, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp
  exact ENNReal.inv_mul_cancel h0 (by simp)


theorem unif_unmarked_le [Nonempty X] (mk : X → Bool) (t : ℕ)
    (hcount : t = {x | mk x = true}.ncard)
    (h34 : ¬ 4 * t ≤ 3 * Fintype.card X) :
    unifX X {x | mk x = false} ≤ 1 / 4 := by
  rw [unifX_apply]
  have hc : {x | mk x = false}.ncard + t = Fintype.card X := by
    have hset : {x | mk x = false} = {x | mk x = true}ᶜ := by ext x; simp
    have := Set.ncard_add_ncard_compl {x | mk x = true}
    rw [Nat.card_eq_fintype_card] at this
    rw [hcount, hset, add_comm]
    exact this
  have h0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp
  have h1 : ((({x | mk x = false} : Set X).ncard : ℕ) : ℝ≥0∞) * 4 ≤ Fintype.card X := by
    exact_mod_cast (by omega : ({x | mk x = false} : Set X).ncard * 4 ≤ Fintype.card X)
  calc (Fintype.card X : ℝ≥0∞)⁻¹ * ((({x | mk x = false} : Set X).ncard : ℕ) : ℝ≥0∞)
      ≤ (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞) / 4) := by
        gcongr
        exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 h1
    _ = 1 / 4 := by
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm _ (4 : ℝ≥0∞)⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel h0 (by simp), mul_one, one_div]

variable [Countable Ω] [MeasurableSingletonClass Ω]

/-- The algorithm rejects with probability at most `2^{-K}` when a marked fraction of at least
`P / 4` exists and the run satisfies the two cited properties. -/
theorem reject_prob_le [Nonempty X] [IsProbabilityMeasure μ] (K : ℕ) (mk : X → Bool)
    (item : Ω → X) (hitem : ∀ ω, mk (item ω) = true) (t : ℕ)
    (hcount : t = {x | mk x = true}.ncard)
    (P : ℝ) (hP : 0 < P) (hP1 : P ≤ 1) (hPt : P * Fintype.card X ≤ 4 * t)
    (hproc : 4 * t ≤ 3 * Fintype.card X →
      BBHT_L2 (Fintype.card X) t μ R ∧ BBHT_T3 (Fintype.card X) t μ G) :
    ((Measure.pi fun _ : Fin K => unifX X).prod (Measure.pi fun _ : Fin K => μ))
      {p | ¬ Accept K ⌈40 / Real.sqrt P⌉₊ mk (fun ω => R ω + G ω) item p.1 p.2}
      ≤ (1 / 2) ^ K := by
  have hN : 0 < Fintype.card X := Fintype.card_pos
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) < P * Fintype.card X := by positivity
    have : (0 : ℝ) < 4 * t := lt_of_lt_of_le this hPt
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  by_cases h34 : 4 * t ≤ 3 * Fintype.card X
  · obtain ⟨hL, hT⟩ := hproc h34
    have hRm : Measurable R := measurable_of_countable R
    have hGm : Measurable G := measurable_of_countable G
    have hf := trial_fail_le hN ht1 h34 P hP hP1 hPt hL hT hRm hGm
    have hsub : {p : (Fin K → X) × (Fin K → Ω) |
        ¬ Accept K ⌈40 / Real.sqrt P⌉₊ mk (fun ω => R ω + G ω) item p.1 p.2} ⊆
        (Set.univ : Set (Fin K → X)) ×ˢ
          Set.pi Set.univ (fun _ : Fin K => {ω | ⌈40 / Real.sqrt P⌉₊ < R ω + G ω}) := by
      intro p hp
      refine ⟨Set.mem_univ _, ?_⟩
      intro k _
      simp only [Accept, not_or, not_exists, not_and] at hp
      have := hp.2 k (hitem _)
      simpa using this
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, Measure.pi_pi, measure_univ, one_mul]
    calc ∏ _i : Fin K, μ {ω | ⌈40 / Real.sqrt P⌉₊ < R ω + G ω} ≤ ∏ _i : Fin K, (1 / 2 : ℝ≥0∞) :=
          Finset.prod_le_prod' (fun _ _ => hf)
      _ = _ := by simp
  · have hu := unif_unmarked_le mk t hcount h34
    have hsub : {p : (Fin K → X) × (Fin K → Ω) |
        ¬ Accept K ⌈40 / Real.sqrt P⌉₊ mk (fun ω => R ω + G ω) item p.1 p.2} ⊆
        Set.pi Set.univ (fun _ : Fin K => {x : X | mk x = false}) ×ˢ
          (Set.univ : Set (Fin K → Ω)) := by
      intro p hp
      refine ⟨?_, Set.mem_univ _⟩
      intro k _
      simp only [Accept, not_or, not_exists, not_and] at hp
      have := hp.1 k
      simpa using this
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, Measure.pi_pi, measure_univ, mul_one]
    calc ∏ _i : Fin K, unifX X {x | mk x = false} ≤ ∏ _i : Fin K, (1 / 2 : ℝ≥0∞) :=
          Finset.prod_le_prod' (fun _ _ => hu.trans (by
            apply ENNReal.div_le_div_left; norm_num))
      _ = _ := by simp

end Algorithm

end U01C11
