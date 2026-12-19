import U05D_Average

/-!
# Logarithmic retries and vanishing exceptional density for Theorem 1(c)

Lean: cost model with named primitive costs.

With per-run success probability bounded below by a positive constant `c0`
in `(0, 1)`, running `r(n) = ⌈log n / (-log (1 - c0))⌉` retries
(`⌈log₂ n⌉` at `c0 = 1/2`) yields residual failure probability at most
`1 / n <= n ^ (-1/3)` on every good input. Replacing the superpolynomial
`Negligible` condition by uniform convergence of the exceptional density
to zero matches the tail bound of [1, Theorem 4].
-/

namespace U05Q1
open U05C2 U05CM U05Z U05B U05D Filter Topology

/-- [1, Proposition 2, Algorithm 1]. Per-run success probability bounded below
by a positive constant `c0` on good inputs (the printed `O(1)` is read as
`Omega(1)`). -/
def ConstSuccess (S : Stage) (G : GoodSets) (c0 : ℝ) : Prop :=
  ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x ∈ G n q,
    c0 ≤ (S.params n q x).pc1 ∧ (S.params n q x).pc1 ≤ 1

/-- Logarithmic retry count achieving residual failure probability at most
`1 / n` at per-run success lower bound `c0`. -/
noncomputable def retries (c0 : ℝ) (n : ℕ) : ℕ :=
  ⌈Real.log n / (-Real.log (1 - c0))⌉₊

/-- At per-run success lower bound `1 / 2`, the logarithmic retry count is
`⌈log₂ n⌉`. -/
theorem retries_half (n : ℕ) : retries (1 / 2) n = ⌈Real.logb 2 n⌉₊ := by
  unfold retries
  have h : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [h, Real.logb]

/-- Probability that all `r n + 1` independent calls fail at sufficient
precision. -/
noncomputable def residualN (S : Stage) (r : ℕ → ℕ) : Probability :=
  fun n q x => (1 - (S.params n q x).pc1) ^ (r n + 1)

/-- The residual failure probability on good inputs is at most `n ^ (-1/3)`. -/
def DecayN (G : GoodSets) (ρ : Probability) : Prop :=
  ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x ∈ G n q,
    0 ≤ ρ n q x ∧ ρ n q x ≤ (n : ℝ) ^ (-(1 / 3 : ℝ))

/-- With per-run success at least `c0` in `(0, 1)` and `retries c0 n` retries,
the residual failure probability is at most `1 / n`, hence at most
`n ^ (-1/3)`. -/
theorem residualN_retries_le {S : Stage} {G : GoodSets} {c0 : ℝ}
    (hc0 : 0 < c0) (hc1 : c0 < 1) (hcs : ConstSuccess S G c0)
    {n q : ℕ} (hn : 1 ≤ n) (hq : IsPrimePow q) {x : Fin n → Fin q} (hx : x ∈ G n q) :
    0 ≤ residualN S (retries c0) n q x ∧
    residualN S (retries c0) n q x ≤ 1 / (n : ℝ) ∧
    1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨hp0, hp1⟩ := hcs n q hn hq x hx
  have h1c0_pos : 0 < 1 - c0 := by linarith
  have h1c0_lt1 : 1 - c0 < 1 := by linarith
  have h1p_nonneg : 0 ≤ 1 - (S.params n q x).pc1 := by linarith
  have h1p_le : 1 - (S.params n q x).pc1 ≤ 1 - c0 := by linarith
  have hlog_neg : Real.log (1 - c0) < 0 := Real.log_neg h1c0_pos h1c0_lt1
  have hdenom_pos : 0 < -Real.log (1 - c0) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  refine ⟨pow_nonneg h1p_nonneg _, ?_, ?_⟩
  · have hstep1 : (1 - (S.params n q x).pc1) ^ (retries c0 n + 1) ≤
        (1 - c0) ^ (retries c0 n + 1) :=
      pow_le_pow_left₀ h1p_nonneg h1p_le _
    have hstep2 : (1 - c0) ^ (retries c0 n + 1) ≤ (1 - c0) ^ (retries c0 n) :=
      calc
        (1 - c0) ^ (retries c0 n + 1)
          = (1 - c0) ^ (retries c0 n) * (1 - c0) := pow_succ _ _
        _ ≤ (1 - c0) ^ (retries c0 n) * 1 :=
            mul_le_mul_of_nonneg_left h1c0_lt1.le (pow_nonneg h1c0_pos.le _)
        _ = (1 - c0) ^ (retries c0 n) := mul_one _
    have hceil : Real.log (n : ℝ) / (-Real.log (1 - c0)) ≤ (retries c0 n : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log (n : ℝ) ≤ (retries c0 n : ℝ) * (-Real.log (1 - c0)) :=
      (div_le_iff₀ hdenom_pos).mp hceil
    have hlog_pow : Real.log ((1 - c0) ^ retries c0 n) ≤ Real.log (1 / (n : ℝ)) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      linarith
    have hstep3 : (1 - c0) ^ retries c0 n ≤ 1 / (n : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hlog_pow
      rwa [Real.exp_log (by positivity : 0 < (1 - c0) ^ retries c0 n),
        Real.exp_log (by positivity)] at hexp
    exact (hstep1.trans hstep2).trans hstep3
  · rw [one_div, ← Real.rpow_neg_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- Constant per-run success probability `c0` in `(0, 1)` implies the
`n ^ (-1/3)` residual decay bound under logarithmic retries. -/
theorem decay_log {S : Stage} {G : GoodSets} {c0 : ℝ}
    (hc0 : 0 < c0) (hc1 : c0 < 1) (hcs : ConstSuccess S G c0) :
    DecayN G (residualN S (retries c0)) := by
  intro n q hn hq x hx
  have h := residualN_retries_le hc0 hc1 hcs hn hq hx
  exact ⟨h.1, h.2.1.trans h.2.2⟩

/-- [1, Theorem 1, Algorithm 1, Theorem 4]. Quantitative average-case
hypothesis at the squared-logarithm precision with uniformly vanishing
exceptional density. -/
def AverageOnV (S : Stage) (G : GoodSets) : Prop :=
  ∃ (ε : ℕ → ℝ) (F : ℕ → ℝ → ℝ), Tendsto ε atTop (𝓝 0) ∧ Bnd 1 F ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → outside G n q ≤ ε n ∧
      ∀ x ∈ G n q,
        let p := (S.params n q x).pc1
        let a := S.cost n q x n (precision n) (fieldLog q)
        x ∉ largeOrders S.order n q ∧ 0 < p ∧ p ≤ 1 ∧ 0 ≤ a ∧
          repeatCost p a ≤ F n (fieldLog q)

/-- Negligible exceptional density in `AverageOn` implies uniformly vanishing
exceptional density in `AverageOnV`. -/
theorem averageOnV_of_averageOn {S : Stage} {G : GoodSets} (hS : AverageOn S G) :
    AverageOnV S G := by
  obtain ⟨ε, F, hε, hF, hg⟩ := hS
  refine ⟨ε, F, ?_, hF, hg⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ (1 : ℕ) < δ := by
    have hgt : ∀ᶠ n : ℕ in atTop, 1 / δ < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / δ))
    filter_upwards [hgt, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [pow_one, div_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hδ).mp hn
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, dist (ε n) 0 < δ := by
    filter_upwards [hε 1, h1, eventually_ge_atTop (1 : ℕ)] with n hlt hδn hn1
    have h0 : 0 ≤ ε n := by
      have hout : 0 ≤ outside G n 2 := by unfold outside; positivity
      exact hout.trans (hg n 2 hn1 Nat.prime_two.isPrimePow).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hlt.trans hδn
  exact Filter.eventually_atTop.mp hev

/-- If the order exceeds `2 ^ precision n`, the full fallback charge is paid.
Otherwise `ρ` is the probability of invoking the fallback after `r n` retries. -/
noncomputable def combinedN (S : Stage) (r : ℕ → ℕ) (ρ : Probability)
    (n q : ℕ) (x : Fin n → Fin q) (w : ℝ) : ℝ :=
  attempts (S.params n q x) (S.cost n q x) (r n) n (S.order n q x) (fieldLog q) +
    if 2 ^ precision n < S.order n q x then w else ρ n q x * w

/-- A single exponent error and field logarithm power work for every good
input and every admissible fallback under an `n`-dependent retry schedule.
The exceptional fraction tends to zero uniformly in the prime power `q`. -/
def TypicalOnN (G : GoodSets) (S : Stage) (r : ℕ → ℕ) (ρ : Probability) (W : Charges) : Prop :=
  ∃ (η : ℕ → ℝ) (D : ℕ), Tendsto η atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q → outside G n q < δ) ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x ∈ G n q, ∀ w, W n q w →
      combinedN S r ρ n q x w ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D

/-- Existence of good sets witnessing `TypicalOnN`. -/
def TypicalBoundN (S : Stage) (r : ℕ → ℕ) (ρ : Probability) (W : Charges) : Prop :=
  ∃ G, TypicalOnN G S r ρ W

/-- The preliminary stage with `r n` retries and the probability-weighted
fallback retain the same good sets and uniformly vanishing exceptional
density. -/
theorem combineN {S : Stage} {G : GoodSets} {ρ : Probability} {W : Charges} (r : ℕ → ℕ)
    (hS : AverageOnV S G) (hρ : DecayN G ρ) (hW : WorstBound W) :
    TypicalOnN G S r ρ W := by
  obtain ⟨ε, F, hε, hF, hg⟩ := hS
  obtain ⟨u, D, hu, htu, hf⟩ := U05B.uniform_bound hF
  obtain ⟨v, K, hv, htv, hw⟩ := hW
  refine ⟨fun n => u n + v n, D + K + 1, ?_, ?_, ?_⟩
  · simpa only [add_zero] using htu.add htv
  · intro δ hδ
    have hε' : ∀ᶠ n in atTop, ε n < δ := hε.eventually (gt_mem_nhds hδ)
    filter_upwards [hε', eventually_ge_atTop (1 : ℕ)] with n he hn
    intro q hq
    exact (hg n q hn hq).1.trans_lt he
  intro n q hn hq x hx w hmem
  obtain ⟨hsmall, hp, hp1, ha, hc⟩ := (hg n q hn hq).2 x hx
  have hm : ¬ 2 ^ precision n < S.order n q x :=
    fun h => hsmall (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hL := fieldLog_ge hq.pos
  have hcap := capped_le (S.params n q x) (S.cost n q x) (r n) n (S.order n q x)
    (fieldLog q) hm hp hp1 ha
  obtain ⟨h0, hr⟩ := hρ n q hn hq x hx
  rw [combinedN, ite_eq_right hm]
  exact weighted_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hL (hu n) (hv n)
    (hcap.trans (hc.trans (hf n _ hn hL))) (hw n q hn hq w hmem) h0 hr

/-- Any order strictly above `2 ^ precision n` has logarithm strictly greater
than `(log n) ^ 2`. -/
theorem precision_log_threshold {n m : ℕ} (_hn : 1 ≤ n)
    (hm : 2 ^ precision n < m) :
    Real.log n ^ 2 < Real.log m := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hceil : (Real.logb 2 n) ^ 2 ≤ (precision n : ℝ) := Nat.le_ceil _
  have hm' : (2 : ℝ) ^ precision n < (m : ℝ) := by exact_mod_cast hm
  have hlogm : Real.log ((2 : ℝ) ^ precision n) < Real.log (m : ℝ) :=
    Real.log_lt_log (by positivity) hm'
  rw [Real.log_pow] at hlogm
  have hlogn : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ h2.ne']
  calc
    Real.log (n : ℝ) ^ 2
      = (Real.logb 2 (n : ℝ) * Real.log 2) ^ 2 := by rw [hlogn]
    _ = (Real.logb 2 (n : ℝ)) ^ 2 * Real.log 2 ^ 2 := by ring
    _ ≤ (Real.logb 2 (n : ℝ)) ^ 2 * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ ≤ (precision n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hceil h2.le
    _ < Real.log (m : ℝ) := hlogm

/-- [1, Theorem 4] implies that the fraction of inputs whose order exceeds
`2 ^ precision n` vanishes uniformly over prime powers `q`. -/
theorem rareOrders_of_shapeTail {s : ShapeOrders} (hs : ShapeTail s) :
    RareOrders s := by
  obtain ⟨c, hc, h⟩ := hs
  intro δ hδ
  let τ := 4 * (c / δ + 1)
  have ht : 1 ≤ τ := by
    have : 0 ≤ c / δ := by positivity
    unfold τ
    linarith
  have he : c * Real.exp (-(τ / 4)) ≤ δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
    apply (div_le_iff₀ hδ).mp
    have := Real.add_one_le_exp (τ / 4)
    unfold τ at this ⊢
    linarith
  filter_upwards [h τ ht, cutoff_eventually τ, eventually_ge_atTop (1 : ℕ)] with n hn ht' hn1
  intro q hq
  have hsub : largeOrders s n q ⊆
      (Finset.univ.filter fun x => cutoff n τ < Real.log (s n q x)) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.trans_lt ?_⟩
    exact precision_log_threshold hn1 (Finset.mem_filter.mp hx).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hcard : ((largeOrders s n q).card : ℝ) ≤ δ * (q : ℝ) ^ n :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((hn q hq).trans (mul_le_mul_of_nonneg_right he (by positivity)))
  unfold fallbackProb
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ n)]
  exact hcard

/-- Good sets associated to an order statistic: all inputs outside
`largeOrders`. -/
noncomputable def goodOfShape (s : ShapeOrders) : GoodSets :=
  fun n q => Finset.univ \ largeOrders s n q

theorem outside_goodOfShape (s : ShapeOrders) (n q : ℕ) :
    outside (goodOfShape s) n q = fallbackProb s n q := by
  unfold outside goodOfShape fallbackProb
  have h : Finset.univ \ (Finset.univ \ largeOrders s n q) = largeOrders s n q := by
    ext x
    simp
  rw [h]

/-- Under `ShapeTail s`, the complement density of `goodOfShape s` is bounded
uniformly in `q` by a sequence tending to zero. -/
theorem goodOfShape_density {s : ShapeOrders} (hs : ShapeTail s) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → outside (goodOfShape s) n q ≤ ε n) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q →
      outside (goodOfShape s) n q < δ) := by
  have hrare := rareOrders_of_shapeTail hs
  have hstrict : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q →
      outside (goodOfShape s) n q < δ := by
    intro δ hδ
    filter_upwards [hrare (δ / 2) (by positivity)] with n hn
    intro q hq
    rw [outside_goodOfShape]
    exact (hn q hq).trans_lt (by linarith)
  have : Nonempty {q : ℕ // IsPrimePow q} := ⟨⟨2, Nat.prime_two.isPrimePow⟩⟩
  let ε : ℕ → ℝ := fun n => ⨆ q : {q : ℕ // IsPrimePow q}, outside (goodOfShape s) n q.1
  have hbdd : ∀ n : ℕ,
      BddAbove (Set.range fun q : {q : ℕ // IsPrimePow q} => outside (goodOfShape s) n q.1) := by
    intro n
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    unfold outside
    rw [div_le_one (by positivity : (0 : ℝ) < (q : ℝ) ^ n)]
    have hle : (Finset.univ \ goodOfShape s n q).card ≤
        (Finset.univ : Finset (Fin n → Fin q)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have hcard : ((Finset.univ : Finset (Fin n → Fin q)).card : ℝ) = (q : ℝ) ^ n := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact (Nat.cast_le.mpr hle).trans_eq hcard
  have hε0 : ∀ n : ℕ, 0 ≤ ε n := fun n =>
    Real.iSup_nonneg fun q => by unfold outside; positivity
  have hε_le : ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → outside (goodOfShape s) n q ≤ ε n :=
    fun n q _ hq => le_ciSup (hbdd n) ⟨q, hq⟩
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev : ∀ᶠ n in atTop, dist (ε n) 0 < δ := by
      filter_upwards [hrare (δ / 2) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 n)]
      have hsup : ε n ≤ δ / 2 := ciSup_le fun ⟨q, hq⟩ => by
        rw [outside_goodOfShape]
        exact hn q hq
      linarith
    exact Filter.eventually_atTop.mp hev
  exact ⟨⟨ε, hε_tend, hε_le⟩, hstrict⟩

/-- [1, Theorem 4] yields good sets whose elements avoid `largeOrders` and
whose complement density vanishes uniformly over prime powers `q`. -/
theorem exists_good_of_shapeTail {s : ShapeOrders} (hs : ShapeTail s) :
    ∃ G : GoodSets,
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → outside G n q ≤ ε n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q → outside G n q < δ) ∧
      ∀ n q : ℕ, ∀ x ∈ G n q, x ∉ largeOrders s n q := by
  obtain ⟨hε, hstrict⟩ := goodOfShape_density hs
  exact ⟨goodOfShape s, hε, hstrict, fun _ _ _ hx => (Finset.mem_sdiff.mp hx).2⟩

/-- Quasilinear expected preliminary cost on all inputs whose order does not
exceed `2 ^ precision n`. -/
def SmallOrderCost (S : Stage) : Prop :=
  ∃ F : ℕ → ℝ → ℝ, Bnd 1 F ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x : Fin n → Fin q,
      x ∉ largeOrders S.order n q →
        let p := (S.params n q x).pc1
        let a := S.cost n q x n (precision n) (fieldLog q)
        0 < p ∧ p ≤ 1 ∧ 0 ≤ a ∧ repeatCost p a ≤ F n (fieldLog q)

/-- Combining `ShapeTail S.order` with `SmallOrderCost S` yields `AverageOnV`
on the good sets `goodOfShape S.order`. -/
theorem averageOnV_of_shapeTail {S : Stage}
    (htail : ShapeTail S.order) (hcost : SmallOrderCost S) :
    AverageOnV S (goodOfShape S.order) := by
  obtain ⟨⟨ε, hε, hε_le⟩, _⟩ := goodOfShape_density htail
  obtain ⟨F, hF, hc⟩ := hcost
  refine ⟨ε, F, hε, hF, fun n q hn hq => ⟨hε_le n q hn hq, fun x hx => ?_⟩⟩
  have hnot : x ∉ largeOrders S.order n q := (Finset.mem_sdiff.mp hx).2
  exact ⟨hnot, hc n q hn hq x hnot⟩

end U05Q1
