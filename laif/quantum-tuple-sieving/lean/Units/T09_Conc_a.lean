import Mathlib

/-! # Unit T09_Conc_a: upper tail of the number of list vectors in a region

Statement. If `n` list vectors are independent and each lies in a fixed region with probability `q`, the
probability that at least `k` of them lie in the region is at most `(n q)^k / k!`. This is the upper-tail bound
behind "whp the bucket and the good sets contain at most max{1, expected} 2^{eps d} vectors" (Step 2 of the written
proof, in the manner of [1, Lemmas 3.11, 3.12]); the count of the vectors in a region is a sum of independent
Bernoulli variables.
Proof: the accompanying notes Step 2.
-/
namespace Targets.T09

open MeasureTheory ProbabilityTheory unitInterval

/-- The probability that all coordinates in `S` are successes is `q^|S|`. -/
theorem box_measure (n : ℕ) (q : I) (S : Finset (Fin n)) :
    Measure.pi (fun _ : Fin n => Ber(true, false, q)) {ω : Fin n → Bool | ∀ i ∈ S, ω i = true} =
      (toNNReal q : ENNReal) ^ S.card := by
  classical
  have h1 : (Ber(true, false, q) : Measure Bool) {true} = (toNNReal q : ENNReal) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true) (by simp) (by simp)]
  have hset : {ω : Fin n → Bool | ∀ i ∈ S, ω i = true} =
      Set.pi Set.univ (fun i => if i ∈ S then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  rw [hset, Measure.pi_pi]
  have : ∀ i : Fin n, (Ber(true, false, q) : Measure Bool) (if i ∈ S then ({true} : Set Bool) else Set.univ)
      = if i ∈ S then (toNNReal q : ENNReal) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, h1]
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter]

/-- `n` independent Bernoulli(q) trials: at least `k` successes has probability at most `(n q)^k / k!`. -/
theorem bernoulli_tail (n k : ℕ) (q : I) :
    Measure.pi (fun _ : Fin n => Ber(true, false, q))
        {ω : Fin n → Bool | k ≤ (Finset.univ.filter fun i => ω i = true).card} ≤
      ENNReal.ofReal (((n : ℝ) * (q : ℝ)) ^ k / (k.factorial : ℝ)) := by
  classical
  set μ := Measure.pi (fun _ : Fin n => Ber(true, false, q)) with hμ
  have hsub : {ω : Fin n → Bool | k ≤ (Finset.univ.filter fun i => ω i = true).card} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {ω : Fin n → Bool | ∀ i ∈ S, ω i = true} := by
    intro ω hω
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show k ≤ _ from hω)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, fun i hi => ?_⟩
    simpa using (Finset.mem_filter.1 (hT hi)).2
  calc μ _ ≤ μ (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {ω : Fin n → Bool | ∀ i ∈ S, ω i = true}) := measure_mono hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        μ {ω : Fin n → Bool | ∀ i ∈ S, ω i = true} := measure_biUnion_finset_le _ _
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (toNNReal q : ENNReal) ^ k := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hμ, box_measure, (Finset.mem_powersetCard.1 hS).2]
    _ = ENNReal.ofReal ((n.choose k : ℝ) * (q : ℝ) ^ k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow q.2.1]
        congr 2
        rw [← ENNReal.ofReal_coe_nnreal]; rfl
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h := Nat.choose_le_pow_div (α := ℝ) k n
        rw [mul_pow, mul_div_right_comm]
        have : (0 : ℝ) ≤ (q : ℝ) ^ k := pow_nonneg q.2.1 k
        calc (n.choose k : ℝ) * (q : ℝ) ^ k ≤ ((n : ℝ) ^ k / k.factorial) * (q : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right h this
          _ = _ := by ring

/-- Non-vacuity, instance: `n = 2`, `q = 1/2`, `k = 2`: probability at most `1/2`. -/
theorem bernoulli_tail_instance :
    Measure.pi (fun _ : Fin 2 => Ber(true, false, (⟨1 / 2, by norm_num, by norm_num⟩ : I)))
        {ω : Fin 2 → Bool | 2 ≤ (Finset.univ.filter fun i => ω i = true).card} ≤ ENNReal.ofReal (1 / 2) := by
  have h := bernoulli_tail 2 2 (⟨1 / 2, by norm_num, by norm_num⟩ : I)
  refine h.trans (le_of_eq ?_)
  norm_num

/-- Non-vacuity, failing case: the factor `n` cannot be dropped: for `n = 2`, `q = 1/2` the probability of at
least one success exceeds `q`. -/
theorem bernoulli_tail_needs_n :
    ENNReal.ofReal (1 / 2) <
      Measure.pi (fun _ : Fin 2 => Ber(true, false, (⟨1 / 2, by norm_num, by norm_num⟩ : I)))
        {ω : Fin 2 → Bool | 1 ≤ (Finset.univ.filter fun i => ω i = true).card} := by
  classical
  set q : I := ⟨1 / 2, by norm_num, by norm_num⟩ with hq
  have ht : toNNReal q = 2⁻¹ := by
    ext; simp [hq]
  have hs : toNNReal (σ q) = 2⁻¹ := by
    ext; simp [hq, unitInterval.coe_symm_eq]; norm_num
  have hq1 : (Ber(true, false, q) : Measure Bool) {true} = 2⁻¹ := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true) (by simp) (by simp),
      ht, ENNReal.coe_inv_two]
  have hq0 : (Ber(true, false, q) : Measure Bool) {false} = 2⁻¹ := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.singleton false) (by simp) (by simp),
      hs, ENNReal.coe_inv_two]
  have hA := box_measure 2 q {0}
  rw [ht, ENNReal.coe_inv_two, Finset.card_singleton, pow_one] at hA
  set B : Set (Fin 2 → Bool) := Set.pi Set.univ (fun i => if i = 0 then ({false} : Set Bool) else {true}) with hB
  have hBm : Measure.pi (fun _ : Fin 2 => Ber(true, false, q)) B = 2⁻¹ * 2⁻¹ := by
    rw [hB, Measure.pi_pi, Fin.prod_univ_two]
    simp [hq1, hq0]
  have hBmeas : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.univ_pi fun i => by split_ifs <;> exact MeasurableSet.singleton _
  have hdisj : Disjoint {ω : Fin 2 → Bool | ∀ i ∈ ({0} : Finset (Fin 2)), ω i = true} B := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have := h1 0 (by simp)
    have h3 := h2 0 (Set.mem_univ _)
    simp [this] at h3
  have hsub : {ω : Fin 2 → Bool | ∀ i ∈ ({0} : Finset (Fin 2)), ω i = true} ∪ B ⊆
      {ω : Fin 2 → Bool | 1 ≤ (Finset.univ.filter fun i => ω i = true).card} := by
    rintro ω (h | h)
    · have := h 0 (by simp)
      simp only [Set.mem_ofPred_eq]
      exact Finset.card_pos.2 ⟨0, by simp [this]⟩
    · have h3 := h 1 (Set.mem_univ _)
      simp only [Set.mem_ofPred_eq]
      exact Finset.card_pos.2 ⟨1, by simpa using h3⟩
  calc ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    _ < 2⁻¹ + 2⁻¹ * 2⁻¹ := ENNReal.lt_add_right (by simp) (by simp)
    _ = _ := by
        rw [measure_union hdisj hBmeas, hA, hBm]
    _ ≤ _ := measure_mono hsub

end Targets.T09
