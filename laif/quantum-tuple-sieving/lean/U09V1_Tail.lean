import Mathlib
import U09V1_Elem

/-! # Multiplicative Chernoff bounds for the number of i.i.d. points in a region

For `n` independent points with common law `μ` (a probability measure on any measurable space) and a
measurable region `A` of probability `q = μ A`, the count `cnt A x` of points in `A` is a sum of
independent Bernoulli(q) variables. Its moment generating function is `(1 + q (e^t - 1))^n`, which is
at most `exp (n q (e^t - 1))`. Optimizing `t` gives the lower and upper multiplicative tails.
-/
namespace U09V1

open MeasureTheory ProbabilityTheory Real

variable {α : Type*} [MeasurableSpace α]

open scoped Classical in
/-- The number of coordinates of `x` lying in `A`. -/
noncomputable def cnt {n : ℕ} (A : Set α) (x : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => x i ∈ A)).card

/-- The count as a sum of indicator values. -/
theorem cnt_eq_sum {n : ℕ} (A : Set α) (x : Fin n → α) :
    (cnt A x : ℝ) = ∑ i, A.indicator (1 : α → ℝ) (x i) := by
  classical
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x i ∈ A <;> simp [h]

theorem measurable_cnt {n : ℕ} {A : Set α} (hA : MeasurableSet A) :
    Measurable (fun x : Fin n → α => (cnt A x : ℝ)) := by
  simp_rw [cnt_eq_sum]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator hA).comp (measurable_pi_apply i)

/-- The moment generating function of the count is `(1 + q (e^t - 1))^n`. -/
theorem mgf_cnt {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A)
    (t : ℝ) :
    mgf (fun x : Fin n → α => (cnt A x : ℝ)) (Measure.pi (fun _ : Fin n => μ)) t =
      (1 + (μ A).toReal * (Real.exp t - 1)) ^ n := by
  unfold mgf
  have h1 : ∀ x : Fin n → α, Real.exp (t * (cnt A x : ℝ)) =
      ∏ i, Real.exp (t * A.indicator (1 : α → ℝ) (x i)) := by
    intro x
    rw [cnt_eq_sum, Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (fun _ (a : α) => Real.exp (t * A.indicator (1 : α → ℝ) a))]
  have h2 : ∀ a : α, Real.exp (t * A.indicator (1 : α → ℝ) a) =
      1 + (Real.exp t - 1) * A.indicator (1 : α → ℝ) a := by
    intro a
    by_cases h : a ∈ A <;> simp [h]
  have h3 : ∫ a, Real.exp (t * A.indicator (1 : α → ℝ) a) ∂μ =
      1 + (μ A).toReal * (Real.exp t - 1) := by
    simp_rw [h2]
    have hi : Integrable (A.indicator (1 : α → ℝ)) μ := (integrable_const (1:ℝ)).indicator hA
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
      integral_indicator_one hA]
    simp [measureReal_def]
    ring
  simp [h3]


/-- The mgf of the count is at most `exp (n q (e^t - 1))`. -/
theorem mgf_cnt_le {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) (t : ℝ) :
    mgf (fun x : Fin n → α => (cnt A x : ℝ)) (Measure.pi (fun _ : Fin n => μ)) t ≤
      Real.exp (n * ((μ A).toReal * (Real.exp t - 1))) := by
  rw [mgf_cnt μ hA t]
  have hq0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have hq1 : (μ A).toReal ≤ 1 := by
    have := prob_le_one (μ := μ) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hpos : 0 ≤ 1 + (μ A).toReal * (Real.exp t - 1) := by
    nlinarith [Real.exp_pos t]
  calc (1 + (μ A).toReal * (Real.exp t - 1)) ^ n
      ≤ (Real.exp ((μ A).toReal * (Real.exp t - 1))) ^ n :=
        pow_le_pow_left₀ hpos (by linarith [Real.add_one_le_exp ((μ A).toReal * (Real.exp t - 1))]) n
    _ = _ := by rw [← Real.exp_nat_mul]

theorem integrable_exp_cnt {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) (t : ℝ) :
    Integrable (fun x : Fin n → α => Real.exp (t * (cnt A x : ℝ))) (Measure.pi (fun _ : Fin n => μ)) := by
  have hm : Measurable (fun x : Fin n → α => Real.exp (t * (cnt A x : ℝ))) :=
    (Real.measurable_exp.comp ((measurable_cnt hA).const_mul t))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * n)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have : (cnt A x : ℝ) ≤ n := by
    classical
    unfold cnt
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h0 : (0:ℝ) ≤ cnt A x := Nat.cast_nonneg _
  calc t * (cnt A x : ℝ) ≤ |t| * (cnt A x : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self t) h0
    _ ≤ |t| * n := mul_le_mul_of_nonneg_left this (abs_nonneg t)

/-- Upper tail. -/
theorem count_upper_tail {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n => μ) {x | (1 + δ) * n * (μ A).toReal ≤ (cnt A x : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (μ A).toReal / 3) := by
  set q := (μ A).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have h1 : 0 < 1 + δ := by linarith
  have ht : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hM := measure_ge_le_exp_mul_mgf (μ := Measure.pi (fun _ : Fin n => μ))
    (X := fun x : Fin n → α => (cnt A x : ℝ)) ((1 + δ) * n * q) ht (integrable_exp_cnt μ hA _)
  have hB := mgf_cnt_le (n := n) μ hA (Real.log (1 + δ))
  rw [Real.exp_log h1] at hB
  refine le_trans hM ?_
  have hnq : (0:ℝ) ≤ n * q := mul_nonneg (Nat.cast_nonneg _) hq0
  calc Real.exp (-Real.log (1 + δ) * ((1 + δ) * n * q)) *
        mgf (fun x : Fin n → α => (cnt A x : ℝ)) (Measure.pi (fun _ : Fin n => μ)) (Real.log (1 + δ))
      ≤ Real.exp (-Real.log (1 + δ) * ((1 + δ) * n * q)) * Real.exp (n * (q * (1 + δ - 1))) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ = Real.exp (-(n * q) * ((1 + δ) * Real.log (1 + δ) - δ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left (U09V1.upper_exponent δ hδ0.le hδ1) hnq
        nlinarith

/-- Lower tail. -/
theorem count_lower_tail {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi (fun _ : Fin n => μ) {x | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (μ A).toReal / 2) := by
  set q := (μ A).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have h1 : 0 < 1 - δ := by linarith
  have ht : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1.le (by linarith)
  have hM := measure_le_le_exp_mul_mgf (μ := Measure.pi (fun _ : Fin n => μ))
    (X := fun x : Fin n → α => (cnt A x : ℝ)) ((1 - δ) * n * q) ht (integrable_exp_cnt μ hA _)
  have hB := mgf_cnt_le (n := n) μ hA (Real.log (1 - δ))
  rw [Real.exp_log h1] at hB
  refine le_trans hM ?_
  have hnq : (0:ℝ) ≤ n * q := mul_nonneg (Nat.cast_nonneg _) hq0
  calc Real.exp (-Real.log (1 - δ) * ((1 - δ) * n * q)) *
        mgf (fun x : Fin n → α => (cnt A x : ℝ)) (Measure.pi (fun _ : Fin n => μ)) (Real.log (1 - δ))
      ≤ Real.exp (-Real.log (1 - δ) * ((1 - δ) * n * q)) * Real.exp (n * (q * (1 - δ - 1))) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
    _ = Real.exp (-(n * q) * ((1 - δ) * Real.log (1 - δ) + δ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left (U09V1.lower_exponent δ hδ0.le hδ1) hnq
        nlinarith


/-- Lower tail with the exponent `δ^2 / 3`, valid up to `δ = 1`. -/
theorem count_lower_tail_third {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n => μ) {x | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (μ A).toReal / 3) := by
  have hnq : (0:ℝ) ≤ n * (μ A).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  rcases le_or_gt δ (9 / 10) with h | h
  · refine (count_lower_tail μ hA hδ0 (by linarith)).trans (Real.exp_le_exp.2 ?_)
    nlinarith [sq_nonneg δ]
  · have hsub : {x : Fin n → α | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal} ⊆
        {x | (cnt A x : ℝ) ≤ (1 - 9 / 10) * n * (μ A).toReal} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      nlinarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((count_lower_tail μ hA (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_))
    nlinarith [mul_nonneg hnq (by nlinarith : (0:ℝ) ≤ 1 - δ ^ 2)]

/-- Two-sided multiplicative bound. -/
theorem count_two_sided {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n => μ)
        {x | |(cnt A x : ℝ) - n * (μ A).toReal| ≥ δ * n * (μ A).toReal}).toReal ≤
      2 * Real.exp (-(δ ^ 2) * n * (μ A).toReal / 3) := by
  have hsub : {x : Fin n → α | |(cnt A x : ℝ) - n * (μ A).toReal| ≥ δ * n * (μ A).toReal} ⊆
      {x | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal} ∪
        {x | (1 + δ) * n * (μ A).toReal ≤ (cnt A x : ℝ)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, ge_iff_le] at hx
    rcases le_abs'.1 hx with h | h
    · left; simp only [Set.mem_setOf_eq]; linarith
    · right; simp only [Set.mem_setOf_eq]; linarith
  have h1 := measureReal_mono (μ := Measure.pi (fun _ : Fin n => μ)) hsub (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := Measure.pi (fun _ : Fin n => μ))
    {x : Fin n → α | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal}
    {x | (1 + δ) * n * (μ A).toReal ≤ (cnt A x : ℝ)}
  have h3 := count_lower_tail_third (n := n) μ hA hδ0 hδ1
  have h4 := count_upper_tail (n := n) μ hA hδ0 hδ1
  have := h1.trans h2
  simp only [measureReal_def] at this
  linarith

/-- The form used for list-size heuristics: if the expected count is at least `2^(ε d)`, the count lies
in `[n q / 2, 3 n q / 2]` with probability at least `1 - 2 exp (-2^(ε d) / 12)`. -/
theorem count_sieve_form {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) (ε : ℝ) (d : ℕ) (h : (2:ℝ) ^ (ε * d) ≤ n * (μ A).toReal) :
    1 - 2 * Real.exp (-(2:ℝ) ^ (ε * d) / 12) ≤
      (Measure.pi (fun _ : Fin n => μ)
        {x | n * (μ A).toReal / 2 ≤ (cnt A x : ℝ) ∧ (cnt A x : ℝ) ≤ 3 * (n * (μ A).toReal) / 2}).toReal := by
  set P := Measure.pi (fun _ : Fin n => μ) with hP
  set q := (μ A).toReal with hq
  have hT : MeasurableSet {x : Fin n → α | |(cnt A x : ℝ) - n * q| ≥ (1 / 2) * n * q} :=
    measurableSet_le measurable_const (((measurable_cnt hA).sub measurable_const).abs)
  have h1 := count_two_sided (n := n) μ hA (δ := 1 / 2) (by norm_num) (by norm_num)
  have hsub : {x : Fin n → α | |(cnt A x : ℝ) - n * q| ≥ (1 / 2) * n * q}ᶜ ⊆
      {x | n * q / 2 ≤ (cnt A x : ℝ) ∧ (cnt A x : ℝ) ≤ 3 * (n * q) / 2} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, ge_iff_le, not_le] at hx ⊢
    have := abs_lt.1 hx
    constructor <;> linarith [this.1, this.2]
  have h2 := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  rw [measureReal_compl hT, probReal_univ] at h2
  have h3 : Real.exp (-((1 / 2 : ℝ) ^ 2) * n * q / 3) ≤ Real.exp (-(2:ℝ) ^ (ε * d) / 12) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [← hq, ← hP] at h1
  simp only [measureReal_def] at h2
  linarith

/-- The `k` coordinates of a fixed set `S` all lie in `A` with probability `(μ A)^|S|`. -/
theorem box_measure_gen {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α)
    (hA : MeasurableSet A) (S : Finset (Fin n)) :
    Measure.pi (fun _ : Fin n => μ) {x : Fin n → α | ∀ i ∈ S, x i ∈ A} = (μ A) ^ S.card := by
  classical
  have hset : {x : Fin n → α | ∀ i ∈ S, x i ∈ A} =
      Set.pi Set.univ (fun i => if i ∈ S then A else Set.univ) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  rw [hset, Measure.pi_pi]
  have : ∀ i : Fin n, μ (if i ∈ S then A else Set.univ) = if i ∈ S then μ A else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter]

/-- Upper tail for small expectation: at least `k` points in `A` has probability at most
`(n q)^k / k!`. -/
theorem count_upper_small {n : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) (k : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {x | k ≤ cnt A x} ≤
      ENNReal.ofReal (((n : ℝ) * (μ A).toReal) ^ k / (k.factorial : ℝ)) := by
  classical
  set P := Measure.pi (fun _ : Fin n => μ) with hP
  have hsub : {x : Fin n → α | k ≤ cnt A x} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, {x : Fin n → α | ∀ i ∈ S, x i ∈ A} := by
    intro x hx
    unfold cnt at hx
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show k ≤ _ from hx)
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    exact ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩,
      fun i hi => (Finset.mem_filter.1 (hT hi)).2⟩
  calc P _ ≤ P (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {x : Fin n → α | ∀ i ∈ S, x i ∈ A}) := measure_mono hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        P {x : Fin n → α | ∀ i ∈ S, x i ∈ A} := measure_biUnion_finset_le _ _
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (μ A) ^ k := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hP, box_measure_gen μ A hA, (Finset.mem_powersetCard.1 hS).2]
    _ = ENNReal.ofReal ((n.choose k : ℝ) * (μ A).toReal ^ k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h := Nat.choose_le_pow_div (α := ℝ) k n
        rw [mul_pow, mul_div_right_comm]
        have : (0 : ℝ) ≤ (μ A).toReal ^ k := pow_nonneg ENNReal.toReal_nonneg k
        calc (n.choose k : ℝ) * (μ A).toReal ^ k ≤ ((n : ℝ) ^ k / k.factorial) * (μ A).toReal ^ k :=
              mul_le_mul_of_nonneg_right h this
          _ = _ := by ring

end U09V1
