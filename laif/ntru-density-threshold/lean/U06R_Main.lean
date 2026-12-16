import Mathlib
import U06R_Chebyshev
namespace U06R
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

/-- The coefficient vector of a Gaussian key of width `c` at modulus `q` and degree `n`:
`2n` independent centred Gaussian coordinates of variance `c^2 q / (2 n)`. -/
def GaussKey {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (c q : ℝ)
    (Z : Fin (2 * n) → Ω → ℝ) : Prop :=
  (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧
    ∀ i, P.map (Z i) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))

/-- Squared Euclidean norm of the coefficient vector. -/
noncomputable def normSq {Ω : Type*} {n : ℕ} (Z : Fin (2 * n) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, Z i ω ^ 2

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Mean and variance of the squared norm. -/
theorem normSq_mean_var {n : ℕ} (hn : 1 ≤ n) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    {Z : Fin (2 * n) → Ω → ℝ} (h : GaussKey P n c q Z) :
    ∫ ω, normSq Z ω ∂P = c ^ 2 * q ∧ variance (normSq Z) P = c ^ 4 * q ^ 2 / n := by
  obtain ⟨hm, hi, hl⟩ := h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : ((Real.toNNReal (c ^ 2 * q / (2 * n)) : ℝ≥0) : ℝ) = c ^ 2 * q / (2 * n) :=
    Real.coe_toNNReal _ (by positivity)
  have hcard : (Fintype.card (Fin (2 * n)) : ℝ) = 2 * n := by simp
  constructor
  · have := mean_sumsq hm hl
    have e : normSq Z = fun ω => ∑ a, Z a ω ^ 2 := rfl
    rw [e, this, hv, hcard]; field_simp
  · have := var_sumsq hm hi hl
    have e : normSq Z = fun ω => ∑ a, Z a ω ^ 2 := rfl
    rw [e, this, hv, hcard]; field_simp

/-- Chebyshev bound for the squared norm over `q`:
`P(|‖(f,g)‖² / q - c²| ≥ ε) ≤ c⁴ / (n ε²)`. -/
theorem norm_sq_concentration {n : ℕ} (hn : 1 ≤ n) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    {Z : Fin (2 * n) → Ω → ℝ} (h : GaussKey P n c q Z) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |normSq Z ω / q - c ^ 2|} ≤ ENNReal.ofReal (c ^ 4 / (n * ε ^ 2)) := by
  obtain ⟨hmean, hvar⟩ := normSq_mean_var hn hc hq h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL2 : MemLp (normSq Z) 2 P := by
    obtain ⟨hm, hi, hl⟩ := h
    have : normSq Z = ∑ a ∈ Finset.univ, fun ω => Z a ω ^ 2 := by
      funext ω; simp [normSq]
    rw [this]
    exact memLp_finsetSum' _ (fun a _ => sq_memLp hm hl a)
  have hsub : {ω | ε ≤ |normSq Z ω / q - c ^ 2|} ⊆ {ω | ε * q ≤ |normSq Z ω - P[normSq Z]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmean]
    have : normSq Z ω - c ^ 2 * q = q * (normSq Z ω / q - c ^ 2) := by field_simp
    rw [this, abs_mul, abs_of_pos hq]; nlinarith
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hL2 (by positivity)).trans ?_)
  rw [hvar]
  apply le_of_eq; congr 1; field_simp

/-- The norm itself: `P(|‖(f,g)‖ / √q - c| ≥ δ) ≤ c² / (n δ²)`. -/
theorem norm_concentration {n : ℕ} (hn : 1 ≤ n) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    {Z : Fin (2 * n) → Ω → ℝ} (h : GaussKey P n c q Z) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ ≤ |Real.sqrt (normSq Z ω) / Real.sqrt q - c|} ≤ ENNReal.ofReal (c ^ 2 / (n * δ ^ 2)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsub : {ω | δ ≤ |Real.sqrt (normSq Z ω) / Real.sqrt q - c|}
      ⊆ {ω | c * δ ≤ |normSq Z ω / q - c ^ 2|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hS : 0 ≤ normSq Z ω := Finset.sum_nonneg fun i _ => sq_nonneg _
    set x := Real.sqrt (normSq Z ω) / Real.sqrt q with hx
    have hx0 : 0 ≤ x := by positivity
    have hxx : x ^ 2 = normSq Z ω / q := by
      rw [hx, div_pow, Real.sq_sqrt hS, Real.sq_sqrt hq.le]
    rw [← hxx]
    have : x ^ 2 - c ^ 2 = (x - c) * (x + c) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    nlinarith [abs_nonneg (x - c)]
  refine (measure_mono hsub).trans ((norm_sq_concentration hn hc hq h (by positivity)).trans ?_)
  apply le_of_eq; congr 1; field_simp

/-- Threshold form: if `c < d` then the norm exceeds `d √q` with probability at most
`c² / (n (d-c)²)`. -/
theorem norm_ge_threshold {n : ℕ} (hn : 1 ≤ n) {c q d : ℝ} (hc : 0 < c) (hq : 0 < q)
    {Z : Fin (2 * n) → Ω → ℝ} (h : GaussKey P n c q Z) (hcd : c < d) :
    P {ω | d * Real.sqrt q ≤ Real.sqrt (normSq Z ω)}
      ≤ ENNReal.ofReal (c ^ 2 / (n * (d - c) ^ 2)) := by
  refine le_trans (measure_mono ?_) (norm_concentration hn hc hq h (sub_pos.2 hcd))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have : d ≤ Real.sqrt (normSq Z ω) / Real.sqrt q := by rw [le_div_iff₀ hs]; exact hω
  exact le_trans (by linarith) (le_abs_self _)

end

/-- Convergence in probability of `‖(f,g)‖² / q` to `c²`: for keys of every degree
`n ≥ 1` on a common probability space. -/
theorem norm_sq_tendsto_in_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    {Z : ∀ n : ℕ, Fin (2 * n) → Ω → ℝ} (h : ∀ n, 1 ≤ n → GaussKey P n c (q n) (Z n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ |normSq (Z n) ω / q n - c ^ 2|}) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 4 / (n * ε ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => (c ^ 4 / ε ^ 2) * (1 / (n : ℝ))) atTop (𝓝 ((c ^ 4 / ε ^ 2) * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat).const_mul _
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_sq_concentration hn hc (hq n) (h n hn) hε

/-- Convergence in probability of `‖(f,g)‖ / √q` to `c`. -/
theorem norm_tendsto_in_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    {Z : ∀ n : ℕ, Fin (2 * n) → Ω → ℝ} (h : ∀ n, 1 ≤ n → GaussKey P n c (q n) (Z n))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P {ω | δ ≤ |Real.sqrt (normSq (Z n) ω) / Real.sqrt (q n) - c|}) atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 2 / (n * δ ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => (c ^ 2 / δ ^ 2) * (1 / (n : ℝ))) atTop (𝓝 ((c ^ 2 / δ ^ 2) * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat).const_mul _
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_concentration hn hc (hq n) (h n hn) hδ

/-- The constant `c* = √(2 e^{γ-1})`. -/
noncomputable def cStar : ℝ := Real.sqrt (2 * Real.exp (Real.eulerMascheroniConstant - 1))

lemma cStar_pos : 0 < cStar := Real.sqrt_pos.2 (by positivity)

/-- For widths `c < c*` a Gaussian key has norm below `c* √q` with probability tending to one. -/
theorem norm_lt_cStar_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) (hcs : c < cStar) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    {Z : ∀ n : ℕ, Fin (2 * n) → Ω → ℝ} (h : ∀ n, 1 ≤ n → GaussKey P n c (q n) (Z n)) :
    Tendsto (fun n => P {ω | cStar * Real.sqrt (q n) ≤ Real.sqrt (normSq (Z n) ω)}) atTop (𝓝 0) := by
  have hd : 0 < cStar - c := sub_pos.2 hcs
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 2 / (n * (cStar - c) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => (c ^ 2 / (cStar - c) ^ 2) * (1 / (n : ℝ))) atTop
        (𝓝 ((c ^ 2 / (cStar - c) ^ 2) * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat).const_mul _
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_ge_threshold hn hc (hq n) (h n hn) hcs

/-- Non-vacuity: the hypotheses hold for the product Gaussian measure on `ℝ^(2n)`. -/
theorem gaussKey_exists (n : ℕ) (c q : ℝ) :
    GaussKey (Measure.pi fun _ : Fin (2 * n) =>
        gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) n c q (fun i x => x i) := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · exact iIndepFun_pi (fun i => measurable_id.aemeasurable)
  · exact (Measure.pi_map_eval (fun _ : Fin (2 * n) =>
        gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) i).trans (by simp)

/-- Without the Gaussian law the bound fails: the zero vector has `‖(f,g)‖² / q = 0`,
so the event `|‖(f,g)‖² / q - c²| ≥ c²` has probability `1 > c⁴ / (n (c²)²) = 1/2` for `n = 2`. -/
theorem bound_fails_without_gaussian (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    ¬ (Measure.dirac ()) {ω : Unit | c ^ 2 ≤ |normSq (fun (_ : Fin (2 * 2)) (_ : Unit) => (0:ℝ)) ω / q - c ^ 2|}
      ≤ ENNReal.ofReal (c ^ 4 / ((2:ℕ) * (c ^ 2) ^ 2)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hset : {ω : Unit | c ^ 2 ≤ |normSq (fun (_ : Fin (2 * 2)) (_ : Unit) => (0:ℝ)) ω / q - c ^ 2|}
      = Set.univ := by
    ext ω; simp [normSq, abs_of_pos hc2]
  rw [hset, measure_univ]
  have : c ^ 4 / (((2:ℕ):ℝ) * (c ^ 2) ^ 2) = 1 / 2 := by push_cast; field_simp
  rw [this]
  intro h
  have h2 : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact absurd h (not_le.2 h2)

end U06R
