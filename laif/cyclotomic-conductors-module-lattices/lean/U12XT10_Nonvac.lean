import Mathlib
import U12XT10_Thm10

/-!
# Non-vacuity of Theorem 10 (a) to (c)

Concrete instances in which all hypotheses hold, and instances in which the conclusion fails when a hypothesis is
dropped.
-/

namespace U12XT10

open MeasureTheory

/-- (a), concrete instance: on a one-point probability space with `n = 1`, `k = 2`, `d = m = 1`, `w = 0`, `η = 1`,
`γ0 = 3`, `ν = τ = ω = 1`, `q = 2`, `B0 = 1`, `p0 = 0`, `S = 0`, all hypotheses of Theorem 10 (a) hold. -/
theorem theorem10_a_nonvacuous :
    ∃ (σe α : ℝ), 0 < σe ∧ σe = α * 2 ∧
      α ≤ 1 * (2:ℝ) ^ (-((1:ℕ):ℝ) / (2:ℕ)) / ((2:ℝ) ^ (1:ℝ) * 3 * 1 * Real.sqrt (((2 * 1 : ℕ)) : ℝ)) ∧
      RingTransferProp127 (Measure.dirac ()) {ω' : Unit | (fun _ => (0:ℝ)) ω' ≤
        Real.exp (-1 / 5) * (1 * lamq 1 2 1 1 2)} 2 1 1 0 ∧
      OneSidedTail (Measure.dirac ()) (fun _ : Unit => (0:ℝ)) 0
        (1 / Real.sqrt 2 * ((2 * 1 : ℕ) : ℝ) * σe ^ 2) (1 ^ 2 * σe ^ 2) (2 * 1) ∧
      CoefficientBound (Measure.dirac ()) (∅ : Set Unit) 0 ∧
      DecoderSpec 3 (fun _ : Unit => (0:ℝ)) (fun _ : Unit => (0:ℝ)) (fun _ => True) := by
  set α : ℝ := 1 * (2:ℝ) ^ (-((1:ℕ):ℝ) / (2:ℕ)) / ((2:ℝ) ^ (1:ℝ) * 3 * 1 * Real.sqrt (((2 * 1 : ℕ)) : ℝ)) with hα
  have hαpos : 0 < α := by rw [hα]; positivity
  refine ⟨α * 2, α, by positivity, rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · unfold RingTransferProp127
    have hset : {ω' : Unit | (fun _ => (0:ℝ)) ω' ≤ Real.exp (-1 / 5) * (1 * lamq 1 2 1 1 2)} = Set.univ := by
      ext ω'
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have := lamq_pos 1 2 1 1 2 one_pos two_pos
      positivity
    rw [hset, measure_univ]
    refine ENNReal.one_le_ofReal.2 ?_
    have h := Real.add_one_le_exp (-1 / 5 : ℝ)
    have : (-1 / 5 : ℝ) * ((1:ℕ):ℝ) = -1 / 5 := by norm_num
    norm_num at *
    nlinarith
  · unfold OneSidedTail
    have : {ω' : Unit | 1 / Real.sqrt 2 * ((2 * 1 : ℕ) : ℝ) * (α * 2) ^ 2 ≤ (fun _ : Unit => (0:ℝ)) ω' - 0} = ∅ := by
      ext ω'
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, sub_zero]
      positivity
    rw [this]; simp
  · unfold CoefficientBound; simp
  · intro ρ r _ ω' _ _; trivial

/-- (a), the decoder hypothesis is needed: without it the list may miss the sample, and the probability bound
fails. Here `n = 100`, `k = 2`, `η = 1`, `B0 = 1`, `p0 = 0`, `w = 0`, `q = 2`, and the list is always empty. -/
theorem theorem10_a_needs_decoder :
    ¬ ((Measure.dirac ()) {ω' : Unit | ¬ False} ≤
        ENNReal.ofReal (7 * Real.exp (2 * (0:ℕ)) * (3 / 2) ^ 2 * Real.log (2 * 2) * Real.exp (-1 / 5 * (100:ℕ)))
        + ENNReal.ofReal (Real.exp (-(1 ^ 2 * (((2 * 100 : ℕ)) : ℝ) / 1 ^ 4))) + ENNReal.ofReal 0) := by
  intro h
  simp only [not_false_eq_true, Set.setOf_true, measure_univ, Nat.cast_zero, mul_zero, Real.exp_zero,
    ENNReal.ofReal_zero, add_zero] at h
  have hlog : Real.log (2 * 2) ≤ 3 := by
    have : Real.log (2 * 2) ≤ 2 * 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have h5 : Real.exp (-5) ≤ 1 / 6 := by
    have : (6:ℝ) ≤ Real.exp 5 := by
      have := Real.add_one_le_exp (5:ℝ); linarith
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by simpa using this)
  have h20 : Real.exp (-20) ≤ 1 / 1296 := by
    have : Real.exp (-20) = Real.exp (-5) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp (-5) ^ 4 ≤ (1 / 6) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h5 4
      _ = 1 / 1296 := by norm_num
  have h200 : Real.exp (-(1 ^ 2 * (((2 * 100 : ℕ)) : ℝ) / 1 ^ 4)) ≤ 1 / 1296 := by
    refine le_trans (Real.exp_le_exp.2 ?_) h20
    norm_num
  have hE : Real.exp (-1 / 5 * (100:ℕ)) ≤ 1 / 1296 := by
    refine le_trans (le_of_eq ?_) h20
    norm_num
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.one_le_ofReal] at h
  have hl0 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have : 7 * 1 * (3 / 2 : ℝ) ^ 2 * Real.log (2 * 2) * Real.exp (-1 / 5 * (100:ℕ)) ≤ 7 * 1 * (3 / 2) ^ 2 * 3 * (1 / 1296) := by
    gcongr
  norm_num at this h200 ⊢
  linarith

/-- (b), concrete instance of the hypotheses of `theorem10_b_half`: `Q = 5`, `N = 2` prime ideals of norm `5`. -/
theorem theorem10_b_instance : (2 : ℝ) ≤ 5 ∧ 2 * ((2:ℕ):ℝ) ≤ 5 - 1 ∧
    1 / 2 ≤ (∏ l ∈ Finset.range 3, (1 - ((5:ℝ)⁻¹) ^ (l + 1))) ^ 2 :=
  ⟨by norm_num, by norm_num, theorem10_b_half 5 2 3 (by norm_num) (by norm_num)⟩

/-- (b), the condition `Q - 1 ≥ 2 N` is needed: for `Q = 2`, `N = 2`, `d = 1` the probability is `1/4 < 1/2`. -/
theorem theorem10_b_needs_separation :
    ¬ (1 / 2 : ℝ) ≤ (∏ l ∈ Finset.range 1, (1 - ((2:ℝ)⁻¹) ^ (l + 1))) ^ 2 := by
  norm_num

/-- (c), windows, concrete instance: `F = ℚ`, `f = X² + 1`, `g = 1`, `n = 2`, `q = 2`. -/
theorem theorem10_c_instance :
    ∃ κ : ℕ, (1 : Polynomial ℚ).natDegree + κ = 2 ∧ 2 / 2 ≤ κ :=
  by
    obtain ⟨κ, h1, h2, -⟩ := thm10c_windows (F := ℚ) (Polynomial.X ^ 2 + 1) 1 2 2 le_rfl even_two
      (by simp) (one_dvd _) Polynomial.monic_one (by simp) (by simp)
    exact ⟨κ, h1, h2⟩

/-- (c), the window condition is needed: for `g = f` of degree `2 = n` (norm `q^2 > q^{n/2}`) the half window does not
fit into the window of size `κ = 0`. -/
theorem theorem10_c_needs_norm_bound : ¬ (2 / 2 ≤ 2 - (2:ℕ)) := by norm_num

end U12XT10
