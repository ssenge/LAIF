import Mathlib
import U09V1_Tail

/-! # Multiplicative Chernoff bounds: statements, concrete instances and a dependent counterexample

The bounds of `U09V1_Tail` are restated, then checked on the fair coin with `n = 100`, on the
normalized sphere of a Euclidean space, and on a fully dependent family where they fail.
-/
namespace U09V1

open MeasureTheory ProbabilityTheory unitInterval Real

/-- Lower tail: `P (count ≤ (1 - δ) n q) ≤ exp (-δ^2 n q / 2)` for `0 < δ < 1`. -/
theorem main_lower_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (Measure.pi (fun _ : Fin n => μ) {x | (cnt A x : ℝ) ≤ (1 - δ) * n * (μ A).toReal}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (μ A).toReal / 2) :=
  count_lower_tail μ hA h0 h1

/-- Upper tail: `P (count ≥ (1 + δ) n q) ≤ exp (-δ^2 n q / 3)` for `0 < δ ≤ 1`. -/
theorem main_upper_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n => μ) {x | (1 + δ) * n * (μ A).toReal ≤ (cnt A x : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (μ A).toReal / 3) :=
  count_upper_tail μ hA h0 h1

/-! ### Concrete instance: the fair coin, `n = 100`, `δ = 1/2` -/

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := Ber(true, false, (⟨1 / 2, by norm_num, by norm_num⟩ : I))

theorem coin_true : (coin {true}).toReal = 1 / 2 := by
  unfold coin
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) (by simp) (by simp)]
  simp

theorem coin_false : (coin {false}).toReal = 1 / 2 := by
  unfold coin
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by simp) (by simp)]
  simp [unitInterval.coe_symm_eq]
  norm_num

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- Lower tail on 100 fair coins, `δ = 1/2`: probability of at most 25 heads is at most `exp (-25/4)`. -/
theorem nonvac_lower :
    (Measure.pi (fun _ : Fin 100 => coin) {x | (cnt {true} x : ℝ) ≤ 25}).toReal ≤
      Real.exp (-(25 / 4)) := by
  have h := main_lower_tail (n := 100) coin (A := {true}) (MeasurableSet.singleton true)
    (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [coin_true] at h
  convert h using 3 <;> norm_num

/-- Upper tail on 100 fair coins, `δ = 1/2`: probability of at least 75 heads is at most
`exp (-25/6)`. -/
theorem nonvac_upper :
    (Measure.pi (fun _ : Fin 100 => coin) {x | 75 ≤ (cnt {true} x : ℝ)}).toReal ≤
      Real.exp (-(25 / 6)) := by
  have h := main_upper_tail (n := 100) coin (A := {true}) (MeasurableSet.singleton true)
    (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [coin_true] at h
  convert h using 3 <;> norm_num


/-- Two-sided bound. -/
theorem main_two_sided {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (Measure.pi (fun _ : Fin n => μ)
        {x | |(cnt A x : ℝ) - n * (μ A).toReal| ≥ δ * n * (μ A).toReal}).toReal ≤
      2 * Real.exp (-(δ ^ 2) * n * (μ A).toReal / 3) :=
  count_two_sided μ hA h0 h1

/-- Concentration in `[n q / 2, 3 n q / 2]` when `n q ≥ 2^(ε d)`. -/
theorem main_sieve_form {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) (ε : ℝ) (d : ℕ)
    (h : (2:ℝ) ^ (ε * d) ≤ n * (μ A).toReal) :
    1 - 2 * Real.exp (-(2:ℝ) ^ (ε * d) / 12) ≤
      (Measure.pi (fun _ : Fin n => μ)
        {x | n * (μ A).toReal / 2 ≤ (cnt A x : ℝ) ∧
          (cnt A x : ℝ) ≤ 3 * (n * (μ A).toReal) / 2}).toReal :=
  count_sieve_form μ hA ε d h

/-- Small expectation: at least `k` points in `A` has probability at most `(n q)^k / k!`. -/
theorem main_upper_small {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {A : Set α} (hA : MeasurableSet A) (k : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {x | k ≤ cnt A x} ≤
      ENNReal.ofReal (((n : ℝ) * (μ A).toReal) ^ k / (k.factorial : ℝ)) :=
  count_upper_small μ hA k

/-- Two-sided bound on 100 fair coins with `δ = 1/2`. -/
theorem nonvac_two_sided :
    (Measure.pi (fun _ : Fin 100 => coin)
        {x | |(cnt {true} x : ℝ) - 50| ≥ 25}).toReal ≤ 2 * Real.exp (-(25 / 6)) := by
  have h := main_two_sided (n := 100) coin (A := {true}) (MeasurableSet.singleton true)
    (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [coin_true] at h
  convert h using 3 <;> norm_num

/-- The sieve form for 100 fair coins with `ε d = 0`, i.e. `2^(ε d) = 1 ≤ n q = 50`. -/
theorem nonvac_sieve_form :
    1 - 2 * Real.exp (-(2:ℝ) ^ ((0:ℝ) * (3:ℕ)) / 12) ≤
      (Measure.pi (fun _ : Fin 100 => coin)
        {x | (100:ℕ) * (coin {true}).toReal / 2 ≤ (cnt {true} x : ℝ) ∧
          (cnt {true} x : ℝ) ≤ 3 * ((100:ℕ) * (coin {true}).toReal) / 2}).toReal :=
  main_sieve_form (n := 100) coin (A := {true}) (MeasurableSet.singleton true) 0 3
    (by rw [coin_true]; norm_num)

/-- Small-expectation bound on 100 fair coins with `k = 100`: the bound is `50^100/100!`. -/
theorem nonvac_upper_small :
    Measure.pi (fun _ : Fin 100 => coin) {x | 100 ≤ cnt {true} x} ≤
      ENNReal.ofReal (((100 : ℝ) * (coin {true}).toReal) ^ 100 / ((100:ℕ).factorial : ℝ)) := by
  have h := main_upper_small (n := 100) coin (A := {true}) (MeasurableSet.singleton true) 100
  simpa using h

/-! ### The normalized sphere as an instance -/

/-- The normalized surface measure on the unit sphere of `ℝ^d`. -/
noncomputable def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ

instance sphereProb_isProb (d : ℕ) [NeZero d] : IsProbabilityMeasure (sphereProb d) := by
  unfold sphereProb
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    infer_instance
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (by rw [Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _)

/-- The lower tail for i.i.d. points of the unit sphere of `ℝ^d`, `d ≥ 2`. -/
theorem sphere_lower_tail (d : ℕ) (hd : 2 ≤ d) (n : ℕ)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hA : MeasurableSet A)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    (Measure.pi (fun _ : Fin n => sphereProb d)
        {x | (cnt A x : ℝ) ≤ (1 - δ) * n * (sphereProb d A).toReal}).toReal ≤
      Real.exp (-(δ ^ 2) * n * (sphereProb d A).toReal / 2) := by
  haveI : NeZero d := ⟨by omega⟩
  exact main_lower_tail (sphereProb d) hA h0 h1

/-! ### Dependent coordinates -/

/-- The law of the fully dependent family `x i = x 0`, with the same one-point marginals as the
fair coin. -/
noncomputable def dependentLaw : Measure (Fin 100 → Bool) :=
  Measure.map (fun b : Bool => fun _ : Fin 100 => b) coin

/-- Without independence the lower tail bound fails: for the dependent family, `P (count ≤ 25)`
equals `1/2`, while the bound `exp (-25/4)` is smaller. -/
theorem count_lower_tail_needs_indep :
    Real.exp (-(25 / 4)) < (dependentLaw {x | (cnt {true} x : ℝ) ≤ 25}).toReal := by
  have hmeas : MeasurableSet {x : Fin 100 → Bool | (cnt {true} x : ℝ) ≤ 25} :=
    measurableSet_le (measurable_cnt (MeasurableSet.singleton true)) measurable_const
  have hpre : (fun b : Bool => fun _ : Fin 100 => b) ⁻¹'
      {x : Fin 100 → Bool | (cnt {true} x : ℝ) ≤ 25} = {false} := by
    ext b
    cases b <;> simp [cnt]
  have hv : (dependentLaw {x | (cnt {true} x : ℝ) ≤ 25}) = coin {false} := by
    unfold dependentLaw
    rw [Measure.map_apply (f := fun b : Bool => fun _ : Fin 100 => b) (by fun_prop) hmeas, hpre]
  rw [hv, coin_false]
  have : (2:ℝ) < Real.exp (25 / 4) := by
    have := Real.add_one_le_exp (25 / 4 : ℝ)
    linarith
  rw [Real.exp_neg]
  have h2 : (Real.exp (25 / 4))⁻¹ < 2⁻¹ := inv_strictAnti₀ (by norm_num) this
  linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]

end U09V1
