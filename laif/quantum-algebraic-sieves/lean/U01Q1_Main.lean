import U01Q1_Grover
import U01Y_Main

/-!
Hypothesis-free versions of the Hamiltonicity, travelling salesman, and
k-path theorems, together with concrete instances and a boundary counterexample.
-/

namespace U01Q1
noncomputable section
open Finset U01Y U01CM U01C2 U01C8
open scoped Classical

section Tours
variable {n v : ℕ} [NeZero n] {c : Parts}

/-- Undirected Hamiltonicity with balanced splits and three trials. -/
theorem C1_free (a d : ℕ) (G : SimpleGraph (Fin n)) (p : Coeff n v)
    (hc : TourSieve G (fun _ _ => 0) 0 p) (h : Costs c (poly a d n)) :
    Decision (hamTest G p) (cycle n).P (∃ e, IsTour G e) ∧
    queries (cycle n).P 3 ≤ (hamCost (allowance c) n).queries ∧
    Fits (hamCost (allowance c) n) (poly a d n) 3 (cycle n).P
      (grid n * (cycleFactor n * newBase ^ n)) :=
  U01Y.C1 a d G p hc h (BBHT_all _ _)

/-- Minimum tour weight with one-sided threshold tests and no table of field values. -/
theorem C2_free (a d : ℕ) (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ)
    (w : ℕ) (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) (p : Coeff n v)
    (hc : TourSieve G ℓ w p) (h : Costs c (poly a d (n + Nat.clog 2 (w + 1)))) :
    Optimum G ℓ w (threshold G ℓ w p) ∧
    queries (cycle n).P (tspTrials w) ≤ (tsp (allowance c) n w).queries ∧
    ThresholdBudget w ∧ Fits (tsp (allowance c) n w) (poly a d (n + Nat.clog 2 (w + 1)))
      (tspTrials w) (cycle n).P (tspFactor n * U01C9.tspCost (max 1 (w : ℝ)) n) :=
  U01Y.C2 a d G ℓ w hwt p hc h (thresholdSearch_all G ℓ w p)

end Tours

/-- Undirected paths on k vertices, with the starting vertex in the register. -/
theorem C3_free {n : ℕ} {c : Parts} (a d : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ)
    (h : Costs c (poly a d n)) :
    Decision (pathTest G k) (U01CM.path n k).P (U01C3.HasKPath G k) ∧
    queries (U01CM.path n k).P 3 ≤ (pathCost (allowance c) n k).queries ∧
    Fits (pathCost (allowance c) n k) (poly a d n) 3 (U01CM.path n k).P
      (pathFactor n k * newBase ^ k) :=
  U01Y.C3 a d G k h (BBHT_all _ _)

def oneWord (b : ℕ) : Bits b := fun _ => true

def quarterMarks : Finset (Bits 3) := {zeroWord 3, oneWord 3}

def eighthTest : Test := ⟨3, {zeroWord 3}⟩

/-- The all-false and all-true three-bit strings are distinct. -/
theorem zeroWord_ne_oneWord : zeroWord 3 ≠ oneWord 3 := by
  intro h
  have := congrFun h 0
  simp [zeroWord, oneWord] at this

/-- The quarter-density marked set on three bits has cardinality two. -/
theorem quarterMarks_card : quarterMarks.card = 2 := by
  rw [quarterMarks, Finset.card_pair zeroWord_ne_oneWord]

/-- Concrete hit probabilities at density 1/2 (angle π/4) and density 1/4 (angle π/6). -/
theorem hit_content :
    sample halfTest = 1 / 2 ∧
    (∀ j : ℕ, hit halfTest.marks j = 1 / 2) ∧
    average halfTest (rounds 1) = 1 / 2 ∧
    1 / 4 ≤ average halfTest (rounds 1) ∧
    sample ⟨3, quarterMarks⟩ = 1 / 4 ∧
    hit quarterMarks 1 = 1 := by
  have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have harcsin_half : Real.arcsin (Real.sqrt (1 / 2 : ℝ)) = Real.pi / 4 := by
    rw [hsqrt_half]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hhalf_sample : sample halfTest = 1 / 2 := by
    simp [sample, hit_zero, halfTest]
  have hhalf_hit : ∀ j : ℕ, hit halfTest.marks j = 1 / 2 := by
    have hcard : halfTest.marks.card = 1 := by simp [halfTest]
    have hpos : 0 < halfTest.marks.card := by rw [hcard]; norm_num
    have hlt : halfTest.marks.card < 2 ^ halfTest.b := by
      rw [hcard]
      simp only [halfTest]
      norm_num
    have hθ : Real.arcsin (Real.sqrt ((halfTest.marks.card : ℝ) / (2 : ℝ) ^ halfTest.b)) =
        Real.pi / 4 := by
      rw [hcard]
      have hdiv : ((1 : ℕ) : ℝ) / (2 : ℝ) ^ halfTest.b = 1 / 2 := by
        simp only [halfTest]
        norm_num
      rw [hdiv]
      exact harcsin_half
    have hsin_sq : ∀ j : ℕ, Real.sin ((2 * (j : ℝ) + 1) * (Real.pi / 4)) ^ 2 = 1 / 2 := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Real.sin_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      | succ j ih =>
        have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.pi / 4) =
            (2 * (j : ℝ) + 1) * (Real.pi / 4) + Real.pi / 2 := by
          push_cast
          ring
        rw [harg, Real.sin_add_pi_div_two]
        linarith [Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * (Real.pi / 4))]
    intro j
    rw [hit_eq_sin_sq halfTest.marks hpos hlt j, hθ]
    exact hsin_sq j
  have hhalf_avg : average halfTest (rounds 1) = 1 / 2 := by
    have hr : rounds 1 = 2 := by norm_num [rounds]
    rw [hr, average, Finset.sum_range_succ, Finset.sum_range_one, hhalf_hit, hhalf_hit]
    norm_num
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harcsin_quarter : Real.arcsin (Real.sqrt (1 / 4 : ℝ)) = Real.pi / 6 := by
    rw [hsqrt_quarter]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hq_sample : sample ⟨3, quarterMarks⟩ = 1 / 4 := by
    rw [sample, hit_zero, quarterMarks_card]
    norm_num
  have hq_hit : hit quarterMarks 1 = 1 := by
    have hpos : 0 < quarterMarks.card := by rw [quarterMarks_card]; norm_num
    have hlt : quarterMarks.card < 2 ^ 3 := by rw [quarterMarks_card]; norm_num
    rw [hit_eq_sin_sq quarterMarks hpos hlt 1, quarterMarks_card]
    have hdiv : ((2 : ℕ) : ℝ) / (2 : ℝ) ^ 3 = 1 / 4 := by norm_num
    rw [hdiv, harcsin_quarter]
    have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_div_two, one_pow]
  exact ⟨hhalf_sample, hhalf_hit, hhalf_avg, by linarith, hq_sample, hq_hit⟩

/-- At six vertices the empty graph rejects every tour.
A scratch pool of size two exceeds the unit allowance. -/
theorem C1_free_nonvacuity :
    TourSieve emptyGraph (fun _ _ => 0) 0 zeroCoeff ∧
    Costs unitCosts (poly 0 0 6) ∧
    Witness (fun c =>
      Decision (hamTest emptyGraph zeroCoeff) (cycle 6).P (∃ e, IsTour emptyGraph e) ∧
      queries (cycle 6).P 3 ≤ (hamCost (allowance c) 6).queries ∧
      Fits (hamCost (allowance c) 6) 1 3 (cycle 6).P (grid 6 * (cycleFactor 6 * newBase ^ 6))) := by
  refine ⟨empty_coeff _ _, unit_costs, witness ?_ ?_⟩
  · exact C1_free 0 0 emptyGraph zeroCoeff (empty_coeff _ _) unit_costs
  · exact fun h => too_wide h.2.2

/-- Unit edge weights on six vertices with no edges.
Increasing the scratch width alone violates the qubit bound. -/
theorem C2_free_nonvacuity :
    (∀ e, IsTour emptyGraph e → tourWt (fun _ _ => 1) e ≤ 6) ∧
    TourSieve emptyGraph (fun _ _ => 1) 6 zeroCoeff ∧
    Costs unitCosts (poly 0 0 (6 + Nat.clog 2 (6 + 1))) ∧
    Witness (fun c =>
      Optimum emptyGraph (fun _ _ => 1) 6 (threshold emptyGraph (fun _ _ => 1) 6 zeroCoeff) ∧
      queries (cycle 6).P (tspTrials 6) ≤ (tsp (allowance c) 6 6).queries ∧
      ThresholdBudget 6 ∧ Fits (tsp (allowance c) 6 6) 1 (tspTrials 6) (cycle 6).P
        (tspFactor 6 * U01C9.tspCost (max 1 ((6 : ℕ) : ℝ)) 6)) := by
  have hw : ∀ e, IsTour emptyGraph e → tourWt (fun _ _ => 1) e ≤ 6 :=
    fun e he => (no_tour ⟨e, he⟩).elim
  refine ⟨hw, empty_coeff _ _, unit_costs, witness ?_ ?_⟩
  · exact C2_free 0 0 emptyGraph (fun _ _ => 1) 6 hw zeroCoeff (empty_coeff _ _) unit_costs
  · exact fun h => too_wide h.2.2.2

/-- Six vertices, six positions and the empty edge set.
The enlarged scratch pool requires four qubits instead of three. -/
theorem C3_free_nonvacuity :
    Costs unitCosts (poly 0 0 6) ∧
    Witness (fun c =>
      Decision (pathTest emptyGraph 6) (U01CM.path 6 6).P (U01C3.HasKPath emptyGraph 6) ∧
      queries (U01CM.path 6 6).P 3 ≤ (pathCost (allowance c) 6 6).queries ∧
      Fits (pathCost (allowance c) 6 6) 1 3 (U01CM.path 6 6).P
        (pathFactor 6 6 * newBase ^ 6)) := by
  refine ⟨unit_costs, witness ?_ ?_⟩
  · exact C3_free 0 0 emptyGraph 6 unit_costs
  · exact fun h => too_wide h.2.2

/-- At marked density 1/8 with one round (attained at parameter 4), both the
threshold hypothesis m² · 4 s (1 - s) ≥ 1 and the bound average ≥ 1/4 fail. -/
theorem BBHT_threshold_needed :
    0 < sample eighthTest ∧
    sample eighthTest < 1 ∧
    rounds 4 = 1 ∧
    ¬ 1 ≤ (rounds 4 : ℝ) ^ 2 * (4 * sample eighthTest * (1 - sample eighthTest)) ∧
    average eighthTest (rounds 4) = 1 / 8 ∧
    ¬ 1 / 4 ≤ average eighthTest (rounds 4) := by
  have hs : sample eighthTest = 1 / 8 := by
    simp only [sample, hit_zero, eighthTest, Finset.card_singleton, Nat.cast_one]
    norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : rounds 4 = 1 := by
    rw [rounds, h4, div_self (by norm_num), Nat.ceil_one]
  have havg : average eighthTest (rounds 4) = 1 / 8 := by
    rw [hr, average, Finset.sum_range_one, Nat.cast_one, div_one]
    exact hs
  refine ⟨by linarith, by linarith, hr, ?_, havg, by linarith⟩
  rw [hr, hs]
  norm_num

end
end U01Q1
