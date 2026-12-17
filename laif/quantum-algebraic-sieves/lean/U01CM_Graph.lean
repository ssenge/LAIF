import U01CM_Model
import U01CM_Generic
import U01CM_ArbGroups
import U01C2_Main
import U01C3_Cost
import U01C8_Gain
import U01C9_TSPBelow

/-!
The split is uniform among subsets of the prescribed size. A vertex index
is part of the partition for paths. Exhaustive tests on fewer than six
vertices or positions are single polynomial size predicates.
-/

namespace U01CM
noncomputable section

open U01C8

structure Profile where
  L : ℕ
  P : ℝ

def Estimate (s : Profile) (X : ℝ) : Prop :=
  0 < s.P ∧ s.P ≤ 1 ∧ 2 ^ s.L / Real.sqrt s.P ≤ X

def exhaustive : Profile := ⟨0, 1⟩

theorem exhaustive_bound {X : ℝ} (h : 1 ≤ X) : Estimate exhaustive X := by
  simpa [Estimate, exhaustive] using h

/-- A fixed size partition with floor(n/6) internal arcs. -/
def cycle (n : ℕ) : Profile :=
  if 6 ≤ n then ⟨U01C2.ell n, U01C2.Pn n⟩ else exhaustive

def cycleFactor (n : ℕ) : ℝ := 6 * ((n : ℝ) / 2 + 1)

theorem cycle_bound (n : ℕ) : Estimate (cycle n) (cycleFactor n * newBase ^ n) := by
  unfold cycle
  split
  next hn =>
    letI : NeZero n := ⟨by omega⟩
    exact ⟨U01C2.Pn_pos n hn, U01C2.Pn_le_one n hn, U01C2.amplified_cost n hn⟩
  next =>
    apply exhaustive_bound
    apply one_le_mul_of_one_le_of_one_le
    · unfold cycleFactor
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · apply one_le_pow₀
      unfold newBase
      rw [Real.one_le_sqrt]
      norm_num

/-- All six residue classes use the two binomial factors of [2, Lemma 7]. -/
theorem path_prob_le (t r : ℕ) (ht : 1 ≤ t) (hr : r < 6) : U01C3.Pprob t r ≤ 1 := by
  unfold U01C3.Pprob
  rw [div_le_one (by positivity)]
  have he : 3 * t + U01C3.aOf r + 1 + (3 * t + U01C3.cOf r - 1) = 6 * t + r := by
    unfold U01C3.aOf U01C3.cOf
    omega
  have h := Nat.mul_le_mul (Nat.choose_le_two_pow (3 * t + U01C3.aOf r + 1)
    (2 * t + U01C3.cOf r)) (Nat.choose_le_two_pow (3 * t + U01C3.cOf r - 1) t)
  rw [← pow_add, he] at h
  unfold U01C3.Qnum
  exact_mod_cast h

/-- One dummy index in addition to the n possible start vertices. -/
def path (n k : ℕ) : Profile :=
  if 6 ≤ k ∧ k ≤ n then
    ⟨4 * (k / 6) + U01C3.aOf (k % 6), U01C3.Pprob (k / 6) (k % 6) / (n + 1 : ℝ)⟩
  else exhaustive

def pathFactor (n k : ℕ) : ℝ :=
  Real.sqrt (n + 1 : ℝ) * (5 * (3 * ((k / 6 : ℕ) : ℝ) + 1))

theorem path_bound (n k : ℕ) : Estimate (path n k) (pathFactor n k * newBase ^ k) := by
  unfold path
  split
  next hk =>
    have ht : 1 ≤ k / 6 := by omega
    have hr : k % 6 < 6 := by omega
    have hp := U01C3.Pprob_pos _ _ hr ht
    have hu := path_prob_le _ _ ht hr
    refine ⟨div_pos hp (by positivity), (div_le_one (by positivity)).2
      (hu.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])), ?_⟩
    have h := U01C3.cost_lin _ _ hr ht
    rw [Nat.div_add_mod k 6, ArbGroups.sqrt_pow' (by norm_num : (0 : ℝ) ≤ 8 / 3)] at h
    change (2 : ℝ) ^ (4 * (k / 6) + U01C3.aOf (k % 6)) /
      Real.sqrt (U01C3.Pprob (k / 6) (k % 6) / (n + 1 : ℝ)) ≤ _
    rw [Real.sqrt_div hp.le, div_div_eq_mul_div]
    unfold pathFactor newBase
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ (4 * (k / 6) + U01C3.aOf (k % 6))), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  next =>
    apply exhaustive_bound
    refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ ?_)
    · unfold pathFactor
      apply one_le_mul_of_one_le_of_one_le
      · rw [Real.one_le_sqrt]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · linarith [Nat.cast_nonneg (α := ℝ) (k / 6)]
    · unfold newBase
      rw [Real.one_le_sqrt]
      norm_num

variable {c : Parts}

/-- The interpolation grid has at most n² + 1 points. -/
def grid (n : ℕ) : ℕ := n ^ 2 + 1

def hamCost (c : Parts) (n : ℕ) : Bill :=
  search c (cycle n).L (grid n) (cycle n).P 3

def pathCost (c : Parts) (n k : ℕ) : Bill :=
  search c (path n k).L 1 (path n k).P 3

theorem C1 (a d n : ℕ)
    (hB : BBHT c (poly a d n)) (hA : Reversible c (poly a d n)) (hC : Counting c (poly a d n)) :
    Fits (hamCost c n) (poly a d n) 3 (cycle n).P (grid n * (cycleFactor n * newBase ^ n)) := by
  obtain ⟨hp, hu, hx⟩ := cycle_bound n
  exact compose hB hA hC (cycle n).L (grid n) 3 (cycle n).P _ (by unfold grid; omega) hp hu
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

theorem C3 (a d n k : ℕ)
    (hB : BBHT c (poly a d n)) (hA : Reversible c (poly a d n)) (hC : Counting c (poly a d n)) :
    Fits (pathCost c n k) (poly a d n) 3 (path n k).P (pathFactor n k * newBase ^ k) := by
  obtain ⟨hp, hu, hx⟩ := path_bound n k
  exact compose hB hA hC (path n k).L 1 3 (path n k).P _ le_rfl hp hu (by simpa using hx)

/-- Both gain comparisons use the same polynomial and trial factors
on the two sides. -/
theorem C8 (a d n k : ℕ)
    (hB : BBHT c (poly a d n)) (hA : Reversible c (poly a d n)) (hC : Counting c (poly a d n)) :
    Fits (hamCost c n) (poly a d n) 3 (cycle n).P
      (grid n * (cycleFactor n * (classicalBase ^ n / 1.0146 ^ n))) ∧
    Fits (pathCost c n k) (poly a d n) 3 (path n k).P
      (pathFactor n k * (classicalBase ^ k / 1.0146 ^ k)) := by
  have gain (m : ℕ) : newBase ^ m ≤ classicalBase ^ m / 1.0146 ^ m := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact gain_factor_mul m
  have h1 := C1 a d n hB hA hC
  have h3 := C3 a d n k hB hA hC
  refine ⟨⟨h1.1, h1.2.1.trans ?_, h1.2.2⟩, ⟨h3.1, h3.2.1.trans ?_, h3.2.2⟩⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gain n) (by unfold cycleFactor; positivity))
      (Nat.cast_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gain k)
      (by unfold pathFactor; positivity)) (by positivity)

/-- Field size strictly above the largest possible tour weight plus one. -/
def fieldMin (n w : ℕ) : ℕ := 2 * (n + w) + n ^ 2 + 2
def samples (n w : ℕ) : ℕ := 2 ^ Nat.clog 2 (fieldMin n w) - 1

/-- One geometric sum per nonzero field point, with no table. -/
def tspFactor (n : ℕ) : ℝ :=
  ((4 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 8) * grid n) * cycleFactor n

/-- `2^{⌈log₂ n⌉} - 1 < 2n` for `n ≥ 1`. -/
theorem tree_angles (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n - 1 < 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    omega
  · have : n = 1 := by omega
    subst this; simp

theorem sample_bound (n w : ℕ) :
    w < samples n w ∧ (samples n w : ℝ) ≤
      (4 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 8) * max 1 (w : ℝ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (fieldMin n w)
  have he := tree_angles (fieldMin n w) (by unfold fieldMin; omega)
  constructor
  · unfold samples
    unfold fieldMin at *
    omega
  · have h' : (samples n w : ℝ) < 2 * (fieldMin n w : ℝ) := by
      unfold samples
      exact_mod_cast he
    unfold fieldMin at h'
    push_cast at h'
    have h1 := le_max_left (1 : ℝ) (w : ℝ)
    have h2 := le_max_right (1 : ℝ) (w : ℝ)
    have h3 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 4 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 4)
    linarith

/-- Each pair of independent trials has failure probability at most 1/4. -/
def tspTrials (w : ℕ) := ∑ _i ∈ Finset.range (U01C2.numTests w), 2 * U01C2.numReps w

def tsp (c : Parts) (n w : ℕ) : Bill :=
  search c (cycle n).L (samples n w * grid n) (cycle n).P (tspTrials w)

theorem repetition_bound (w : ℕ) :
    w + 1 ≤ 2 ^ (U01C2.numTests w - 2) ∧
    (1 / 2 : ℝ) ^ (2 * U01C2.numReps w) ≤ 1 / (3 * U01C2.numTests w) := by
  constructor
  · simpa only [U01C2.numTests, Nat.add_sub_cancel] using
      Nat.le_pow_clog (by norm_num : 1 < 2) (w + 1)
  · rw [pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    exact U01C2.reps_enough (U01C2.numTests w) (by unfold U01C2.numTests; omega)

/-- Binary search capacity, total trial count and total error allowance. -/
def ThresholdBudget (w : ℕ) : Prop :=
  w + 1 ≤ 2 ^ (U01C2.numTests w - 2) ∧
  tspTrials w ≤ 6 * U01C2.numTests w ^ 2 ∧
  (∑ _i ∈ Finset.range (U01C2.numTests w), (1 / 2 : ℝ) ^ (2 * U01C2.numReps w)) ≤ 1 / 3

theorem C2 (a d n w : ℕ)
    (hB : BBHT c (poly a d (n + Nat.clog 2 (w + 1)))) (hA : Reversible c (poly a d (n + Nat.clog 2 (w + 1)))) (hC : Counting c (poly a d (n + Nat.clog 2 (w + 1)))) :
    ThresholdBudget w ∧ Fits (tsp c n w) (poly a d (n + Nat.clog 2 (w + 1))) (tspTrials w) (cycle n).P
      (tspFactor n * U01C9.tspCost (max 1 (w : ℝ)) n) := by
  obtain ⟨hcap, herr⟩ := repetition_bound w
  refine ⟨⟨hcap, stage_trials (U01C2.numTests w), aggregate_failure (U01C2.numTests w)
    (by unfold U01C2.numTests; omega) _ herr⟩, ?_⟩
  obtain ⟨hp, hu, hx⟩ := cycle_bound n
  obtain ⟨hw, hs⟩ := sample_bound n w
  have hd : 1 ≤ samples n w * grid n := by
    have hs0 : 0 < samples n w := by omega
    unfold grid
    exact Nat.succ_le_of_lt (by positivity)
  refine compose hB hA hC (cycle n).L _ (tspTrials w) _ _ hd hp hu ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ ((4 * (n : ℝ) + 2 * (n : ℝ) ^ 2 + 8) * max 1 (w : ℝ) * grid n) *
        (cycleFactor n * newBase ^ n) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) hx
        (by positivity) (by positivity)
    _ = _ := by unfold tspFactor U01C9.tspCost U01C9.tspBase newBase; ring

theorem C9 (a d n w : ℕ)
    (hB : BBHT c (poly a d (n + Nat.clog 2 (w + 1)))) (hA : Reversible c (poly a d (n + Nat.clog 2 (w + 1)))) (hC : Counting c (poly a d (n + Nat.clog 2 (w + 1))))
    (hw : (w : ℝ) < 1.0578 ^ n) :
    U01C9.tspCost w n < 1.728 ^ n ∧
    Fits (tsp c n w) (poly a d (n + Nat.clog 2 (w + 1))) (tspTrials w) (cycle n).P (tspFactor n * 1.728 ^ n) := by
  have ht := (C2 a d n w hB hA hC).2
  have ha := U01C9.tsp_below_1728 w n hw
  have hb : U01C9.tspCost (max 1 (w : ℝ)) n ≤ 1.728 ^ n := by
    rcases le_total (1 : ℝ) (w : ℝ) with h | h
    · rw [max_eq_right h]; exact ha.le
    · rw [max_eq_left h, U01C9.tspCost, one_mul]
      exact pow_le_pow_left₀ U01C9.tspBase_pos.le
        (U01C9.tspBase_lt.le.trans (by norm_num)) _
  refine ⟨ha, ht.1, ht.2.1.trans ?_, ht.2.2⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by unfold tspFactor cycleFactor; positivity)) (by positivity)

end
end U01CM
