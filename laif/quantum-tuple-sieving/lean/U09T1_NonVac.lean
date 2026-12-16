import Mathlib
import TupA
import TupB
import TupC2
import TupMain
import U09T1_Main
/-!
# Non-vacuity of Theorem 1

* the chain of the configuration `cos t_i = (1/4, 1/sqrt 6, sqrt (3/8))` closes with `‖s_4‖ = 1`, so the
  hypothesis `MinimalMemory4` is not contradicted by its own extremal chain;
* without the closing condition the memory bound fails (three small cosines give a smaller memory);
* without `NestedSearchCost` the sieve conclusions fail;
* with the canonical sieve predicate both parts of Theorem 1 hold.
-/
namespace U09T1
open TupMain

lemma sqrt_32 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
  rw [show (6 : ℝ) = 2 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- The chain of the configuration closes with `‖s_4‖² = 1`. -/
theorem config_chain_closes : TupC2.chainOK 1 [TupB.ct1, TupB.ct2, TupB.ct3] := by
  have h1 : TupC2.stepS 1 TupB.ct1 = 3 / 2 := by
    unfold TupC2.stepS TupB.ct1; simp; norm_num
  have hs : Real.sqrt (3 / 2) ≠ 0 := by positivity
  have h2 : TupC2.stepS (3 / 2) TupB.ct2 = 3 / 2 := by
    unfold TupC2.stepS TupB.ct2; rw [sqrt_32]; field_simp; norm_num
  have h3 : TupC2.stepS (3 / 2) TupB.ct3 = 1 := by
    unfold TupC2.stepS TupB.ct3
    have : Real.sqrt (3 / 2) * Real.sqrt (3 / 8) = 3 / 4 := by
      rw [← Real.sqrt_mul (by norm_num)]
      rw [show (3 / 2 * (3 / 8) : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith [this]
  simp only [TupC2.chainOK]
  rw [h1, h2, h3]
  norm_num

/-- Without the closing condition, `MinimalMemory4` would be false: three cosines `0.1` give a smaller memory
exponent but the chain does not close. -/
theorem minimalMemory4_needs_closing :
    ¬ TupC2.chainOK 1 [(1 / 10 : ℝ), 1 / 10, 1 / 10] ∧
      TupB.memExp4 (1 / 10) (1 / 10) (1 / 10) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 := by
  constructor
  · intro h
    simp only [TupC2.chainOK, TupC2.stepS] at h
    obtain ⟨_, _, h3⟩ := h
    have s1 : Real.sqrt (2 - 2 * (1 / 10 : ℝ)) ≤ 2 - 2 * (1 / 10 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have a2 : (1 : ℝ) ≤ 1 + 1 - 2 * (1 / 10 : ℝ) := by norm_num
    set S2 := 1 + 1 - 2 * Real.sqrt 1 * (1 / 10 : ℝ) with hS2
    have hS2v : S2 = 9 / 5 := by rw [hS2, Real.sqrt_one]; norm_num
    rw [hS2v] at h3
    have s2 : Real.sqrt (9 / 5 : ℝ) ≤ 9 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    set S3 := 9 / 5 + 1 - 2 * Real.sqrt (9 / 5 : ℝ) * (1 / 10 : ℝ) with hS3
    have hS3v : 61 / 25 ≤ S3 := by rw [hS3]; nlinarith
    have s3 : Real.sqrt S3 ≤ S3 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    nlinarith
  · unfold TupB.memExp4 TupB.capExp
    have hm := TupB.memExp4_enclosure
    unfold TupB.memExp4 TupB.capExp at hm
    have hl2 := Real.log_two_gt_d9
    have hy : Real.logb 2 (1 - (1 / 10 : ℝ) ^ 2) > -(1 / 10 : ℝ) := by
      rw [Real.logb, gt_iff_lt, lt_div_iff₀ (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - (1 / 10) ^ 2) by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at this
      linarith
    linarith [hm.1]

/-- Without the cost-formula hypothesis the conclusions fail: for the empty sieve predicate no part holds. -/
theorem theorem1_needs_cost_hypothesis :
    ∃ Ach : AchT, AchMono Ach ∧ ¬ Ach 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3044954 ∧
      ¬ ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 → ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k m (tableTol m) :=
  ⟨fun _ _ _ => False, fun _ _ _ _ _ h _ _ => h, fun h => h, fun hall => by
    obtain ⟨_, _, h⟩ := hall 0.17 (by norm_num) (by norm_num); exact h⟩

/-- Instance: for the canonical sieve predicate both parts hold (given the minimal-memory hypothesis). -/
theorem theorem1_canon (hmin : MinimalMemory4) :
    (((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
        TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧ canon 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3044954) ∧
    (∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ canon k m (tableTol m)) := by
  have := theorem1 canon NestedSearchCost_content.1.1 canon_mono hmin
  exact ⟨⟨this.1.1, this.1.2.2.2⟩, fun m h0 h1 => (this.2 m h0 h1).1⟩

/-- The three exact rows are consistent with the table: memory at most the listed value. -/
theorem rows_nonempty : RowArith1 4 0.18 0.288084 ∧ RowArith1 4 0.1825 0.287445 ∧ RowArith1 4 0.1846 0.287305 :=
  ⟨row08_exact, row09_exact, row10_exact⟩

end U09T1
