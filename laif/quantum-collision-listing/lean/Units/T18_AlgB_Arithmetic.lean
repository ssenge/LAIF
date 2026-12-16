import Targets.Defs

/-!
# T18: arithmetic of the algorithm with a new walk for each class

With `h` a guess of the number `L` of classes, a stage of the algorithm that starts a new walk of subset size
`r = rB N h` for each class costs `h r + h √r + N √(h/r)`: set-up for each of at most `h` classes, the update cost
of the searches, and the sum `Σ_l N/√(r l)` over the classes found. With
`rB N h = min{⌈N^(2/3) h^(-1/3)⌉, ⌊N/4⌋}` it is at most `C N^(2/3) h^(2/3)` for `1 <= h <= N`, and the stages `h = 2^i`
add up to `O(N^(2/3) (L+1)^(2/3))` for `2^I <= 4(L+1)`.
-/

namespace Targets
open Real

/-- The subset size of the walk when a new walk is started for each class. -/
noncomputable def rB (N h : ℝ) : ℝ :=
  min ((⌈N ^ ((2:ℝ) / 3) * h ^ (-(1:ℝ) / 3)⌉ : ℤ) : ℝ) ((⌊N / 4⌋ : ℤ) : ℝ)

/-- The cost of a stage with guess `h`. -/
noncomputable def stageExprB (N h : ℝ) : ℝ := h * rB N h + h * sqrt (rB N h) + N * sqrt (h / rB N h)

/-- Cube root parametrisation: `N = p^3`, `h = q^3`, `N^(2/3) = p^2`, `h^(-1/3) = 1/q`. -/
private lemma cube_facts {N h : ℝ} (hN : 0 < N) (hh : 0 < h) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p ^ 3 = N ∧ q ^ 3 = h ∧ N ^ ((2:ℝ) / 3) = p ^ 2 ∧
      h ^ (-(1:ℝ) / 3) = 1 / q ∧ h ^ ((2:ℝ) / 3) = q ^ 2 := by
  refine ⟨N ^ ((1:ℝ) / 3), h ^ ((1:ℝ) / 3), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  · rw [one_div, ← Real.rpow_neg (by positivity)]; congr 1; ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num

private lemma rB_core {N h : ℝ} (hN : 12 ≤ N) (hh : 1 ≤ h) (hhN : h ≤ N) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ q ≤ p ∧ p ^ 3 = N ∧ q ^ 3 = h ∧ 1 ≤ q ∧ 1 ≤ p ∧
      N ^ ((2:ℝ) / 3) = p ^ 2 ∧ h ^ ((2:ℝ) / 3) = q ^ 2 ∧
      2 ≤ rB N h ∧ rB N h ≤ N / 4 ∧ rB N h ≤ p ^ 2 / q + 1 ∧
      (p ^ 2 / q ≤ rB N h ∨ N / 6 ≤ rB N h) := by
  obtain ⟨p, q, hp, hq, hp3, hq3, hp2, hq1, hq2⟩ := cube_facts (by linarith : 0 < N) (by linarith : 0 < h)
  have hq1' : 1 ≤ q := by
    by_contra hc; push Not at hc
    have : q ^ 3 < 1 := pow_lt_one₀ hq.le hc (by norm_num)
    linarith
  have hp1 : 1 ≤ p := by
    by_contra hc; push Not at hc
    have : p ^ 3 < 1 := pow_lt_one₀ hp.le hc (by norm_num)
    linarith
  have hqp : q ≤ p := by
    by_contra hc; push Not at hc
    have : p ^ 3 < q ^ 3 := by gcongr
    linarith
  have hpp : 1 < p := by
    by_contra hc; push Not at hc
    have : p = 1 := le_antisymm hc hp1
    subst this; norm_num at hp3; linarith
  have ha : N ^ ((2:ℝ) / 3) * h ^ (-(1:ℝ) / 3) = p ^ 2 / q := by rw [hp2, hq1]; ring
  have ha1 : 1 < p ^ 2 / q := by
    rw [lt_div_iff₀ hq]; nlinarith
  unfold rB
  rw [ha]
  set c1 : ℤ := ⌈p ^ 2 / q⌉ with hc1
  set c2 : ℤ := ⌊N / 4⌋ with hc2
  have hc1a : p ^ 2 / q ≤ (c1 : ℝ) := Int.le_ceil _
  have hc1b : (c1 : ℝ) < p ^ 2 / q + 1 := Int.ceil_lt_add_one _
  have hc2a : (c2 : ℝ) ≤ N / 4 := Int.floor_le _
  have hc2b : N / 4 - 1 < (c2 : ℝ) := Int.sub_one_lt_floor _
  have hc1two : (2:ℝ) ≤ c1 := by
    have : (1:ℤ) < c1 := by
      rw [hc1]; apply Int.lt_ceil.mpr; simpa using ha1
    have : (2:ℤ) ≤ c1 := this
    exact_mod_cast this
  have hc2two : (2:ℝ) ≤ c2 := by linarith
  refine ⟨p, q, hp, hq, hqp, hp3, hq3, hq1', hp1, hp2, hq2, ?_, ?_, ?_, ?_⟩
  · exact le_min hc1two hc2two
  · exact (min_le_right _ _).trans hc2a
  · exact (min_le_left _ _).trans hc1b.le
  · by_cases hcc : (c1 : ℝ) ≤ c2
    · left; rw [min_eq_left hcc]; exact hc1a
    · right; push Not at hcc; rw [min_eq_right hcc.le]; linarith

theorem rB_bounds {N h : ℝ} (hN : 12 ≤ N) (hh : 1 ≤ h) (hhN : h ≤ N) :
    2 ≤ rB N h ∧ rB N h ≤ N / 4 ∧ rB N h ≤ N ^ ((2:ℝ) / 3) * h ^ (-(1:ℝ) / 3) + 1 := by
  obtain ⟨p, q, hp, hq, hqp, hp3, hq3, hq1, hp1, hp2, hq2, h2, h4, hr, -⟩ := rB_core hN hh hhN
  refine ⟨h2, h4, ?_⟩
  have e : h ^ (-(1:ℝ) / 3) = 1 / q := by
    rw [show h = q ^ 3 from hq3.symm, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num; exact Real.rpow_neg_one q
  rw [hp2, e]; calc _ ≤ p ^ 2 / q + 1 := hr
    _ = _ := by ring

theorem stageB_cost {N h : ℝ} (hN : 12 ≤ N) (hh : 1 ≤ h) (hhN : h ≤ N) :
    stageExprB N h ≤ 60 * (N ^ ((2:ℝ) / 3) * h ^ ((2:ℝ) / 3)) := by
  obtain ⟨p, q, hp, hq, hqp, hp3, hq3, hq1, hp1, hp2, hq2, h2, h4, hr, hcase⟩ := rB_core hN hh hhN
  rw [hp2, hq2]
  set r := rB N h with hrdef
  have hr0 : 0 < r := by linarith
  have hT : 0 < p ^ 2 * q ^ 2 := by positivity
  -- h r <= 2 p^2 q^2
  have h1 : h * r ≤ 2 * (p ^ 2 * q ^ 2) := by
    have : h * r ≤ h * (p ^ 2 / q + 1) := by gcongr
    have e : h * (p ^ 2 / q + 1) = p ^ 2 * q ^ 2 + q ^ 3 := by
      rw [← hq3]; field_simp
    have : q ^ 3 ≤ p ^ 2 * q ^ 2 := by nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (sub_nonneg.2 (hqp.trans (by nlinarith : p ≤ p ^ 2)))]
    linarith
  have h2' : h * sqrt r ≤ h * r := by
    have : sqrt r ≤ r := by
      rw [Real.sqrt_le_left hr0.le]; nlinarith
    gcongr
  -- N sqrt(h/r) <= 3 p^2 q^2
  have h3 : N * sqrt (h / r) ≤ 3 * (p ^ 2 * q ^ 2) := by
    have hy : sqrt (h / r) ≤ 3 * q ^ 2 / p := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_le_iff₀ hr0]
      rcases hcase with hc | hc
      · have : h / (p ^ 2 / q) = q ^ 4 / p ^ 2 := by rw [← hq3]; field_simp
        calc h = (h / (p ^ 2 / q)) * (p ^ 2 / q) := by field_simp
          _ ≤ (3 * q ^ 2 / p) ^ 2 * (p ^ 2 / q) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [this, div_pow, mul_pow]
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith [pow_pos hq 4]
          _ ≤ _ := by gcongr
      · have hN6 : N / 6 = p ^ 3 / 6 := by rw [hp3]
        rw [hN6] at hc
        have : h ≤ (3 * q ^ 2 / p) ^ 2 * (p ^ 3 / 6) := by
          have e : (3 * q ^ 2 / p) ^ 2 * (p ^ 3 / 6) = (3 / 2) * q ^ 4 * p := by
            field_simp; ring
          rw [e, ← hq3]
          have : q ^ 3 ≤ q ^ 4 * p := by nlinarith [pow_pos hq 3, mul_nonneg (pow_pos hq 3).le (sub_nonneg.2 hq1)]
          nlinarith [pow_pos hq 4]
        calc h ≤ _ := this
          _ ≤ _ := by gcongr
    calc N * sqrt (h / r) ≤ p ^ 3 * (3 * q ^ 2 / p) := by rw [← hp3]; gcongr
      _ = 3 * (p ^ 2 * q ^ 2) := by field_simp
  unfold stageExprB
  linarith

theorem stagesB_sum {N L : ℝ} (hN : 12 ≤ N) (hL : 0 ≤ L) (I : ℕ) (hI : (2:ℝ) ^ I ≤ 4 * (L + 1))
    (hIN : (2:ℝ) ^ I ≤ N) :
    ∑ i ∈ Finset.range (I + 1), stageExprB N ((2:ℝ) ^ i) ≤ 1000 * (N ^ ((2:ℝ) / 3) * (L + 1) ^ ((2:ℝ) / 3)) := by
  set w : ℝ := (2:ℝ) ^ ((2:ℝ) / 3) with hw
  have hw0 : 0 < w := by positivity
  have hw3 : w ^ 3 = 4 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hwlo : 3 / 2 ≤ w := by
    by_contra hc; push Not at hc
    have : w ^ 3 < (3 / 2) ^ 3 := by gcongr
    linarith
  have hwhi : w ≤ 8 / 5 := by
    by_contra hc; push Not at hc
    have : (8 / 5 : ℝ) ^ 3 < w ^ 3 := by gcongr
    linarith
  set z : ℝ := (4:ℝ) ^ ((2:ℝ) / 3) with hz
  have hz0 : 0 < z := by positivity
  have hz3 : z ^ 3 = 16 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hzhi : z ≤ 13 / 5 := by
    by_contra hc; push Not at hc
    have : (13 / 5 : ℝ) ^ 3 < z ^ 3 := by gcongr
    linarith
  have hpow : ∀ i : ℕ, ((2:ℝ) ^ i) ^ ((2:ℝ) / 3) = w ^ i := by
    intro i
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  set A : ℝ := N ^ ((2:ℝ) / 3) with hA
  have hA0 : 0 < A := by positivity
  have hterm : ∀ i ∈ Finset.range (I + 1), stageExprB N ((2:ℝ) ^ i) ≤ 60 * A * w ^ i := by
    intro i hi
    have hiI : i ≤ I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2 : (2:ℝ) ^ i ≤ N := (pow_le_pow_right₀ (by norm_num) hiI).trans hIN
    have := stageB_cost hN h1 h2
    rw [hpow i] at this
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hgeo : ∑ i ∈ Finset.range (I + 1), w ^ i ≤ 16 / 5 * w ^ I := by
    have := geom_sum_eq (by linarith : w ≠ 1) (I + 1)
    have hd : 0 < w - 1 := by linarith
    rw [this, div_le_iff₀ hd]
    have : 0 < w ^ I := by positivity
    rw [pow_succ]
    nlinarith [mul_nonneg this.le (by linarith : (0:ℝ) ≤ w - 3/2)]
  have hI' : w ^ I ≤ z * (L + 1) ^ ((2:ℝ) / 3) := by
    rw [← hpow, hz, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hI (by norm_num)
  have hL0 : 0 ≤ (L + 1) ^ ((2:ℝ) / 3) := by positivity
  calc _ ≤ ∑ i ∈ Finset.range (I + 1), 60 * A * w ^ i := hsum
    _ = 60 * A * ∑ i ∈ Finset.range (I + 1), w ^ i := by rw [← Finset.mul_sum]
    _ ≤ 60 * A * (16 / 5 * (z * (L + 1) ^ ((2:ℝ) / 3))) := by
        gcongr; exact hgeo.trans (by gcongr)
    _ ≤ 1000 * (A * (L + 1) ^ ((2:ℝ) / 3)) := by
        have : z * (L + 1) ^ ((2:ℝ) / 3) ≤ 13 / 5 * (L + 1) ^ ((2:ℝ) / 3) := by gcongr
        nlinarith [mul_nonneg hA0.le hL0]

/-- Non-vacuity: `N = 64`, `h = 1`: `rB = 16` and the stage cost is positive. -/
theorem stageB_content : 0 < stageExprB 64 1 := by
  have h := (rB_bounds (N := 64) (h := 1) (by norm_num) le_rfl (by norm_num)).1
  unfold stageExprB
  have := Real.sqrt_nonneg (rB 64 1)
  have := Real.sqrt_nonneg ((1:ℝ) / rB 64 1)
  nlinarith

/-- Failing case: for `h = N^2` the subset size is below two and the walk is not defined. -/
theorem stageB_needs_range : ∃ N h : ℝ, 12 ≤ N ∧ 1 ≤ h ∧ rB N h < 2 := by
  refine ⟨27, 729, by norm_num, by norm_num, ?_⟩
  have e1 : (27:ℝ) ^ ((2:ℝ) / 3) = 9 := by
    rw [show (27:ℝ) = 3 ^ (3:ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have e2 : (729:ℝ) ^ (-(1:ℝ) / 3) = 1 / 9 := by
    rw [show (729:ℝ) = 9 ^ (3:ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  unfold rB
  rw [e1, e2]
  have : ⌈(9:ℝ) * (1 / 9)⌉ = 1 := by norm_num
  rw [this]
  calc _ ≤ ((1:ℤ):ℝ) := min_le_left _ _
    _ < 2 := by norm_num

end Targets
