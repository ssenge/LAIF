import U02C7_Main
import U02C8_Main

/-!
# Exact phase-estimation level specification and expected cost

Identifies the two finite-sum phase-estimation failure functions `U02C8.levelNone` and
`U02C7.levelNone`, derives `U02C8.I_Level f aL` and the expected search-loop cost bound directly
from `U02C8.H_Level f aL τ U02C8.levelNone` with `τ ≤ 1 / 20` using `U02C7.fejer_ok` (without
requiring the false `2 / 3 - 1 / 10` threshold of `U02C8.I_Fejer`), and provides both a
non-degenerate sound witness and a failing family for every `τ > 1 / 6`.
-/

namespace U02C8L

open QueryModel QueryModel.Prog CollList CollListG
open scoped ENNReal

/-- Pointwise agreement of `U02C8.levelAmp` and `U02C7.amp` at register size `2^i`. -/
theorem levelAmp_eq_amp (i : ℕ) (ω : ℝ) (y : ℕ) :
    U02C8.levelAmp i ω y = U02C7.amp ω (2 ^ i) y := by
  unfold U02C8.levelAmp U02C7.amp
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- Equality of the two phase-estimation failure functions `U02C8.levelNone` and
`U02C7.levelNone`. -/
theorem levelNone_eq : U02C8.levelNone = U02C7.levelNone := by
  funext ε i
  unfold U02C8.levelNone U02C7.levelNone
  dsimp only
  exact congrArg (1 - ·) (Finset.sum_congr rfl fun y _ => by rw [levelAmp_eq_amp, levelAmp_eq_amp])

/-- The exact phase-estimation failure function `U02C8.levelNone` does not satisfy the `2 / 3 - 1 / 10`
threshold of `U02C8.I_Fejer`. -/
theorem not_u02c8_fejer_exact : ¬ U02C8.I_Fejer U02C8.levelNone := by
  intro h
  exact U02C7.not_I_Fejer_tenth fun ε i hε0 hε1 hi => by
    rw [← levelNone_eq]
    exact h ε i hε0 hε1 hi

/-- Level specification at the exact finite-sum phase-estimation law: if a sound level answer law
has `none` probability at most `U02C8.levelNone (markedFrac f D s) i + τ` with `τ ≤ 1 / 20`, then
`U02C8.I_Level f aL` holds (`PhaseSearchSpec f aL ∧ LevelSound f aL`). -/
theorem level_of_pub_exact {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ}
    (hH : U02C8.H_Level f aL τ U02C8.levelNone) (hτ : τ ≤ 1 / 20) :
    U02C8.I_Level f aL := by
  refine ⟨?_, hH.1⟩
  intro D s i hε0 hε1 hi
  have h1 : aL ⟨D, s, i⟩ none ≤ ENNReal.ofReal (U02C8.levelNone (markedFrac f D s) i + τ) :=
    hH.2 D s i
  have h2 : U02C8.levelNone (markedFrac f D s) i ≤ 2 / 3 - 1 / 20 := by
    rw [levelNone_eq]
    exact U02C7.fejer_ok (markedFrac f D s) i hε0 hε1 hi
  have h3 : ENNReal.ofReal (U02C8.levelNone (markedFrac f D s) i + τ) ≤
      ENNReal.ofReal (2 / 3 : ℝ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact h1.trans (h3.trans U02C8.ofReal_two_thirds.le)

/-- Expected search-loop cost bound at the exact finite-sum phase-estimation law under
`U02C8.H_Level f aL τ U02C8.levelNone` and `τ ≤ 1 / 20`. -/
theorem search_expCost_of_exact {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ}
    (hH : U02C8.H_Level f aL τ U02C8.levelNone) (hτ : τ ≤ 1 / 20)
    (κ : ℕ) (D : Finset α) (s : ℕ)
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) (fuel : ℕ) :
    expCost aL (levelCost κ) (searchLoop D s 1 fuel) ≤
      ENNReal.ofReal (136 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) / Real.sqrt (markedFrac f D s)) :=
  search_expCost (level_of_pub_exact hH hτ).1 κ D s hε0 hε1 fuel

/-! ## Bounds on `U02C8.levelNone` -/

/-- For every real `ε` and level `i`, `0 ≤ U02C8.levelNone ε i`. -/
theorem levelNone_nonneg (ε : ℝ) (i : ℕ) : 0 ≤ U02C8.levelNone ε i := by
  rw [levelNone_eq]
  set ω : ℝ := Real.arcsin (Real.sqrt ε) / Real.pi with hω_def
  have hM : 0 < 2 ^ i := by positivity
  have h0 : 0 ∈ Finset.range (2 ^ i) := Finset.mem_range.mpr hM
  have hnorm_le : ‖U02C7.amp (2 * ω) (2 ^ i) 0‖ ^ 2 ≤ 1 := by
    calc ‖U02C7.amp (2 * ω) (2 ^ i) 0‖ ^ 2
        ≤ ∑ y ∈ Finset.range (2 ^ i), ‖U02C7.amp (2 * ω) (2 ^ i) y‖ ^ 2 :=
          Finset.single_le_sum (f := fun y => ‖U02C7.amp (2 * ω) (2 ^ i) y‖ ^ 2)
            (fun _ _ => sq_nonneg _) h0
      _ = 1 := U02C7.amp_parseval hM (2 * ω)
  have hsq := Complex.sq_norm_sub_sq_re (U02C7.amp (2 * ω) (2 ^ i) 0)
  have hre : -1 ≤ (U02C7.amp (2 * ω) (2 ^ i) 0).re := by
    nlinarith [sq_nonneg ((U02C7.amp (2 * ω) (2 ^ i) 0).re + 1),
      sq_nonneg (U02C7.amp (2 * ω) (2 ^ i) 0).im]
  have hclosed := U02C7.levelNone_eq_closed ε i
  dsimp only at hclosed
  rw [hclosed, ← hω_def]
  linarith [sq_nonneg (U02C7.amp ω (2 ^ i) 0).im]

/-- For every real `ε` and level `i`, `U02C8.levelNone ε i ≤ 1`. -/
theorem levelNone_le_one (ε : ℝ) (i : ℕ) : U02C8.levelNone ε i ≤ 1 := by
  unfold U02C8.levelNone
  dsimp only
  have hsum : 0 ≤ ∑ y ∈ (Finset.range (2 ^ i)).erase 0,
      ‖U02C8.levelAmp i (Real.arcsin (Real.sqrt ε) / Real.pi) y -
        U02C8.levelAmp i (1 - Real.arcsin (Real.sqrt ε) / Real.pi) y‖ ^ 2 / 4 :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  linarith

/-- At zero marked fraction, `U02C8.levelNone 0 i = 1` for every level `i`. -/
theorem levelNone_zero (i : ℕ) : U02C8.levelNone 0 i = 1 := by
  rw [levelNone_eq]
  have hclosed := U02C7.levelNone_eq_closed 0 i
  dsimp only at hclosed
  have hω : Real.arcsin (Real.sqrt (0 : ℝ)) / Real.pi = 0 := by
    rw [Real.sqrt_zero, Real.arcsin_zero, zero_div]
  have hM : 0 < 2 ^ i := by positivity
  have hamp : U02C7.amp 0 (2 ^ i) 0 = 1 :=
    U02C7.amp_eq_one_of_sin_eq_zero 0 hM 0 (by simp)
  rw [hclosed, hω, mul_zero, hamp]
  simp only [Complex.one_re, Complex.one_im]
  norm_num

/-! ## Non-vacuity instances -/

/-- Sound level answer law whose `none` probability equals the exact phase-estimation value
`U02C8.levelNone (markedFrac f D s) i` and whose `some` outcome is the sound extraction
`U02C8.pickExtraction f D s`. -/
noncomputable def exactAns (f : ℕ → ℕ) : LQ ℕ → PMF (Option (Finset ℕ)) :=
  U02C8.clampedAns f (fun q => U02C8.levelNone (markedFrac f q.D q.s) q.i)

theorem exactAns_none (f : ℕ → ℕ) (D : Finset ℕ) (s i : ℕ) :
    exactAns f ⟨D, s, i⟩ none = ENNReal.ofReal (U02C8.levelNone (markedFrac f D s) i) := by
  unfold exactAns
  cases hpick : U02C8.pickExtraction f D s with
  | none =>
    rw [U02C8.clampedAns_none_of_none hpick]
    rw [U02C8.pickExtraction_none_imp_markedFrac_zero hpick, levelNone_zero, ENNReal.ofReal_one]
  | some X =>
    rw [U02C8.clampedAns_none_of_some hpick]
    dsimp only
    rw [max_eq_right (levelNone_nonneg (markedFrac f D s) i),
      min_eq_right (levelNone_le_one (markedFrac f D s) i)]

/-- For every `f : ℕ → ℕ` and `τ ≥ 0`, `exactAns f` satisfies
`U02C8.H_Level f (exactAns f) τ U02C8.levelNone`. -/
theorem hLevel_exactAns (f : ℕ → ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    U02C8.H_Level f (exactAns f) τ U02C8.levelNone := by
  refine ⟨U02C8.clampedAns_levelSound _ _, fun D s i => ?_⟩
  rw [exactAns_none]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For every `f : ℕ → ℕ`, `exactAns f` satisfies `U02C8.I_Level f (exactAns f)` via
`level_of_pub_exact`. -/
theorem iLevel_exactAns (f : ℕ → ℕ) : U02C8.I_Level f (exactAns f) :=
  level_of_pub_exact (hLevel_exactAns f (le_refl 0)) (by norm_num)

theorem exactAns_dom6_some_pair01 :
    exactAns U02C8.halfNat ⟨U02C8.dom6, 2, 4⟩ (some {0, 1}) =
      ENNReal.ofReal (1 - U02C8.levelNone (1 / 5) 4) := by
  unfold exactAns
  rw [U02C8.clampedAns_some_self U02C8.pickExtraction_dom6_halfNat]
  dsimp only
  rw [U02C8.markedFrac_dom6_halfNat, max_eq_right (levelNone_nonneg _ _),
    min_eq_right (levelNone_le_one _ _)]

/-- Non-vacuity witness for `level_of_pub_exact`: on `D = Finset.range 6` with `f x = x / 2`,
`exactAns U02C8.halfNat` satisfies `U02C8.H_Level` at the exact law `U02C8.levelNone` with
`τ = 1 / 20 ≤ 1 / 20`, yielding `U02C8.I_Level`, marked fraction `1 / 5`, active level `i = 4`
with `none` probability at most `2 / 3 - 1 / 20`, nonzero mass on the sound extraction `{0, 1}`,
and `Sound`. -/
theorem exact_nondegenerate :
    U02C8.H_Level U02C8.halfNat (exactAns U02C8.halfNat) (1 / 20) U02C8.levelNone ∧
    (1 / 20 : ℝ) ≤ 1 / 20 ∧
    U02C8.I_Level U02C8.halfNat (exactAns U02C8.halfNat) ∧
    markedFrac U02C8.halfNat U02C8.dom6 2 = 1 / 5 ∧
    (0 : ℝ) < markedFrac U02C8.halfNat U02C8.dom6 2 ∧
    (1 / 2 : ℝ) ^ (4 : ℕ) < Real.arcsin (Real.sqrt (markedFrac U02C8.halfNat U02C8.dom6 2)) / 4 ∧
    exactAns U02C8.halfNat ⟨U02C8.dom6, 2, 4⟩ none ≤ ENNReal.ofReal (2 / 3 - 1 / 20) ∧
    exactAns U02C8.halfNat ⟨U02C8.dom6, 2, 4⟩ (some {0, 1}) ≠ 0 ∧
    Sound U02C8.halfNat U02C8.dom6 2 {0, 1} := by
  have hle : U02C8.levelNone (1 / 5) 4 ≤ 2 / 3 - 1 / 20 := by
    rw [levelNone_eq]
    exact U02C7.fejer_ok (1 / 5) 4 (by norm_num) (by norm_num) U02C8.level4_lt_arcsin_fifth
  refine ⟨hLevel_exactAns U02C8.halfNat (by norm_num), le_rfl,
    level_of_pub_exact (hLevel_exactAns U02C8.halfNat (by norm_num)) le_rfl,
    U02C8.markedFrac_dom6_halfNat, ?_, ?_, ?_, ?_,
    U02C8.pickExtraction_sound U02C8.pickExtraction_dom6_halfNat⟩
  · rw [U02C8.markedFrac_dom6_halfNat]; norm_num
  · rw [U02C8.markedFrac_dom6_halfNat]; exact U02C8.level4_lt_arcsin_fifth
  · rw [exactAns_none, U02C8.markedFrac_dom6_halfNat]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [exactAns_dom6_some_pair01, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith

/-- Non-vacuity witness for `search_expCost_of_exact` on `U02C8.dom6` and `U02C8.halfNat` with
`s = 2`, `κ = 1`, `τ = 1 / 20`, and any `fuel : ℕ`. -/
theorem search_expCost_of_exact_nonvac (fuel : ℕ) :
    U02C8.H_Level U02C8.halfNat (exactAns U02C8.halfNat) (1 / 20) U02C8.levelNone ∧
    (1 / 20 : ℝ) ≤ 1 / 20 ∧
    (0 : ℝ) < markedFrac U02C8.halfNat U02C8.dom6 2 ∧
    markedFrac U02C8.halfNat U02C8.dom6 2 ≤ 1 / 2 ∧
    expCost (exactAns U02C8.halfNat) (levelCost 1) (searchLoop U02C8.dom6 2 1 fuel) ≤
      ENNReal.ofReal
        (136 * ((1 * (Nat.sqrt 2 + 1) : ℕ) : ℝ) /
          Real.sqrt (markedFrac U02C8.halfNat U02C8.dom6 2)) := by
  have hε0 : 0 < markedFrac U02C8.halfNat U02C8.dom6 2 := by
    rw [U02C8.markedFrac_dom6_halfNat]; norm_num
  have hε1 : markedFrac U02C8.halfNat U02C8.dom6 2 ≤ 1 / 2 := by
    rw [U02C8.markedFrac_dom6_halfNat]; norm_num
  exact ⟨hLevel_exactAns U02C8.halfNat (by norm_num), le_rfl, hε0, hε1,
    search_expCost_of_exact (hLevel_exactAns U02C8.halfNat (by norm_num)) le_rfl
      1 U02C8.dom6 2 hε0 hε1 fuel⟩

/-! ## Failing case for `τ > 1 / 6` -/

/-- Division by three on natural numbers, yielding classes `{0, 1, 2}` and `{3}` on
`Finset.range 4`. -/
def thirdNat (x : ℕ) : ℕ := x / 3

/-- Four-element domain `{0, 1, 2, 3}`. -/
def dom4 : Finset ℕ := Finset.range 4

/-- On `Finset.range 4` under `x ↦ x / 3`, exactly `3` of the `6` pairs are marked. -/
theorem markedCount_dom4_thirdNat : markedCount dom4 thirdNat 2 = 3 := by
  unfold dom4 thirdNat
  rw [markedCount_eq']
  decide +kernel

/-- On `Finset.range 4` under `x ↦ x / 3`, the marked fraction of `2`-subsets is `3 / 6 = 1 / 2`. -/
theorem markedFrac_dom4_thirdNat : markedFrac thirdNat dom4 2 = 1 / 2 := by
  unfold markedFrac
  rw [markedCount_dom4_thirdNat]
  simp only [dom4, Finset.card_range]
  norm_num [Nat.choose]

theorem mem_marked_pair01_dom4 :
    ({0, 1} : Finset ℕ) ∈ (dom4.powersetCard 2).filter (Marked thirdNat) := by
  unfold dom4 thirdNat
  decide +kernel

theorem xset_pair01_thirdNat : xset thirdNat {0, 1} = {0, 1} := by
  unfold thirdNat xset
  decide +kernel

theorem pickExtraction_dom4_thirdNat : U02C8.pickExtraction thirdNat dom4 2 = some {0, 1} := by
  unfold U02C8.pickExtraction
  split_ifs with h01
  · rw [xset_pair01_thirdNat]
  all_goals exact absurd mem_marked_pair01_dom4 h01

/-- Sound level answer law whose `none` probability is
`min 1 (U02C8.levelNone (markedFrac f D s) i + τ)` whenever a marked `s`-subset of `D` exists,
and `1` otherwise. -/
noncomputable def shiftedAns (f : ℕ → ℕ) (τ : ℝ) : LQ ℕ → PMF (Option (Finset ℕ)) :=
  U02C8.clampedAns f (fun q => U02C8.levelNone (markedFrac f q.D q.s) q.i + τ)

theorem hLevel_shiftedAns (f : ℕ → ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    U02C8.H_Level f (shiftedAns f τ) τ U02C8.levelNone := by
  refine ⟨U02C8.clampedAns_levelSound _ _, fun D s i => ?_⟩
  unfold shiftedAns
  cases hpick : U02C8.pickExtraction f D s with
  | none =>
    rw [U02C8.clampedAns_none_of_none hpick]
    rw [U02C8.pickExtraction_none_imp_markedFrac_zero hpick, levelNone_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | some X =>
    rw [U02C8.clampedAns_none_of_some hpick]
    dsimp only
    rw [max_eq_right (by linarith [levelNone_nonneg (markedFrac f D s) i])]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem shiftedAns_dom4_none {τ : ℝ} (hτ0 : 0 ≤ τ) :
    shiftedAns thirdNat τ ⟨dom4, 2, 3⟩ none = ENNReal.ofReal (min 1 (1 / 2 + τ)) := by
  unfold shiftedAns
  rw [U02C8.clampedAns_none_of_some pickExtraction_dom4_thirdNat]
  dsimp only
  rw [markedFrac_dom4_thirdNat, levelNone_eq, U02C7.levelNone_half_three]
  rw [max_eq_right (by linarith)]

theorem shiftedAns_not_phaseSearchSpec {τ : ℝ} (hτ : 1 / 6 < τ) :
    ¬ PhaseSearchSpec thirdNat (shiftedAns thirdNat τ) := by
  intro h
  have hbound : shiftedAns thirdNat τ ⟨dom4, 2, 3⟩ none ≤ 2 / 3 := by
    refine h dom4 2 3 ?_ ?_ ?_
    · rw [markedFrac_dom4_thirdNat]; norm_num
    · rw [markedFrac_dom4_thirdNat]
    · rw [markedFrac_dom4_thirdNat]; exact U02C7.fejer_nonvac_half.2.2.1
  rw [shiftedAns_dom4_none (by linarith), ← U02C8.ofReal_two_thirds,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbound
  have hlt : (2 / 3 : ℝ) < min 1 (1 / 2 + τ) := lt_min (by norm_num) (by linarith)
  linarith

/-- Failing case for `τ > 1 / 6`: for every `τ > 1 / 6`, the sound answer law
`shiftedAns thirdNat τ` satisfies `U02C8.H_Level` at the exact law `U02C8.levelNone`, yet at
`D = Finset.range 4`, `s = 2` (`markedFrac = 1 / 2`), and active level `i = 3` (where
`U02C8.levelNone (1 / 2) 3 = 1 / 2`), its `none` probability exceeds `2 / 3`, so both
`PhaseSearchSpec` and `U02C8.I_Level` fail. -/
theorem level_of_pub_exact_needs_tau {τ : ℝ} (hτ : 1 / 6 < τ) :
    U02C8.H_Level thirdNat (shiftedAns thirdNat τ) τ U02C8.levelNone ∧
    markedFrac thirdNat dom4 2 = 1 / 2 ∧
    U02C8.levelNone (markedFrac thirdNat dom4 2) 3 = 1 / 2 ∧
    shiftedAns thirdNat τ ⟨dom4, 2, 3⟩ none = ENNReal.ofReal (min 1 (1 / 2 + τ)) ∧
    ¬ PhaseSearchSpec thirdNat (shiftedAns thirdNat τ) ∧
    ¬ U02C8.I_Level thirdNat (shiftedAns thirdNat τ) := by
  refine ⟨hLevel_shiftedAns thirdNat (by linarith), markedFrac_dom4_thirdNat, ?_,
    shiftedAns_dom4_none (by linarith), shiftedAns_not_phaseSearchSpec hτ,
    fun h => shiftedAns_not_phaseSearchSpec hτ h.1⟩
  rw [markedFrac_dom4_thirdNat, levelNone_eq]
  exact U02C7.levelNone_half_three

end U02C8L
