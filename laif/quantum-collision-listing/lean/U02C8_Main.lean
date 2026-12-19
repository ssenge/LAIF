import U02C8_Iface
import CollList.SearchContent

/-!
# Derivation of the level specification and non-degenerate instances

Proves `I_Level f aL` (combining `PhaseSearchSpec f aL` and `LevelSound f aL`) from the modelling
hypothesis `H_Level f aL tau ln`, the Fejer bound `I_Fejer ln`, and `tau <= 1/10`, and applies the
resulting `PhaseSearchSpec` to `search_expCost`. Also constructs a non-degenerate sound answer law
on `D = Finset.range 6` with `f x = x / 2` (marked fraction `1/5` on `2`-subsets) and exhibits
failing cases for an always-`none` law and for `tau > 1/10`.
-/

namespace U02C8

open QueryModel QueryModel.Prog CollList CollListG
open scoped ENNReal

/-- Conversion of the real fraction `2 / 3` to `ℝ≥0∞`. -/
theorem ofReal_two_thirds : ENNReal.ofReal (2 / 3 : ℝ) = (2 : ℝ≥0∞) / 3 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **Level specification from `H_Level` and `I_Fejer`.** If a sound level answer law has `none`
probability bounded by `ln (markedFrac f D s) i + tau`, where `ln` satisfies the Fejer bound
`ln eps i <= 2/3 - 1/10` in the active regime and `tau <= 1/10`, then `I_Level f aL` holds
(`PhaseSearchSpec f aL ∧ LevelSound f aL`). -/
theorem level_of_pub {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ} {ln : ℝ → ℕ → ℝ}
    (hH : H_Level f aL τ ln) (hF : I_Fejer ln) (hτ : τ ≤ 1 / 10) :
    I_Level f aL := by
  refine ⟨?_, hH.1⟩
  intro D s i hε0 hε1 hi
  have h1 : aL ⟨D, s, i⟩ none ≤ ENNReal.ofReal (ln (markedFrac f D s) i + τ) := hH.2 D s i
  have h2 : ln (markedFrac f D s) i ≤ 2 / 3 - 1 / 10 := hF (markedFrac f D s) i hε0 hε1 hi
  have h3 : ENNReal.ofReal (ln (markedFrac f D s) i + τ) ≤ ENNReal.ofReal (2 / 3 - 1 / 10 + τ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : ENNReal.ofReal (2 / 3 - 1 / 10 + τ) ≤ ENNReal.ofReal (2 / 3 : ℝ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact h1.trans (h3.trans (h4.trans ofReal_two_thirds.le))

/-- **Search loop expected cost from `H_Level` and `I_Fejer`.** Re-export of `search_expCost`
with `PhaseSearchSpec` derived by `level_of_pub`. -/
theorem search_expCost_of_pub {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ} {ln : ℝ → ℕ → ℝ}
    (hH : H_Level f aL τ ln) (hF : I_Fejer ln) (hτ : τ ≤ 1 / 10)
    (κ : ℕ) (D : Finset α) (s : ℕ)
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) (fuel : ℕ) :
    expCost aL (levelCost κ) (searchLoop D s 1 fuel) ≤
      ENNReal.ofReal (136 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) / Real.sqrt (markedFrac f D s)) :=
  search_expCost (level_of_pub hH hF hτ).1 κ D s hε0 hε1 fuel

/-! ## Non-degenerate instance -/

/-- Two-point probability mass function on `Option α`: assigns mass `p` to `none` and `1 - p` to
`some X`, for `0 <= p <= 1`. -/
noncomputable def twoPointPMF {α : Type} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : α) :
    PMF (Option α) :=
  (PMF.ofFintype (fun b : Bool => match b with
    | true => ENNReal.ofReal p
    | false => ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add hp0 (by linarith),
      show p + (1 - p) = 1 by ring, ENNReal.ofReal_one])).map
    (fun b : Bool => match b with | true => none | false => some X)

theorem twoPointPMF_none {α : Type} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : α) :
    twoPointPMF p hp0 hp1 X none = ENNReal.ofReal p := by
  unfold twoPointPMF
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply]

theorem twoPointPMF_some {α : Type} [DecidableEq α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X Y : α) :
    twoPointPMF p hp0 hp1 X (some Y) = if Y = X then ENNReal.ofReal (1 - p) else 0 := by
  unfold twoPointPMF
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases h : Y = X
  · subst h; simp [PMF.ofFintype_apply]
  · simp [h]

/-- Division by two on natural numbers, yielding classes `{0, 1}`, `{2, 3}`, `{4, 5}` on
`Finset.range 6`. -/
def halfNat (x : ℕ) : ℕ := x / 2

/-- Six-element domain `{0, 1, 2, 3, 4, 5}`. -/
def dom6 : Finset ℕ := Finset.range 6

/-- The domain `Finset.range 6` under `x ↦ x / 2` has exactly `3` marked `2`-subsets. -/
theorem markedCount_dom6_halfNat : markedCount dom6 halfNat 2 = 3 := by
  unfold dom6 halfNat
  rw [markedCount_eq']
  decide +kernel

/-- On `Finset.range 6` with `x ↦ x / 2`, the marked fraction of `2`-subsets is `3 / 15 = 1 / 5`. -/
theorem markedFrac_dom6_halfNat : markedFrac halfNat dom6 2 = 1 / 5 := by
  unfold markedFrac
  rw [markedCount_dom6_halfNat]
  simp only [dom6, Finset.card_range]
  norm_num [Nat.choose]

/-- Level `i = 4` lies in the active phase-estimation regime for `eps = 1 / 5`:
`(1 / 2)^4 = 1 / 16 < 1 / 10 <= sqrt (1 / 5) / 4 <= arcsin (sqrt (1 / 5)) / 4`. -/
theorem level4_lt_arcsin_fifth :
    (1 / 2 : ℝ) ^ (4 : ℕ) < Real.arcsin (Real.sqrt (1 / 5 : ℝ)) / 4 := by
  have hsq_pos : (0 : ℝ) < Real.sqrt (1 / 5) := Real.sqrt_pos.2 (by norm_num)
  have hsq_le : Real.sqrt (1 / 5 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hsq_ge : (2 / 5 : ℝ) ≤ Real.sqrt (1 / 5) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hθ_pos : 0 < Real.arcsin (Real.sqrt (1 / 5 : ℝ)) := Real.arcsin_pos.2 hsq_pos
  have hθ_ge : Real.sqrt (1 / 5 : ℝ) ≤ Real.arcsin (Real.sqrt (1 / 5 : ℝ)) := by
    have hsin := Real.sin_le hθ_pos.le
    rwa [Real.sin_arcsin (by linarith) hsq_le] at hsin
  have hpow : (1 / 2 : ℝ) ^ (4 : ℕ) = 1 / 16 := by norm_num
  rw [hpow]
  linarith

theorem mem_marked_pair01 :
    ({0, 1} : Finset ℕ) ∈ (dom6.powersetCard 2).filter (Marked halfNat) := by
  unfold dom6 halfNat
  decide +kernel

theorem xset_pair01 : xset halfNat {0, 1} = {0, 1} := by
  unfold halfNat xset
  decide +kernel

/-- The extraction `xset f S` of any marked `s`-subset `S` of `D` is sound. -/
theorem sound_of_mem_marked {f : ℕ → ℕ} {D S : Finset ℕ} {s : ℕ}
    (hS : S ∈ (D.powersetCard s).filter (Marked f)) :
    Sound f D s (xset f S) := by
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
  obtain ⟨⟨hSD, hSc⟩, hM⟩ := hS
  refine ⟨?_, xset_admissible hM, ?_⟩
  · unfold xset
    exact (Finset.filter_subset _ _).trans hSD
  · unfold xset
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hSc.le

/-- Extracts the repeated part of a fixed marked `s`-subset of `D` (preferring `{0, 1}` when
present), or returns `none` when no marked `s`-subset exists. -/
noncomputable def pickExtraction (f : ℕ → ℕ) (D : Finset ℕ) (s : ℕ) : Option (Finset ℕ) :=
  if ({0, 1} : Finset ℕ) ∈ (D.powersetCard s).filter (Marked f) then
    some (xset f {0, 1})
  else if hcard : 0 < ((D.powersetCard s).filter (Marked f)).card then
    some (xset f (Classical.choose (Finset.card_pos.1 hcard)))
  else
    none

theorem pickExtraction_sound {f : ℕ → ℕ} {D : Finset ℕ} {s : ℕ} {X : Finset ℕ}
    (h : pickExtraction f D s = some X) : Sound f D s X := by
  unfold pickExtraction at h
  split_ifs at h with h01 hpos
  · cases h; exact sound_of_mem_marked h01
  · cases h; exact sound_of_mem_marked (Classical.choose_spec (Finset.card_pos.1 hpos))

theorem pickExtraction_none_imp_markedFrac_zero {f : ℕ → ℕ} {D : Finset ℕ} {s : ℕ}
    (h : pickExtraction f D s = none) : markedFrac f D s = 0 := by
  unfold pickExtraction at h
  split_ifs at h with h01 hpos
  have hcnt : markedCount D f s = 0 := by
    rw [markedCount_eq']
    omega
  unfold markedFrac
  rw [hcnt]
  simp

theorem pickExtraction_dom6_halfNat : pickExtraction halfNat dom6 2 = some {0, 1} := by
  unfold pickExtraction
  split_ifs with h01
  · rw [xset_pair01]
  all_goals exact absurd mem_marked_pair01 h01

open Classical in
/-- Explicit level-failure function satisfying `I_Fejer`: equal to `1 / 2` in the active regime
`0 < eps <= 1 / 2` and `(1 / 2)^i < arcsin (sqrt eps) / 4`, and equal to `1` elsewhere. -/
noncomputable def sampleLevelNone (ε : ℝ) (i : ℕ) : ℝ :=
  if 0 < ε ∧ ε ≤ 1 / 2 ∧ (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4 then
    1 / 2
  else
    1

theorem sampleLevelNone_nonneg (ε : ℝ) (i : ℕ) : 0 ≤ sampleLevelNone ε i := by
  unfold sampleLevelNone
  split_ifs <;> norm_num

theorem sampleLevelNone_le_one (ε : ℝ) (i : ℕ) : sampleLevelNone ε i ≤ 1 := by
  unfold sampleLevelNone
  split_ifs <;> norm_num

theorem sampleLevelNone_ge_half (ε : ℝ) (i : ℕ) : 1 / 2 ≤ sampleLevelNone ε i := by
  unfold sampleLevelNone
  split_ifs <;> norm_num

theorem sampleLevelNone_zero (i : ℕ) : sampleLevelNone 0 i = 1 := by
  unfold sampleLevelNone
  split_ifs with h
  · exact absurd h.1 (lt_irrefl _)
  · rfl

theorem sampleLevelNone_dom6_level4 :
    sampleLevelNone (markedFrac halfNat dom6 2) 4 = 1 / 2 := by
  rw [markedFrac_dom6_halfNat]
  unfold sampleLevelNone
  split_ifs with h
  · rfl
  · exact absurd ⟨by norm_num, by norm_num, level4_lt_arcsin_fifth⟩ h

/-- The explicit level-failure function `sampleLevelNone` satisfies `I_Fejer`. -/
theorem fejer_sampleLevelNone : I_Fejer sampleLevelNone := by
  intro ε i hε0 hε1 hi
  unfold sampleLevelNone
  split_ifs with h
  · norm_num
  · exact absurd ⟨hε0, hε1, hi⟩ h

/-- Sound answer law that returns `none` with probability `min 1 (max 0 (p q))` and otherwise
returns `some X` for the extracted marked `q.s`-subset `X` of `q.D`, or `PMF.pure none` when no
marked `q.s`-subset exists. -/
noncomputable def clampedAns (f : ℕ → ℕ) (p : LQ ℕ → ℝ) (q : LQ ℕ) : PMF (Option (Finset ℕ)) :=
  match pickExtraction f q.D q.s with
  | none => PMF.pure none
  | some X =>
    twoPointPMF (min 1 (max 0 (p q)))
      (le_min zero_le_one (le_max_left _ _))
      (min_le_left _ _) X

theorem clampedAns_levelSound (f : ℕ → ℕ) (p : LQ ℕ → ℝ) : LevelSound f (clampedAns f p) := by
  intro q X hne
  unfold clampedAns at hne
  revert hne
  cases hpick : pickExtraction f q.D q.s with
  | none =>
    intro hne
    simp at hne
  | some Y =>
    intro hne
    rw [twoPointPMF_some] at hne
    by_cases hXY : X = Y
    · subst hXY
      exact pickExtraction_sound hpick
    · simp [hXY] at hne

theorem clampedAns_none_of_some {f : ℕ → ℕ} {p : LQ ℕ → ℝ} {D : Finset ℕ} {s i : ℕ} {X : Finset ℕ}
    (hpick : pickExtraction f D s = some X) :
    clampedAns f p ⟨D, s, i⟩ none = ENNReal.ofReal (min 1 (max 0 (p ⟨D, s, i⟩))) := by
  unfold clampedAns
  dsimp only
  rw [hpick, twoPointPMF_none]

theorem clampedAns_some_self {f : ℕ → ℕ} {p : LQ ℕ → ℝ} {D : Finset ℕ} {s i : ℕ} {X : Finset ℕ}
    (hpick : pickExtraction f D s = some X) :
    clampedAns f p ⟨D, s, i⟩ (some X) = ENNReal.ofReal (1 - min 1 (max 0 (p ⟨D, s, i⟩))) := by
  unfold clampedAns
  dsimp only
  rw [hpick, twoPointPMF_some]
  simp

theorem clampedAns_none_of_none {f : ℕ → ℕ} {p : LQ ℕ → ℝ} {D : Finset ℕ} {s i : ℕ}
    (hpick : pickExtraction f D s = none) :
    clampedAns f p ⟨D, s, i⟩ none = 1 := by
  unfold clampedAns
  dsimp only
  rw [hpick]
  simp

/-- Non-degenerate level answer law whose `none` probability equals
`min 1 (sampleLevelNone (markedFrac f D s) i)` and whose `some` outcome is the sound extraction
of a fixed marked `s`-subset of `D`. -/
noncomputable def sampleAns (f : ℕ → ℕ) : LQ ℕ → PMF (Option (Finset ℕ)) :=
  clampedAns f (fun q => sampleLevelNone (markedFrac f q.D q.s) q.i)

theorem sampleAns_none (f : ℕ → ℕ) (D : Finset ℕ) (s i : ℕ) :
    sampleAns f ⟨D, s, i⟩ none =
      ENNReal.ofReal (min 1 (sampleLevelNone (markedFrac f D s) i)) := by
  unfold sampleAns
  cases hpick : pickExtraction f D s with
  | none =>
    rw [clampedAns_none_of_none hpick]
    rw [pickExtraction_none_imp_markedFrac_zero hpick, sampleLevelNone_zero]
    simp
  | some X =>
    rw [clampedAns_none_of_some hpick]
    dsimp only
    rw [max_eq_right (sampleLevelNone_nonneg (markedFrac f D s) i)]

theorem sampleAns_dom6_none :
    sampleAns halfNat ⟨dom6, 2, 4⟩ none = ENNReal.ofReal (1 / 2) := by
  rw [sampleAns_none, sampleLevelNone_dom6_level4]
  congr 1
  norm_num

theorem sampleAns_dom6_some_pair01 :
    sampleAns halfNat ⟨dom6, 2, 4⟩ (some {0, 1}) = ENNReal.ofReal (1 / 2) := by
  unfold sampleAns
  rw [clampedAns_some_self pickExtraction_dom6_halfNat]
  dsimp only
  rw [sampleLevelNone_dom6_level4]
  congr 1
  norm_num

/-- The non-degenerate answer law `sampleAns f` satisfies `H_Level f (sampleAns f) tau sampleLevelNone`
for every `tau >= 0`. -/
theorem hLevel_sampleAns (f : ℕ → ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    H_Level f (sampleAns f) τ sampleLevelNone := by
  refine ⟨clampedAns_levelSound _ _, fun D s i => ?_⟩
  rw [sampleAns_none]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [min_le_right (1 : ℝ) (sampleLevelNone (markedFrac f D s) i)]

/-- The non-degenerate answer law `sampleAns f` satisfies `I_Level f (sampleAns f)` via
`level_of_pub`. -/
theorem iLevel_sampleAns (f : ℕ → ℕ) : I_Level f (sampleAns f) :=
  level_of_pub (hLevel_sampleAns f (le_refl 0)) fejer_sampleLevelNone (by norm_num)

/-- **Non-degenerate instance replacing the trivial `some ∅` witness.** On `D = Finset.range 6`
with `f x = x / 2` (three colliding pairs `{0, 1}`, `{2, 3}`, `{4, 5}`), `sampleAns halfNat`
satisfies `H_Level`, `I_Fejer`, `PhaseSearchSpec`, and `LevelSound`, with nonzero marked fraction
`1 / 5` on `2`-subsets, active level `i = 4`, `none` probability `1 / 2`, and sound extraction
`{0, 1}` returned with probability `1 / 2`. -/
theorem phaseSpec_nondegenerate :
    H_Level halfNat (sampleAns halfNat) 0 sampleLevelNone ∧
    I_Fejer sampleLevelNone ∧
    I_Level halfNat (sampleAns halfNat) ∧
    markedFrac halfNat dom6 2 = 1 / 5 ∧
    (0 : ℝ) < markedFrac halfNat dom6 2 ∧
    (1 / 2 : ℝ) ^ (4 : ℕ) < Real.arcsin (Real.sqrt (markedFrac halfNat dom6 2)) / 4 ∧
    sampleAns halfNat ⟨dom6, 2, 4⟩ none = ENNReal.ofReal (1 / 2) ∧
    sampleAns halfNat ⟨dom6, 2, 4⟩ (some {0, 1}) = ENNReal.ofReal (1 / 2) ∧
    sampleAns halfNat ⟨dom6, 2, 4⟩ (some {0, 1}) ≠ 0 ∧
    Sound halfNat dom6 2 {0, 1} := by
  refine ⟨hLevel_sampleAns halfNat (le_refl 0), fejer_sampleLevelNone,
    iLevel_sampleAns halfNat, markedFrac_dom6_halfNat, ?_, ?_,
    sampleAns_dom6_none, sampleAns_dom6_some_pair01, ?_, ?_⟩
  · rw [markedFrac_dom6_halfNat]; norm_num
  · rw [markedFrac_dom6_halfNat]; exact level4_lt_arcsin_fifth
  · rw [sampleAns_dom6_some_pair01, ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  · exact pickExtraction_sound pickExtraction_dom6_halfNat

/-- The degenerate answer law returning `some ∅` with certainty fails `LevelSound`, since `∅` is
not an admissible extraction. -/
theorem trivial_empty_not_levelSound :
    ¬ LevelSound halfNat (fun _ => PMF.pure (some ∅)) := by
  intro h
  have hsound : Sound halfNat dom6 2 ∅ := h ⟨dom6, 2, 4⟩ ∅ (by simp)
  exact Finset.not_nonempty_empty hsound.2.1.1

/-! ## Failing cases -/

/-- Answer law that returns `none` with probability `1` on every level. -/
noncomputable def alwaysNoneAns : LQ ℕ → PMF (Option (Finset ℕ)) := fun _ => PMF.pure none

/-- Failing case (i), part 1: an answer law returning `none` with probability `1` on every level
violates `I_Level` (and `PhaseSearchSpec`). -/
theorem alwaysNone_not_iLevel : ¬ I_Level halfNat alwaysNoneAns := by
  intro h
  have hbound : alwaysNoneAns ⟨dom6, 2, 4⟩ none ≤ 2 / 3 := by
    refine h.1 dom6 2 4 ?_ ?_ ?_
    · rw [markedFrac_dom6_halfNat]; norm_num
    · rw [markedFrac_dom6_halfNat]; norm_num
    · rw [markedFrac_dom6_halfNat]; exact level4_lt_arcsin_fifth
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [ofReal_two_thirds]
    simpa [alwaysNoneAns] using hbound
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-- Failing case (i), part 2: an answer law returning `none` with probability `1` on every level
violates `H_Level` for `tau = 0` when the level-failure function is strictly less than `1`. -/
theorem alwaysNone_not_hLevel : ¬ H_Level halfNat alwaysNoneAns 0 sampleLevelNone := by
  intro h
  have hbound : alwaysNoneAns ⟨dom6, 2, 4⟩ none ≤
      ENNReal.ofReal (sampleLevelNone (markedFrac halfNat dom6 2) 4 + 0) :=
    h.2 dom6 2 4
  rw [sampleLevelNone_dom6_level4, add_zero] at hbound
  simp [alwaysNoneAns] at hbound

/-- Sound answer law with `none` probability `9 / 10` whenever a marked subset exists. -/
noncomputable def highFailAns : LQ ℕ → PMF (Option (Finset ℕ)) :=
  clampedAns halfNat (fun _ => 9 / 10)

theorem highFailAns_dom6_none :
    highFailAns ⟨dom6, 2, 4⟩ none = ENNReal.ofReal (9 / 10) := by
  unfold highFailAns
  rw [clampedAns_none_of_some pickExtraction_dom6_halfNat]
  congr 1
  norm_num

/-- With `tau = 1 / 2` and `sampleLevelNone >= 1 / 2`, `H_Level` holds for `highFailAns` since
`sampleLevelNone + tau >= 1 >= 9 / 10`. -/
theorem hLevel_highFailAns : H_Level halfNat highFailAns (1 / 2) sampleLevelNone := by
  refine ⟨clampedAns_levelSound _ _, fun D s i => ?_⟩
  have hge : (1 : ℝ) ≤ sampleLevelNone (markedFrac halfNat D s) i + 1 / 2 := by
    linarith [sampleLevelNone_ge_half (markedFrac halfNat D s) i]
  calc
    highFailAns ⟨D, s, i⟩ none ≤ 1 := PMF.coe_le_one _ _
    _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (sampleLevelNone (markedFrac halfNat D s) i + 1 / 2) :=
      ENNReal.ofReal_le_ofReal hge

/-- `highFailAns` violates `PhaseSearchSpec` because at `D = Finset.range 6`, `s = 2`, `i = 4`
its `none` probability is `9 / 10 > 2 / 3`. -/
theorem highFailAns_not_phaseSearchSpec : ¬ PhaseSearchSpec halfNat highFailAns := by
  intro h
  have hbound : highFailAns ⟨dom6, 2, 4⟩ none ≤ 2 / 3 := by
    refine h dom6 2 4 ?_ ?_ ?_
    · rw [markedFrac_dom6_halfNat]; norm_num
    · rw [markedFrac_dom6_halfNat]; norm_num
    · rw [markedFrac_dom6_halfNat]; exact level4_lt_arcsin_fifth
  rw [highFailAns_dom6_none, ← ofReal_two_thirds,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbound
  norm_num at hbound

/-- Failing case (ii): `level_of_pub` requires `tau <= 1 / 10`. With `tau = 1 / 2`,
`sampleLevelNone = 1 / 2` in the active regime (so `sampleLevelNone + tau = 1 >= 9 / 10`), and
`highFailAns` having `none` probability `9 / 10`, both `H_Level` and `I_Fejer` hold while
`PhaseSearchSpec` and `I_Level` fail. -/
theorem level_of_pub_needs_tau :
    H_Level halfNat highFailAns (1 / 2) sampleLevelNone ∧
    I_Fejer sampleLevelNone ∧
    sampleLevelNone (markedFrac halfNat dom6 2) 4 = 1 / 2 ∧
    highFailAns ⟨dom6, 2, 4⟩ none = ENNReal.ofReal (9 / 10) ∧
    ¬ PhaseSearchSpec halfNat highFailAns ∧
    ¬ I_Level halfNat highFailAns :=
  ⟨hLevel_highFailAns, fejer_sampleLevelNone, sampleLevelNone_dom6_level4,
    highFailAns_dom6_none, highFailAns_not_phaseSearchSpec,
    fun h => highFailAns_not_phaseSearchSpec h.1⟩

end U02C8
