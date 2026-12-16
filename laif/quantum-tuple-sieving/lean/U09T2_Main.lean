import Mathlib
import U09T2_Rows
import TupMain
/-! # Theorem 1.2 for the memory range `[0.1625, 0.1887)`

Write `Ach k m t` for the sieve predicate of the abstract cost model: `k`-tuple sieving with `2^{md + o(d)}` memory
runs in time `2^{td + o(d)}`. Under the cost hypothesis of the nested search (`TupC2.NestedSearchCost`) and
monotonicity of `Ach`, for every `m` in `[0.1625, 0.1887)` there is `k` in `{4, 5, 6}` with `Ach k m (tPlus m)`, where
`tPlus m` is the entry of the table at the largest listed memory not above `m`, and `tPlus m <= 0.298262 < 0.2989`.

Every table row is a configuration of chain cosines and bucket cosines with seven decimals; the regime conditions of
the cost formula and the bound of its value are certified by rational interval arithmetic (module `U09T2_Rows`). -/
namespace U09T2

open TupC2

/-- Sieve predicate. -/
abbrev AchT := TupMain.AchT

/-- Monotonicity of the sieve predicate in memory and time. -/
abbrev AchMono := TupMain.AchMono

/-- One table row gives a sieve: a configuration whose check succeeds, with memory `M` and time `T`, yields
`Ach k m t` for every `m >= M`, `t >= T`. -/
lemma row_ach {Ach : AchT} (h : NestedSearchCost Ach) (hm : AchMono Ach) {L : List (ℚ × ℚ)}
    {sq : List (ℚ × ℚ × ℚ)} {M T : ℚ} {k : ℕ} (hk : L.length + 1 = k) (hc : rowChk L sq M T = true)
    {m t : ℝ} (h1 : (M : ℝ) ≤ m) (h2 : (T : ℝ) ≤ t) : Ach k m t := by
  obtain ⟨m0, hadm, hm0, ht0⟩ := rowChk_sound hc
  have := h m0 (castL L) hadm
  have hl : (castL L).length = L.length := by simp [castL]
  rw [hl, hk] at this
  exact hm _ _ _ _ _ this (le_trans hm0 h1) (le_trans ht0 h2)

/-- The table: the pair `(k, t⁺)` at the largest listed memory not above `m`. -/

noncomputable def row (m : ℝ) : ℕ × ℝ :=
  if m < 0.165 then (6, 0.298262) else
  if m < 0.1675 then (6, 0.296819) else
  if m < 0.17 then (6, 0.295704) else
  if m < 0.1725 then (5, 0.294325) else
  if m < 0.175 then (5, 0.292943) else
  if m < 0.1775 then (5, 0.292125) else
  if m < 0.18 then (4, 0.289575) else
  if m < 0.1825 then (4, 0.288099) else
  if m < 0.1846 then (4, 0.287459) else
  (4, 0.287314)

/-- The number of tuples of the table at memory `m`. -/
noncomputable def kOf (m : ℝ) : ℕ := (row m).1

/-- The time exponent of the table (the entry `t⁺`) at memory `m`. -/
noncomputable def tPlus (m : ℝ) : ℝ := (row m).2

/-- **Theorem 1.2 (table with certified entries).** Assuming the cost hypothesis of the nested search (the
algorithm and heuristics of [1], arXiv:2510.08473, Sections 2.3.3, 3.3, 4 and Lemmas 2.7, 2.8, 3.16, carried to `k - 1`
nested levels): for every
memory exponent `m` in `[0.1625, 0.1887)`, `k`-tuple sieving with `k = kOf m` in `{4, 5, 6}` runs with memory
exponent `m` and time exponent `tPlus m`, and `tPlus m <= 0.298262 < 0.2989`. -/
theorem theorem1_2 (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    (kOf m = 4 ∨ kOf m = 5 ∨ kOf m = 6) ∧ Ach (kOf m) m (tPlus m) ∧
      tPlus m ≤ 0.298262 ∧ tPlus m < 0.2989 := by
  unfold kOf tPlus

  by_cases c1 : m < 0.165
  · have e : row m = (6, 0.298262) := by unfold row; rw [if_pos c1]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row01L) (sq := row01H) (k := 6) rfl row01_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [h0]
    · norm_num
  by_cases c2 : m < 0.1675
  · have e : row m = (6, 0.296819) := by unfold row; rw [if_neg c1, if_pos c2]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row02L) (sq := row02H) (k := 6) rfl row02_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c1]
    · norm_num
  by_cases c3 : m < 0.17
  · have e : row m = (6, 0.295704) := by unfold row; rw [if_neg c1, if_neg c2, if_pos c3]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row03L) (sq := row03H) (k := 6) rfl row03_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c2]
    · norm_num
  by_cases c4 : m < 0.1725
  · have e : row m = (5, 0.294325) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row04L) (sq := row04H) (k := 5) rfl row04_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c3]
    · norm_num
  by_cases c5 : m < 0.175
  · have e : row m = (5, 0.292943) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row05L) (sq := row05H) (k := 5) rfl row05_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c4]
    · norm_num
  by_cases c6 : m < 0.1775
  · have e : row m = (5, 0.292125) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row06L) (sq := row06H) (k := 5) rfl row06_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c5]
    · norm_num
  by_cases c7 : m < 0.18
  · have e : row m = (4, 0.289575) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos c7]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row07L) (sq := row07H) (k := 4) rfl row07_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c6]
    · norm_num
  by_cases c8 : m < 0.1825
  · have e : row m = (4, 0.288099) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_pos c8]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row08L) (sq := row08H) (k := 4) rfl row08_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c7]
    · norm_num
  by_cases c9 : m < 0.1846
  · have e : row m = (4, 0.287459) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_pos c9]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row09L) (sq := row09H) (k := 4) rfl row09_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c8]
    · norm_num
  · have e : row m = (4, 0.287314) := by unfold row; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9]
    rw [e]
    refine ⟨by simp, row_ach h hm (L := row10L) (sq := row10H) (k := 4) rfl row10_chk ?_ ?_, by norm_num, by norm_num⟩
    · norm_num; linarith [not_lt.1 c9]
    · norm_num

/-- The proved entries lie above the entries of the six-decimal table of the README, by at most `2.6e-5`
(the README entries are not valid upper bounds for configurations satisfying the regime conditions strictly). -/
theorem tPlus_vs_table (m : ℝ) :
    TupMain.table m ≤ tPlus m ∧ tPlus m ≤ TupMain.table m + 0.000026 := by
  unfold TupMain.table tPlus row
  split_ifs <;> norm_num

/-- Comparison with the previous best `0.2989` on the whole range. -/
theorem tPlus_lt_prev {m : ℝ} (h0 : 0.1625 ≤ m) : tPlus m < 0.2989 := by
  unfold tPlus row
  split_ifs <;> norm_num

/-! ## Non-vacuity -/

/-- The hypotheses hold together: for the canonical sieve predicate both `NestedSearchCost` and `AchMono` hold. -/
theorem hypotheses_satisfiable : ∃ Ach : AchT, NestedSearchCost Ach ∧ AchMono Ach :=
  ⟨TupMain.canon, TupMain.NestedSearchCost_content.1.1.2.1, TupMain.canon_mono⟩

/-- A concrete instance of Theorem 1.2: the canonical model at memory `0.17`. -/
theorem theorem1_2_instance :
    (kOf 0.17 = 4 ∨ kOf 0.17 = 5 ∨ kOf 0.17 = 6) ∧ TupMain.canon (kOf 0.17) 0.17 (tPlus 0.17) ∧
      tPlus 0.17 ≤ 0.298262 ∧ tPlus 0.17 < 0.2989 :=
  theorem1_2 TupMain.canon TupMain.NestedSearchCost_content.1.1.2.1 TupMain.canon_mono
    (by norm_num) (by norm_num)

/-- The cost hypothesis is not trivially true: it fails for the empty sieve predicate, because the first
configuration of the table is admissible. -/
theorem hypothesis_not_trivial : ¬ NestedSearchCost (fun _ _ _ => False) := by
  intro h
  obtain ⟨m0, hadm, -, -⟩ := rowChk_sound row01_chk
  exact h m0 _ hadm

/-- Without the cost hypothesis the conclusion fails: for the empty sieve predicate (which is monotone) no memory
of the range has a sieve. -/
theorem conclusion_needs_hypothesis :
    ∃ Ach : AchT, AchMono Ach ∧ ¬ ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      Ach (kOf m) m (tPlus m) := by
  refine ⟨fun _ _ _ => False, fun _ _ _ _ _ h _ _ => h, fun hall => ?_⟩
  exact hall 0.17 (by norm_num) (by norm_num)

/-- The certified time bound of a row cannot be lowered: with the time `0.287313` the check of the last row fails,
and so does the check of the first row with the memory `0.16249`. -/
theorem check_sharp :
    rowChk row10L row10H (1846 / 10000 : ℚ) (287313 / 1000000 : ℚ) = false ∧
    rowChk row01L row01H (16249 / 100000 : ℚ) (298262 / 1000000 : ℚ) = false := by
  constructor <;> decide +kernel

/-- Dropping the regime condition on the closing of the chain: a chain cosine list that does not close
(`‖s_k‖ > 1`) is rejected by the check. -/
theorem check_rejects_open_chain :
    rowChk [((3400535 / 10000000 : ℚ), (743419 / 10000000 : ℚ)), ((3400535 / 10000000 : ℚ), (2826642 / 10000000 : ℚ))]
      [] (1 / 5 : ℚ) 1 = false := by
  decide +kernel

/-- The regime conditions (A1), (A3) to (A7) hold for the configuration of every row of the table. -/
theorem rows_regime :
    Regime (memOf (castL row01L)) (castL row01L) ∧ Regime (memOf (castL row02L)) (castL row02L) ∧
    Regime (memOf (castL row03L)) (castL row03L) ∧ Regime (memOf (castL row04L)) (castL row04L) ∧
    Regime (memOf (castL row05L)) (castL row05L) ∧ Regime (memOf (castL row06L)) (castL row06L) ∧
    Regime (memOf (castL row07L)) (castL row07L) ∧ Regime (memOf (castL row08L)) (castL row08L) ∧
    Regime (memOf (castL row09L)) (castL row09L) ∧ Regime (memOf (castL row10L)) (castL row10L) :=
  ⟨row01_regime, row02_regime, row03_regime, row04_regime, row05_regime, row06_regime, row07_regime,
    row08_regime, row09_regime, row10_regime⟩

end U09T2
