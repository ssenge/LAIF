import U09X_Main
import U09T2_Main

/-!
# Rounded four-tuple corollary and trade-off table bounds

Corollary of Theorem 1 at rounded memory exponent `0.1724` and time exponent `0.3045`,
row-by-row comparison of the six-decimal trade-off table against the tolerance-adjusted
table `U09T1.tableTol` and the rounded-up table `U09T2.tPlus`, and non-vacuity and
boundary statements.
-/

namespace U09Q

open TupB TupE

/-- Rounded corollary of Theorem 1: under the four primitive cost hypotheses
`GroverRule` [1, Section 2.3.3], `CapVolume` and `WedgeVolume` [1, Lemmas 2.7 and 2.8],
and `RandomLike` [1, Section 4], 4-tuple sieving runs with memory exponent `0.1724` and
time exponent `0.3045`. -/
theorem theorem1_2 (M : Model) (hs : GroverRule M) (hc : CapVolume M)
    (hw : WedgeVolume M) (hr : RandomLike M) :
    Ach M 4 0.1724 0.3045 := by
  have h := U09X.theorem1 M hs hc hw hr
  exact achMono M 4 (memExp4 ct1 ct2 ct3) 0.1724 0.3044954 0.3045
    h.1.2.2.2 (by linarith [h.1.1.2]) (by norm_num)

/-- Comparison with the previous bound `0.3178` [2, Table 3] and the upward rounding
of the minimal 4-tuple memory exponent `0.172369` to `0.1724`. -/
theorem theorem1_2_prev :
    (0.3045 : ℝ) < 0.3178 ∧ (0.172369 : ℝ) ≤ 0.1724 ∧ memExp4 ct1 ct2 ct3 < 0.1724 :=
  ⟨by norm_num, by norm_num, by linarith [memExp4_enclosure.2]⟩

/-- Non-vacuity: the standard model satisfies `Ach stdModel 4 0.1724 0.3045`. -/
theorem theorem1_2_nonvac : Ach stdModel 4 0.1724 0.3045 :=
  theorem1_2 stdModel stdModel_hyp.1 stdModel_hyp.2.1
    stdModel_hyp.2.2.1 stdModel_hyp.2.2.2

/-- Failing case: keeping the volume and randomness rules intact while setting the search
exponent to `1000` violates `GroverRule` and precludes `Ach badModel 4 0.1724 0.3045`. -/
theorem theorem1_2_fails_badModel :
    (CapVolume badModel ∧ WedgeVolume badModel ∧ RandomLike badModel) ∧
    ¬ GroverRule badModel ∧
    ¬ Ach badModel 4 0.1724 0.3045 := by
  refine ⟨badModel_hyp_rest, badModel_not_grover, ?_⟩
  rintro ⟨L, _, hv, _, ht⟩
  linarith only [badModel_cost_ge hv, ht]

/-- Memory lower bound: neither the extremal 4-chain nor any closing 4-chain with
cosines in `(0, 1)` has memory exponent at most `0.1723`. -/
theorem theorem1_2_mem_lower :
    ¬ (memExp4 ct1 ct2 ct3 ≤ 0.1723) ∧
    ∀ t1 t2 t3 : ℝ, 0 < t1 → t1 < 1 → 0 < t2 → t2 < 1 → 0 < t3 → t3 < 1 →
      TupC2.chainOK 1 [t1, t2, t3] → ¬ (memExp4 t1 t2 t3 ≤ 0.1723) := by
  refine ⟨fun hle => by linarith [memExp4_enclosure.1], ?_⟩
  intro t1 t2 t3 h1 h1' h2 h2' h3 h3' hc hle
  have hmin := U09X.minimalMemory4 t1 t2 t3 h1 h1' h2 h2' h3 h3' hc
  linarith [memExp4_enclosure.1, hmin]

private lemma row1 {m : ℝ} (h1 : m < 0.165) : U09T2.row m = (6, 0.298262) := by
  unfold U09T2.row; rw [if_pos h1]

private lemma row2 {m : ℝ} (h0 : 0.165 ≤ m) (h1 : m < 0.1675) : U09T2.row m = (6, 0.296819) := by
  unfold U09T2.row; rw [if_neg (not_lt.2 h0), if_pos h1]

private lemma row3 {m : ℝ} (h0 : 0.1675 ≤ m) (h1 : m < 0.17) : U09T2.row m = (6, 0.295704) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 h0), if_pos h1]

private lemma row4 {m : ℝ} (h0 : 0.17 ≤ m) (h1 : m < 0.1725) : U09T2.row m = (5, 0.294325) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 h0), if_pos h1]

private lemma row5 {m : ℝ} (h0 : 0.1725 ≤ m) (h1 : m < 0.175) : U09T2.row m = (5, 0.292943) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 h0), if_pos h1]

private lemma row6 {m : ℝ} (h0 : 0.175 ≤ m) (h1 : m < 0.1775) : U09T2.row m = (5, 0.292125) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 h0), if_pos h1]

private lemma row7 {m : ℝ} (h0 : 0.1775 ≤ m) (h1 : m < 0.18) : U09T2.row m = (4, 0.289575) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 h0), if_pos h1]

private lemma row8 {m : ℝ} (h0 : 0.18 ≤ m) (h1 : m < 0.1825) : U09T2.row m = (4, 0.288099) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 h0), if_pos h1]

private lemma row9 {m : ℝ} (h0 : 0.1825 ≤ m) (h1 : m < 0.1846) : U09T2.row m = (4, 0.287459) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 h0), if_pos h1]

private lemma row10 {m : ℝ} (h0 : 0.1846 ≤ m) : U09T2.row m = (4, 0.287314) := by
  unfold U09T2.row
  rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
    if_neg (not_lt.2 h0)]

/-- Row 1 (`m = 0.1625`, `k = 6`, listed time `0.298236`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row01_cmp :
    (0.1625 : ℝ) ≤ 0.1625 ∧ (0.1625 : ℝ) < 0.1887 ∧
    TupMain.table 0.1625 = 0.298236 ∧
    U09T1.tableTol 0.1625 = 0.298237 ∧
    (0.298236 : ℝ) ≤ U09T1.tableTol 0.1625 ∧
    U09T1.tableTol 0.1625 - 0.298236 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1625 = 6 ∧
    U09T2.tPlus 0.1625 = 0.298262 ∧
    (0.298236 : ℝ) ≤ U09T2.tPlus 0.1625 ∧
    ¬ (U09T2.tPlus 0.1625 - 0.298236 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1625 = 0.298236 := U09T1.tb1 (by norm_num)
  have htt : U09T1.tableTol 0.1625 = 0.298237 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1625 = (6, 0.298262) := row1 (by norm_num)
  have hk : U09T2.kOf 0.1625 = 6 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1625 = 0.298262 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 2 (`m = 0.1650`, `k = 6`, listed time `0.296795`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row02_cmp :
    (0.1625 : ℝ) ≤ 0.1650 ∧ (0.1650 : ℝ) < 0.1887 ∧
    TupMain.table 0.1650 = 0.296795 ∧
    U09T1.tableTol 0.1650 = 0.296796 ∧
    (0.296795 : ℝ) ≤ U09T1.tableTol 0.1650 ∧
    U09T1.tableTol 0.1650 - 0.296795 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1650 = 6 ∧
    U09T2.tPlus 0.1650 = 0.296819 ∧
    (0.296795 : ℝ) ≤ U09T2.tPlus 0.1650 ∧
    ¬ (U09T2.tPlus 0.1650 - 0.296795 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1650 = 0.296795 := U09T1.tb2 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1650 = 0.296796 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1650 = (6, 0.296819) := row2 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1650 = 6 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1650 = 0.296819 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 3 (`m = 0.1675`, `k = 6`, listed time `0.295680`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row03_cmp :
    (0.1625 : ℝ) ≤ 0.1675 ∧ (0.1675 : ℝ) < 0.1887 ∧
    TupMain.table 0.1675 = 0.295680 ∧
    U09T1.tableTol 0.1675 = 0.295681 ∧
    (0.295680 : ℝ) ≤ U09T1.tableTol 0.1675 ∧
    U09T1.tableTol 0.1675 - 0.295680 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1675 = 6 ∧
    U09T2.tPlus 0.1675 = 0.295704 ∧
    (0.295680 : ℝ) ≤ U09T2.tPlus 0.1675 ∧
    ¬ (U09T2.tPlus 0.1675 - 0.295680 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1675 = 0.295680 := U09T1.tb3 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1675 = 0.295681 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1675 = (6, 0.295704) := row3 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1675 = 6 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1675 = 0.295704 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 4 (`m = 0.1700`, `k = 5`, listed time `0.294306`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row04_cmp :
    (0.1625 : ℝ) ≤ 0.1700 ∧ (0.1700 : ℝ) < 0.1887 ∧
    TupMain.table 0.1700 = 0.294306 ∧
    U09T1.tableTol 0.1700 = 0.294307 ∧
    (0.294306 : ℝ) ≤ U09T1.tableTol 0.1700 ∧
    U09T1.tableTol 0.1700 - 0.294306 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1700 = 5 ∧
    U09T2.tPlus 0.1700 = 0.294325 ∧
    (0.294306 : ℝ) ≤ U09T2.tPlus 0.1700 ∧
    ¬ (U09T2.tPlus 0.1700 - 0.294306 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1700 = 0.294306 := U09T1.tb4 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1700 = 0.294307 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1700 = (5, 0.294325) := row4 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1700 = 5 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1700 = 0.294325 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 5 (`m = 0.1725`, `k = 5`, listed time `0.292926`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row05_cmp :
    (0.1625 : ℝ) ≤ 0.1725 ∧ (0.1725 : ℝ) < 0.1887 ∧
    TupMain.table 0.1725 = 0.292926 ∧
    U09T1.tableTol 0.1725 = 0.292927 ∧
    (0.292926 : ℝ) ≤ U09T1.tableTol 0.1725 ∧
    U09T1.tableTol 0.1725 - 0.292926 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1725 = 5 ∧
    U09T2.tPlus 0.1725 = 0.292943 ∧
    (0.292926 : ℝ) ≤ U09T2.tPlus 0.1725 ∧
    ¬ (U09T2.tPlus 0.1725 - 0.292926 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1725 = 0.292926 := U09T1.tb5 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1725 = 0.292927 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1725 = (5, 0.292943) := row5 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1725 = 5 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1725 = 0.292943 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 6 (`m = 0.1750`, `k = 5`, listed time `0.292104`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row06_cmp :
    (0.1625 : ℝ) ≤ 0.1750 ∧ (0.1750 : ℝ) < 0.1887 ∧
    TupMain.table 0.1750 = 0.292104 ∧
    U09T1.tableTol 0.1750 = 0.292105 ∧
    (0.292104 : ℝ) ≤ U09T1.tableTol 0.1750 ∧
    U09T1.tableTol 0.1750 - 0.292104 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1750 = 5 ∧
    U09T2.tPlus 0.1750 = 0.292125 ∧
    (0.292104 : ℝ) ≤ U09T2.tPlus 0.1750 ∧
    ¬ (U09T2.tPlus 0.1750 - 0.292104 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1750 = 0.292104 := U09T1.tb6 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1750 = 0.292105 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1750 = (5, 0.292125) := row6 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1750 = 5 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1750 = 0.292125 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 7 (`m = 0.1775`, `k = 4`, listed time `0.289559`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row07_cmp :
    (0.1625 : ℝ) ≤ 0.1775 ∧ (0.1775 : ℝ) < 0.1887 ∧
    TupMain.table 0.1775 = 0.289559 ∧
    U09T1.tableTol 0.1775 = 0.289560 ∧
    (0.289559 : ℝ) ≤ U09T1.tableTol 0.1775 ∧
    U09T1.tableTol 0.1775 - 0.289559 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1775 = 4 ∧
    U09T2.tPlus 0.1775 = 0.289575 ∧
    (0.289559 : ℝ) ≤ U09T2.tPlus 0.1775 ∧
    ¬ (U09T2.tPlus 0.1775 - 0.289559 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1775 = 0.289559 := U09T1.tb7 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1775 = 0.289560 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1775 = (4, 0.289575) := row7 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1775 = 4 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1775 = 0.289575 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 8 (`m = 0.1800`, `k = 4`, listed time `0.288084`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row08_cmp :
    (0.1625 : ℝ) ≤ 0.1800 ∧ (0.1800 : ℝ) < 0.1887 ∧
    TupMain.table 0.1800 = 0.288084 ∧
    U09T1.tableTol 0.1800 = 0.288085 ∧
    (0.288084 : ℝ) ≤ U09T1.tableTol 0.1800 ∧
    U09T1.tableTol 0.1800 - 0.288084 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1800 = 4 ∧
    U09T2.tPlus 0.1800 = 0.288099 ∧
    (0.288084 : ℝ) ≤ U09T2.tPlus 0.1800 ∧
    ¬ (U09T2.tPlus 0.1800 - 0.288084 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1800 = 0.288084 := U09T1.tb8 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1800 = 0.288085 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1800 = (4, 0.288099) := row8 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1800 = 4 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1800 = 0.288099 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 9 (`m = 0.1825`, `k = 4`, listed time `0.287445`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`. -/
theorem row09_cmp :
    (0.1625 : ℝ) ≤ 0.1825 ∧ (0.1825 : ℝ) < 0.1887 ∧
    TupMain.table 0.1825 = 0.287445 ∧
    U09T1.tableTol 0.1825 = 0.287446 ∧
    (0.287445 : ℝ) ≤ U09T1.tableTol 0.1825 ∧
    U09T1.tableTol 0.1825 - 0.287445 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1825 = 4 ∧
    U09T2.tPlus 0.1825 = 0.287459 ∧
    (0.287445 : ℝ) ≤ U09T2.tPlus 0.1825 ∧
    ¬ (U09T2.tPlus 0.1825 - 0.287445 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ)) := by
  have ht : TupMain.table 0.1825 = 0.287445 := U09T1.tb9 (by norm_num) (by norm_num)
  have htt : U09T1.tableTol 0.1825 = 0.287446 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1825 = (4, 0.287459) := row9 (by norm_num) (by norm_num)
  have hk : U09T2.kOf 0.1825 = 4 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1825 = 0.287459 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; push_neg; norm_num⟩

/-- Row 10 (`m = 0.1846`, `k = 4`, listed time `0.287305`): comparison against `U09T1.tableTol`
and `U09T2.tPlus`, where `U09T2.tPlus 0.1846 = 143657 / 500000 = 0.287314`. -/
theorem row10_cmp :
    (0.1625 : ℝ) ≤ 0.1846 ∧ (0.1846 : ℝ) < 0.1887 ∧
    TupMain.table 0.1846 = 0.287305 ∧
    U09T1.tableTol 0.1846 = 0.287306 ∧
    (0.287305 : ℝ) ≤ U09T1.tableTol 0.1846 ∧
    U09T1.tableTol 0.1846 - 0.287305 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) ∧
    U09T2.kOf 0.1846 = 4 ∧
    U09T2.tPlus 0.1846 = 0.287314 ∧
    U09T2.tPlus 0.1846 = 143657 / 500000 ∧
    (0.287305 : ℝ) ≤ U09T2.tPlus 0.1846 ∧
    U09T2.tPlus 0.1846 - 0.287305 ≤ (1 / 10 ^ 5 + 1 / 10 ^ 6 : ℝ) := by
  have ht : TupMain.table 0.1846 = 0.287305 := U09T1.tb10 (by norm_num)
  have htt : U09T1.tableTol 0.1846 = 0.287306 := by
    unfold U09T1.tableTol U09T1.eps1; rw [ht]; norm_num
  have hr : U09T2.row 0.1846 = (4, 0.287314) := row10 (by norm_num)
  have hk : U09T2.kOf 0.1846 = 4 := by unfold U09T2.kOf; rw [hr]
  have htp : U09T2.tPlus 0.1846 = 0.287314 := by unfold U09T2.tPlus; rw [hr]
  refine ⟨by norm_num, by norm_num, ht, htt, by rw [htt]; norm_num, by rw [htt]; norm_num,
    hk, htp, by rw [htp]; norm_num, by rw [htp]; norm_num, by rw [htp]; norm_num⟩

/-- Row 11 (`m = 0.1900`, `k = 3`, listed time `0.280649`) lies outside `[0.1625, 0.1887)`. -/
theorem row11_outside : ¬ ((0.1900 : ℝ) < 0.1887) ∧ (0.1887 : ℝ) ≤ 0.1900 :=
  ⟨by push_neg; norm_num, by norm_num⟩

/-- Row 12 (`m = 0.1925`, `k = 3`, listed time `0.279693`) lies outside `[0.1625, 0.1887)`. -/
theorem row12_outside : ¬ ((0.1925 : ℝ) < 0.1887) ∧ (0.1887 : ℝ) ≤ 0.1925 :=
  ⟨by push_neg; norm_num, by norm_num⟩

/-- Row 13 (`m = 0.1929`, `k = 3`, listed time `0.279680`) lies outside `[0.1625, 0.1887)`. -/
theorem row13_outside : ¬ ((0.1929 : ℝ) < 0.1887) ∧ (0.1887 : ℝ) ≤ 0.1929 :=
  ⟨by push_neg; norm_num, by norm_num⟩

/-- Range bound and four-decimal rounding of the endpoints at `m = 0.1625` and `m = 0.1846`:
both `U09T1.tableTol` and `U09T2.tPlus` stay below `0.2989` on `[0.1625, 0.1887)`, while
`U09T2.tPlus 0.1625 = 0.298262` rounds to `0.2983` at four decimals and
`U09T2.tPlus 0.1846 = 0.287314` rounds to `0.2873`. -/
theorem table_range_and_endpoints :
    (∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      U09T1.tableTol m < 0.2989 ∧ U09T2.tPlus m < 0.2989) ∧
    (U09T1.tableTol 0.1625 = 0.298237 ∧ (0.2982 : ℝ) < U09T1.tableTol 0.1625 ∧
      U09T1.tableTol 0.1625 < 0.29825) ∧
    (U09T1.tableTol 0.1846 = 0.287306 ∧ (0.2873 : ℝ) < U09T1.tableTol 0.1846 ∧
      U09T1.tableTol 0.1846 < 0.28735) ∧
    (U09T2.tPlus 0.1625 = 0.298262 ∧ (0.29825 : ℝ) < U09T2.tPlus 0.1625 ∧
      U09T2.tPlus 0.1625 < 0.2983) ∧
    (U09T2.tPlus 0.1846 = 143657 / 500000 ∧ (0.2873 : ℝ) < U09T2.tPlus 0.1846 ∧
      U09T2.tPlus 0.1846 < 0.28735) := by
  have ht1 : U09T1.tableTol 0.1625 = 0.298237 := row01_cmp.2.2.2.1
  have ht10 : U09T1.tableTol 0.1846 = 0.287306 := row10_cmp.2.2.2.1
  have hp1 : U09T2.tPlus 0.1625 = 0.298262 := row01_cmp.2.2.2.2.2.2.2.1
  have hp10 : U09T2.tPlus 0.1846 = 143657 / 500000 := row10_cmp.2.2.2.2.2.2.2.2.1
  refine ⟨fun m h0 h1 => ⟨U09T1.tableTol_lt_prev h0 h1, U09T2.tPlus_lt_prev h0⟩,
    ⟨ht1, by rw [ht1]; norm_num, by rw [ht1]; norm_num⟩,
    ⟨ht10, by rw [ht10]; norm_num, by rw [ht10]; norm_num⟩,
    ⟨hp1, by rw [hp1]; norm_num, by rw [hp1]; norm_num⟩,
    ⟨hp10, by rw [hp10]; norm_num, by rw [hp10]; norm_num⟩⟩

end U09Q
