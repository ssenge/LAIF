import Mathlib
import TupA
import TupB
import TupC1
import TupC2
import TupMain
import U09T1_Rows
/-!
# Theorem 1 of the tuple-sieving row, in the form of the statement

Main statements: `U09T1.theorem1` (both parts at the listed memory, time tolerance `1e-6`),
`U09T1.MinimalMemory4` (hypothesis), `U09T1.theorem1_part2_exact_table`.

Hypotheses (taken as arguments, never axioms):
* `TupMain.NestedSearchCost Ach`: the cost formula of the nested two-oracle search of [1], carried to
  `k - 1` levels.
* `MinimalMemory4`: the memory exponent of the 4-tuple configuration is the smallest one among all
  chains of four unit vectors that close, as in the k-sieve of [2].
-/
namespace U09T1
open TupMain

/-- HYPOTHESIS (result of [2], Table 2: minimal memory of the 4-tuple sieve). Among all chains of three
cosines `t1, t2, t3` in `(0, 1)` whose chain `s_{i+1} = s_i - x_{i+1}` closes (`‖s_4‖ ≤ 1`), the memory exponent
`-(p(t1) + p(t2) + p(t3))/3` is at least the one of the configuration `cos t_i = (1/4, 1/sqrt 6, sqrt (3/8))`. -/
def MinimalMemory4 : Prop :=
  ∀ t1 t2 t3 : ℝ, 0 < t1 → t1 < 1 → 0 < t2 → t2 < 1 → 0 < t3 → t3 < 1 →
    TupC2.chainOK 1 [t1, t2, t3] →
    TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ≤ TupB.memExp4 t1 t2 t3

/-- The value of the table at the listed memories, rounded as printed, plus the tolerance `1e-6` of the
six-decimal table. -/
noncomputable def tableTol (m : ℝ) : ℝ := TupMain.table m + eps1

/-! ## Rows of the table at memory exactly `m` -/

lemma row_ach {Ach : AchT} (hN : NestedSearchCost Ach) (hm : AchMono Ach) {k : ℕ} {M T : ℝ}
    (hr : RowArith1 k M T) {m : ℝ} (hMm : M ≤ m) : Ach k m (T + eps1) := by
  obtain ⟨L, m0, hk, hadm, hM, hT⟩ := hr
  have h := hN.2.1 m0 L hadm
  rw [hk] at h
  exact hm _ _ _ _ _ h (hM.trans hMm) hT

lemma tb1 {m : ℝ} (h : m < 0.165) : table m = 0.298236 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb2 {m : ℝ} (h0 : 0.165 ≤ m) (h : m < 0.1675) : table m = 0.296795 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb3 {m : ℝ} (h0 : 0.1675 ≤ m) (h : m < 0.17) : table m = 0.295680 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb4 {m : ℝ} (h0 : 0.17 ≤ m) (h : m < 0.1725) : table m = 0.294306 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb5 {m : ℝ} (h0 : 0.1725 ≤ m) (h : m < 0.175) : table m = 0.292926 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb6 {m : ℝ} (h0 : 0.175 ≤ m) (h : m < 0.1775) : table m = 0.292104 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb7 {m : ℝ} (h0 : 0.1775 ≤ m) (h : m < 0.18) : table m = 0.289559 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb8 {m : ℝ} (h0 : 0.18 ≤ m) (h : m < 0.1825) : table m = 0.288084 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb9 {m : ℝ} (h0 : 0.1825 ≤ m) (h : m < 0.1846) : table m = 0.287445 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)
lemma tb10 {m : ℝ} (h0 : 0.1846 ≤ m) : table m = 0.287305 := by
  unfold table; split_ifs <;> first | rfl | (exfalso; linarith)

/-- **Theorem 1.2 (heuristic), the table at the listed memory.** Assuming `NestedSearchCost`: for every
memory exponent `m` in `[0.1625, 0.1887)` there is `k` in `{4, 5, 6}` such that `k`-tuple sieving runs with
memory exponent `m` and time exponent `t(m) + 1e-6`, where `t(m)` is the table entry at the largest listed
memory not above `m`. -/
theorem theorem1_part2_exact_table (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k m (tableTol m) := by
  have e : eps1 = 1 / 10 ^ 6 := rfl
  unfold tableTol
  by_cases c1 : m < 0.165
  · refine ⟨6, by simp, ?_⟩
    rw [tb1 c1]; have := r1 h hm h0; convert this using 1; rw [e]; norm_num
  by_cases c2 : m < 0.1675
  · refine ⟨6, by simp, ?_⟩
    rw [tb2 (not_lt.1 c1) c2]; have := r2 h hm (not_lt.1 c1); convert this using 1; rw [e]; norm_num
  by_cases c3 : m < 0.17
  · refine ⟨6, by simp, ?_⟩
    rw [tb3 (not_lt.1 c2) c3]; have := r3 h hm (not_lt.1 c2); convert this using 1; rw [e]; norm_num
  by_cases c4 : m < 0.1725
  · refine ⟨5, by simp, ?_⟩
    rw [tb4 (not_lt.1 c3) c4]; have := r4 h hm (not_lt.1 c3); convert this using 1; rw [e]; norm_num
  by_cases c5 : m < 0.175
  · refine ⟨5, by simp, ?_⟩
    rw [tb5 (not_lt.1 c4) c5]; have := r5 h hm (not_lt.1 c4); convert this using 1; rw [e]; norm_num
  by_cases c6 : m < 0.1775
  · refine ⟨5, by simp, ?_⟩
    rw [tb6 (not_lt.1 c5) c6]; have := r6 h hm (not_lt.1 c5); convert this using 1; rw [e]; norm_num
  by_cases c7 : m < 0.18
  · refine ⟨4, by simp, ?_⟩
    rw [tb7 (not_lt.1 c6) c7]; have := r7 h hm (not_lt.1 c6); convert this using 1; rw [e]; norm_num
  by_cases c8 : m < 0.1825
  · exact ⟨4, by simp, by rw [tb8 (not_lt.1 c7) c8]; exact row_ach h hm row08_exact (not_lt.1 c7)⟩
  by_cases c9 : m < 0.1846
  · exact ⟨4, by simp, by rw [tb9 (not_lt.1 c8) c9]; exact row_ach h hm row09_exact (not_lt.1 c8)⟩
  · exact ⟨4, by simp, by rw [tb10 (not_lt.1 c9)]; exact row_ach h hm row10_exact (not_lt.1 c9)⟩

/-- The tolerance-adjusted table entry stays below the previous best `0.2989` of [2, Table 2]. -/
theorem tableTol_lt_prev {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) : tableTol m < 0.2989 := by
  have := table_lt_prev h0 h1
  have e : eps1 = 1 / 10 ^ 6 := rfl
  unfold table at this
  unfold tableTol table
  rw [e]
  split_ifs at this ⊢ <;> norm_num at this ⊢

/-- **Theorem 1 (heuristic).** In the cost model of `NestedSearchCost`:
1. the 4-tuple configuration `cos t_i = (1/4, 1/sqrt 6, sqrt (3/8))` has memory exponent in
   `(0.172368, 0.172370)`, which is the least memory exponent of any closing 4-chain (hypothesis
   `MinimalMemory4`), and 4-tuple sieving with this memory runs in time exponent `0.3044954`
   (the cost formula lies in `[0.3044949, 0.3044954]`);
2. for every memory exponent `m` in `[0.1625, 0.1887)`, `k`-tuple sieving with some `k` in `{4, 5, 6}` runs with
   memory exponent `m` and time exponent `t(m) + 1e-6`, which is below `0.2989`. -/
theorem theorem1 (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) (hmin : MinimalMemory4) :
    (((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
        TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
      (∀ t1 t2 t3 : ℝ, 0 < t1 → t1 < 1 → 0 < t2 → t2 < 1 → 0 < t3 → t3 < 1 →
        TupC2.chainOK 1 [t1, t2, t3] →
        TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ≤ TupB.memExp4 t1 t2 t3) ∧
      ((0.3044949 : ℝ) ≤ TupB.time4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) TupB.cfg4 ∧
        TupB.time4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) TupB.cfg4 ≤ 0.3044954) ∧
      Ach 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3044954) ∧
    (∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      (∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k m (tableTol m)) ∧ tableTol m < 0.2989) := by
  refine ⟨⟨TupB.memExp4_enclosure, hmin, TupB.time4_enclosure, ?_⟩, ?_⟩
  · have h1 := h.2.2 TupB.cfg4 TupB.valid4_main
    exact hm 4 _ _ _ _ h1 le_rfl TupB.time4_enclosure.2
  · intro m h0 h1
    exact ⟨theorem1_part2_exact_table Ach h hm h0 h1, tableTol_lt_prev h0 h1⟩

end U09T1
