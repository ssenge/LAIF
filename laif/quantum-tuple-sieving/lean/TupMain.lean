import Mathlib
import TupA
import TupB
import TupC1
import TupC2
/-! # Assembly of Theorem 1 (parts 1 and 2) and comparison with the previous best



Statements:
* `Ach k m t` : the sieve predicate "k-tuple sieving runs with memory exponent `m` and time exponent `t`".
* `AchMono Ach` : more memory and more time are allowed (padding the list, waiting).
* `NestedSearchCost Ach` : HYPOTHESIS (def : Prop, never an axiom). The algorithmic model and heuristics of
  Engelberts et al., arXiv:2510.08473 [1] (classical memory readable in superposition, nested two-oracle
  search with one random product code per level, [1, Sec. 2.3.3, 3.3, 4], Lemmas 2.7, 2.8, 3.16): every
  admissible configuration achieves the cost formula of README Section 2. It is the conjunction of the three
  renderings of this one model used by the proved modules (`TupB.NestedSearchCost4` for the `k = 4` case with
  records, `NestedSearchCostC1` for chains given as lists, `TupC2.NestedSearchCost`).
* `theorem1_part1` : memory exponent `m = 0.172369 +- 1e-6` (`0.172368 < m < 0.172370`) and time `0.3045`
  (the enclosure `0.3044949 <= t <= 0.3044954` of the cost formula is `theorem1_part1_formula`).
* `table` : the listed times of the table of README Section 3 for the memories `0.1625, ..., 0.1846`
  (the entry at the largest listed memory not above `m`).
* `theorem1_part2` : for every `m` in `[0.1625, 0.1887)` there are `k` in `{4,5,6}` and a time `t < 0.2989`
  with `Ach k m t`.
* `theorem1_part2_table` : the same with the table entry: `Ach k (m + 5e-6) (table m + 5e-6)`. The slack `5e-6`
  is the tolerance of the six-decimal table, the rows 0.18 and 0.1825 have configurations of memory
  `0.18000043` and `0.18250026`.
* `table_lt_prev` : `table m < 0.2989` on `[0.1625, 0.1887)`.
* `compare_part1` : `0.3045 < 0.3178` [2, Table 3]; `compare_part2` : `0.2989 < 0.2989 + ...` is the content
  of `table_lt_prev`; `compare_part1_formula` : the cost formula value at the 4-tuple configuration is
  below `0.3178`.
* Non-vacuity: `NestedSearchCost_content` (the hypotheses hold for a model and a model with `Ach = False`
  violates them), `theorem1_part1_needs_hypothesis`, `theorem1_part2_needs_hypothesis`, `k3_reproduces`
  (the formula gives `0.284551` of [1] at `k = 3`), `time4_bad_gt` (another `k = 4` configuration exceeds the bound).
-/
namespace TupMain

open TupC1

/-- Sieve predicate: `Ach k m t` says that `k`-tuple sieving runs with memory exponent `m` and time exponent
`t` (that is, `2^{md + o(d)}` memory and `2^{td + o(d)}` time). -/
abbrev AchT := ℕ → ℝ → ℝ → Prop

/-- Monotonicity of the sieve predicate: a sieve with memory exponent `m` and time exponent `t` is also a sieve
with a larger memory exponent and a larger time exponent. -/
def AchMono (Ach : AchT) : Prop :=
  ∀ k m m' t t', Ach k m t → m ≤ m' → t ≤ t' → Ach k m' t'

/-- Rendering of the cost-formula hypothesis for chains given as lists of cosines (the form of module TupC1):
every admissible configuration `(ts, cs)` of chain cosines and bucket cosines (levels admissible, chain
closes, at most one completion per prefix) gives a `(length ts + 1)`-tuple sieve with memory
`memExp ts` and time `timeK (memExp ts) ts cs`. -/
def NestedSearchCostC1 (Ach : AchT) : Prop :=
  ∀ ts cs : List ℝ, LevelsOK ts cs → ChainOK ts →
    CostRegime (memExp ts) (capList cs) (wlList ts cs) (waList ts cs) →
    Ach (ts.length + 1) (memExp ts) (timeK (memExp ts) ts cs)

/-- HYPOTHESIS (algorithm and heuristics of [1] = Engelberts, Chen, Gilani, van Hoof, Jeffery, de Wolf,
arXiv:2510.08473, Sections 2.3.3, 3.3, 4 with Lemmas 2.7, 2.8, 3.16, carried to `k - 1` nested levels as in
README Section 1; model of classical memory readable in superposition): the time of the nested two-oracle
search with one random product code per level equals the cost formula of README Section 2 for each
admissible configuration. The derivation of the formula from the algorithm is a Claim, not proved here. The
three conjuncts are the renderings of this one statement used by TupC1 (lists), TupC2 (lists of pairs) and TupB
(`k = 4`, records). -/
def NestedSearchCost (Ach : AchT) : Prop :=
  NestedSearchCostC1 Ach ∧ TupC2.NestedSearchCost Ach ∧ TupB.NestedSearchCost4 (Ach 4)

/-! ## Theorem 1, part 1 -/

/-- `RunsMono` for `k = 4` from `AchMono`. -/
lemma runsMono_of_achMono {Ach : AchT} (hm : AchMono Ach) : TupB.RunsMono (Ach 4) :=
  fun m t t' h htt => hm 4 m m t t' h le_rfl htt

/-- **Theorem 1.1 (heuristic).** Assuming `NestedSearchCost`: the minimal 4-tuple memory exponent is
`0.172369 +- 1e-6` and 4-tuple sieving with this memory runs in time exponent `0.3045`
(the cost formula gives `0.304495`, see `theorem1_part1_formula`). -/
theorem theorem1_part1 (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) :
    ((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
    Ach 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045 :=
  TupB.theorem1_part1 (Ach 4) h.2.2 (runsMono_of_achMono hm)

/-- Cost formula at the configuration of the written proof (arithmetic part of part 1, no hypothesis):
`0.3044949 <= t <= 0.3044954`. -/
theorem theorem1_part1_formula :
    (0.3044949 : ℝ) ≤ TupB.time4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) TupB.cfg4 ∧
      TupB.time4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) TupB.cfg4 ≤ 0.3044954 :=
  TupB.time4_enclosure

/-- Chain count: the expected number of chains of the 4-tuple configuration is `2^{md}`
(`4m + sum p(t_i) = m`). -/
theorem part1_chain_count :
    4 * TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 +
      (TupB.capExp TupB.ct1 + TupB.capExp TupB.ct2 + TupB.capExp TupB.ct3) =
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 :=
  TupB.chain_count _ _ _

/-! ## Comparison with the previous best, part 1 -/

/-- `0.3045 < 0.3178` [2, Table 3]: the time of part 1 is below the previous best at the minimal memory. -/
theorem compare_part1 : (0.3045 : ℝ) < 0.3178 := by norm_num

/-- The cost formula at the 4-tuple configuration is below `0.3178` [2, Table 3]. -/
theorem compare_part1_formula :
    TupB.time4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) TupB.cfg4 < 0.3178 :=
  TupB.time4_lt_previous

/-- Part 1 with the comparison: under the hypotheses the sieve at memory `0.172369 +- 1e-6` runs in time exponent
`0.3045`, strictly below the previous best `0.3178`. -/
theorem part1_beats_previous (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) :
    ∃ t : ℝ, t < 0.3178 ∧ Ach 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) t :=
  ⟨0.3045, compare_part1, (theorem1_part1 Ach h hm).2⟩

/-! ## Theorem 1, part 2: the table -/

/-- The table of README Section 3 for the memories `0.1625, ..., 0.1846` (`k` in `{6,6,6,5,5,5,4,4,4,4}`):
at memory exponent `m` the time `table m` of the largest listed memory not above `m` (for `m` in
`[0.1625, 0.1887)`; the rows with memory `>= 0.19` belong to `k = 3` and lie outside this range). -/
noncomputable def table (m : ℝ) : ℝ :=
  if m < 0.165 then 0.298236 else
  if m < 0.1675 then 0.296795 else
  if m < 0.17 then 0.295680 else
  if m < 0.1725 then 0.294306 else
  if m < 0.175 then 0.292926 else
  if m < 0.1775 then 0.292104 else
  if m < 0.18 then 0.289559 else
  if m < 0.1825 then 0.288084 else
  if m < 0.1846 then 0.287445 else 0.287305

/-- Tolerance of the six-decimal table. -/
noncomputable def tol : ℝ := 5 / 10 ^ 6

/-- `t(m) < 0.2989` on `[0.1625, 0.1887)`: the previous best `0.2989` [2, Table 2] is beaten at every memory of
the range. -/
theorem table_lt_prev {m : ℝ} (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) : table m < 0.2989 := by
  unfold table
  split_ifs <;> norm_num

/-- The table entries lie in `[0.2873, 0.2983)`, ranging from `0.2982` at `m = 0.1625` to `0.2873` at `m = 0.1846`
(README "Before and after"). -/
theorem table_endpoints : table 0.1625 = 0.298236 ∧ table 0.1846 = 0.287305 := by
  unfold table; norm_num

/-- A listed row of TupC1 gives a sieve at any larger memory and any larger time. -/
lemma c1_row {Ach : AchT} (h : NestedSearchCostC1 Ach) (hm : AchMono Ach) {M T : ℝ} {ts cs : List ℝ}
    (hr : RowCert M T ts cs) {m T' : ℝ} (hMm : M ≤ m) (hT : T ≤ T') : Ach (ts.length + 1) m T' :=
  hm _ _ _ _ _ (h ts cs hr.levels hr.chain hr.regime) (le_trans hr.mem hMm) (le_trans hr.time hT)

/-- A listed row of TupC2 gives a sieve with memory `m` at any memory `m >= M + 5e-6` and time `>= T + 5e-6`. -/
lemma c2_row {Ach : AchT} (hm : AchMono Ach) {k : ℕ} {M T : ℝ} (hr : TupC2.RowClaim Ach k M T)
    {m T' : ℝ} (hMm : M + tol ≤ m) (hT : T + tol ≤ T') : Ach k m T' := by
  obtain ⟨L, m0, _, _, hm0, ht0, hA⟩ := hr
  have e : TupC2.eps = tol := rfl
  exact hm _ _ _ _ _ hA (by rw [e] at hm0; linarith) (by rw [e] at ht0; linarith)

/- Row lemmas in the uniform form: a sieve with `k` tuples and the listed time. -/
section Rows
variable {Ach : AchT} (h : NestedSearchCost Ach) (hm : AchMono Ach)
include h hm

lemma r1 {m : ℝ} (hmm : 0.1625 ≤ m) : Ach 6 m (298237 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row1 (by norm_num; linarith) le_rfl
lemma r2 {m : ℝ} (hmm : 0.165 ≤ m) : Ach 6 m (296796 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row2 (by norm_num; linarith) le_rfl
lemma r3 {m : ℝ} (hmm : 0.1675 ≤ m) : Ach 6 m (295681 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row3 (by norm_num; linarith) le_rfl
lemma r4 {m : ℝ} (hmm : 0.17 ≤ m) : Ach 5 m (294307 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row4 (by norm_num; linarith) le_rfl
lemma r5 {m : ℝ} (hmm : 0.1725 ≤ m) : Ach 5 m (292927 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row5 (by norm_num; linarith) le_rfl
lemma r6 {m : ℝ} (hmm : 0.175 ≤ m) : Ach 5 m (292105 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row6 (by norm_num; linarith) le_rfl
lemma r7 {m : ℝ} (hmm : 0.1775 ≤ m) : Ach 4 m (289560 / 1000000 : ℝ) :=
  c1_row h.1 hm TupC1.row7 (by norm_num; linarith) le_rfl
lemma r8 {m : ℝ} (hmm : 0.18 + tol ≤ m) : Ach 4 m (0.288084 + tol) :=
  c2_row hm (TupC2.row08 h.2.1) hmm le_rfl
lemma r9 {m : ℝ} (hmm : 0.1825 + tol ≤ m) : Ach 4 m (0.287445 + tol) :=
  c2_row hm (TupC2.row09 h.2.1) hmm le_rfl
lemma r10 {m : ℝ} (hmm : 0.1846 + tol ≤ m) : Ach 4 m (0.287305 + tol) :=
  c2_row hm (TupC2.row10 h.2.1) hmm le_rfl

end Rows

/-- **Theorem 1.2 (heuristic), the bound `0.2989`.** Assuming `NestedSearchCost`: for every memory exponent
`m` in `[0.1625, 0.1887)` there are `k` in `{4, 5, 6}` and a time exponent `t < 0.2989` such that `k`-tuple
sieving runs with memory exponent `m` and time exponent `t`. -/
theorem theorem1_part2 (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ Ach k m t := by
  have e : tol = 5 / 10 ^ 6 := rfl
  by_cases c1 : m < 0.165
  · exact ⟨6, by simp, _, by norm_num, r1 h hm h0⟩
  by_cases c2 : m < 0.1675
  · exact ⟨6, by simp, _, by norm_num, r2 h hm (not_lt.1 c1)⟩
  by_cases c3 : m < 0.17
  · exact ⟨6, by simp, _, by norm_num, r3 h hm (not_lt.1 c2)⟩
  by_cases c4 : m < 0.1725
  · exact ⟨5, by simp, _, by norm_num, r4 h hm (not_lt.1 c3)⟩
  by_cases c5 : m < 0.175
  · exact ⟨5, by simp, _, by norm_num, r5 h hm (not_lt.1 c4)⟩
  by_cases c6 : m < 0.1775
  · exact ⟨5, by simp, _, by norm_num, r6 h hm (not_lt.1 c5)⟩
  by_cases c7 : m < 0.18 + tol
  · exact ⟨4, by simp, _, by norm_num, r7 h hm (not_lt.1 c6)⟩
  by_cases c8 : m < 0.1825 + tol
  · exact ⟨4, by simp, _, by rw [e]; norm_num, r8 h hm (not_lt.1 c7)⟩
  by_cases c9 : m < 0.1846 + tol
  · exact ⟨4, by simp, _, by rw [e]; norm_num, r9 h hm (not_lt.1 c8)⟩
  · exact ⟨4, by simp, _, by rw [e]; norm_num, r10 h hm (not_lt.1 c9)⟩

/-- **Theorem 1.2 (heuristic), the table.** Assuming `NestedSearchCost`: for every `m` in `[0.1625, 0.1887)` there
is `k` in `{4, 5, 6}` such that `k`-tuple sieving runs with memory exponent `m + 5e-6` and time exponent
`table m + 5e-6` (the tolerance of the six-decimal table). -/
theorem theorem1_part2_table (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ Ach k (m + tol) (table m + tol) := by
  have e : tol = 5 / 10 ^ 6 := rfl
  have tp : (0 : ℝ) < tol := by rw [e]; norm_num
  have mono' : ∀ k (m1 t1 : ℝ), Ach k m1 t1 → m1 ≤ m + tol → t1 ≤ table m + tol → Ach k (m + tol) (table m + tol) :=
    fun k m1 t1 hA hmm htt => hm _ _ _ _ _ hA hmm htt
  by_cases c1 : m < 0.165
  · exact ⟨6, by simp, mono' _ _ _ (r1 h hm h0) (by linarith)
      (by unfold table; rw [if_pos c1] <;> (rw [e]; norm_num))⟩
  by_cases c2 : m < 0.1675
  · exact ⟨6, by simp, mono' _ _ _ (r2 h hm (not_lt.1 c1)) (by linarith)
      (by unfold table; rw [if_neg c1, if_pos c2] <;> (rw [e]; norm_num))⟩
  by_cases c3 : m < 0.17
  · exact ⟨6, by simp, mono' _ _ _ (r3 h hm (not_lt.1 c2)) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_pos c3] <;> (rw [e]; norm_num))⟩
  by_cases c4 : m < 0.1725
  · exact ⟨5, by simp, mono' _ _ _ (r4 h hm (not_lt.1 c3)) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4] <;> (rw [e]; norm_num))⟩
  by_cases c5 : m < 0.175
  · exact ⟨5, by simp, mono' _ _ _ (r5 h hm (not_lt.1 c4)) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5] <;> (rw [e]; norm_num))⟩
  by_cases c6 : m < 0.1775
  · exact ⟨5, by simp, mono' _ _ _ (r6 h hm (not_lt.1 c5)) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6] <;> (rw [e]; norm_num))⟩
  by_cases c7 : m < 0.18
  · exact ⟨4, by simp, mono' _ _ _ (r7 h hm (not_lt.1 c6)) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos c7] <;> (rw [e]; norm_num))⟩
  by_cases c8 : m < 0.1825
  · exact ⟨4, by simp, mono' _ _ _ (r8 h hm (m := m + tol) (by linarith [not_lt.1 c7])) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_pos c8] <;> (rw [e]; norm_num))⟩
  by_cases c9 : m < 0.1846
  · exact ⟨4, by simp, mono' _ _ _ (r9 h hm (m := m + tol) (by linarith [not_lt.1 c8])) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_pos c9] <;> (rw [e]; norm_num))⟩
  · exact ⟨4, by simp, mono' _ _ _ (r10 h hm (m := m + tol) (by linarith [not_lt.1 c9])) (by linarith)
      (by unfold table; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9] <;> (rw [e]; norm_num))⟩

/-- Comparison, part 2: at every memory of the range, the table time is below the previous best `0.2989` of
[2, Table 2] and the sieve of part 2 runs in a time below it. -/
theorem compare_part2 (Ach : AchT) (h : NestedSearchCost Ach) (hm : AchMono Ach) {m : ℝ}
    (h0 : 0.1625 ≤ m) (h1 : m < 0.1887) :
    table m < 0.2989 ∧ ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ Ach k m t :=
  ⟨table_lt_prev h0 h1, theorem1_part2 Ach h hm h0 h1⟩

/-! ## Non-vacuity -/

/-- The canonical sieve predicate: `Ach k m t` iff some admissible configuration of any of the three
renderings has memory at most `m`, time at most `t`, and `k` tuples. -/
def canon (k : ℕ) (m t : ℝ) : Prop :=
  ∃ m0 t0 : ℝ, m0 ≤ m ∧ t0 ≤ t ∧
    ((∃ ts cs : List ℝ, LevelsOK ts cs ∧ ChainOK ts ∧
        CostRegime (memExp ts) (capList cs) (wlList ts cs) (waList ts cs) ∧
        k = ts.length + 1 ∧ m0 = memExp ts ∧ t0 = timeK (memExp ts) ts cs) ∨
      (∃ L : List (ℝ × ℝ), k = L.length + 1 ∧ TupC2.Admissible m0 L ∧ t0 = TupC2.sieveTime m0 L) ∨
      (k = 4 ∧ ∃ C : TupB.Cfg4, TupB.Valid4 (TupB.memExp4 C.t1 C.t2 C.t3) C ∧
        m0 = TupB.memExp4 C.t1 C.t2 C.t3 ∧ t0 = TupB.time4 (TupB.memExp4 C.t1 C.t2 C.t3) C))

lemma canon_mono : AchMono canon := by
  rintro k m m' t t' ⟨m0, t0, hm0, ht0, hc⟩ hmm htt
  exact ⟨m0, t0, le_trans hm0 hmm, le_trans ht0 htt, hc⟩

/-- The hypothesis `NestedSearchCost` is satisfiable (by the canonical model, which is monotone), and it is not
trivially true: it fails for the empty model `Ach = False`, because the configuration of part 1 is admissible. -/
theorem NestedSearchCost_content :
    (NestedSearchCost canon ∧ AchMono canon) ∧ ¬ NestedSearchCost (fun _ _ _ => False) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, canon_mono⟩, ?_⟩
  · intro ts cs hl hc hr
    exact ⟨_, _, le_rfl, le_rfl, Or.inl ⟨ts, cs, hl, hc, hr, rfl, rfl, rfl⟩⟩
  · intro m L hL
    exact ⟨m, _, le_rfl, le_rfl, Or.inr (Or.inl ⟨L, rfl, hL, rfl⟩)⟩
  · intro C hC
    exact ⟨_, _, le_rfl, le_rfl, Or.inr (Or.inr ⟨rfl, C, hC, rfl, rfl⟩)⟩
  · intro h
    exact (TupB.NestedSearchCost4_content).2 h.2.2

/-- Without the hypothesis, part 1 fails: for the empty model the conclusion is false. -/
theorem theorem1_part1_needs_hypothesis :
    ∃ Ach : AchT, AchMono Ach ∧ ¬ Ach 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045 :=
  ⟨fun _ _ _ => False, fun _ _ _ _ _ h _ _ => h, fun h => h⟩

/-- Without the hypothesis, part 2 fails: for the empty model no memory of the range has a sieve. -/
theorem theorem1_part2_needs_hypothesis :
    ∃ Ach : AchT, AchMono Ach ∧ ¬ ∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ Ach k m t := by
  refine ⟨fun _ _ _ => False, fun _ _ _ _ _ h _ _ => h, fun hall => ?_⟩
  obtain ⟨_, _, _, _, h⟩ := hall 0.17 (by norm_num) (by norm_num)
  exact h

/-- The conclusions of both parts hold for the canonical model, as instances of the theorems. -/
theorem theorems_instance :
    (((0.172368 : ℝ) < TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 ∧
      TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3 < 0.172370) ∧
      canon 4 (TupB.memExp4 TupB.ct1 TupB.ct2 TupB.ct3) 0.3045) ∧ (∀ m : ℝ, 0.1625 ≤ m → m < 0.1887 →
      ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ ∃ t : ℝ, t < 0.2989 ∧ canon k m t) :=
  ⟨theorem1_part1 canon NestedSearchCost_content.1.1 canon_mono,
   fun _ h0 h1 => theorem1_part2 canon NestedSearchCost_content.1.1 canon_mono h0 h1⟩

/-- Formula check at `k = 3`: the same cost formula gives the exponent `0.284551` of [1] (to the sixth decimal),
so it is not trivially small. -/
theorem k3_reproduces :
    (0.2845506 : ℝ) ≤ TupB.time3 (TupB.memExp3 TupB.ct31 TupB.ct32) TupB.cfg3 ∧
      TupB.time3 (TupB.memExp3 TupB.ct31 TupB.ct32) TupB.cfg3 ≤ 0.2845510 :=
  TupB.time3_reproduces

/-- Formula check at `k = 3` in the general-`k` form of TupA: `0.28455 <= t <= 0.284552`. -/
theorem k3_reproduces_general :
    0.28455 ≤ TupA.timeExp 3 (TupA.memExp TupA.ts3 2) TupA.ts3 TupA.as3 ∧
      TupA.timeExp 3 (TupA.memExp TupA.ts3 2) TupA.ts3 TupA.as3 ≤ 0.284552 :=
  TupA.time_k3_content

/-- A worse `k = 4` configuration does exceed the bound `0.3045` (the formula is not trivially below it). -/
theorem time4_bad_gt : (0.3045 : ℝ) < TupA.timeExp 4 (3 / 10) TupA.ts4 TupA.as4 :=
  TupA.time_k4_content_fail

end TupMain

#print axioms TupMain.theorem1_part1
#print axioms TupMain.theorem1_part1_formula
#print axioms TupMain.part1_beats_previous
#print axioms TupMain.table_lt_prev
#print axioms TupMain.theorem1_part2
#print axioms TupMain.theorem1_part2_table
#print axioms TupMain.compare_part2
#print axioms TupMain.NestedSearchCost_content
#print axioms TupMain.theorem1_part1_needs_hypothesis
#print axioms TupMain.theorem1_part2_needs_hypothesis
#print axioms TupMain.theorems_instance
#print axioms TupMain.k3_reproduces
#print axioms TupMain.k3_reproduces_general
#print axioms TupMain.time4_bad_gt
