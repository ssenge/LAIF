import VCKernel.Search
import VCKernel.Bound
import VCKernel.Classic

/-!
# Vertex cover with a parameter: the algorithm and its analysis

The query program `algo c k` follows the six steps of the written proof; `algo_safe` is the failure
analysis (weighted union bound) and `algo_cost` the worst-case cost analysis.
-/

namespace VCKernel

open QueryModel QueryModel.Prog
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

/-- The output is wrong: a returned set is not a vertex cover of size at most `k`, or `none` is returned
while a vertex cover of size at most `k` exists. -/
def Wrong (adj : V → V → Prop) (k : ℕ) : Option (Finset V) → Prop
  | some S => ¬ (Cov adj S ∧ S.card ≤ k)
  | none => ∃ S, Cov adj S ∧ S.card ≤ k

/-- `S` covers the pairs in `E`. -/
def CovE (E : Finset (V × V)) (S : Finset V) : Prop := ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S

/-- A minimum cover of the pairs in `E` among subsets of `Vh` (computed without queries). -/
noncomputable def minCov (Vh : Finset V) (E : Finset (V × V)) : Finset V :=
  if h : ∃ S, S ⊆ Vh ∧ CovE E S ∧ ∀ S', S' ⊆ Vh → CovE E S' → S.card ≤ S'.card then h.choose else ∅

theorem minCov_spec {Vh : Finset V} {E : Finset (V × V)} (h : ∃ S, S ⊆ Vh ∧ CovE E S) :
    minCov Vh E ⊆ Vh ∧ CovE E (minCov Vh E) ∧
      ∀ S', S' ⊆ Vh → CovE E S' → (minCov Vh E).card ≤ S'.card := by
  have hex : ∃ S, S ⊆ Vh ∧ CovE E S ∧ ∀ S', S' ⊆ Vh → CovE E S' → S.card ≤ S'.card := by
    obtain ⟨S₀, h1, h2⟩ := h
    have hne : ((Vh.powerset).filter (CovE E)).Nonempty := ⟨S₀, by simp [h1, h2]⟩
    obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS hmin
    exact ⟨S, hS.1, hS.2, fun S' h1' h2' => hmin S' ⟨h1', h2'⟩⟩
  unfold minCov
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The pairs of distinct vertices of `Vh`. -/
noncomputable def pairsList (Vh : Finset V) : List (V × V) :=
  (Vh ×ˢ Vh).toList.filter (fun e => e.1 ≠ e.2)

theorem pairsList_length (Vh : Finset V) : (pairsList Vh).length ≤ Vh.card * Vh.card := by
  unfold pairsList
  refine (List.length_filter_le _ _).trans ?_
  simp [Finset.card_product]

/-- Step 6: output of the kernel step. -/
noncomputable def finalOut (k : ℕ) (V1 Vh : Finset V) (E : Finset (V × V)) : Option (Finset V) :=
  if (minCov Vh E).card ≤ k - V1.card then some (V1 ∪ minCov Vh E) else none

/-- Steps 5 and 6: reject, or read the kernel and output. -/
noncomputable def tailProg (k : ℕ) (M : Finset (V × V)) (Z : Finset V) : QProg V (Option (Finset V)) :=
  if k < (V1 (cz M Z)).card ∨ 2 * (k - (V1 (cz M Z)).card) < (Vh (cz M Z)).card then Prog.pure none
  else (readPairs (pairsList (Vh (cz M Z))) ∅).bind fun E =>
    Prog.pure (finalOut k (V1 (cz M Z)) (Vh (cz M Z)) E)

/-- The algorithm of Theorem 1. `c` is the constant of the cited bounds (it enters only the accounting
of the cost of the find-all calls). Failure parameter `m = 120 k + 1`. -/
noncomputable def algo (c k : ℕ) : QProg V (Option (Finset V)) :=
  Prog.query (Query.kMatch (2 * k + 1)) fun r1 =>
    if 2 * k + 1 ≤ (r1 : Finset (V × V)).card then Prog.pure none else
    Prog.query (Query.maxMatch (2 * k)) fun M =>
      if 2 * k < (M : Finset (V × V)).card then Prog.pure none else
      (phase1 (Finset.univ \ lm M) (120 * k + 1) (rm M).toList ∅).bind fun Z1 =>
        (bfs c M (120 * k + 1) M.card Z1 (Z1.toList.map (ptn M))).bind fun Z =>
          tailProg k M Z

/-! ## The pure correctness argument for steps 5 and 6 -/

theorem ZGood_of_post {adj : V → V → Prop} (hsymm : ∀ v w, adj v w → adj w v) {M : Finset (V × V)}
    {Z₁ Z : Finset V} (h1 : ∀ w, w ∈ Z₁ ↔ w ∈ rm M ∧ ∃ v, v ∉ lm M ∧ adj w v)
    (hP : BPost adj M Z₁ Z) : ZGood adj M Z := by
  have hbase : ∀ w ∈ rm M, (∃ v, v ∉ lm M ∧ adj v w) → w ∈ Z₁ := by
    intro w hw ⟨v, hv, hvw⟩
    exact (h1 w).2 ⟨hw, v, hv, hsymm _ _ hvw⟩
  refine ⟨hP.sub, fun w hw h => hP.base (hbase w hw h), hP.closed, ?_⟩
  intro S hS1 hS2
  refine hP.least S ?_ hS2
  intro w hw
  obtain ⟨hwr, v, hv, hvw⟩ := (h1 w).1 hw
  exact hS1 w hwr ⟨v, hv, hsymm _ _ hvw⟩

theorem tail_safe (hNT : NemhauserTrotter V) (hK : Konig V) {adj : V → V → Prop}
    (hsymm : ∀ v w, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v) {M : Finset (V × V)}
    (hM : IsMatch adj M) (hmax : ∀ M', IsMatch adj M' → M'.card ≤ M.card) {Z : Finset V}
    (hZ : ZGood adj M Z) (k : ℕ) :
    SafeW (good adj) qδ (fun out => ¬ Wrong adj k out) (tailProg k M Z) 0 := by
  have hC := cover_H hK hM hmax hZ
  obtain ⟨hle, hfeas, hopt⟩ := cz_opt hsymm hM hZ.sub hC
  unfold tailProg
  split_ifs with hg
  · refine SafeW.pure _ ?_ _
    rintro ⟨S₀, hS₀, hk⟩
    obtain ⟨h1, T, hTsub, hTcov, hT⟩ := kernel_complete hNT hsymm hirr hle hfeas hopt hS₀ hk
    have := half_le hle hfeas hopt hTcov
    omega
  · have hg' : (V1 (cz M Z)).card ≤ k ∧ (Vh (cz M Z)).card ≤ 2 * (k - (V1 (cz M Z)).card) := by
      push_neg at hg; omega
    have hex : ∃ S, S ⊆ Vh (cz M Z) ∧ CovE ((pairsList (Vh (cz M Z))).toFinset.filter
        (fun e => adj e.1 e.2)) S := by
      refine ⟨Vh (cz M Z), subset_rfl, ?_⟩
      intro e he
      have := (Finset.mem_filter.1 he).1
      unfold pairsList at this
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_product] at this
      exact Or.inl this.1.1
    have hrp := readPairs_safe adj (pairsList (Vh (cz M Z))) ∅
    refine (SafeW.bind (b₂ := 0) hrp ?_).mono (by simp)
    intro E hE
    simp only [Finset.empty_union] at hE
    subst hE
    refine SafeW.pure _ ?_ _
    obtain ⟨hs1, hs2, hs3⟩ := minCov_spec hex
    unfold finalOut
    split_ifs with hs
    · intro hw
      apply hw
      refine ⟨cover_out hsymm hC (T := minCov (Vh (cz M Z)) _) ?_, ?_⟩
      · intro v w hvw hv hw'
        have hne : v ≠ w := by rintro rfl; exact hirr v hvw
        have hmem : (v, w) ∈ (pairsList (Vh (cz M Z))).toFinset.filter (fun e => adj e.1 e.2) := by
          refine Finset.mem_filter.2 ⟨?_, hvw⟩
          unfold pairsList
          simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_product]
          exact ⟨⟨hv, hw'⟩, by simpa using hne⟩
        exact hs2 _ hmem
      · exact (Finset.card_union_le _ _).trans (by omega)
    · rintro ⟨S₀, hS₀, hk⟩
      obtain ⟨h1, T, hTsub, hTcov, hT⟩ := kernel_complete hNT hsymm hirr hle hfeas hopt hS₀ hk
      have hTE : CovE ((pairsList (Vh (cz M Z))).toFinset.filter (fun e => adj e.1 e.2)) T := by
        intro e he
        obtain ⟨hl, hadj⟩ := Finset.mem_filter.1 he
        unfold pairsList at hl
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_product] at hl
        exact hTcov _ _ hadj hl.1.1 hl.1.2
      have := hs3 T hTsub hTE
      omega


/-! ## Failure analysis of the whole program -/

theorem W_le (k : ℕ) : ((2 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 / 60 := by
  have hm : ((120 * k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hmt : ((120 * k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc ((2 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ * 60
      = ((120 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        push_cast; ring
    _ ≤ ((120 * k + 1 : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        gcongr; push_cast; exact le_self_add
    _ = 1 := ENNReal.mul_inv_cancel hm hmt

theorem total_le (W : ℝ≥0∞) (h : W ≤ 1 / 60) : 1 / 10 + (1 / 10 + (W + W)) ≤ 1 / 3 := by
  calc 1 / 10 + (1 / 10 + (W + W)) ≤ 1 / 10 + (1 / 10 + (1 / 60 + 1 / 60)) := by gcongr
    _ ≤ 1 / 3 := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp [ENNReal.toReal_add]; norm_num

theorem algo_safe (hNT : NemhauserTrotter V) (hK : Konig V) {adj : V → V → Prop}
    (hsymm : ∀ v w, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v) (c k : ℕ) :
    SafeW (good adj) qδ (fun out => ¬ Wrong adj k out) (algo c k)
      (1 / 10 + (1 / 10 + (((2 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
        ((2 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹))) := by
  set W : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ with hW
  have hWn : ∀ n : ℕ, n ≤ 2 * k → (n : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ W := by
    intro n hn
    rw [hW]
    gcongr
  unfold algo
  refine SafeW.query (Query.kMatch (2 * k + 1)) _ _ (1 / 10 + (W + W)) (by simp only [qδ]; exact le_rfl) ?_
  intro r1 hr1
  obtain ⟨hr1m, hr1c⟩ := hr1
  split_ifs with h1
  · refine SafeW.pure _ ?_ _
    rintro ⟨S, hS, hSk⟩
    have := card_le_two_mul hr1m hS
    omega
  · have hbound : ∀ M', IsMatch adj M' → M'.card ≤ 2 * k := by
      intro M' hM'
      by_contra hlt
      push_neg at hlt
      exact h1 (hr1c ⟨M', hM', hlt⟩)
    refine SafeW.query (Query.maxMatch (2 * k)) _ _ (W + W) (by simp only [qδ]; exact le_rfl) ?_
    intro M hM
    obtain ⟨hMm, hMc⟩ := hM
    have hmax := hMc hbound
    have hMk := hbound M hMm
    split_ifs with h2
    · omega
    · have p1 := phase1_safe adj (Finset.univ \ lm M) (120 * k + 1) (rm M).toList ∅
      have hlen : ((rm M).toList.length : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ W := by
        apply hWn
        rw [Finset.length_toList]
        exact (Finset.card_image_le).trans hMk
      refine (SafeW.bind (b₂ := W) (p1.mono hlen) ?_)
      intro Z1 hZ1
      have h1' : ∀ w, w ∈ Z1 ↔ w ∈ rm M ∧ ∃ v, v ∉ lm M ∧ adj w v := by
        intro w
        rw [hZ1]
        simp [Finset.mem_filter]
      have hinv : BInv adj M Z1 M.card Z1 (Z1.toList.map (ptn M)) := by
        have hsub : Z1 ⊆ rm M := fun w hw => ((h1' w).1 hw).1
        refine ⟨hsub, subset_rfl, ?_, ?_, ?_, fun S hS _ => hS⟩
        · intro w hw
          exact Or.inl (List.mem_map.2 ⟨w, Finset.mem_toList.2 hw, rfl⟩)
        · intro u hu
          obtain ⟨w, hw, hp⟩ := List.mem_map.1 hu
          exact ⟨w, Finset.mem_toList.1 hw, hp⟩
        · rw [List.length_map, Finset.length_toList]
          have := Finset.card_sdiff_add_card_eq_card hsub
          have h3 : (rm M).card ≤ M.card := Finset.card_image_le
          omega
      have hb := bfs_safe adj c M (120 * k + 1) Z1 M.card Z1 _ hinv
      have hbw : (M.card : ℝ≥0∞) * ((120 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ W := hWn _ hMk
      refine ((SafeW.bind (b₂ := 0) (hb.mono hbw) ?_).mono (by simp))
      intro Z hZ
      exact tail_safe hNT hK hsymm hirr hMm hmax (ZGood_of_post hsymm h1' hZ) k


/-! ## Cost analysis of the whole program -/

theorem tail_cost (c n k : ℕ) (M : Finset (V × V)) (Z : Finset V) :
    CostLE (qcost c n) (tailProg k M Z) ((2 * k) * (2 * k)) := by
  unfold tailProg
  split_ifs with hg
  · exact CostLE.pure _ _
  · have hg' : (Vh (cz M Z)).card ≤ 2 * k := by
      push_neg at hg; omega
    have h1 := (readPairs_cost (V := V) c n (pairsList (Vh (cz M Z))) ∅)
    have h2 := CostLE.bind (f := fun E => (Prog.pure (finalOut k (V1 (cz M Z)) (Vh (cz M Z)) E) : QProg V _))
      h1 (fun a => CostLE.pure _ 0)
    refine CostLE.mono _ h2 ?_
    have := pairsList_length (Vh (cz M Z))
    have h3 : (Vh (cz M Z)).card * (Vh (cz M Z)).card ≤ (2 * k) * (2 * k) := Nat.mul_le_mul hg' hg'
    omega

theorem algo_cost (c k : ℕ) :
    CostLE (qcost (V := V) c (Fintype.card V)) (algo c k) (costBound c (Fintype.card V) k) := by
  unfold algo costBound
  set n := Fintype.card V with hn
  refine CostLE.query _ _ _ (by simp only [qcost]; exact Nat.le_add_right _ _) ?_
  intro r1
  simp only [qcost]
  rw [Nat.add_sub_cancel_left]
  split_ifs with h1
  · exact CostLE.pure _ _
  · refine CostLE.query _ _ _ (by simp only [qcost]; exact Nat.le_add_right _ _) ?_
    intro M
    simp only [qcost]
    rw [Nat.add_sub_cancel_left]
    split_ifs with h2
    · exact CostLE.pure _ _
    · have hMk : M.card ≤ 2 * k := by omega
      have hrm : (rm M).card ≤ 2 * k := (Finset.card_image_le).trans hMk
      refine CostLE.bind (CostLE.mono _ (phase1_cost c n _ (120 * k + 1) (rm M).toList ∅) ?_) ?_
      · rw [Finset.length_toList]
        have hU : (Finset.univ \ lm M).card ≤ n := by
          calc _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card Finset.sdiff_subset
            _ = n := by simp [hn]
        have := Nat.sqrt_le_sqrt hU
        have h3 : c * (Nat.sqrt (Finset.univ \ lm M).card + 1) * (Nat.log 2 (120 * k + 1) + 1) ≤
            c * (Nat.sqrt n + 1) * (Nat.log 2 (120 * k + 1) + 1) := by gcongr
        exact Nat.mul_le_mul hrm h3
      · intro Z1
        refine CostLE.bind (CostLE.mono _ (bfs_cost c n (120 * k + 1) (2 * k) M hrm M.card Z1 _) ?_) ?_
        · have h4 : (rm M \ Z1).card ≤ 2 * k := (Finset.card_le_card Finset.sdiff_subset).trans hrm
          have := Nat.mul_le_mul_left (c * (Nat.sqrt (2 * k) + 1) * (Nat.log 2 (120 * k + 1) + 1)) hMk
          have := Nat.mul_le_mul_left (c * (Nat.sqrt (2 * k) + 1) * (Nat.log 2 (120 * k + 1) + 1)) h4
          omega
        · intro Z
          exact tail_cost c n k M Z

/-! ## Theorem 1 -/

/-- **Theorem 1** (vertex cover with a parameter, adjacency matrix model). For every symmetric irreflexive
adjacency relation on the finite vertex type `V` (`n = |V|`) and every `k`, the query program `algo c k`
(adjacency queries and calls to the cited primitives, answered by any laws meeting their specifications)

* is wrong (returns a set that is not a vertex cover of size at most `k`, or `none` although such a cover
  exists) with probability at most `1/3`;
* costs at most `costBound c n k` queries on every run (worst case over all answers, with the cost of the
  find-all calls charged at the number of accepted elements, see `qcost`), and
  `costBound c n k ≤ 143 c (√k n + k²)` for `c, n, k ≥ 1`, where `c ≥ 1` is the constant hidden in the
  cited `O(.)` bounds.

Hypotheses: the specifications of the cited primitives (`AdjSpec`, `KMatchSpec`, `MaxMatchSpec`,
`SearchSpec`, `FindAllSpec`), the Nemhauser-Trotter theorem and Konig's theorem. -/
theorem vertex_cover_kernel_queries (hNT : NemhauserTrotter V) (hK : Konig V) {adj : V → V → Prop}
    (hsymm : ∀ v w, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v)
    (ans : (q : Query V) → PMF (Ans V q)) (h1 : AdjSpec adj ans) (h2 : KMatchSpec adj ans)
    (h3 : MaxMatchSpec adj ans) (h4 : SearchSpec adj ans) (h5 : FindAllSpec adj ans) (c k : ℕ) :
    (eval ans (qcost c (Fintype.card V)) (algo c k)).toOuterMeasure {x | Wrong adj k x.1} ≤ 1 / 3 ∧
    CostLE (qcost (V := V) c (Fintype.card V)) (algo c k) (costBound c (Fintype.card V) k) ∧
    (1 ≤ c → 1 ≤ Fintype.card V → 1 ≤ k →
      (costBound c (Fintype.card V) k : ℝ) ≤
        143 * c * (Real.sqrt k * (Fintype.card V : ℝ) + (k : ℝ) ^ 2)) := by
  refine ⟨?_, algo_cost c k, fun hc hn hk => costBound_le c _ k hc hn hk⟩
  have hs := SafeW.fail_le (cost := qcost c (Fintype.card V)) ans (wgood h1 h2 h3 h4 h5)
    (algo_safe hNT hK hsymm hirr c k)
  simp only [not_not] at hs
  exact hs.trans (total_le _ (W_le k))

/-- **Theorem 1**, with the Nemhauser-Trotter theorem and Konig's theorem proved (`nt_true`, `konig_true`):
the only hypotheses are the specifications of the cited primitives. -/
theorem vertex_cover_queries {adj : V → V → Prop}
    (hsymm : ∀ v w, adj v w → adj w v) (hirr : ∀ v, ¬ adj v v)
    (ans : (q : Query V) → PMF (Ans V q)) (h1 : AdjSpec adj ans) (h2 : KMatchSpec adj ans)
    (h3 : MaxMatchSpec adj ans) (h4 : SearchSpec adj ans) (h5 : FindAllSpec adj ans) (c k : ℕ) :
    (eval ans (qcost c (Fintype.card V)) (algo c k)).toOuterMeasure {x | Wrong adj k x.1} ≤ 1 / 3 ∧
    CostLE (qcost (V := V) c (Fintype.card V)) (algo c k) (costBound c (Fintype.card V) k) ∧
    (1 ≤ c → 1 ≤ Fintype.card V → 1 ≤ k →
      (costBound c (Fintype.card V) k : ℝ) ≤
        143 * c * (Real.sqrt k * (Fintype.card V : ℝ) + (k : ℝ) ^ 2)) :=
  vertex_cover_kernel_queries nt_true konig_true hsymm hirr ans h1 h2 h3 h4 h5 c k

end VCKernel
