import WildQuery.Block

/-!
# Theorem 1 of the README: the algorithm for a known pattern with wildcards

The program `topProg` searches over the `K = ⌊(n - m)/w⌋ + 1` blocks with the search [4] whose tests are the block
decisions `blockProg`, and then reruns the decision of the block found. It sees the text only through the answers of
the primitives (`Q1`) and of the search (`SearchQ`), whose specifications are the hypotheses `Spec1` and `SearchSpec`.
-/

namespace WildQuery

open QueryModel QueryModel.Prog KnownPattern
open scoped ENNReal

open Classical

variable {α : Type} [Inhabited α]

/-- Union bound for one query followed by continuations that fail with probability at most `e` on good answers. -/
theorem fail_query_le {Q : Type} {R : Q → Type} {β : Type} (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (q : Q) (k : R q → Prog Q R β) (Pt : β → Prop) (good : R q → Prop) (e1 e2 : ℝ≥0∞)
    (hq : (ans q).toOuterMeasure {r | ¬ good r} ≤ e1)
    (hk : ∀ r, good r → (eval ans cost (k r)).toOuterMeasure {y | ¬ Pt y.1} ≤ e2) :
    (eval ans cost (Prog.query q k)).toOuterMeasure {y | ¬ Pt y.1} ≤ e1 + e2 := by
  classical
  rw [eval, PMF.toOuterMeasure_bind_apply]
  have hsplit : ∀ r, ((eval ans cost (k r)).map fun y => (y.1, y.2 + cost q)).toOuterMeasure
      {y | ¬ Pt y.1} ≤ (if good r then e2 else 1) := by
    intro r
    rw [PMF.toOuterMeasure_map_apply]
    split_ifs with hg
    · simpa [Set.preimage] using hk r hg
    · calc _ ≤ (eval ans cost (k r)).toOuterMeasure Set.univ :=
            PMF.toOuterMeasure_mono _ (by simp)
        _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  calc ∑' r, ans q r * ((eval ans cost (k r)).map fun y => (y.1, y.2 + cost q)).toOuterMeasure
        {y | ¬ Pt y.1}
      ≤ ∑' r, ans q r * (if good r then e2 else 1) :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
    _ ≤ ∑' r, (ans q r * e2 + ans q r * Set.indicator {r | ¬ good r} 1 r) := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hg : good r <;> simp [hg]
    _ = e2 + (ans q).toOuterMeasure {r | ¬ good r} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
        congr 1
        refine tsum_congr fun r => ?_
        by_cases hg : good r <;> simp [hg, Set.indicator]
    _ ≤ e2 + e1 := by gcongr
    _ = e1 + e2 := add_comm _ _

/-- The cost bound of one block decision. -/
noncomputable def blockT (C : ℕ) (P : ℕ → Option α) (m : ℕ) : ℕ :=
  4 * (C * sq m) + C * sq (2 * (wildCount P m + 1)) * sq m

/-- The number of blocks. -/
def numBlocks (m n ℓ : ℕ) : ℕ := (n - m) / wBlk ℓ + 1

/-- The continuation of the search: run the decision of the block found again, to read off the start. -/
noncomputable def topK (P : ℕ → Option α) (m n o ℓ : ℕ) :
    Option (Fin (numBlocks m n ℓ)) → Prog (Q2 α) R2 (Option ℕ)
  | none => .pure none
  | some i => Prog.lift (blockProg P m n o ℓ (i.val * wBlk ℓ))

/-- The program of Theorem 1: a search over the blocks, then the decision of the block found. -/
noncomputable def topProg (C : ℕ) (P : ℕ → Option α) (m n o ℓ : ℕ) : Prog (Q2 α) R2 (Option ℕ) :=
  Prog.query (Sum.inr ⟨numBlocks m n ℓ, blockT C P m,
      fun i => blockProg P m n o ℓ (i.val * wBlk ℓ)⟩) (topK P m n o ℓ)

/-- The output of the algorithm is correct: a start returned is an occurrence in `[0, n - m]`, and `none` is returned
only if there is no occurrence. -/
def Correct (x : ℕ → α) (P : ℕ → Option α) (m n : ℕ) (out : Option ℕ) : Prop :=
  (∀ t, out = some t → t + m ≤ n ∧ WOcc x P m t) ∧ (out = none → ∀ t, t + m ≤ n → ¬ WOcc x P m t)

/-- The block `i` contains an occurrence. -/
def BlockHas (x : ℕ → α) (P : ℕ → Option α) (m n w i : ℕ) : Prop :=
  ∃ t, i * w ≤ t ∧ t < i * w + w ∧ t + m ≤ n ∧ WOcc x P m t

theorem blockPost_isSome {x : ℕ → α} {P : ℕ → Option α} {m n w i : ℕ} {out : Option ℕ}
    (h : BlockPost x P m n (i * w) w out) : out.isSome = decide (BlockHas x P m n w i) := by
  cases out with
  | none =>
    rw [Option.isSome_none]; symm
    exact decide_eq_false fun ⟨t, h1, h2, h3, h4⟩ => h.2 rfl t h1 h2 h3 h4
  | some t =>
    obtain ⟨h1, h2, h3, h4⟩ := h.1 t rfl
    rw [Option.isSome_some]; symm
    exact decide_eq_true ⟨t, h1, h2, h3, h4⟩

theorem blk_ok {P : ℕ → Option α} {o ℓ m n : ℕ} (hrun : ∀ i < ℓ, ∃ c, P (o + i) = some c) (hℓ1 : 1 ≤ ℓ)
    (hom : o + ℓ ≤ m) (hmn : m ≤ n) (i : Fin (numBlocks m n ℓ)) : BlkOK P o ℓ m n (i.val * wBlk ℓ) := by
  obtain ⟨hw1, -, -⟩ := wBlk_facts ℓ hℓ1
  refine ⟨hrun, hℓ1, hom, ?_⟩
  have hi := i.isLt
  unfold numBlocks at hi
  have h1 : i.val ≤ (n - m) / wBlk ℓ := by omega
  have h2 : i.val * wBlk ℓ ≤ n - m := by
    calc i.val * wBlk ℓ ≤ ((n - m) / wBlk ℓ) * wBlk ℓ := Nat.mul_le_mul_right _ h1
      _ ≤ n - m := Nat.div_mul_le_self _ _
  omega

theorem five_fifty : ((5 : ℕ) : ℝ≥0∞) * (1 / 50) ≤ 1 / 10 := by
  have h : ((5 : ℕ) : ℝ≥0∞) * (1 / 50) = 1 / 10 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp)]
    simp
    norm_num
  exact h.le

theorem six_fifty : (6 : ℝ≥0∞) * (1 / 50) ≤ 1 / 3 := by
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.mul_eq_top]) (by simp)]
  simp
  norm_num

/-- The cost of the program on every run. -/
theorem upper_cost (C : ℕ) {P : ℕ → Option α} {m n o ℓ : ℕ} (hrun : ∀ i < ℓ, ∃ c, P (o + i) = some c)
    (hℓ1 : 1 ≤ ℓ) (hom : o + ℓ ≤ m) (hmn : m ≤ n) :
    CostLE (cost2 C) (topProg C P m n o ℓ)
      (C * sq (numBlocks m n ℓ) * blockT C P m + blockT C P m) := by
  unfold topProg
  refine costLE_query _ _ _ _ (blockT C P m) le_rfl (fun r => ?_)
  cases r with
  | none => exact CostLE.pure _ _
  | some i => exact costLE_lift C (block_cost C (blk_ok hrun hℓ1 hom hmn i))

/-- **Theorem 1, correctness**: the program errs with probability at most `6/50 < 1/3`. -/
theorem upper_correct (C : ℕ) {x : ℕ → α} {P : ℕ → Option α} {m n o ℓ : ℕ}
    (hrun : ∀ i < ℓ, ∃ c, P (o + i) = some c) (hℓ1 : 1 ≤ ℓ) (hom : o + ℓ ≤ m) (hmn : m ≤ n)
    (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q))
    (hcoh : ∀ q, ans2 (Sum.inl q) = ans1 q) (h1 : Spec1 ans1 x) (h2 : SearchSpec ans1 C ans2) :
    (eval ans2 (cost2 C) (topProg C P m n o ℓ)).toOuterMeasure {y | ¬ Correct x P m n y.1} ≤ 6 * (1 / 50) := by
  obtain ⟨hw1, -, -⟩ := wBlk_facts ℓ hℓ1
  set K := numBlocks m n ℓ with hK
  let s : SearchQ α := ⟨K, blockT C P m, fun i => blockProg P m n o ℓ (i.val * wBlk ℓ)⟩
  let bs : Fin K → Bool := fun i => decide (BlockHas x P m n (wBlk ℓ) i.val)
  have hans2 : GoodAnswers ans2 (good2 x) (1 / 50) := by
    intro q
    cases q with
    | inl q =>
      show (ans2 (Sum.inl q)).toOuterMeasure {r : R1 q | ¬ good1 x q r} ≤ _
      rw [hcoh q]; exact h1 q
    | inr s' => simp [good2]
  have hacc : TestsAccurate ans1 C s bs := by
    intro i
    refine ⟨block_cost C (blk_ok hrun hℓ1 hom hmn i), ?_⟩
    have hf := fail_le ans1 (cost1 C) h1 (block_safe x (blk_ok hrun hℓ1 hom hmn i))
    refine le_trans (le_trans (PMF.toOuterMeasure_mono _ ?_) hf) five_fifty
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hy ⊢
    intro hp
    exact hy.1 (by rw [blockPost_isSome hp])
  have hsearch := h2 s bs hacc
  have hcorr : ∀ i : Fin K, bs i = true → ∀ out, BlockPost x P m n (i.val * wBlk ℓ) (wBlk ℓ) out →
      Correct x P m n out := by
    intro i hi out hp
    have hH : BlockHas x P m n (wBlk ℓ) i.val := by simpa [bs] using hi
    refine ⟨fun t h => ?_, fun h t htn hocc => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hp.1 t h
      exact ⟨a3, a4⟩
    · obtain ⟨t', a1, a2, a3, a4⟩ := hH
      exact hp.2 h t' a1 a2 a3 a4
  have hk : ∀ r : Option (Fin K), SearchGood bs r →
      (eval ans2 (cost2 C) (topK P m n o ℓ r)).toOuterMeasure
        {y | ¬ Correct x P m n y.1} ≤ ((5 : ℕ) : ℝ≥0∞) * (1 / 50) := by
    intro r hg
    cases r with
    | none =>
      have hc : Correct x P m n none := by
        refine ⟨fun t h => by simp at h, fun _ t htn hocc => ?_⟩
        have hlt : t / wBlk ℓ < K := by
          rw [hK]; unfold numBlocks
          have := Nat.div_le_div_right (c := wBlk ℓ) (show t ≤ n - m by omega)
          omega
        have := hg.2 rfl ⟨t / wBlk ℓ, hlt⟩
        simp only [bs, decide_eq_false_iff_not] at this
        exact this ⟨t, Nat.div_mul_le_self _ _, by
          have := Nat.lt_div_mul_add (a := t) hw1; omega, htn, hocc⟩
      simp [topK, eval, PMF.toOuterMeasure_pure_apply, hc]
    | some i =>
      show (eval ans2 (cost2 C) (Prog.lift (blockProg P m n o ℓ (i.val * wBlk ℓ)))).toOuterMeasure _ ≤ _
      have hfl := fail_le ans2 (cost2 C) hans2 (safe_lift x (block_safe x (blk_ok hrun hℓ1 hom hmn i)))
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) hfl
      intro y hy
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hy ⊢
      intro hp
      exact hy.1 (hcorr i (hg.1 i rfl) _ hp)
  have := fail_query_le ans2 (cost2 C) (Sum.inr s) _ (Correct x P m n) (fun r => SearchGood bs r)
    (1 / 50) (((5 : ℕ) : ℝ≥0∞) * (1 / 50)) hsearch hk
  have e : (1 / 50 : ℝ≥0∞) + ((5 : ℕ) : ℝ≥0∞) * (1 / 50) = 6 * (1 / 50) := by push_cast; ring
  rw [e] at this
  unfold topProg
  exact this

end WildQuery
