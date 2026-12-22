import DictMatch.BlockSafe

/-!
# Theorem 1: the algorithm, its correctness and its query bound

`fullProg` searches over the blocks with the bounded-error test `blockProg`, and then runs `blockProg` again on the
block found, whose output is the start of an occurrence. `theorem1` states: a single program, built from the
dictionary alone, such that for every text and every answer law that meets the specifications of the cited
subroutines, every run costs at most `searchBudget` queries and the output is correct with probability at least
`1 - (εs + 6 ε₀)`.
-/

namespace DictMatch

open QueryModel QueryModel.Prog Classical
open scoped ENNReal

variable {α : Type} [Inhabited α]

theorem costLE_query {Q : Type} {R : Q → Type} {β : Type} {cost : Q → ℕ} (q : Q) (k : R q → Prog Q R β)
    (a c : ℕ) (hq : cost q ≤ a) (hk : ∀ r, CostLE cost (k r) c) : CostLE cost (Prog.query q k) (a + c) :=
  CostLE.query q k (a + c) (by omega) fun r => (hk r).mono _ (by omega)

/-- Number of blocks. -/
def numBlocks (m n : ℕ) : ℕ := (n - m) / blockW m + 1

/-- The correct output of the whole algorithm. -/
def Correct (x : ℕ → α) (m n : ℕ) (D : Finset (Fin m → α)) : Option ℕ → Prop
  | some t => t + m ≤ n ∧ ∃ y ∈ D, OccAt x (pat y) m t
  | none => ∀ t, t + m ≤ n → ∀ y ∈ D, ¬ OccAt x (pat y) m t

/-- The program of the whole algorithm, with the budget `B` of the block test. -/
noncomputable def fullProg (m n : ℕ) (D : Finset (Fin m → α)) (B : ℕ) : Prog (Q1 α) (R1 α) (Option ℕ) :=
  .query (Q1.search (numBlocks m n) B
      (fun j => (blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome))
    fun r =>
      match r with
      | none => .pure none
      | some j => lift (blockProg m n (j * blockW m) D)

section cost

variable [Fintype α]

theorem wnd_eq_ofFn (f : ℕ → α) (δ L : ℕ) : wnd f δ L = List.ofFn (fun i : Fin L => f (δ + i)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < L
  · rw [wnd_getElem? _ _ _ _ hk, List.getElem?_ofFn]; simp [hk]
  · rw [List.getElem?_eq_none (by simp [wnd]; omega), List.getElem?_eq_none (by simp; omega)]

/-- The candidate windows number at most `d w` and at most `2^(Lκ)` (`σ ≥ 2`). -/
theorem candWindows_card_le (hσ : 2 ≤ Fintype.card α) (m : ℕ) (D : Finset (Fin m → α)) :
    (candWindows m D).card ≤ min (D.card * blockW m) (2 ^ (blockL m * kappa α)) := by
  refine le_min ?_ ?_
  · unfold candWindows
    exact Finset.card_image_le.trans (by simp)
  · have hsub : candWindows m D ⊆ (Finset.univ : Finset (Fin (blockL m) → α)).image List.ofFn := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, (wnd_eq_ofFn _ _ _).symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by unfold kappa; exact Nat.le_pow_clog (by omega) _) _

theorem candWindows_len (m : ℕ) (D : Finset (Fin m → α)) : ∀ z ∈ candWindows m D, z.length = blockL m := by
  intro z hz
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hz
  exact wnd_length _ _ _

/-- The budget of one block: identification, check, two breaks, two walks. -/
noncomputable def blockBudget (cK cB cD cW : ℕ) (m : ℕ) (D : Finset (Fin m → α)) : ℕ :=
  ⌈(cK : ℝ) * identBound (blockL m * kappa α) (min (D.card * blockW m) (2 ^ (blockL m * kappa α)))⌉₊ +
    (cB * (Nat.sqrt (blockL m) + 1) + (cD * (Nat.sqrt m + 1) + (cD * (Nat.sqrt m + 1) +
      (cW * walkBudget D.card m + (cW * walkBudget D.card m + 0)))))

theorem alpha_cost {cost : Q0 α → ℕ} {cW : ℕ} (hW : ∀ rev start U W P, cost (.walk rev start U W P) ≤ cW * W)
    (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (lam : Option ℕ) :
    CostLE cost (alphaProg m n b D M lam) (cW * walkBudget D.card m + 0) := by
  unfold alphaProg
  cases lam with
  | none => exact CostLE.pure _ _
  | some l =>
    simp only
    split_ifs
    · exact costLE_query _ _ _ 0 (hW _ _ _ _ _) fun r => CostLE.pure _ _
    · exact CostLE.pure _ _

theorem beta_cost {cost : Q0 α → ℕ} {cW : ℕ} (hW : ∀ rev start U W P, cost (.walk rev start U W P) ≤ cW * W)
    (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (rho : Option ℕ) :
    CostLE cost (betaProg m n b D M rho) (cW * walkBudget D.card m + 0) := by
  unfold betaProg
  cases rho with
  | none => exact CostLE.pure _ _
  | some l =>
    simp only
    split_ifs
    · exact costLE_query _ _ _ 0 (hW _ _ _ _ _) fun r => CostLE.pure _ _
    · exact CostLE.pure _ _

/-- Every run of the block program costs at most `blockBudget`. -/
theorem costLE_block (hσ : 2 ≤ Fintype.card α) {cost : Q0 α → ℕ} {cK cB cD cW : ℕ}
    (hK : ∀ Z s L, (∀ z ∈ Z, z.length = L) → ∀ d, Z.card ≤ d → d ≤ 2 ^ (L * kappa α) →
      (cost (.ident Z s L) : ℝ) ≤ cK * identBound (L * kappa α) d)
    (hB : ∀ s M, cost (.verify s M) ≤ cB * (Nat.sqrt M.length + 1))
    (hD1 : ∀ q lo hi, cost (.lastBreak q lo hi) ≤ cD * (Nat.sqrt (hi - lo) + 1))
    (hD2 : ∀ q lo hi, cost (.firstBreak q lo hi) ≤ cD * (Nat.sqrt (hi - lo) + 1))
    (hW : ∀ rev start U W P, cost (.walk rev start U W P) ≤ cW * W)
    (m n b : ℕ) (D : Finset (Fin m → α)) (hm : 1 ≤ m) :
    CostLE cost (blockProg m n b D) (blockBudget cK cB cD cW m D) := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  unfold blockProg blockBudget
  refine costLE_query _ _ _ _ ?_ fun M => ?_
  · have := hK (candWindows m D) (blockS m b) (blockL m) (candWindows_len m D) _
      (candWindows_card_le hσ m D) (min_le_right _ _)
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  · by_cases hL : M.length = blockL m
    · rw [if_pos hL]
      refine costLE_query _ _ _ _ ?_ fun ok => ?_
      · have := hB (blockS m b) M; rw [hL] at this; exact this
      · by_cases hok : ok = true
        · rw [if_pos hok]
          refine costLE_query _ _ _ _ ?_ fun lam => ?_
          · refine (hD1 _ _ _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)))
            omega
          · refine costLE_query _ _ _ _ ?_ fun rho => ?_
            · refine (hD2 _ _ _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)))
              omega
            · exact costLE_bind (alpha_cost hW m n b D M lam) fun αs =>
                costLE_bind (beta_cost hW m n b D M rho) fun βs => CostLE.pure _ _
        · rw [if_neg hok]; exact CostLE.pure _ _
    · rw [if_neg hL]; exact CostLE.pure _ _

end cost

section main

variable [Fintype α]

theorem goodAnswers_of_specs {x : ℕ → α} {ans : (q : Q0 α) → PMF (R0 α q)} {cost : Q0 α → ℕ} {cK cB cD cW : ℕ}
    {ε : ℝ≥0∞} (hK : KothariSpec cK ε x ans cost) (hB : BBHTSpec cB ε x ans cost)
    (hD : DurrHoyerSpec cD ε x ans cost) (hW : ComposeSpec cW ε x ans cost) : GoodAnswers ans (good0 x) ε := by
  intro q
  cases q with
  | ident Z s L => exact (hK Z s L).1
  | verify s M => exact (hB s M).1
  | lastBreak q lo hi => exact (hD.1 q lo hi).1
  | firstBreak q lo hi => exact (hD.2 q lo hi).1
  | walk rev start U W P => exact (hW rev start U W P).1

/-- The search over blocks covers every start. -/
theorem blockHas_of_occ {x : ℕ → α} {m n : ℕ} {D : Finset (Fin m → α)} (hm : 1 ≤ m) {t : ℕ} (ht : t + m ≤ n)
    {y : Fin m → α} (hy : y ∈ D) (hocc : OccAt x (pat y) m t) :
    t / blockW m < numBlocks m n ∧ BlockHas x m n D (t / blockW m * blockW m) := by
  obtain ⟨hW1, -⟩ := blockW_facts hm
  refine ⟨?_, ?_⟩
  · unfold numBlocks
    have := Nat.div_le_div_right (c := blockW m) (show t ≤ n - m by omega)
    omega
  · exact ⟨t, Nat.div_mul_le_self t _, Nat.lt_div_mul_add (by omega), ht, y, hy, hocc⟩

theorem block_start_fits {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {j : ℕ} (hj : j < numBlocks m n) :
    j * blockW m + m ≤ n := by
  obtain ⟨hW1, -⟩ := blockW_facts hm
  unfold numBlocks at hj
  have : j ≤ (n - m) / blockW m := by omega
  have := (Nat.le_div_iff_mul_le (by omega)).1 this
  omega

theorem test_spec {x : ℕ → α} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (D : Finset (Fin m → α))
    {ans : (q : Q0 α) → PMF (R0 α q)} {cost : Q0 α → ℕ} {ε : ℝ≥0∞} (hans : GoodAnswers ans (good0 x) ε)
    {B : ℕ} (hB : ∀ b, CostLE cost (blockProg m n b D) B) {j : ℕ} (hj : j < numBlocks m n) :
    CostLE cost ((blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome) (B + 0) ∧
    (Prog.eval ans cost ((blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome)).toOuterMeasure
      {r | r.1 ≠ decide (BlockHas x m n D (j * blockW m))} ≤ 6 * ε := by
  refine ⟨costLE_bind (hB _) fun _ => CostLE.pure _ _, ?_⟩
  have hsafe : SafeWithin (good0 x) (fun o' => o' = decide (BlockHas x m n D (j * blockW m)))
      ((blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome) (6 + 0) := by
    refine safe_bind (block_safe D hm (by have := block_start_fits hm hmn hj; omega)) fun o ho => ?_
    refine SafeWithin.pure _ ?_ 0
    cases o with
    | none => simpa [BlockOut] using ho
    | some t =>
      have hh : BlockHas x m n D (j * blockW m) := ⟨t, ho⟩
      simp [hh]
  have := fail_le ans cost hans hsafe
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) (by simpa using this)
  intro r hr
  exact hr.1

end main

section thm

variable [Fintype α]

/-- The query bound of the whole algorithm. -/
noncomputable def searchBudget (cK cB cD cW cS : ℕ) (m n : ℕ) (D : Finset (Fin m → α)) : ℕ :=
  cS * (Nat.sqrt (numBlocks m n) + 1) * blockBudget cK cB cD cW m D + blockBudget cK cB cD cW m D

/-- **Theorem 1 (structure).** For every dictionary `D` of patterns of length `m` and `m ≤ n`, the program
`fullProg` is built without the text. For every text `x`, every answer law and every cost function that meet the
specifications of the cited subroutines (with error `ε₀` for the block queries, `6 ε₀` for the test, `εs` for the
search over blocks), every run makes at most `searchBudget` queries, and the output is correct (an occurrence, or
no occurrence) except with probability `εs + 6 ε₀`. -/
theorem theorem1 (hσ : 2 ≤ Fintype.card α) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (D : Finset (Fin m → α))
    (cK cB cD cW cS : ℕ) (ε0 εs : ℝ≥0∞) :
    ∃ p : Prog (Q1 α) (R1 α) (Option ℕ), ∀ (x : ℕ → α) (ans : (q : Q1 α) → PMF (R1 α q)) (cost : Q1 α → ℕ),
      KothariSpec cK ε0 x (fun q => ans (.base q)) (fun q => cost (.base q)) →
      BBHTSpec cB ε0 x (fun q => ans (.base q)) (fun q => cost (.base q)) →
      DurrHoyerSpec cD ε0 x (fun q => ans (.base q)) (fun q => cost (.base q)) →
      ComposeSpec cW ε0 x (fun q => ans (.base q)) (fun q => cost (.base q)) →
      SearchSpec cS (6 * ε0) εs x m n D ans cost →
      CostLE cost p (searchBudget cK cB cD cW cS m n D) ∧
      (Prog.eval ans cost p).toOuterMeasure {r | ¬ Correct x m n D r.1} ≤ 6 * ε0 + εs := by
  refine ⟨fullProg m n D (blockBudget cK cB cD cW m D), fun x ans cost hK hB hD hW hS => ?_⟩
  have hans := goodAnswers_of_specs hK hB hD hW
  have hblock : ∀ b, CostLE (fun q => cost (.base q)) (blockProg m n b D) (blockBudget cK cB cD cW m D) :=
    fun b => costLE_block hσ (fun Z s L => (hK Z s L).2) (fun s M => (hB s M).2)
      (fun q lo hi => (hD.1 q lo hi).2) (fun q lo hi => (hD.2 q lo hi).2)
      (fun rev start U W P => (hW rev start U W P).2) m n b D hm
  have htests : ∀ j < numBlocks m n,
      CostLE (fun q => cost (.base q)) ((blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome)
        (blockBudget cK cB cD cW m D) ∧
      (Prog.eval (fun q => ans (.base q)) (fun q => cost (.base q))
        ((blockProg m n (j * blockW m) D).bind fun o => .pure o.isSome)).toOuterMeasure
        {r | r.1 ≠ decide (BlockHas x m n D (j * blockW m))} ≤ 6 * ε0 := by
    intro j hj
    have := test_spec hm hmn D hans hblock hj
    exact ⟨this.1, this.2⟩
  obtain ⟨hs1, hs2⟩ := hS _ _ _ htests
  constructor
  · unfold fullProg searchBudget
    refine costLE_query _ _ _ _ hs2 fun r => ?_
    cases r with
    | none => exact CostLE.pure _ _
    | some j => exact costLE_lift cost (hblock _)
  · unfold fullProg
    refine fail_query_bind ans cost _ _ _ (GoodSearch x m n D (numBlocks m n)) _ _ hs1 fun r hr => ?_
    cases r with
    | none =>
      have hcor : Correct x m n D none := by
        intro t ht y hy hocc
        obtain ⟨hj, hh⟩ := blockHas_of_occ hm ht hy hocc
        exact hr _ hj hh
      simp [eval, PMF.toOuterMeasure_pure_apply, hcor]
    | some j =>
      obtain ⟨hj, hh⟩ := hr
      have hsafe := block_safe (x := x) D hm (by have := block_start_fits hm hmn hj; omega)
        (b := j * blockW m)
      have hf := fail_le (fun q => ans (.base q)) (fun q => cost (.base q)) hans hsafe
      show (Prog.eval ans cost (lift (blockProg m n (j * blockW m) D))).toOuterMeasure _ ≤ _
      rw [eval_lift]
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) (by simpa using hf)
      rintro r ⟨hr1, -⟩
      intro hbo
      apply hr1
      cases hr' : r.1 with
      | none => exact absurd hh (by rw [hr'] at hbo; exact hbo)
      | some t =>
        rw [hr'] at hbo
        exact ⟨hbo.2.2.1, hbo.2.2.2⟩

end thm

end DictMatch
