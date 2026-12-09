import TTNSTest.Basic

/-!
# The edge rejection bound on words

Letters are `Fin m`, letter `0` is the dominant letter and `p : ℕ → ℝ` gives the letter weights.
A word of length `N` is `x : Fin N → Fin m`, drawn with weight `∏ i, p (x i)`. The rank test with
`N` copies rejects when the word has a strictly decreasing subsequence of length `r + 1`
(`Rej r x`). The main result `word_bound` gives the total weight of these words as at most
`C(N, r) T(r)`, where `T(r)` is the weight of strictly decreasing sequences of `r` tail letters;
with `T_le` this is at most `C(N, r) δ^r / r!`, `δ` the total tail weight.
-/

namespace TTNSTest

open Finset

open Classical in
/-- Strictly decreasing subsequence of length `r + 1`. -/
def Rej {N m : ℕ} (r : ℕ) (x : Fin N → Fin m) : Prop :=
  ∃ f : Fin (r + 1) → Fin N, StrictMono f ∧ StrictAnti (x ∘ f)

/-- Tail weights: the dominant letter `0` gets weight `0`. -/
noncomputable def qt (p : ℕ → ℝ) (b : ℕ) : ℝ := if b = 0 then 0 else p b

lemma cons_strictAnti {m n : ℕ} (b : Fin m) (y : Fin n → Fin m) :
    StrictAnti (Fin.cons b y : Fin (n + 1) → Fin m) ↔ (∀ j, y j < b) ∧ StrictAnti y := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · simpa using h (Fin.succ_pos j)
    · simpa using h (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨h1, h2⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simpa using h1 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      | succ j => simpa using h2 (Fin.succ_lt_succ_iff.mp hij)

open Classical in
/-- Weight of strictly decreasing sequences of `r` tail letters below `a`. -/
theorem sum_seq (p : ℕ → ℝ) (m : ℕ) : ∀ (r a : ℕ), a ≤ m →
    ∑ y : Fin r → Fin m,
      (if StrictAnti y ∧ ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < a then ∏ j, p (y j) else 0)
      = T (qt p) r a
  | 0, a, _ => by
    simp [T, Subsingleton.strictAnti]
  | r + 1, a, ha => by
    rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
    have inner : ∀ b : Fin m,
        ∑ y : Fin r → Fin m,
          (if StrictAnti ((Fin.consEquiv fun _ => Fin m) (b, y)) ∧
              ∀ j, 0 < (((Fin.consEquiv fun _ => Fin m) (b, y)) j : ℕ) ∧
                (((Fin.consEquiv fun _ => Fin m) (b, y)) j : ℕ) < a
            then ∏ j, p (((Fin.consEquiv fun _ => Fin m) (b, y)) j) else 0)
        = if 0 < (b : ℕ) ∧ (b : ℕ) < a then p b * T (qt p) r b else 0 := by
      intro b
      have hT := sum_seq p m r b (by omega)
      by_cases hb : 0 < (b : ℕ) ∧ (b : ℕ) < a
      · rw [if_pos hb, ← hT, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [Fin.consEquiv_apply, cons_strictAnti, Fin.forall_fin_succ, Fin.cons_zero,
          Fin.cons_succ, Fin.prod_univ_succ]
        by_cases hy : (∀ j, y j < b) ∧ StrictAnti y ∧ ∀ j, 0 < (y j : ℕ)
        · have h1 : ((∀ j, y j < b) ∧ StrictAnti y) ∧ (0 < (b : ℕ) ∧ (b : ℕ) < a) ∧
              ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < a :=
            ⟨⟨hy.1, hy.2.1⟩, hb, fun j => ⟨hy.2.2 j, lt_trans (Fin.lt_def.mp (hy.1 j)) hb.2⟩⟩
          have h2 : StrictAnti y ∧ ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < (b : ℕ) :=
            ⟨hy.2.1, fun j => ⟨hy.2.2 j, Fin.lt_def.mp (hy.1 j)⟩⟩
          rw [if_pos h1, if_pos h2]
        · have h1 : ¬ (((∀ j, y j < b) ∧ StrictAnti y) ∧ (0 < (b : ℕ) ∧ (b : ℕ) < a) ∧
              ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < a) := fun h =>
            hy ⟨h.1.1, h.1.2, fun j => (h.2.2 j).1⟩
          have h2 : ¬ (StrictAnti y ∧ ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < (b : ℕ)) := fun h =>
            hy ⟨fun j => Fin.lt_def.mpr (h.2 j).2, h.1, fun j => (h.2 j).1⟩
          rw [if_neg h1, if_neg h2, mul_zero]
      · rw [if_neg hb]
        refine sum_eq_zero fun y _ => ?_
        rw [if_neg]
        simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero]
        exact fun h => hb (h.2.1)
    rw [sum_congr rfl fun b _ => inner b]
    show _ = ∑ b ∈ range a, qt p b * T (qt p) r b
    rw [Fin.sum_univ_eq_sum_range (fun i => if 0 < i ∧ i < a then p i * T (qt p) r i else 0) m]
    rw [← sum_subset (range_subset_range.mpr ha) (fun i _ hi => by
      simp only [mem_range] at hi; rw [if_neg (fun h => hi h.2)])]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    by_cases h0 : i = 0
    · subst h0; simp [qt]
    · rw [if_pos ⟨Nat.pos_of_ne_zero h0, hi⟩]; simp [qt, h0]

/-- Marginalization: letters outside an injective set of positions sum out. -/
theorem marg (p : ℕ → ℝ) {m : ℕ} (hsum : ∑ a : Fin m, p a = 1) {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) (g : (κ → Fin m) → ℝ) :
    ∑ x : ι → Fin m, (∏ i, p (x i)) * g (x ∘ e) = ∑ y : κ → Fin m, (∏ k, p (y k)) * g y := by
  classical
  rw [← Finset.sum_fiberwise univ (fun x : ι → Fin m => x ∘ e)]
  refine sum_congr rfl fun y _ => ?_
  have hset : (univ.filter fun x : ι → Fin m => x ∘ e = y) =
      Fintype.piFinset (fun i => univ.filter fun a : Fin m => ∀ k, e k = i → a = y k) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i k rfl; rfl
    · intro h; funext k; exact h (e k) k rfl
  calc ∑ x ∈ univ.filter (fun x : ι → Fin m => x ∘ e = y), (∏ i, p (x i)) * g (x ∘ e)
      = ∑ x ∈ univ.filter (fun x : ι → Fin m => x ∘ e = y), (∏ i, p (x i)) * g y :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = (∑ x ∈ univ.filter (fun x : ι → Fin m => x ∘ e = y), ∏ i, p (x i)) * g y := by
        rw [sum_mul]
    _ = (∏ k, p (y k)) * g y := by
        congr 1
        rw [hset, ← prod_univ_sum (fun i => univ.filter fun a : Fin m => ∀ k, e k = i → a = y k)
          (fun _ a => p a)]
        have hfib : ∀ i, ∑ a ∈ univ.filter (fun a : Fin m => ∀ k, e k = i → a = y k), p a
            = if h : ∃ k, e k = i then p (y h.choose) else 1 := by
          intro i
          by_cases h : ∃ k, e k = i
          · rw [dif_pos h]
            have : (univ.filter fun a : Fin m => ∀ k, e k = i → a = y k) = {y h.choose} := by
              ext a
              simp only [mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · intro ha; exact ha _ h.choose_spec
              · rintro rfl k hk
                rw [e.injective (hk.trans h.choose_spec.symm)]
            rw [this, sum_singleton]
          · rw [dif_neg h]
            have : (univ.filter fun a : Fin m => ∀ k, e k = i → a = y k) = univ := by
              ext a; simp only [mem_filter, mem_univ, true_and, iff_true]
              intro k hk; exact absurd ⟨k, hk⟩ h
            rw [this, hsum]
        rw [prod_congr rfl fun i _ => hfib i]
        rw [← prod_subset (subset_univ (univ.map e)) (fun i _ hi => by
          rw [dif_neg]; rintro ⟨k, rfl⟩; exact hi (mem_map_of_mem e (mem_univ k)))]
        rw [prod_map]
        refine prod_congr rfl fun k _ => ?_
        have h : ∃ k', e k' = e k := ⟨k, rfl⟩
        rw [dif_pos h, e.injective h.choose_spec]

/-- At most `C(N, r)` strictly increasing maps `Fin r → Fin N`. -/
theorem card_strictMono_le (N r : ℕ) :
    (univ.filter fun f : Fin r → Fin N => StrictMono f).card ≤ N.choose r := by
  classical
  have hc : ∀ f : Fin r → Fin N, StrictMono f → (univ.image f).card = r := fun f hf => by
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have h := card_le_card_of_injOn (fun f : Fin r → Fin N => univ.image f)
    (s := univ.filter fun f : Fin r → Fin N => StrictMono f)
    (t := powersetCard r (univ : Finset (Fin N))) (fun f hf => by
      have hf' : StrictMono f := (mem_filter.mp (mem_coe.mp hf)).2
      exact mem_powersetCard.mpr ⟨subset_univ _, hc f hf'⟩) (fun f hf g hg hfg => by
      have hf' : StrictMono f := (mem_filter.mp (mem_coe.mp hf)).2
      have hg' : StrictMono g := (mem_filter.mp (mem_coe.mp hg)).2
      have e1 := orderEmbOfFin_unique (hc f hf') (fun x => mem_image_of_mem f (mem_univ x)) hf'
      have e2 := orderEmbOfFin_unique (s := univ.image f) (hc f hf') (fun x => by
        have : univ.image g = univ.image f := hfg.symm
        rw [← this]; exact mem_image_of_mem g (mem_univ x)) hg'
      exact e1.trans e2.symm)
  calc _ ≤ (powersetCard r (univ : Finset (Fin N))).card := h
    _ = N.choose r := by rw [card_powersetCard, card_univ, Fintype.card_fin]

open Classical in
/-- Edge rejection bound on words: the total weight of words with a strictly decreasing
subsequence of length `r + 1` is at most `C(N, r)` times the weight `T` of strictly decreasing
sequences of `r` tail letters. -/
theorem word_bound (p : ℕ → ℝ) {m : ℕ} (hp : ∀ b, 0 ≤ p b) (hsum : ∑ a : Fin m, p a = 1)
    (N r : ℕ) :
    ∑ x : Fin N → Fin m, (if Rej r x then ∏ i, p (x i) else 0)
      ≤ N.choose r * T (qt p) r m := by
  set SM := univ.filter fun f : Fin r → Fin N => StrictMono f
  set G : (Fin r → Fin m) → ℝ := fun y =>
    if StrictAnti y ∧ ∀ j, 0 < (y j : ℕ) ∧ (y j : ℕ) < m then 1 else 0
  have hw : ∀ x : Fin N → Fin m, 0 ≤ ∏ i, p (x i) := fun x => prod_nonneg fun i _ => hp _
  -- pointwise: Rej implies some f ∈ SM with G (x ∘ f) = 1
  have hpt : ∀ x : Fin N → Fin m, (if Rej r x then ∏ i, p (x i) else 0)
      ≤ ∑ f ∈ SM, (∏ i, p (x i)) * G (x ∘ f) := by
    intro x
    split_ifs with h
    · obtain ⟨f, hf, hx⟩ := h
      set f' : Fin r → Fin N := f ∘ Fin.castSucc
      have hf' : f' ∈ SM := by
        simp only [SM, mem_filter, mem_univ, true_and]
        exact hf.comp Fin.strictMono_castSucc
      have hG : G (x ∘ f') = 1 := by
        simp only [G]
        rw [if_pos]
        refine ⟨hx.comp_strictMono Fin.strictMono_castSucc, fun j => ⟨?_, (x _).isLt⟩⟩
        have := hx (Fin.castSucc_lt_last j)
        simp only [Function.comp] at this ⊢
        exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp this)
      calc ∏ i, p (x i) = (∏ i, p (x i)) * G (x ∘ f') := by rw [hG, mul_one]
        _ ≤ ∑ f ∈ SM, (∏ i, p (x i)) * G (x ∘ f) :=
          single_le_sum (f := fun f => (∏ i, p (x i)) * G (x ∘ f))
            (fun f _ => mul_nonneg (hw x) (by simp only [G]; split_ifs <;> norm_num)) hf'
    · exact sum_nonneg fun f _ => mul_nonneg (hw x) (by simp only [G]; split_ifs <;> norm_num)
  calc ∑ x : Fin N → Fin m, (if Rej r x then ∏ i, p (x i) else 0)
      ≤ ∑ x : Fin N → Fin m, ∑ f ∈ SM, (∏ i, p (x i)) * G (x ∘ f) := sum_le_sum fun x _ => hpt x
    _ = ∑ f ∈ SM, ∑ x : Fin N → Fin m, (∏ i, p (x i)) * G (x ∘ f) := sum_comm
    _ = ∑ f ∈ SM, T (qt p) r m := by
        refine sum_congr rfl fun f hf => ?_
        simp only [SM, mem_filter, mem_univ, true_and] at hf
        rw [show (∑ x : Fin N → Fin m, (∏ i, p (x i)) * G (x ∘ f)) = _ from
          marg p hsum ⟨f, hf.injective⟩ G, ← sum_seq p m r m le_rfl]
        refine sum_congr rfl fun y _ => ?_
        simp only [G]; split_ifs <;> simp
    _ = SM.card * T (qt p) r m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N.choose r * T (qt p) r m := by
        apply mul_le_mul_of_nonneg_right _ (T_nonneg (fun b => by
          simp only [qt]; split_ifs; exacts [le_rfl, hp b]) r m)
        exact_mod_cast card_strictMono_le N r

/-- Non-vacuity of `Rej`: the word `1 0` has a strictly decreasing subsequence of length `2`. -/
lemma rej_example : Rej 1 (![1, 0] : Fin 2 → Fin 2) :=
  ⟨id, strictMono_id, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]⟩

end TTNSTest
