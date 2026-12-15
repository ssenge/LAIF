import TTNSTest.BaseCopy
import TTNSTest.Poisson

/-!
# Thinning of the copies into independent edge events

A base configuration `x` is followed by `M` copies drawn from the law `p`. A split
`s : (K → A) → K → ℝ` with `s y k ≥ 0` and `∑ k, s y k ≤ p y` labels a copy `y` with the edge `k`
with weight `s y k` and with no edge with the remaining weight. The labelled letters live in
`(K → A) × Option K` with law `qL p s`. For a count vector `m : (K → A) → ℕ` and an edge `k`, the
event `EvX x r k m` says that the configurations with positive count show at least `r` letters at
`k` other than `x k`.

* `AccX_succ_le`, `AccX_antitone`: more copies do not increase `AccX`.
* `shuf_cons_le`: a word with `r` distinct letters other than the front letter has
  `shuf ≤ 1 - 1 / (r + 1)!`.
* `accF_le_events`: pointwise, the acceptance factor of a labelled word is at most
  `evF x r n`, the product over the edges of `1 - [EvX at k] / (r + 1)!` with the counts `n` of the
  labelled letters.
* `labelled_mix`: `AccX` is at most the expectation of `evF` over i.i.d. labelled letters.
* `thinning_bound`: `AccX p r M univ x ≤ 2 * ∏ k, E_k`, where `E_k` is the expectation of
  `1 - [EvX at k] / (r + 1)!` under independent Poisson counts with means `M / 2 * s y k`.
* Content: `thinning_hyp_example` (all hypotheses hold for a point mass with `s = 0`),
  `thinning_rhs_le_two` (the right side of `thinning_bound` is at most `2`), `evX_example` (the
  event holds for a concrete count vector).
-/

namespace TTNSTest

open Finset
open scoped Nat

variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [LinearOrder A]

variable {p : (K → A) → ℝ}

/-! ### Fewer copies -/

theorem AccX_nonneg (hp : ∀ y, 0 ≤ p y) (r M : ℕ) (S : Finset K) (x : K → A) :
    0 ≤ AccX p r M S x :=
  sum_nonneg fun t _ => mul_nonneg (wtN_nonneg hp t) (prod_shuf_nonneg r S _)

/-- One more copy does not increase `AccX`. -/
theorem AccX_succ_le (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r M : ℕ) (S : Finset K)
    (x : K → A) : AccX p r (M + 1) S x ≤ AccX p r M S x := by
  unfold AccX
  rw [sum_wtN_cons M (fun t => ∏ k ∈ S, shuf r (fun c =>
    (Fin.cons x t : Fin (M + 1 + 1) → K → A) c k))]
  have hinj : Function.Injective
      (Fin.cons 0 (fun j : Fin M => j.succ.succ) : Fin (M + 1) → Fin (M + 1 + 1)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, fun a b h => by simpa using h⟩
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero _ hj
  calc ∑ a, p a * ∑ t : Fin M → K → A, wtN p t * ∏ k ∈ S, shuf r (fun c =>
        (Fin.cons x (Fin.cons a t : Fin (M + 1) → K → A) : Fin (M + 1 + 1) → K → A) c k)
      ≤ ∑ a, p a * ∑ t : Fin M → K → A, wtN p t *
          ∏ k ∈ S, shuf r (fun c => (Fin.cons x t : Fin (M + 1) → K → A) c k) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp t)) (hp a)
        refine prod_le_prod₀ (fun k _ => shuf_nonneg r _) fun k _ => ?_
        refine (shuf_le_restrict r _ _ hinj).trans_eq (congrArg _ (funext fun j => ?_))
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
    _ = _ := by rw [← sum_mul, hsum, one_mul]

/-- `AccX` is antitone in the number of copies. -/
theorem AccX_antitone (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r : ℕ) (S : Finset K)
    (x : K → A) : Antitone fun M => AccX p r M S x :=
  antitone_nat_of_succ_le fun M => AccX_succ_le hp hsum r M S x

/-! ### Edge events -/

/-- At edge `k`, the configurations with positive count show at least `r` letters other than
`x k`. -/
abbrev EvX (x : K → A) (r : ℕ) (k : K) (m : (K → A) → ℕ) : Prop :=
  r ≤ (((univ.filter fun y => 0 < m y).image fun y => y k).erase (x k)).card

/-- The factor `1 - [P] / (r + 1)!` lies in `[0, 1]`. -/
lemma evFac_mem (P : Prop) [Decidable P] (r : ℕ) :
    0 ≤ 1 - (if P then (1 : ℝ) else 0) / ((r + 1)! : ℝ) ∧
      1 - (if P then (1 : ℝ) else 0) / ((r + 1)! : ℝ) ≤ 1 := by
  have hf : (1 : ℝ) ≤ ((r + 1)! : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos : (0 : ℝ) ≤ 1 / ((r + 1)! : ℝ) := by positivity
  split_ifs
  · exact ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 hf), by linarith⟩
  · simp

/-- Product over the edges of `1 - [EvX at k] / (r + 1)!`, for counts of labelled letters. -/
noncomputable def evF (x : K → A) (r : ℕ) (n : (K → A) × Option K → ℕ) : ℝ :=
  ∏ k, (1 - (if EvX x r k (fun y => n (y, some k)) then 1 else 0) / ((r + 1)! : ℝ))

lemma evF_mem (x : K → A) (r : ℕ) (n : (K → A) × Option K → ℕ) :
    0 ≤ evF x r n ∧ evF x r n ≤ 1 :=
  ⟨prod_nonneg fun k _ => (evFac_mem _ r).1,
    prod_le_one₀ (fun k _ => (evFac_mem _ r).1) fun k _ => (evFac_mem _ r).2⟩

/-- A finset with at least `r` elements contains the values of an injective `Fin r` tuple. -/
lemma exists_inj_of_card (r : ℕ) (E : Finset A) (h : r ≤ E.card) :
    ∃ L : Fin r → A, Function.Injective L ∧ ∀ j, L j ∈ E :=
  ⟨fun j => E.orderEmbOfFin rfl (Fin.castLE h j),
    fun i j hij => Fin.castLE_injective h ((E.orderEmbOfFin rfl).injective hij),
    fun j => E.orderEmbOfFin_mem rfl _⟩

/-- A word whose letters include `r` distinct letters other than the front letter `a0` has
`shuf r ≤ 1 - 1 / (r + 1)!`. -/
theorem shuf_cons_le (r : ℕ) {M : ℕ} (a0 : A) (w : Fin M → A)
    (h : r ≤ ((univ.image w).erase a0).card) :
    shuf r (Fin.cons a0 w : Fin (M + 1) → A) ≤ 1 - 1 / ((r + 1)! : ℝ) := by
  obtain ⟨L, hLinj, hLE⟩ := exists_inj_of_card r _ h
  have hpos : ∀ j, ∃ c, w c = L j := fun j => by
    have := mem_of_mem_erase (hLE j)
    simpa using this
  choose pos hpos using hpos
  let G : Fin 1 → Fin (r + 1) → Fin (M + 1) :=
    fun _ => (Fin.cons (0 : Fin (M + 1)) (fun j : Fin r => (pos j).succ) : Fin (r + 1) → Fin (M + 1))
  have hw : ∀ i, Function.Injective ((Fin.cons a0 w : Fin (M + 1) → A) ∘ G i) := by
    intro i
    have hfun : (Fin.cons a0 w : Fin (M + 1) → A) ∘ G i = (Fin.cons a0 L : Fin (r + 1) → A) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [G, hpos]
    rw [hfun]
    refine Fin.cons_injective_iff.mpr ⟨?_, hLinj⟩
    rintro ⟨j, hj⟩
    exact (ne_of_mem_erase (hLE j)) hj
  have hG : Function.Injective (fun q : Fin 1 × Fin (r + 1) => G q.1 q.2) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    have hi : i = i' := Subsingleton.elim _ _
    subst hi
    have hj : j = j' := (hw i) (congrArg (Fin.cons a0 w : Fin (M + 1) → A) hij)
    rw [hj]
  have := shuf_groups r (Fin.cons a0 w : Fin (M + 1) → A) G hG hw
  rwa [pow_one] at this

/-- The word at edge `k` of `x` followed by the copies `t`. -/
lemma cons_word (x : K → A) {M : ℕ} (t : Fin M → K → A) (k : K) :
    (fun c => (Fin.cons x t : Fin (M + 1) → K → A) c k) = Fin.cons (x k) (fun c => t c k) := by
  funext c
  refine Fin.cases ?_ (fun j => ?_) c <;> simp

/-- Pointwise bound: for copies `t` with labels `l`, the acceptance factor is at most
`evF x r n`, where `n` counts the labelled letters. If the event holds at `k`, the `r` copies
labelled `k` with distinct letters other than `x k` form one group of `r + 1` distinct letters with
the front copy `x`. -/
theorem accF_le_events (x : K → A) (r : ℕ) {M : ℕ} (t : Fin M → K → A)
    (l : Fin M → Option K) :
    ∏ k, shuf r (fun c => (Fin.cons x t : Fin (M + 1) → K → A) c k) ≤
      evF x r (cnt fun c => (t c, l c)) := by
  refine prod_le_prod₀ (fun k _ => shuf_nonneg r _) fun k _ => ?_
  by_cases hE : EvX x r k (fun y => cnt (fun c => (t c, l c)) (y, some k))
  · rw [if_pos hE]
    refine (congrArg (shuf r) (cons_word x t k)).trans_le
      (shuf_cons_le r (x k) _ (hE.trans (card_le_card (erase_subset_erase _ ?_))))
    intro a ha
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha ⊢
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨c, hc⟩ := card_pos.1 hy
    rw [mem_filter] at hc
    exact ⟨c, by rw [show t c = y from congrArg Prod.fst hc.2]⟩
  · rw [if_neg hE, zero_div, sub_zero]
    exact shuf_le_one r _

/-! ### Labelled letters -/

/-- Law of the labelled letters: `(y, some k)` has weight `s y k`, `(y, none)` the rest of
`p y`. -/
noncomputable def qL (p : (K → A) → ℝ) (s : (K → A) → K → ℝ) (b : (K → A) × Option K) : ℝ :=
  Option.elim b.2 (p b.1 - ∑ k, s b.1 k) (s b.1)

variable {s : (K → A) → K → ℝ}

lemma qL_nonneg (hs0 : ∀ y k, 0 ≤ s y k) (hs1 : ∀ y, ∑ k, s y k ≤ p y)
    (b : (K → A) × Option K) : 0 ≤ qL p s b := by
  rcases b with ⟨y, _ | k⟩
  · show 0 ≤ p y - ∑ k, s y k
    exact sub_nonneg.2 (hs1 y)
  · exact hs0 y k

lemma sum_qL (y : K → A) : ∑ o, qL p s (y, o) = p y := by
  rw [Fintype.sum_option]
  show p y - ∑ k, s y k + ∑ k, s y k = p y
  ring

lemma sum_qL_total (hsum : ∑ y, p y = 1) : ∑ b, qL p s b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_qL, hsum]

/-- The acceptance with base copy `x` is at most the expectation of `evF` over `M` i.i.d.
labelled letters with law `qL p s`. -/
theorem labelled_mix (hs0 : ∀ y k, 0 ≤ s y k) (hs1 : ∀ y, ∑ k, s y k ≤ p y) (r M : ℕ)
    (x : K → A) :
    AccX p r M univ x ≤
      ∑ u : Fin M → (K → A) × Option K, (∏ c, qL p s (u c)) * evF x r (cnt u) := by
  have hsplit : ∑ u : Fin M → (K → A) × Option K, (∏ c, qL p s (u c)) * evF x r (cnt u)
      = ∑ t : Fin M → K → A, ∑ l : Fin M → Option K,
          (∏ c, qL p s (t c, l c)) * evF x r (cnt fun c => (t c, l c)) := by
    exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _)
      (fun u : Fin M → (K → A) × Option K => (∏ c, qL p s (u c)) * evF x r (cnt u))
      (fun tl : (Fin M → K → A) × (Fin M → Option K) =>
        (∏ c, qL p s (tl.1 c, tl.2 c)) * evF x r (cnt fun c => (tl.1 c, tl.2 c)))
      (fun u => rfl)).trans (Fintype.sum_prod_type _)
  rw [hsplit, AccX]
  refine sum_le_sum fun t _ => ?_
  have hw : wtN p t = ∑ l : Fin M → Option K, ∏ c, qL p s (t c, l c) := by
    rw [← Fintype.prod_sum (fun c o => qL p s (t c, o))]
    exact prod_congr rfl fun c _ => (sum_qL (t c)).symm
  rw [hw, sum_mul]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (accF_le_events x r t l)
    (prod_nonneg fun c _ => qL_nonneg hs0 hs1 _)

/-! ### Thinning bound -/

/-- Thinning: the acceptance with base copy `x` and `M` copies is at most twice the product over
the edges of the expectation of `1 - [EvX at k] / (r + 1)!` under independent Poisson counts with
means `M / 2 * s y k`. -/
theorem thinning_bound (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (hs0 : ∀ y k, 0 ≤ s y k)
    (hs1 : ∀ y, ∑ k, s y k ≤ p y) (r M : ℕ) (x : K → A) :
    AccX p r M univ x ≤ 2 * ∏ k, ∑' m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
      (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) := by
  have hμ : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
  have hq0 : ∀ b, 0 ≤ qL p s b := qL_nonneg hs0 hs1
  have hq1 : ∑ b, qL p s b = 1 := sum_qL_total hsum
  have hF : ∀ n, 0 ≤ evF x r n ∧ evF x r n ≤ 1 := evF_mem x r
  have h2 := antitone_le_two_mix (fun n => AccX p r n univ x) (AccX_antitone hp hsum r univ x)
    (fun n => AccX_nonneg hp r n univ x) (fun n => AccX_le_one hp hsum r n univ x) M
  have hsm : Summable fun n => poi ((M : ℝ) / 2) n * AccX p r n univ x := h2.1
  have hle : AccX p r M univ x ≤ 2 * ∑' n, poi ((M : ℝ) / 2) n * AccX p r n univ x := h2.2
  have hmix : ∑' n, poi ((M : ℝ) / 2) n * AccX p r n univ x ≤
      mixSum ((M : ℝ) / 2) (qL p s) (evF x r) :=
    Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (labelled_mix hs0 hs1 r n x) (poi_nonneg hμ n))
      hsm (summable_mixSum hμ hq0 hq1 hF)
  rw [poisson_split hμ hq0 hq1 hF] at hmix
  have hind : ∑' n : (K → A) × Option K → ℕ,
        (∏ b, poi ((M : ℝ) / 2 * qL p s b) (n b)) * evF x r n
      = ∏ k, ∑' m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
          (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) :=
    poisson_indep (fun b => (M : ℝ) / 2 * qL p s b) (fun b => mul_nonneg hμ (hq0 b))
      (fun k m => 1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ))
      (fun k m => evFac_mem _ r)
  linarith

/-! ### Content -/

/-- The right side of `thinning_bound` is at most `2`: the bound only says something when the
product over the edges is below `1 / 2`. -/
theorem thinning_rhs_le_two (hs0 : ∀ y k, 0 ≤ s y k) (r M : ℕ) (x : K → A) :
    2 * ∏ k, ∑' m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
      (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) ≤ 2 := by
  have hμ : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
  have hk : ∀ k, 0 ≤ ∑' m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
        (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) ∧
      ∑' m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
        (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) ≤ 1 := by
    intro k
    have hP := hasSum_prod_poi (fun y => (M : ℝ) / 2 * s y k) (fun y => mul_nonneg hμ (hs0 y k))
    have hpn : ∀ m : (K → A) → ℕ, 0 ≤ ∏ y, poi ((M : ℝ) / 2 * s y k) (m y) :=
      fun m => prod_nonneg fun y _ => poi_nonneg (mul_nonneg hμ (hs0 y k)) _
    have hnn : ∀ m : (K → A) → ℕ, 0 ≤ (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
        (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) :=
      fun m => mul_nonneg (hpn m) (evFac_mem _ r).1
    have hle : ∀ m : (K → A) → ℕ, (∏ y, poi ((M : ℝ) / 2 * s y k) (m y)) *
        (1 - (if EvX x r k m then 1 else 0) / ((r + 1)! : ℝ)) ≤
          ∏ y, poi ((M : ℝ) / 2 * s y k) (m y) :=
      fun m => mul_le_of_le_one_right (hpn m) (evFac_mem _ r).2
    have hsf := Summable.of_nonneg_of_le hnn hle hP.summable
    exact ⟨tsum_nonneg hnn, (Summable.tsum_le_tsum hle hsf hP.summable).trans_eq hP.tsum_eq⟩
  have := prod_le_one₀ (s := univ) (fun k _ => (hk k).1) (fun k _ => (hk k).2)
  linarith

/-- All hypotheses of `thinning_bound` and the condition `s y k = 0` when `y k = x k` hold for the
point mass at `0` on one edge with two letters, with `s = 0` and `x = 0`. -/
theorem thinning_hyp_example :
    let p : (Unit → Fin 2) → ℝ := fun y => if y = (fun _ => 0) then 1 else 0
    let s : (Unit → Fin 2) → Unit → ℝ := fun _ _ => 0
    (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧ (∀ y k, 0 ≤ s y k) ∧ (∀ y, ∑ k, s y k ≤ p y) ∧
      (∀ y k, y k = (fun _ : Unit => (0 : Fin 2)) k → s y k = 0) := by
  intro p s
  have hp : ∀ y, 0 ≤ p y := fun y => by simp only [p]; split_ifs <;> norm_num
  exact ⟨hp, by simp [p], fun _ _ => le_rfl, fun y => by simpa [s] using hp y, fun _ _ _ => rfl⟩

/-- The event can hold: with base letter `0`, one edge and the count `1` on the configuration
with letter `1`, one letter other than the base letter is seen. -/
theorem evX_example :
    EvX (fun _ : Unit => (0 : Fin 2)) 1 () (fun y => if y () = 1 then 1 else 0) := by
  show 1 ≤ _
  refine Finset.card_pos.2 ⟨1, ?_⟩
  simp only [mem_erase, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨by decide, fun _ => 1, by simp, rfl⟩

end TTNSTest

#print axioms TTNSTest.thinning_bound
#print axioms TTNSTest.labelled_mix
#print axioms TTNSTest.accF_le_events
#print axioms TTNSTest.AccX_antitone
#print axioms TTNSTest.thinning_rhs_le_two
#print axioms TTNSTest.thinning_hyp_example
#print axioms TTNSTest.evX_example
