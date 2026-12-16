import Mathlib

/-!
Counting the `n1`-subsets `U1` of a ground set `X` for which a fixed family `A` of pairwise disjoint
`q`-sets has a prescribed type: exactly `p1` sets of `A` meet `U1` in one point, exactly `p2` in two
points, and none in more than two.
-/

namespace U01C7

open Finset

variable {α : Type*} [DecidableEq α]

lemma union_inter_of (S T V : Finset α) (hTS : T ⊆ S) (hV : ∀ x ∈ V, x ∉ S) :
    (T ∪ V) ∩ S = T ∧ (T ∪ V) \ S = V := by
  constructor
  · ext x; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd hx (hV x h)
    · intro hx; exact ⟨Or.inl hx, hTS hx⟩
  · ext x; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd (hTS h) hx
      · exact h
    · intro hx; exact ⟨Or.inr hx, hV x hx⟩

/-- Splitting a subset along `S`: the `n1`-subsets `U1` of `X` with `|U1 ∩ S| = j` whose part outside
`S` satisfies `Pr` are counted by `C(|S|, j)` times the number of admissible parts. -/
lemma split_count (X S : Finset α) (hS : S ⊆ X) (n1 j : ℕ) (hj : j ≤ n1) (Pr : Finset α → Prop)
    [DecidablePred Pr] :
    ((X.powersetCard n1).filter (fun U => (U ∩ S).card = j ∧ Pr (U \ S))).card =
      S.card.choose j * (((X \ S).powersetCard (n1 - j)).filter Pr).card := by
  rw [← card_powersetCard j S, ← card_product]
  symm
  refine card_nbij' (fun TV => TV.1 ∪ TV.2) (fun U => (U ∩ S, U \ S)) ?_ ?_ ?_ ?_
  · intro TV h
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨hTS, hTc⟩, ⟨⟨hV, hVc⟩, hPr⟩⟩ := h
    have hVS : ∀ x ∈ TV.2, x ∉ S := fun x hx => (mem_sdiff.1 (hV hx)).2
    have hVX : TV.2 ⊆ X := fun x hx => (mem_sdiff.1 (hV hx)).1
    obtain ⟨e1, e2⟩ := union_inter_of S TV.1 TV.2 hTS hVS
    have hdis : Disjoint TV.1 TV.2 := disjoint_left.2 fun x hx hx2 => hVS x hx2 (hTS hx)
    rw [Finset.mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hTS.trans hS) hVX, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, hTc, hVc]; omega
    · rw [e1, hTc]
    · rw [e2]; exact hPr
  · intro U h
    rw [Finset.mem_coe, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨hUX, hUc⟩, hj', hPr⟩ := h
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_filter, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hj'⟩, ⟨⟨?_, ?_⟩, hPr⟩⟩
    · intro x hx
      rw [mem_sdiff] at hx ⊢
      exact ⟨hUX hx.1, hx.2⟩
    · show (U \ S).card = n1 - j
      have := card_inter_add_card_sdiff U S
      omega
  · intro TV h
    rw [Finset.mem_coe, mem_product, mem_powersetCard, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨hTS, hTc⟩, ⟨⟨hV, hVc⟩, hPr⟩⟩ := h
    have hVS : ∀ x ∈ TV.2, x ∉ S := fun x hx => (mem_sdiff.1 (hV hx)).2
    obtain ⟨e1, e2⟩ := union_inter_of S TV.1 TV.2 hTS hVS
    simp only [e1, e2]
  · intro U h
    simp only
    rw [union_comm]; exact sdiff_union_inter U S

/-- The coefficient `C(p,p1+p2) C(p1+p2,p2) q^p1 C(q,2)^p2`. -/
def Fco (q p p1 p2 : ℕ) : ℕ := p.choose (p1 + p2) * (p1 + p2).choose p2 * q ^ p1 * (q.choose 2) ^ p2

lemma Fco_zero (q p1 p2 : ℕ) : Fco q 0 p1 p2 = if p1 + p2 = 0 then 1 else 0 := by
  unfold Fco
  by_cases h : p1 + p2 = 0
  · obtain ⟨rfl, rfl⟩ : p1 = 0 ∧ p2 = 0 := by omega
    simp
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma Fco_succ (q p p1 p2 : ℕ) :
    Fco q (p + 1) p1 p2 = Fco q p p1 p2 + (if 1 ≤ p1 then q * Fco q p (p1 - 1) p2 else 0)
      + (if 1 ≤ p2 then q.choose 2 * Fco q p p1 (p2 - 1) else 0) := by
  unfold Fco
  rcases p1 with _ | a <;> rcases p2 with _ | b
  · simp
  · have h1 := Nat.choose_succ_succ' p b
    simp only [Nat.zero_add, Nat.add_zero, Nat.choose_self, pow_zero, Nat.add_sub_cancel,
      show ¬ (1 ≤ 0) by omega, show 1 ≤ b + 1 by omega, if_false, if_true]
    rw [h1]; ring
  · have h1 := Nat.choose_succ_succ' p a
    simp only [Nat.zero_add, Nat.add_zero, Nat.choose_zero_right, pow_zero, Nat.add_sub_cancel,
      show ¬ (1 ≤ 0) by omega, show 1 ≤ a + 1 by omega, if_false, if_true]
    rw [h1]; ring
  · have h1 := Nat.choose_succ_succ' p (a + b + 1)
    have h2 := Nat.choose_succ_succ' (a + b + 1) b
    simp only [Nat.add_sub_cancel, show 1 ≤ a + 1 by omega, show 1 ≤ b + 1 by omega, if_true]
    rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
      show a + 1 + b = a + b + 1 by ring, h1, h2]
    ring

/-- The number of sets of `A` meeting `U` in exactly `j` points. -/
def prof (A : Finset (Finset α)) (U : Finset α) (j : ℕ) : ℕ :=
  (A.filter fun S => (S ∩ U).card = j).card

/-- `A` has type `(p1,p2)` with respect to `U`: no set meets `U` in more than two points, exactly
`p1` sets meet it in one point and exactly `p2` in two points. -/
def GoodType (A : Finset (Finset α)) (U : Finset α) (p1 p2 : ℕ) : Prop :=
  (∀ S ∈ A, (S ∩ U).card ≤ 2) ∧ prof A U 1 = p1 ∧ prof A U 2 = p2

lemma prof_insert (A : Finset (Finset α)) (S U : Finset α) (hS : S ∉ A) (i : ℕ) :
    prof (insert S A) U i = prof A U i + if (S ∩ U).card = i then 1 else 0 := by
  unfold prof
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hS])]
  · simp

lemma inter_sdiff_eq (T S U : Finset α) (h : Disjoint T S) : T ∩ (U \ S) = T ∩ U := by
  ext x; simp only [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨hT, hU, _⟩; exact ⟨hT, hU⟩
  · rintro ⟨hT, hU⟩; exact ⟨hT, hU, disjoint_left.1 h hT⟩

lemma prof_sdiff (A : Finset (Finset α)) (S U : Finset α) (h : ∀ T ∈ A, Disjoint T S) (i : ℕ) :
    prof A (U \ S) i = prof A U i := by
  unfold prof
  congr 1
  refine filter_congr fun T hT => ?_
  rw [inter_sdiff_eq T S U (h T hT)]

lemma good_sdiff (A : Finset (Finset α)) (S U : Finset α) (h : ∀ T ∈ A, Disjoint T S) (p1 p2 : ℕ) :
    GoodType A (U \ S) p1 p2 ↔ GoodType A U p1 p2 := by
  unfold GoodType
  rw [prof_sdiff A S U h, prof_sdiff A S U h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun T hT => by rw [← inter_sdiff_eq T S U (h T hT)]; exact h1 T hT, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun T hT => by rw [inter_sdiff_eq T S U (h T hT)]; exact h1 T hT, h2⟩

lemma good_insert (A : Finset (Finset α)) (S U : Finset α) (hS : S ∉ A)
    (h : ∀ T ∈ A, Disjoint T S) (p1 p2 : ℕ) :
    GoodType (insert S A) U p1 p2 ↔
      ((S ∩ U).card = 0 ∧ GoodType A (U \ S) p1 p2) ∨
      ((S ∩ U).card = 1 ∧ 1 ≤ p1 ∧ GoodType A (U \ S) (p1 - 1) p2) ∨
      ((S ∩ U).card = 2 ∧ 1 ≤ p2 ∧ GoodType A (U \ S) p1 (p2 - 1)) := by
  rw [good_sdiff A S U h, good_sdiff A S U h, good_sdiff A S U h]
  unfold GoodType
  rw [prof_insert A S U hS 1, prof_insert A S U hS 2, forall_mem_insert]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    by_cases c0 : (S ∩ U).card = 0
    · left; refine ⟨c0, h3, ?_, ?_⟩ <;> simp_all
    by_cases c1 : (S ∩ U).card = 1
    · right; left; refine ⟨c1, ?_, h3, ?_, ?_⟩ <;> simp_all <;> omega
    right; right
    have c2 : (S ∩ U).card = 2 := by omega
    refine ⟨c2, ?_, h3, ?_, ?_⟩ <;> simp_all <;> omega
  · rintro (⟨c0, h3, h4, h5⟩ | ⟨c1, hp, h3, h4, h5⟩ | ⟨c2, hp, h3, h4, h5⟩)
    · refine ⟨⟨by omega, h3⟩, ?_, ?_⟩ <;> simp_all
    · refine ⟨⟨by omega, h3⟩, ?_, ?_⟩ <;> simp_all <;> omega
    · refine ⟨⟨by omega, h3⟩, ?_, ?_⟩ <;> simp_all <;> omega

open Classical in
/-- One branch of the recursion: the `n1`-subsets `U` of `X` meeting `S` in exactly `j` points whose
outside part has type `(p1', p2')` for the remaining family `A`. -/
lemma branch (q : ℕ) (A : Finset (Finset α)) (S X : Finset α) (hSX : S ⊆ X) (hSq : S.card = q)
    (IH : ∀ n1' p1' p2', (((X \ S).powersetCard n1').filter (fun U => GoodType A U p1' p2')).card =
      if p1' + 2 * p2' ≤ n1' then Fco q A.card p1' p2' * ((X \ S).card - A.card * q).choose
        (n1' - (p1' + 2 * p2')) else 0)
    (n1 j p1' p2' s : ℕ) (hs : p1' + 2 * p2' + j = s) :
    ((X.powersetCard n1).filter (fun U => (U ∩ S).card = j ∧ GoodType A (U \ S) p1' p2')).card =
      if s ≤ n1 then q.choose j * Fco q A.card p1' p2' *
        (X.card - (A.card + 1) * q).choose (n1 - s) else 0 := by
  by_cases hj : j ≤ n1
  · rw [split_count X S hSX n1 j hj (fun V => GoodType A V p1' p2'), IH, hSq]
    have hc : (X \ S).card = X.card - q := by rw [card_sdiff_of_subset hSX, hSq]
    rw [hc]
    by_cases h : s ≤ n1
    · rw [if_pos h, if_pos (by omega)]
      have e1 : X.card - q - A.card * q = X.card - (A.card + 1) * q := by
        rw [Nat.sub_sub, add_mul, one_mul, add_comm]
      have e2 : n1 - j - (p1' + 2 * p2') = n1 - s := by omega
      rw [e1, e2]; ring
    · rw [if_neg h, if_neg (by omega)]; simp
  · rw [if_neg (by omega)]
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun U hU => ?_)
    rw [mem_powersetCard] at hU
    intro hc
    have := card_le_card (inter_subset_right (s₁ := S) (s₂ := U))
    have h2 := card_le_card (inter_subset_left (s₁ := U) (s₂ := S))
    omega

open Classical in
/-- Exact count of the `n1`-subsets of `X` for which the disjoint family `A` of `q`-sets has type
`(p1,p2)`: `C(p,p1+p2) C(p1+p2,p2) q^p1 C(q,2)^p2 C(|X| - pq, n1 - s)` with `s = p1 + 2 p2`
(and none when `n1 < s`). -/
theorem count_type (q : ℕ) (A : Finset (Finset α)) (hq : ∀ S ∈ A, S.card = q)
    (hd : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T) (X : Finset α) (hX : ∀ S ∈ A, S ⊆ X)
    (n1 p1 p2 : ℕ) :
    ((X.powersetCard n1).filter (fun U => GoodType A U p1 p2)).card =
      if p1 + 2 * p2 ≤ n1 then Fco q A.card p1 p2 * (X.card - A.card * q).choose (n1 - (p1 + 2 * p2))
      else 0 := by
  revert hq hd X
  induction A using Finset.induction_on generalizing n1 p1 p2 with
  | empty =>
    intro hq hd X hX
    have hg : ∀ U, GoodType (∅ : Finset (Finset α)) U p1 p2 ↔ (p1 = 0 ∧ p2 = 0) := by
      intro U; simp [GoodType, prof, eq_comm]
    by_cases h : p1 = 0 ∧ p2 = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [filter_true_of_mem (fun U _ => (hg U).2 ⟨rfl, rfl⟩)]
      simp [Fco, card_powersetCard]
    · rw [filter_false_of_mem (fun U _ => fun hh => h ((hg U).1 hh))]
      simp only [card_empty, zero_mul, Nat.sub_zero]
      rw [Fco_zero]
      by_cases hs : p1 + 2 * p2 ≤ n1
      · rw [if_pos hs, if_neg (by omega)]; simp
      · rw [if_neg hs]
  | insert S A hS ih =>
    intro hq hd X hX
    have hSq : S.card = q := hq S (mem_insert_self S A)
    have hSX : S ⊆ X := hX S (mem_insert_self S A)
    have hdA : ∀ T ∈ A, Disjoint T S := fun T hT =>
      hd T (mem_insert_of_mem hT) S (mem_insert_self S A) (fun h => hS (h ▸ hT))
    have hIH : ∀ n1' p1' p2', (((X \ S).powersetCard n1').filter (fun U => GoodType A U p1' p2')).card =
        if p1' + 2 * p2' ≤ n1' then Fco q A.card p1' p2' * ((X \ S).card - A.card * q).choose
          (n1' - (p1' + 2 * p2')) else 0 := by
      intro n1' p1' p2'
      refine ih n1' p1' p2' (fun T hT => hq T (mem_insert_of_mem hT))
        (fun T hT T' hT' hne => hd T (mem_insert_of_mem hT) T' (mem_insert_of_mem hT') hne)
        (X \ S) (fun T hT => ?_)
      exact subset_sdiff.2 ⟨hX T (mem_insert_of_mem hT), hdA T hT⟩
    rw [card_insert_of_notMem hS]
    -- decompose by the size of the intersection with S
    have hsplit : ((X.powersetCard n1).filter (fun U => GoodType (insert S A) U p1 p2)) =
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 0 ∧ GoodType A (U \ S) p1 p2)) ∪
        (((X.powersetCard n1).filter (fun U => (U ∩ S).card = 1 ∧ (1 ≤ p1 ∧ GoodType A (U \ S) (p1 - 1) p2))) ∪
         ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 2 ∧ (1 ≤ p2 ∧ GoodType A (U \ S) p1 (p2 - 1))))) := by
      ext U
      simp only [mem_filter, mem_union, good_insert A S U hS hdA, inter_comm U S]
      tauto
    have d01 : Disjoint
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 0 ∧ GoodType A (U \ S) p1 p2))
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 1 ∧ (1 ≤ p1 ∧ GoodType A (U \ S) (p1 - 1) p2))) :=
      disjoint_filter.2 fun U _ h1 h2 => by omega
    have d02 : Disjoint
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 0 ∧ GoodType A (U \ S) p1 p2))
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 2 ∧ (1 ≤ p2 ∧ GoodType A (U \ S) p1 (p2 - 1)))) :=
      disjoint_filter.2 fun U _ h1 h2 => by omega
    have d12 : Disjoint
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 1 ∧ (1 ≤ p1 ∧ GoodType A (U \ S) (p1 - 1) p2)))
        ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 2 ∧ (1 ≤ p2 ∧ GoodType A (U \ S) p1 (p2 - 1)))) :=
      disjoint_filter.2 fun U _ h1 h2 => by omega
    rw [hsplit, card_union_of_disjoint (disjoint_union_right.2 ⟨d01, d02⟩),
      card_union_of_disjoint d12]
    have b0 := branch q A S X hSX hSq hIH n1 0 p1 p2 (p1 + 2 * p2) (by omega)
    have b1 : ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 1 ∧
        (1 ≤ p1 ∧ GoodType A (U \ S) (p1 - 1) p2))).card =
        if 1 ≤ p1 then (if p1 + 2 * p2 ≤ n1 then q.choose 1 * Fco q A.card (p1 - 1) p2 *
          (X.card - (A.card + 1) * q).choose (n1 - (p1 + 2 * p2)) else 0) else 0 := by
      by_cases hp1 : 1 ≤ p1
      · rw [if_pos hp1]
        have := branch q A S X hSX hSq hIH n1 1 (p1 - 1) p2 (p1 + 2 * p2) (by omega)
        simpa [hp1] using this
      · rw [if_neg hp1]
        simp [hp1]
    have b2 : ((X.powersetCard n1).filter (fun U => (U ∩ S).card = 2 ∧
        (1 ≤ p2 ∧ GoodType A (U \ S) p1 (p2 - 1)))).card =
        if 1 ≤ p2 then (if p1 + 2 * p2 ≤ n1 then q.choose 2 * Fco q A.card p1 (p2 - 1) *
          (X.card - (A.card + 1) * q).choose (n1 - (p1 + 2 * p2)) else 0) else 0 := by
      by_cases hp2 : 1 ≤ p2
      · rw [if_pos hp2]
        have := branch q A S X hSX hSq hIH n1 2 p1 (p2 - 1) (p1 + 2 * p2) (by omega)
        simpa [hp2] using this
      · rw [if_neg hp2]
        simp [hp2]
    rw [b0, b1, b2, Fco_succ]
    by_cases hs : p1 + 2 * p2 ≤ n1
    · simp only [hs, if_true, Nat.choose_zero_right, one_mul, Nat.choose_one_right]
      split_ifs <;> ring
    · simp [hs]

end U01C7
