import CollList.NegAssoc

/-!
# Lemma 3, first half: the sum of the class probabilities is at most `4 η`

If a uniformly random `r`-subset of `D` is marked with probability at most `2 η`, `0 ≤ η ≤ 1/4`, and the sampling
is negatively associated, then `Σ_u P(|S ∩ Cl u| ≥ 2) ≤ 4 η`.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The probability that a random `r`-subset has at least two elements of the class of `u`. -/
noncomputable def classProb (D : Finset α) (f : α → β) (r : ℕ) (u : β) : ℝ :=
  open Classical in
  (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ cls D f u).card)).card : ℝ) / (D.card.choose r : ℝ)

theorem classProb_nonneg (D : Finset α) (f : α → β) (r : ℕ) (u : β) : 0 ≤ classProb D f r u := by
  unfold classProb; positivity

theorem avg_single {D : Finset α} {r : ℕ} (hr : r ≤ D.card) (f : α → β) (u : β) :
    avgSub D r (indLE1 D f {u}) = 1 - classProb D f r u := by
  classical
  have hT := choose_total_pos hr
  unfold avgSub classProb
  have h1 : ∀ S ∈ D.powersetCard r, indLE1 D f {u} S =
      if (S ∩ cls D f u).card ≤ 1 then 1 else 0 := by
    intro S _
    unfold indLE1
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have h2 := Finset.card_filter_add_card_filter_not (s := D.powersetCard r) (fun S => (S ∩ cls D f u).card ≤ 1)
  rw [Finset.card_powersetCard] at h2
  have h3 : ((D.powersetCard r).filter (fun S => ¬ (S ∩ cls D f u).card ≤ 1)) =
      ((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ cls D f u).card)) := by
    ext S; simp only [mem_filter]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
  rw [h3] at h2
  field_simp
  have : (((D.powersetCard r).filter (fun S => (S ∩ cls D f u).card ≤ 1)).card : ℝ) +
      (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ cls D f u).card)).card : ℝ) = D.card.choose r := by
    exact_mod_cast h2
  linarith

theorem unmarked_iff {D : Finset α} {f : α → β} {S : Finset α} (hS : S ⊆ D) :
    ¬ Marked f S ↔ ∀ u ∈ D.image f, (S ∩ cls D f u).card ≤ 1 := by
  constructor
  · intro h u _
    by_contra hc
    push_neg at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hc
    simp only [cls, mem_inter, mem_filter] at hx hy
    exact h ⟨x, hx.1, y, hy.1, hxy, hx.2.2.trans hy.2.2.symm⟩
  · rintro h ⟨x, hx, y, hy, hxy, hf⟩
    have hxD := hS hx
    have : (S ∩ cls D f (f x)).card ≤ 1 := h (f x) (Finset.mem_image_of_mem f hxD)
    have hmem : x ∈ S ∩ cls D f (f x) := by simp [cls, hx, hxD]
    have hmem' : y ∈ S ∩ cls D f (f x) := by simp [cls, hy, hS hy, hf]
    exact hxy (Finset.card_le_one.1 this x hmem y hmem')

theorem avg_unmarked {D : Finset α} {r : ℕ} (hr : r ≤ D.card) (f : α → β) :
    avgSub D r (indLE1 D f (D.image f)) = 1 - (markedCount D f r : ℝ) / (D.card.choose r : ℝ) := by
  classical
  have hT := choose_total_pos hr
  unfold avgSub markedCount
  have h1 : ∀ S ∈ D.powersetCard r, indLE1 D f (D.image f) S = if ¬ Marked f S then 1 else 0 := by
    intro S hS
    have hSD : S ⊆ D := (Finset.mem_powersetCard.1 hS).1
    unfold indLE1
    by_cases hm : Marked f S
    · have : ¬ ∀ u ∈ D.image f, (S ∩ cls D f u).card ≤ 1 := fun h => (unmarked_iff hSD).2 h hm
      rw [if_neg this, if_neg (not_not.2 hm)]
    · rw [if_pos ((unmarked_iff hSD).1 hm), if_pos hm]
  rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have h2 := Finset.card_filter_add_card_filter_not (s := D.powersetCard r) (fun S => Marked f S)
  rw [Finset.card_powersetCard] at h2
  have : (((D.powersetCard r).filter (fun S => ¬ Marked f S)).card : ℝ) +
      (((D.powersetCard r).filter (Marked f)).card : ℝ) = D.card.choose r := by
    rw [add_comm]; exact_mod_cast h2
  field_simp
  linarith

/-- The sum of the class probabilities is at most `4 η`. -/
theorem sum_classProb_le {D : Finset α} {r : ℕ} (hr : r ≤ D.card) (hNA : NegAssocSample D r) (f : α → β)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hmarked : (markedCount D f r : ℝ) / (D.card.choose r : ℝ) ≤ 2 * η) :
    ∑ u ∈ D.image f, classProb D f r u ≤ 4 * η := by
  have h1 := indLE1_prod hr hNA f (D.image f)
  rw [avg_unmarked hr] at h1
  have h2 : ∏ u ∈ D.image f, avgSub D r (indLE1 D f {u}) ≤ ∏ u ∈ D.image f, Real.exp (- classProb D f r u) := by
    refine Finset.prod_le_prod₀ (fun u _ => avgSub_nonneg (indLE1_nonneg D f {u})) fun u _ => ?_
    rw [avg_single hr]
    have := Real.add_one_le_exp (- classProb D f r u)
    linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at h2
  apply sum_le_of_exp hη0 hη
  linarith

end CollList
