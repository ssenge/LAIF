import Targets.Defs

/-!
# T01: collision pairs, classes and removal of classes

The number `K = sum_u C(c_u, 2)` of colliding pairs is `pairCount` of the full domain, and equals the number of
pairs `a < b` with `f a = f b`. Every class contributes at least one pair, so a set of classes has at most `K`
elements and the total size of the classes is at most `2K`. Removing the values of an admissible extraction
removes exactly those classes and the pairs inside them.
-/

namespace Targets
open CollList CollListMain

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
set_option linter.unusedSectionVars false

theorem mem_classes_iff {D : Finset α} {f : α → β} {u : β} :
    u ∈ classes D f ↔ u ∈ D.image f ∧ 2 ≤ (cls D f u).card := by
  simp [classes, cls]

theorem classes_subset_image (D : Finset α) (f : α → β) : classes D f ⊆ D.image f :=
  fun _ h => (mem_classes_iff.mp h).1

/-- pairs `a < b` of a finset of a linear order are counted by `choose 2`. -/
theorem card_lt_pairs {γ : Type} [LinearOrder γ] [DecidableEq γ] (S : Finset γ) :
    ((S ×ˢ S).filter fun p : γ × γ => p.1 < p.2).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset γ)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hp.2.ne⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp.1.1
    · exact hp.1.2
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    have h1 := hp.2
    have h2 := hq.2
    have e1 : p.1 ∈ ({q.1, q.2} : Finset γ) := by rw [← h]; simp
    have e2 : p.2 ∈ ({q.1, q.2} : Finset γ) := by rw [← h]; simp
    have e3 : q.1 ∈ ({p.1, p.2} : Finset γ) := by rw [h]; simp
    have e4 : q.2 ∈ ({p.1, p.2} : Finset γ) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3 e4
    apply Prod.ext <;> rcases e1 with h | h <;> rcases e2 with h' | h' <;> rcases e3 with h'' | h'' <;>
      rcases e4 with h''' | h''' <;> order
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1 (by simp), hs.1 (by simp)⟩, h⟩
    · refine ⟨(b, a), ?_, Finset.pair_comm _ _⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1 (by simp), hs.1 (by simp)⟩, h⟩

theorem pairCount_eq_collPairs {N M : ℕ} (f : Fin N → Fin M) :
    pairCount (Finset.univ : Finset (Fin N)) f = (collPairs f : ℝ) := by
  unfold collPairs pairCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin N => f p.1)
    (t := (Finset.univ : Finset (Fin N)).image f)]
  · push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← card_lt_pairs]
    congr 2
    ext p
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, h1.trans h2.symm⟩, h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, h2.symm.trans h3⟩, h1⟩
  · intro p _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem classes_card_le_pairCount (D : Finset α) (f : α → β) :
    ((classes D f).card : ℝ) ≤ pairCount D f := by
  unfold pairCount
  calc ((classes D f).card : ℝ) = ∑ _u ∈ classes D f, (1:ℝ) := by simp
    _ ≤ ∑ u ∈ classes D f, ((cls D f u).card.choose 2 : ℝ) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have := (mem_classes_iff.mp hu).2
      exact_mod_cast Nat.choose_pos this
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_image D f)
      (fun _ _ _ => Nat.cast_nonneg _)

theorem sum_class_sizes_le (D : Finset α) (f : α → β) :
    ∑ u ∈ classes D f, ((cls D f u).card : ℝ) ≤ 2 * pairCount D f := by
  unfold pairCount
  calc ∑ u ∈ classes D f, ((cls D f u).card : ℝ)
      ≤ ∑ u ∈ classes D f, 2 * ((cls D f u).card.choose 2 : ℝ) :=
        Finset.sum_le_sum fun u hu => removed_pairs (mem_classes_iff.mp hu).2
    _ = 2 * ∑ u ∈ classes D f, ((cls D f u).card.choose 2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ u ∈ D.image f, ((cls D f u).card.choose 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_image D f)
        (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num)

theorem cls_restrictDom_of_mem {D : Finset α} {f : α → β} {X : Finset α} {u : β}
    (hu : u ∈ X.image f) : cls (restrictDom D f X) f u = ∅ := by
  ext x
  simp only [cls, restrictDom, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, h1⟩, h2⟩
  exact h1 (h2 ▸ hu)

theorem cls_restrictDom_of_not_mem {D : Finset α} {f : α → β} {X : Finset α} {u : β}
    (hu : u ∉ X.image f) : cls (restrictDom D f X) f u = cls D f u := by
  ext x
  simp only [cls, restrictDom, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h, _⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨h, h2 ▸ hu⟩, h2⟩

theorem image_restrictDom (D : Finset α) (f : α → β) (X : Finset α) :
    (restrictDom D f X).image f = D.image f \ X.image f := by
  ext u
  simp only [restrictDom, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hn⟩
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, hn⟩, rfl⟩

theorem restrictDom_classes {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) :
    classes (restrictDom D f X) f = classes D f \ X.image f ∧
    pairCount (restrictDom D f X) f + ∑ u ∈ X.image f, (((cls D f u).card).choose 2 : ℝ) = pairCount D f := by
  have _ := hX
  constructor
  · ext u
    rw [Finset.mem_sdiff, mem_classes_iff, mem_classes_iff, image_restrictDom, Finset.mem_sdiff]
    by_cases hu : u ∈ X.image f
    · simp [hu, cls_restrictDom_of_mem hu]
    · simp [hu, cls_restrictDom_of_not_mem hu]
  · unfold pairCount
    rw [image_restrictDom]
    have hsub : X.image f ⊆ D.image f := Finset.image_subset_image hXD
    rw [← Finset.sum_sdiff hsub (f := fun u => ((cls D f u).card.choose 2 : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [cls_restrictDom_of_not_mem (Finset.mem_sdiff.mp hu).2]

theorem classes_card_mono {D E : Finset α} (h : D ⊆ E) (f : α → β) :
    (classes D f).card ≤ (classes E f).card := by
  refine Finset.card_le_card fun u hu => ?_
  rw [mem_classes_iff] at hu ⊢
  refine ⟨Finset.image_subset_image h hu.1, hu.2.trans (Finset.card_le_card ?_)⟩
  exact Finset.filter_subset_filter _ h

theorem link_content : (classes (Finset.range 3) (fun _ : ℕ => (0:ℕ))).card = 1 ∧
    pairCount (Finset.range 3) (fun _ : ℕ => (0:ℕ)) = 3 ∧
    ∑ u ∈ classes (Finset.range 3) (fun _ : ℕ => (0:ℕ)), (((cls (Finset.range 3) (fun _ : ℕ => (0:ℕ)) u).card : ℕ) : ℝ)
      ≤ 2 * pairCount (Finset.range 3) (fun _ : ℕ => (0:ℕ)) := by
  have hc : classes (Finset.range 3) (fun _ : ℕ => (0:ℕ)) = {0} := by decide
  have hp : pairCount (Finset.range 3) (fun _ : ℕ => (0:ℕ)) = 3 := by
    have : (Finset.range 3).image (fun _ : ℕ => (0:ℕ)) = {0} := by decide
    have h3 : (cls (Finset.range 3) (fun _ : ℕ => (0:ℕ)) 0).card = 3 := by decide
    simp [pairCount, this, h3]
  have h3 : (cls (Finset.range 3) (fun _ : ℕ => (0:ℕ)) 0).card = 3 := by decide
  refine ⟨by rw [hc]; rfl, hp, ?_⟩
  rw [hc, hp]
  simp [h3]

theorem link_needs_admissible : ¬ (Admissible (fun x : ℕ => x / 2) {0}) ∧
    classes (restrictDom (Finset.range 4) (fun x : ℕ => x / 2) {0}) (fun x : ℕ => x / 2) ≠
      classes (Finset.range 4) (fun x : ℕ => x / 2) := by
  refine ⟨?_, by decide⟩
  rintro ⟨_, h⟩
  obtain ⟨y, hy, hne, _⟩ := h 0 (by simp)
  exact hne (by simpa using hy)

end
end Targets
