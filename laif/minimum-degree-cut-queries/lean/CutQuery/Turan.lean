import Mathlib

/-!
# A lower bound on the number of edges of a graph with small independent sets
-/

open Finset

namespace CutQuery

variable {V : Type*} [LinearOrder V] (R : V → V → Prop) [DecidableRel R]

/-- The edges `a < b` with `R a b` inside `W`. -/
def edgesIn (W : Finset V) : Finset (V × V) := (W ×ˢ W).filter fun p => p.1 < p.2 ∧ R p.1 p.2

/-- If every independent subset of `W` has at most `α` elements, then `|W|² - α |W| ≤ 2 α |E(W)|`. -/
theorem sq_le_edges (α : ℕ) (hα : 1 ≤ α) (W : Finset V)
    (hind : ∀ A ⊆ W, (∀ a ∈ A, ∀ b ∈ A, a < b → ¬ R a b) → A.card ≤ α) :
    (W.card : ℝ) ^ 2 - α * W.card ≤ 2 * α * (edgesIn R W).card := by
  induction W using Finset.strongInduction with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with hW | ⟨w, hw⟩
    · subst hW
      simp [edgesIn]
    let F := W.powerset.filter fun A => ∀ a ∈ A, ∀ b ∈ A, a < b → ¬ R a b
    have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
    obtain ⟨A, hAF, hmax⟩ := F.exists_max_image card hF
    obtain ⟨hAW, hAi⟩ := mem_filter.mp hAF
    rw [mem_powerset] at hAW
    have hsingle : ({w} : Finset V) ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hw), fun a ha b hb hab => ?_⟩
      rw [mem_singleton] at ha hb
      exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
    have hA1 : 1 ≤ A.card := by simpa using hmax _ hsingle
    have hAα : A.card ≤ α := hind A hAW hAi
    have hnb : ∀ v ∈ W \ A, ∃ a ∈ A, (a < v ∧ R a v) ∨ (v < a ∧ R v a) := by
      intro v hv
      obtain ⟨hvW, hvA⟩ := mem_sdiff.mp hv
      by_contra hc
      push Not at hc
      have hins : insert v A ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvW hAW), fun a ha b hb hab => ?_⟩
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd hab (lt_irrefl _)
        · exact (hc b hb').2 hab
        · exact (hc a ha').1 hab
        · exact hAi a ha' b hb' hab
      have := hmax _ hins
      rw [card_insert_of_notMem hvA] at this
      omega
    choose! g hgA hg using hnb
    let e : V → V × V := fun v => if g v < v then (g v, v) else (v, g v)
    have hsub : edgesIn R (W \ A) ∪ (W \ A).image e ⊆ edgesIn R W := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · simp only [edgesIn, mem_filter, mem_product, mem_sdiff] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
        have hvW := (mem_sdiff.mp hv).1
        have hgW := hAW (hgA v hv)
        rcases hg v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show e v = (g v, v) from if_pos h1]
          simp only [edgesIn, mem_filter, mem_product]
          exact ⟨⟨hgW, hvW⟩, h1, h2⟩
        · rw [show e v = (v, g v) from if_neg (not_lt.mpr h1.le)]
          simp only [edgesIn, mem_filter, mem_product]
          exact ⟨⟨hvW, hgW⟩, h1, h2⟩
    have hdisj : Disjoint (edgesIn R (W \ A)) ((W \ A).image e) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hp'
      simp only [edgesIn, mem_filter, mem_product] at hp
      have hg' := hgA v hv
      apply (mem_sdiff.mp (show g v ∈ W \ A from ?_)).2 hg'
      by_cases h : g v < v
      · simpa [e, h] using hp.1.1
      · simpa [e, h] using hp.1.2
    have hinj : Set.InjOn e (W \ A : Finset V) := by
      intro v hv v' hv' h
      have hvA := (mem_sdiff.mp hv).2
      have hv'A := (mem_sdiff.mp hv').2
      have hgv := hgA v hv
      have hgv' := hgA v' hv'
      simp only [e] at h
      split_ifs at h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
      · exact h2
      · exact absurd (h2 ▸ hgv') hvA
      · exact absurd (h1 ▸ hgv') hvA
      · exact h1
    have hcount : (edgesIn R (W \ A)).card + (W \ A).card ≤ (edgesIn R W).card := by
      have := card_le_card hsub
      rwa [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at this
    have hss : W \ A ⊂ W := sdiff_ssubset hAW (card_pos.mp (by omega))
    have hrec := ih (W \ A) hss fun B hB hBi => hind B (hB.trans sdiff_subset) hBi
    have hcard : ((W \ A).card : ℝ) = (W.card : ℝ) - A.card := by
      rw [card_sdiff_of_subset hAW, Nat.cast_sub (card_le_card hAW)]
    have hc' : ((edgesIn R (W \ A)).card : ℝ) + ((W.card : ℝ) - A.card) ≤ (edgesIn R W).card := by
      rw [← hcard]
      exact_mod_cast hcount
    rw [hcard] at hrec
    have ha1 : (A.card : ℝ) ≤ α := by exact_mod_cast hAα
    have ha2 : (A.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hAW
    have ha0 : (0 : ℝ) ≤ A.card := by positivity
    have hα0 : (0 : ℝ) ≤ α := by positivity
    have key : 0 ≤ ((α : ℝ) - A.card) * (2 * W.card - A.card) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ 2 * α)
    nlinarith

end CutQuery
