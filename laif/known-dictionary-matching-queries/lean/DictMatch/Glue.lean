import DictMatch.Plumbing

/-!
# From the walk to the longest left and right parts

The longest string of a set that is a prefix of the matched prefix `r` of the walk (`longestIn`) gives `α*` (after
reversal) and `β*`.
-/

namespace DictMatch

open Classical

variable {α : Type} [Inhabited α]

/-- The longest string of `Z` that is a prefix of `r`, or `[]` if there is none. -/
noncomputable def longestIn {β : Type} (Z : Finset (List β)) (r : List β) : List β :=
  if h : (Z.filter (· <+: r)).Nonempty then (Finset.exists_max_image _ List.length h).choose else []

theorem longestIn_spec {β : Type} {Z : Finset (List β)} {r : List β} (h : (Z.filter (· <+: r)).Nonempty) :
    longestIn Z r ∈ Z ∧ longestIn Z r <+: r ∧ ∀ z ∈ Z, z <+: r → z.length ≤ (longestIn Z r).length := by
  unfold longestIn
  rw [dif_pos h]
  obtain ⟨hm, hmax⟩ := (Finset.exists_max_image _ List.length h).choose_spec
  rw [Finset.mem_filter] at hm
  exact ⟨hm.1, hm.2, fun z hz hzr => hmax z (Finset.mem_filter.2 ⟨hz, hzr⟩)⟩

theorem longestIn_empty {β : Type} {Z : Finset (List β)} {r : List β} (h : ¬ (Z.filter (· <+: r)).Nonempty) :
    longestIn Z r = [] := by
  unfold longestIn; rw [dif_neg h]

/-- The longest left part that ends the text at `l`, from the matched prefix `r` of the walk on the reversed text. -/
theorem left_glue (x : ℕ → α) (l : ℕ) (P : Finset (List α)) (r : List α)
    (hr1 : ∀ i < r.length, r[i]? = some (uOf x true l i)) (hr2 : r.length ≤ l + 1)
    (hmax : ∀ z ∈ P.image List.reverse, z.length ≤ l + 1 → (∀ i < z.length, z[i]? = some (uOf x true l i)) →
      z.length ≤ r.length) :
    IsLongestEnding x l P (longestIn (P.image List.reverse) r).reverse := by
  have key : ∀ p ∈ P, EndsAt x l p ↔ p.reverse <+: r := by
    intro p hp
    have hz : p.reverse ∈ P.image List.reverse := Finset.mem_image.2 ⟨p, hp, rfl⟩
    have hget : ∀ i < p.length, p.reverse[i]? = p[p.length - 1 - i]? := by
      intro i hi; rw [List.getElem?_reverse (by omega)]
    constructor
    · intro hend
      have hu : ∀ i < p.reverse.length, p.reverse[i]? = some (uOf x true l i) := by
        intro i hi
        rw [List.length_reverse] at hi
        rw [hget i hi, hend.2 _ (by omega)]
        simp only [uOf, if_true]
        congr 2; have := hend.1; omega
      have hle := hmax _ hz (by rw [List.length_reverse]; exact hend.1) hu
      have hle' : p.length ≤ r.length := by simpa using hle
      rw [prefix_iff_getElem]
      refine ⟨hle, fun k hk => ?_⟩
      rw [hu k hk, hr1 k (by rw [List.length_reverse] at hk; omega)]
    · intro hpre
      rw [prefix_iff_getElem] at hpre
      rw [List.length_reverse] at hpre
      obtain ⟨hlen, hk⟩ := hpre
      refine ⟨by omega, fun k hk' => ?_⟩
      have := hk (p.length - 1 - k) (by omega)
      rw [hget _ (by omega), show p.length - 1 - (p.length - 1 - k) = k by omega] at this
      rw [this, hr1 _ (by omega)]
      simp only [uOf, if_true]
      congr 2; omega
  have himg : ∀ z ∈ P.image List.reverse, ∃ p ∈ P, p.reverse = z := fun z hz => Finset.mem_image.1 hz
  by_cases hne : ((P.image List.reverse).filter (· <+: r)).Nonempty
  · obtain ⟨h1, h2, h3⟩ := longestIn_spec hne
    obtain ⟨p, hp, hpz⟩ := himg _ h1
    refine ⟨Or.inr ⟨?_, ?_⟩, fun p' hp' he => ?_⟩
    · rw [← hpz, List.reverse_reverse]; exact hp
    · rw [← hpz, List.reverse_reverse]
      exact (key p hp).2 (hpz ▸ h2)
    · have := h3 p'.reverse (Finset.mem_image.2 ⟨p', hp', rfl⟩) ((key p' hp').1 he)
      simpa using this
  · refine ⟨Or.inl (by rw [longestIn_empty hne]; rfl), fun p' hp' he => ?_⟩
    exact absurd ⟨p'.reverse, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p', hp', rfl⟩, (key p' hp').1 he⟩⟩ hne

/-- The longest right part that starts the text at `ρ`, from the matched prefix `r` of the walk on the text. -/
theorem right_glue (x : ℕ → α) (n ρ : ℕ) (P : Finset (List α)) (r : List α)
    (hr1 : ∀ i < r.length, r[i]? = some (x (ρ + i))) (hr2 : r.length ≤ n - ρ)
    (hmax : ∀ z ∈ P, z.length ≤ n - ρ → (∀ i < z.length, z[i]? = some (x (ρ + i))) → z.length ≤ r.length)
    (hρ : ρ ≤ n) :
    IsLongestStarting x n ρ P (longestIn P r) := by
  have key : ∀ p ∈ P, StartsAt x n ρ p ↔ p <+: r := by
    intro p hp
    constructor
    · intro hst
      have hle := hmax p hp (by have := hst.1; omega) hst.2
      rw [prefix_iff_getElem]
      exact ⟨hle, fun k hk => by rw [hst.2 k hk, hr1 k (by omega)]⟩
    · intro hpre
      rw [prefix_iff_getElem] at hpre
      obtain ⟨hlen, hk⟩ := hpre
      exact ⟨by omega, fun k hk' => by rw [hk k hk', hr1 k (by omega)]⟩
  by_cases hne : (P.filter (· <+: r)).Nonempty
  · obtain ⟨h1, h2, h3⟩ := longestIn_spec hne
    refine ⟨Or.inr ⟨h1, (key _ h1).2 h2⟩, fun p' hp' he => h3 p' hp' ((key p' hp').1 he)⟩
  · refine ⟨Or.inl (longestIn_empty hne), fun p' hp' he => ?_⟩
    exact absurd ⟨p', Finset.mem_filter.2 ⟨hp', (key p' hp').1 he⟩⟩ hne

end DictMatch
