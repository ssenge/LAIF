import CollListMain

/-!
# Lemma 5: pair probability after removals, and the size of an extraction

`D ⊆ D₀` are sets of sizes `n ≤ n₀ ≤ 2n`, `n ≥ 256`, and `r/2 ≤ s ≤ r`.
* `pairProb_removal`: the pair probability of `(n, s)` is at most `4.01` times that of `(n₀, r)`.
* `lemma5a`: if `Σ_c μ_c(D₀, r) ≤ 1/32`, then the expected number of colliding pairs of a random
  `s`-subset of `D` is at most `4.01/32`, hence its marked fraction is below `0.126`.
* `lemma5b_sum`: the total size of the extracted sets over all `s`-subsets is at most twice the total
  number of colliding pairs.
-/

namespace U02T1

open Finset CollList CollListMain

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem pairProb_removal {n n₀ r s : ℕ} (hn : 256 ≤ n) (hn₀ : n ≤ n₀) (h2 : n₀ ≤ 2 * n)
    (hr : 2 ≤ r) (hs2 : 2 ≤ s) (hsr : s ≤ r) (hrn : r ≤ n₀) :
    pairProb n s ≤ 401 / 100 * pairProb n₀ r := by
  unfold pairProb
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀' : (n : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have h2' : (n₀ : ℝ) ≤ 2 * n := by exact_mod_cast h2
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hrn' : (r : ℝ) ≤ n₀ := by exact_mod_cast hrn
  have hA : 0 < (n : ℝ) * (n - 1) := by nlinarith
  have hB : 0 < (n₀ : ℝ) * (n₀ - 1) := by nlinarith
  have hC : 0 < (r : ℝ) * (r - 1) := by nlinarith
  rw [div_le_iff₀ hA, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hB]
  have h1 : (s : ℝ) * (s - 1) ≤ r * (r - 1) := by nlinarith
  have h3 : (n₀ : ℝ) * (n₀ - 1) ≤ 401 / 100 * ((n : ℝ) * (n - 1)) := by nlinarith
  calc (s : ℝ) * (s - 1) * (n₀ * (n₀ - 1))
      ≤ (r * (r - 1)) * (401 / 100 * ((n : ℝ) * (n - 1))) :=
        mul_le_mul h1 h3 hB.le hC.le
    _ = _ := by ring

/-- **Lemma 5(a).** -/
theorem lemma5a {D D₀ : Finset α} {f : α → β} {r s : ℕ} (hsub : D ⊆ D₀) (hn : 256 ≤ D.card)
    (h2 : D₀.card ≤ 2 * D.card) (hr : 2 ≤ r) (hs2 : 2 ≤ s) (hsr : s ≤ r) (hrn : r ≤ D₀.card)
    (hsD : s ≤ D.card) (hμ : pairCount D₀ f * pairProb D₀.card r ≤ 1 / 32) :
    pairCount D f * pairProb D.card s ≤ 401 / 100 * (1 / 32) ∧
      markedFrac f D s ≤ 401 / 100 * (1 / 32) := by
  have hq := pairProb_removal hn (card_le_card hsub) h2 hr hs2 hsr hrn
  have hq0 : 0 ≤ pairProb D.card s := by
    unfold pairProb
    have h1 : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have h2 : (256 : ℝ) ≤ D.card := by exact_mod_cast hn
    apply div_nonneg <;> nlinarith
  have hpc := pairCount_mono hsub f
  have hm : pairCount D f * pairProb D.card s ≤ 401 / 100 * (1 / 32) :=
    calc _ ≤ pairCount D₀ f * (401 / 100 * pairProb D₀.card r) :=
          mul_le_mul hpc hq hq0 (pairCount_nonneg _ _)
      _ = 401 / 100 * (pairCount D₀ f * pairProb D₀.card r) := by ring
      _ ≤ _ := by gcongr
  exact ⟨hm, (marked_le_pairs f hs2 hsD).trans hm⟩

/-- Size of the set of repeated elements is at most twice the number of colliding pairs in it. -/
theorem xset_card_le (f : α → β) (S : Finset α) :
    ((xset f S).card : ℝ) ≤ 2 * ∑ u ∈ S.image f, ((S.filter (fun x => f x = u)).card.choose 2 : ℝ) := by
  classical
  have hmaps : ∀ x ∈ xset f S, f x ∈ S.image f := fun x hx =>
    mem_image_of_mem f (mem_filter.1 hx).1
  rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  set k := (S.filter (fun x => f x = u)).card with hk
  have hsub : (xset f S).filter (fun x => f x = u) ⊆ S.filter (fun x => f x = u) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨(mem_filter.1 hx.1).1, hx.2⟩
  by_cases hk2 : 2 ≤ k
  · have h1 : (((xset f S).filter (fun x => f x = u)).card : ℝ) ≤ k := by
      exact_mod_cast card_le_card hsub
    rw [Nat.cast_choose_two]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  · have : (xset f S).filter (fun x => f x = u) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      simp only [xset, mem_filter] at hx
      obtain ⟨⟨hxS, y, hyS, hyx, hfy⟩, hfx⟩ := hx
      apply hk2
      have : ({x, y} : Finset α) ⊆ S.filter (fun x => f x = u) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨hxS, hfx⟩
        · exact mem_filter.2 ⟨hyS, hfy.trans hfx⟩
      have := card_le_card this
      rw [card_pair (Ne.symm hyx)] at this
      exact this
    rw [this]; simp

/-- **Lemma 5(b), summed form.** Over all `s`-subsets of `D`, the extracted sets have total size at
most twice the total number of colliding pairs, `2 · C(n, s) · K(D) · q`. -/
theorem lemma5b_sum {D : Finset α} {f : α → β} {s : ℕ} (hs2 : 2 ≤ s) (hsD : s ≤ D.card) :
    (∑ S ∈ D.powersetCard s, ((xset f S).card : ℝ)) ≤
      2 * ((D.card.choose s : ℝ) * (pairCount D f * pairProb D.card s)) := by
  classical
  have hD : 2 ≤ D.card := hs2.trans hsD
  have step : ∀ S ∈ D.powersetCard s, ((xset f S).card : ℝ) ≤
      2 * ∑ u ∈ D.image f, (((S ∩ cls D f u).card).choose 2 : ℝ) := by
    intro S hS
    have hSD := (mem_powersetCard.1 hS).1
    refine (xset_card_le f S).trans ?_
    gcongr 2 * ?_
    have hS' : S.image f ⊆ D.image f := image_subset_image hSD
    have : ∀ u, ((S.filter (fun x => f x = u)).card.choose 2 : ℝ) = (((S ∩ cls D f u).card).choose 2 : ℝ) := by
      intro u
      congr 3
      ext x
      simp only [cls, mem_filter, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hSD h1, h2⟩
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    simp_rw [this]
    exact sum_le_sum_of_subset_of_nonneg hS' (fun _ _ _ => by positivity)
  calc _ ≤ ∑ S ∈ D.powersetCard s, 2 * ∑ u ∈ D.image f, (((S ∩ cls D f u).card).choose 2 : ℝ) :=
        sum_le_sum step
    _ = 2 * ∑ u ∈ D.image f, ∑ S ∈ D.powersetCard s, (((S ∩ cls D f u).card).choose 2 : ℝ) := by
        rw [← mul_sum, sum_comm]
    _ = _ := by
        congr 1
        rw [sum_congr rfl fun u _ => sum_moment (Cl := cls D f u) (filter_subset _ _) hD hsD]
        rw [← mul_sum]
        unfold pairCount
        simp only [Nat.cast_choose_two, pairProb]
        congr 1
        rw [sum_mul]
        refine sum_congr rfl fun u _ => ?_
        have : (D.card : ℝ) * (D.card - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ D.card := by exact_mod_cast hD
          nlinarith
        field_simp

open scoped Classical in
/-- **Lemma 5(b).** The average size of the extracted set over the marked `s`-subsets is at most
`2 · C(n, s) · K(D) · q / (number of marked s-subsets)`. -/
theorem lemma5b {D : Finset α} {f : α → β} {s : ℕ} (hs2 : 2 ≤ s) (hsD : s ≤ D.card) :
    (∑ S ∈ (D.powersetCard s).filter (Marked f), ((xset f S).card : ℝ)) ≤
      2 * ((D.card.choose s : ℝ) * (pairCount D f * pairProb D.card s)) := by
  classical
  refine le_trans ?_ (lemma5b_sum (f := f) hs2 hsD)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-! ## Non-vacuity -/

/-- An injective function has no colliding pair, so the hypothesis of Lemma 5(a) holds. -/
theorem lemma5a_content :
    pairCount (range 256) (id : ℕ → ℕ) * pairProb (range 256).card 2 ≤ 1 / 32 ∧
      markedFrac (id : ℕ → ℕ) (range 256) 2 ≤ 401 / 100 * (1 / 32) := by
  have h0 : pairCount (range 256) (id : ℕ → ℕ) = 0 := by
    unfold pairCount
    refine sum_eq_zero fun u _ => ?_
    have : (cls (range 256) (id : ℕ → ℕ) u).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [cls, mem_filter, id] at ha hb
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have := lemma5a (D := range 256) (D₀ := range 256) (f := (id : ℕ → ℕ)) (r := 2) (s := 2)
    Subset.rfl (by simp) (by simp) le_rfl le_rfl le_rfl (by simp) (by simp) (by simp [h0])
  exact ⟨by simp [h0], this.2⟩

/-- Without the hypothesis on `Σ μ_c` the conclusion fails: for a constant function every pair collides. -/
theorem lemma5a_needs_mu :
    ¬ (markedFrac (fun _ : ℕ => (0 : ℕ)) (range 256) 2 ≤ 401 / 100 * (1 / 32)) := by
  have hm : markedCount (range 256) (fun _ : ℕ => (0 : ℕ)) 2 = (range 256).card.choose 2 := by
    unfold markedCount
    rw [← card_powersetCard 2 (range 256)]
    congr 1
    ext S
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hS
    have hc := (mem_powersetCard.1 hS).2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
    exact ⟨x, by simp, y, by simp, hxy, rfl⟩
  unfold markedFrac
  rw [hm, div_self (by
    have : 0 < (range 256).card.choose 2 := Nat.choose_pos (by simp)
    exact_mod_cast this.ne')]
  norm_num

end U02T1
