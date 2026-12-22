import Mathlib
import Histogram.Weak
import Histogram.Model

/-!
# Lemma 3: runs of weak records and valleys

A weak left record of `p` is `j ≤ p` with `h j ≤ h i` for all `i ∈ (j, p]`; weak right records mirror this. A *valley*
is a maximal run `[x, e]` of equal heights in `[0, n)` whose two neighbours are both higher, a missing neighbour
counting as higher. In a window `[lo, p]` the weak left records form maximal runs of consecutive positions;
`runsL` counts the outer ends (the leftmost positions) of these runs. Lemma 3: `runsL ≤ V + 2` where `V` is the number
of valleys of the histogram.
-/

namespace Histogram

open Finset
open scoped Classical

/-- `j` is a weak right record of `p`. -/
def IsWeakR (h : ℤ → ℝ) (p j : ℤ) : Prop := p ≤ j ∧ ∀ i, p ≤ i → i < j → h j ≤ h i

/-- `[x, e]` is a valley of the histogram on `[0, n)`. -/
def IsValley (h : ℤ → ℝ) (n : ℕ) (x e : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ e ∧ e < n ∧ (∀ i, x ≤ i → i ≤ e → h i = h x) ∧ (x = 0 ∨ h x < h (x - 1)) ∧
    (e = n - 1 ∨ h x < h (e + 1))

/-- The number of valleys. -/
noncomputable def valleyCount (h : ℤ → ℝ) (n : ℕ) : ℕ :=
  (((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter (fun x => IsValley h n x.1 x.2)).card

/-- The number of runs of weak left records of `p` in `[lo, p]`, counted by their outer ends. -/
noncomputable def runsL (h : ℤ → ℝ) (p lo : ℤ) : ℕ :=
  ((Finset.Icc lo p).filter (fun x => IsWeakL h p x ∧ (x = lo ∨ ¬ IsWeakL h p (x - 1)))).card

/-- The number of runs of weak right records of `p` in `[p, hi]`, counted by their outer ends. -/
noncomputable def runsR (h : ℤ → ℝ) (p hi : ℤ) : ℕ :=
  ((Finset.Icc p hi).filter (fun x => IsWeakR h p x ∧ (x = hi ∨ ¬ IsWeakR h p (x + 1)))).card

theorem plateau_end (h : ℤ → ℝ) {x p : ℤ} (hxp : x ≤ p) :
    ∃ e, x ≤ e ∧ e ≤ p ∧ (∀ i, x ≤ i → i ≤ e → h i = h x) ∧ (e = p ∨ h (e + 1) ≠ h x) := by
  set S := (Finset.Icc x p).filter (fun e => ∀ i, x ≤ i → i ≤ e → h i = h x) with hS
  have hne : S.Nonempty := ⟨x, by
    rw [hS, Finset.mem_filter]
    exact ⟨by simp [hxp], fun i h1 h2 => by rw [le_antisymm h2 h1]⟩⟩
  have hm0 := Finset.max'_mem S hne
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm0
  have hm : (x ≤ S.max' hne ∧ S.max' hne ≤ p) ∧ ∀ i, x ≤ i → i ≤ S.max' hne → h i = h x :=
    ⟨Finset.mem_Icc.1 hm1, hm2⟩
  refine ⟨S.max' hne, hm.1.1, hm.1.2, hm.2, ?_⟩
  by_contra hc
  push_neg at hc
  have hlt : S.max' hne < p := lt_of_le_of_ne hm.1.2 hc.1
  have : S.max' hne + 1 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun i h1 h2 => ?_⟩
    rcases lt_or_eq_of_le h2 with h3 | h3
    · exact hm.2 i h1 (by omega)
    · rw [h3]; exact hc.2
  have := Finset.le_max' S _ this
  omega

theorem plateau_start (h : ℤ → ℝ) {p x : ℤ} (hpx : p ≤ x) :
    ∃ s, p ≤ s ∧ s ≤ x ∧ (∀ i, s ≤ i → i ≤ x → h i = h x) ∧ (s = p ∨ h (s - 1) ≠ h x) := by
  set S := (Finset.Icc p x).filter (fun s => ∀ i, s ≤ i → i ≤ x → h i = h x) with hS
  have hne : S.Nonempty := ⟨x, by
    rw [hS, Finset.mem_filter]
    exact ⟨by simp [hpx], fun i h1 h2 => by rw [le_antisymm h2 h1]⟩⟩
  have hm0 := Finset.min'_mem S hne
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm0
  have hm : (p ≤ S.min' hne ∧ S.min' hne ≤ x) ∧ ∀ i, S.min' hne ≤ i → i ≤ x → h i = h x :=
    ⟨Finset.mem_Icc.1 hm1, hm2⟩
  refine ⟨S.min' hne, hm.1.1, hm.1.2, hm.2, ?_⟩
  by_contra hc
  push_neg at hc
  have hlt : p < S.min' hne := lt_of_le_of_ne hm.1.1 (Ne.symm hc.1)
  have : S.min' hne - 1 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun i h1 h2 => ?_⟩
    rcases lt_or_eq_of_le h1 with h3 | h3
    · exact hm.2 i (by omega) h2
    · rw [← h3]; exact hc.2
  have := Finset.min'_le S _ this
  omega

/-- **Lemma 3** (left): the runs of weak left records of `p` in `[lo, p]` number at most `V + 2`. -/
theorem runsL_le (h : ℤ → ℝ) {n : ℕ} {p lo : ℤ} (hlo : 0 ≤ lo) (hlp : lo ≤ p) (hpn : p < n) :
    runsL h p lo ≤ valleyCount h n + 2 := by
  unfold runsL
  set S := (Finset.Icc lo p).filter (fun x => IsWeakL h p x ∧ (x = lo ∨ ¬ IsWeakL h p (x - 1))) with hS
  set B := S.filter (fun x => x ≠ lo ∧ ∀ i, x ≤ i → i ≤ p → h i = h x) with hB
  set Vs := ((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter (fun x => IsValley h n x.1 x.2) with hVs
  have hgt : ∀ x ∈ S, x ≠ lo → h x < h (x - 1) := by
    intro x hx hxl
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hw, hc⟩ := hx
    rcases hc with hc | hc
    · exact absurd hc hxl
    · have hex : ∃ i, x - 1 < i ∧ i ≤ p ∧ h i < h (x - 1) := by
        by_contra hno
        apply hc
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        by_contra hlt
        exact hno ⟨i, h1, h2, not_le.1 hlt⟩
      obtain ⟨i, hi1, hi2, hi3⟩ := hex
      have : h x ≤ h i := by
        rcases lt_or_eq_of_le (show x ≤ i by omega) with h4 | h4
        · exact hw.2 i h4 hi2
        · rw [← h4]
      linarith
  have hsub : S ⊆ Vs.image Prod.fst ∪ insert lo B := by
    intro x hx
    by_cases hxl : x = lo
    · simp [hxl]
    by_cases hxB : x ∈ B
    · simp [hxB]
    have hxS := hx
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hw, -⟩ := hx
    have hgt' := hgt x hxS hxl
    have hnp : ¬ ∀ i, x ≤ i → i ≤ p → h i = h x := by
      intro hall
      exact hxB (by rw [hB, Finset.mem_filter]; exact ⟨hxS, hxl, hall⟩)
    obtain ⟨e, he1, he2, he3, he4⟩ := plateau_end h hx2
    have hep : e ≠ p := by
      intro hep; subst hep; exact hnp he3
    have hne : h (e + 1) ≠ h x := he4.resolve_left hep
    have hge : h x ≤ h (e + 1) := hw.2 (e + 1) (by omega) (by omega)
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, e), ?_, rfl⟩)
    rw [hVs, Finset.mem_filter]
    refine ⟨by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_⟩
    exact ⟨by omega, he1, by omega, he3, Or.inr hgt', Or.inr (lt_of_le_of_ne hge (Ne.symm hne))⟩
  have hBc : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hB, Finset.mem_filter] at ha hb
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha (Ne.symm hab) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
    have hbS := hb.1
    have h1 := hgt b hbS hb.2.1
    have hbmem := hbS
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hbmem
    have hbp : b ≤ p := hbmem.1.2
    have e1 := ha.2.2 b hlt.le hbp
    have e2 := ha.2.2 (b - 1) (by omega) (by omega)
    linarith
  calc S.card ≤ (Vs.image Prod.fst ∪ insert lo B).card := Finset.card_le_card hsub
    _ ≤ (Vs.image Prod.fst).card + (insert lo B).card := Finset.card_union_le _ _
    _ ≤ Vs.card + (B.card + 1) := add_le_add Finset.card_image_le (Finset.card_insert_le _ _)
    _ ≤ valleyCount h n + 2 := by
      have : valleyCount h n = Vs.card := rfl
      omega

/-- **Lemma 3** (right): the runs of weak right records of `p` in `[p, hi]` number at most `V + 2`. -/
theorem runsR_le (h : ℤ → ℝ) {n : ℕ} {p hi : ℤ} (hp0 : 0 ≤ p) (hphi : p ≤ hi) (hhi : hi < n) :
    runsR h p hi ≤ valleyCount h n + 2 := by
  unfold runsR
  set S := (Finset.Icc p hi).filter (fun x => IsWeakR h p x ∧ (x = hi ∨ ¬ IsWeakR h p (x + 1))) with hS
  set B := S.filter (fun x => x ≠ hi ∧ ∀ i, p ≤ i → i ≤ x → h i = h x) with hB
  set Vs := ((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).filter (fun x => IsValley h n x.1 x.2) with hVs
  have hgt : ∀ x ∈ S, x ≠ hi → h x < h (x + 1) := by
    intro x hx hxl
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hw, hc⟩ := hx
    rcases hc with hc | hc
    · exact absurd hc hxl
    · have hex : ∃ i, p ≤ i ∧ i < x + 1 ∧ h i < h (x + 1) := by
        by_contra hno
        apply hc
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        by_contra hlt
        exact hno ⟨i, h1, h2, not_le.1 hlt⟩
      obtain ⟨i, hi1, hi2, hi3⟩ := hex
      have : h x ≤ h i := by
        rcases lt_or_eq_of_le (show i ≤ x by omega) with h4 | h4
        · exact hw.2 i hi1 h4
        · rw [h4]
      linarith
  have hsub : S ⊆ Vs.image Prod.snd ∪ insert hi B := by
    intro x hx
    by_cases hxl : x = hi
    · simp [hxl]
    by_cases hxB : x ∈ B
    · simp [hxB]
    have hxS := hx
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hx2⟩, hw, -⟩ := hx
    have hgt' := hgt x hxS hxl
    have hnp : ¬ ∀ i, p ≤ i → i ≤ x → h i = h x := by
      intro hall
      exact hxB (by rw [hB, Finset.mem_filter]; exact ⟨hxS, hxl, hall⟩)
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := plateau_start h hx1
    have hsp : s ≠ p := by
      intro hsp; subst hsp; exact hnp hs3
    have hne : h (s - 1) ≠ h x := hs4.resolve_left hsp
    have hge : h x ≤ h (s - 1) := hw.2 (s - 1) (by omega) (by omega)
    have hhs : h s = h x := hs3 s le_rfl hs2
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(s, x), ?_, rfl⟩)
    rw [hVs, Finset.mem_filter]
    refine ⟨by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_⟩
    refine ⟨by omega, hs2, by omega, fun i h1 h2 => by rw [hs3 i h1 h2, hhs], Or.inr ?_, Or.inr ?_⟩
    · rw [hhs]; exact lt_of_le_of_ne hge (Ne.symm hne)
    · rw [hhs]; exact hgt'
  have hBc : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hB, Finset.mem_filter] at ha hb
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha (Ne.symm hab) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
    have haS := ha.1
    have h1 := hgt a haS ha.2.1
    have hamem := haS
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hamem
    have e1 := hb.2.2 a hamem.1.1 hlt.le
    have e2 := hb.2.2 (a + 1) (by omega) (by omega)
    linarith
  calc S.card ≤ (Vs.image Prod.snd ∪ insert hi B).card := Finset.card_le_card hsub
    _ ≤ (Vs.image Prod.snd).card + (insert hi B).card := Finset.card_union_le _ _
    _ ≤ Vs.card + (B.card + 1) := add_le_add Finset.card_image_le (Finset.card_insert_le _ _)
    _ ≤ valleyCount h n + 2 := by
      have : valleyCount h n = Vs.card := rfl
      omega

/-- Every histogram with at least one bar has a valley. -/
theorem valleyCount_pos (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ valleyCount h n := by
  set M := (Finset.Ico (0 : ℤ) n).filter (fun j => ∀ i : ℤ, 0 ≤ i → i < n → h j ≤ h i) with hM
  have hne : M.Nonempty := by
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Ico (0 : ℤ) n) h ⟨0, by simp; omega⟩
    exact ⟨j, Finset.mem_filter.2 ⟨hj, fun (i : ℤ) hi0 hi1 => hmin i (by simp; omega)⟩⟩
  have hm0 := Finset.min'_mem M hne
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm0
  simp only [Finset.mem_Ico] at hm1
  set j := M.min' hne with hj
  obtain ⟨e, he1, he2, he3, he4⟩ := plateau_end h (x := j) (p := (n : ℤ) - 1) (by omega)
  unfold valleyCount
  refine Finset.card_pos.2 ⟨(j, e), Finset.mem_filter.2 ⟨by simp only [Finset.mem_product, Finset.mem_Icc]; omega, ?_⟩⟩
  refine ⟨hm1.1, he1, by omega, he3, ?_, ?_⟩
  · by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      have hge := hm2 (j - 1) (by omega) (by omega)
      refine lt_of_le_of_ne hge fun heq0 => ?_
      have heq : h j = h (j - 1) := heq0
      have : j - 1 ∈ M := Finset.mem_filter.2 ⟨by simp only [Finset.mem_Ico]; omega, fun (i : ℤ) hi0 hi1 => by
        rw [← heq]; exact hm2 i hi0 hi1⟩
      have := Finset.min'_le M _ this
      omega
  · by_cases hen : e = (n : ℤ) - 1
    · exact Or.inl hen
    · right
      have h4 := he4.resolve_left hen
      have hge := hm2 (e + 1) (by omega) (by omega)
      exact lt_of_le_of_ne hge (Ne.symm h4)

end Histogram
