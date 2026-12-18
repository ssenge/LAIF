import Mathlib
import U05C2_Main
import U05W_Main

/-!
# Conversion of progressions to the counting model of the preparatory step

A progression `(a, b, ℓ)` with `ℓ ≥ 1` terms `a + j b`, `0 ≤ j < ℓ`, corresponds to the triple
`(a, b', ℓ - 1)` of `U05W.compCount`, where the step `b'` is `b` when `ℓ ≥ 2` and `0` when the progression
has a single term (the step of a one-term progression does not occur in the set). The size of the sumset
is the product of the lengths, and for sets of bounded elements all the data of the triples are bounded.
-/

namespace U05X
open U05C2

/-- The triple of the counting model of `U05W` for a progression. -/
def toW (p : Tri) : ℕ × ℕ × ℕ := (p.1, if 2 ≤ p.2.2 then p.2.1 else 0, p.2.2 - 1)

/-- The triples of a list of progressions. -/
def toWL (ts : List Tri) : List (ℕ × ℕ × ℕ) := ts.map toW

theorem toWL_length (ts : List Tri) : (toWL ts).length = ts.length := by simp [toWL]

theorem setSize_toWL (ts : List Tri) (h : ∀ p ∈ ts, 1 ≤ p.2.2) : U05W.setSize (toWL ts) = lenProd ts := by
  unfold U05W.setSize toWL lenProd
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have := h p hp
  simp only [Function.comp, toW]
  omega

theorem sumsetL_nonempty (ts : List Tri) (h : ∀ p ∈ ts, 1 ≤ p.2.2) : ∃ y, y ∈ sumsetL ts := by
  induction ts with
  | nil => exact ⟨0, by simp [sumsetL]⟩
  | cons q r ih =>
    obtain ⟨y, hy⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hq : q.1 ∈ Prog q := by
      unfold Prog
      have := h q (by simp)
      exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
    exact ⟨q.1 + y, Finset.add_mem_add hq hy⟩

theorem prog_le_sumset (ts : List Tri) (h : ∀ p ∈ ts, 1 ≤ p.2.2) :
    ∀ p ∈ ts, ∀ x ∈ Prog p, ∃ s ∈ sumsetL ts, x ≤ s := by
  induction ts with
  | nil => intro p hp; simp at hp
  | cons q r ih =>
    intro p hp x hx
    have hr : ∀ p ∈ r, 1 ≤ p.2.2 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.1 hp with rfl | hpr
    · obtain ⟨y, hy⟩ := sumsetL_nonempty r hr
      exact ⟨x + y, Finset.add_mem_add hx hy, Nat.le_add_right _ _⟩
    · obtain ⟨s, hs, hxs⟩ := ih hr p hpr x hx
      have hq : q.1 ∈ Prog q := by
        unfold Prog
        have := h q (by simp)
        exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
      exact ⟨q.1 + s, Finset.add_mem_add hq hs, by omega⟩

/-- All data of the triples of a list of progressions with elements of the sumset at most `exp M` are at most
`exp M`. -/
theorem toWL_bound (ts : List Tri) (h : ∀ p ∈ ts, 1 ≤ p.2.2) {M : ℝ}
    (hs : ∀ s ∈ sumsetL ts, (s : ℝ) ≤ Real.exp M) :
    ∀ p ∈ toWL ts, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
  have h1 := h p hp
  have hmem : ∀ j, j < p.2.2 → ((p.1 + j * p.2.1 : ℕ) : ℝ) ≤ Real.exp M := by
    intro j hj
    obtain ⟨s, hs', hle⟩ := prog_le_sumset ts h p hp (p.1 + j * p.2.1)
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
    exact (Nat.cast_le.2 hle).trans (hs s hs')
  have e0 := hmem 0 (by omega)
  simp only [toW]
  refine ⟨by simpa using e0, ?_⟩
  split_ifs with h2
  · have e1 := hmem 1 (by omega)
    have : (p.2.1 : ℝ) ≤ ((p.1 + 1 * p.2.1 : ℕ) : ℝ) := by push_cast; nlinarith [(Nat.cast_nonneg p.1 : (0:ℝ) ≤ p.1)]
    exact this.trans e1
  · simp only [Nat.cast_zero]; exact (Real.exp_pos M).le

end U05X
