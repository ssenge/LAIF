import Mathlib

/-!
# Replacing the smallest zeros by a block of integers

Let `S` be a finite family of positive reals `z a` with at least `i` members in `(0, i]` for every
integer `1 ≤ i ≤ A`.

* `exists_r`: there is an integer `r ≥ A` with exactly `r` members in `(0, r]` and at least `i` members in
  `(0, i]` for every `1 ≤ i ≤ r`.
* `ratio_le`: if `#R = r` and `R` has at least `i` members in `(0, i]` for each `1 ≤ i ≤ r`, then
  `∏_{i<r} |1 - x/(i+1)| ≤ ∏_{a ∈ R} |1 - x/z a|` for every `x ≥ r`.
* `block_le_one`: `∏_{i<r} |1 - x/(i+1)| ≤ 1` for `0 ≤ x ≤ r`.
-/

open Finset

namespace SmallErrorSearch.UB

theorem exists_r {ι : Type*} (S : Finset ι) (z : ι → ℝ) (hz : ∀ a ∈ S, 0 < z a) (A : ℕ)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ A → i ≤ #(S.filter (fun a => z a ≤ i))) :
    ∃ r : ℕ, A ≤ r ∧ #(S.filter (fun a => z a ≤ r)) = r ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ r → i ≤ #(S.filter (fun a => z a ≤ i)) := by
  classical
  have hex : ∃ r, A ≤ r ∧ #(S.filter (fun a => z a ≤ r)) ≤ r :=
    ⟨max A #S, le_max_left _ _, le_trans (card_filter_le _ _) (le_max_right _ _)⟩
  obtain ⟨r, ⟨hAr, hcr⟩, hmin⟩ : ∃ r, (A ≤ r ∧ #(S.filter (fun a => z a ≤ r)) ≤ r) ∧
      ∀ i < r, ¬(A ≤ i ∧ #(S.filter (fun a => z a ≤ i)) ≤ i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hmono : ∀ i j : ℕ, i ≤ j →
      #(S.filter (fun a => z a ≤ i)) ≤ #(S.filter (fun a => z a ≤ j)) := by
    intro i j hij
    apply card_le_card
    intro a
    simp only [mem_filter]
    intro h
    exact ⟨h.1, le_trans h.2 (by exact_mod_cast hij)⟩
  have hall : ∀ i : ℕ, 1 ≤ i → i ≤ r → i ≤ #(S.filter (fun a => z a ≤ i)) := by
    intro i hi1 hi2
    by_cases hiA : i ≤ A
    · exact hc i hi1 hiA
    · push_neg at hiA
      rcases lt_or_eq_of_le hi2 with h' | h'
      · have := hmin i h'
        push_neg at this
        exact (this hiA.le).le
      · have h1 : r - 1 < r := by omega
        have h2 := hmin (r - 1) h1
        push_neg at h2
        have h3 := h2 (by omega)
        have h4 := hmono (r - 1) i (by omega)
        omega
  refine ⟨r, hAr, ?_, hall⟩
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha
    have := hz a ha
    push_cast
    linarith
  · exact le_antisymm hcr (hall r hpos le_rfl)

theorem ratio_le {ι : Type*} [DecidableEq ι] (z : ι → ℝ) :
    ∀ (r : ℕ) (R : Finset ι), (∀ a ∈ R, 0 < z a) → #R = r →
      (∀ i : ℕ, 1 ≤ i → i ≤ r → i ≤ #(R.filter (fun a => z a ≤ i))) →
      ∀ x : ℝ, (r : ℝ) ≤ x → ∏ i ∈ range r, |1 - x / ((i : ℝ) + 1)| ≤ ∏ a ∈ R, |1 - x / z a| := by
  intro r
  induction r with
  | zero =>
    intro R _ hR _ x _
    rw [card_eq_zero] at hR
    subst hR
    simp
  | succ r ih =>
    intro R hz hR hc x hx
    have hne : R.Nonempty := by rw [← card_pos, hR]; omega
    obtain ⟨a, ha, hmax⟩ := R.exists_max_image z hne
    have hall : ∀ b ∈ R, z b ≤ ((r + 1 : ℕ) : ℝ) := by
      have h := hc (r + 1) (by omega) le_rfl
      have hR' : R.filter (fun b => z b ≤ ((r + 1 : ℕ) : ℝ)) = R := by
        apply eq_of_subset_of_card_le (filter_subset _ _)
        rw [hR]; exact h
      intro b hb
      rw [← hR'] at hb
      exact (mem_filter.mp hb).2
    have hcardR' : #(R.erase a) = r := by rw [card_erase_of_mem ha, hR]; rfl
    have hc' : ∀ i : ℕ, 1 ≤ i → i ≤ r → i ≤ #((R.erase a).filter (fun b => z b ≤ i)) := by
      intro i hi1 hi2
      by_cases hai : z a ≤ i
      · have : (R.erase a).filter (fun b => z b ≤ i) = R.erase a :=
          filter_true_of_mem (fun b hb => le_trans (hmax b (mem_of_mem_erase hb)) hai)
        rw [this, hcardR']; exact hi2
      · have : (R.erase a).filter (fun b => z b ≤ i) = R.filter (fun b => z b ≤ i) := by
          rw [filter_erase]
          apply erase_eq_of_notMem
          simp [hai]
        rw [this]
        exact hc i hi1 (by omega)
    have hx' : (r : ℝ) ≤ x := by push_cast at hx; linarith
    have hih := ih (R.erase a) (fun b hb => hz b (mem_of_mem_erase hb)) hcardR' hc' x hx'
    rw [prod_range_succ, ← mul_prod_erase R _ ha, mul_comm (|1 - x / z a|)]
    apply mul_le_mul hih _ (abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _)
    have hza := hz a ha
    have hzr := hall a ha
    push_cast at hzr hx
    rw [abs_of_nonpos, abs_of_nonpos]
    · have : x / ((r : ℝ) + 1) ≤ x / z a := div_le_div_of_nonneg_left (by linarith) hza hzr
      linarith
    · rw [sub_nonpos, le_div_iff₀ hza]; linarith
    · rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith

theorem block_le_one (r : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    ∏ i ∈ range r, |1 - x / ((i : ℝ) + 1)| ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ]
    push_cast at hxr
    have hlast : |1 - x / ((r : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : x / ((r : ℝ) + 1) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      · have : 0 ≤ x / ((r : ℝ) + 1) := by positivity
        linarith
    rcases le_total x r with h | h
    · calc _ ≤ 1 * 1 := mul_le_mul (ih h) hlast (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    · have hfac : ∀ i ∈ range r, |1 - x / ((i : ℝ) + 1)| ≤ ((r : ℝ) - i) / (i + 1) := by
        intro i hi
        have hi' : (i : ℝ) + 1 ≤ r := by exact_mod_cast (mem_range.mp hi)
        rw [abs_of_nonpos]
        · have e : ((r : ℝ) - i) / (i + 1) = (r + 1) / (i + 1) - 1 := by
            field_simp; ring
          rw [e]
          have : x / ((i : ℝ) + 1) ≤ (r + 1) / (i + 1) :=
            div_le_div_of_nonneg_right hxr (by positivity)
          linarith
        · rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
      have hnn : ∀ i ∈ range r, 0 ≤ ((r : ℝ) - i) / (i + 1) := by
        intro i hi
        have hi' : (i : ℝ) + 1 ≤ r := by exact_mod_cast (mem_range.mp hi)
        apply div_nonneg (by linarith) (by positivity)
      have hone : ∏ i ∈ range r, (((r : ℝ) - i) / (i + 1)) = 1 := by
        rw [prod_div_distrib]
        have h1 : ∏ i ∈ range r, ((r : ℝ) - i) = ∏ i ∈ range r, ((i : ℝ) + 1) := by
          rw [← prod_range_reflect (fun i : ℕ => ((i : ℝ) + 1)) r]
          apply prod_congr rfl
          intro i hi
          have := mem_range.mp hi
          rw [show r - 1 - i = r - (i + 1) by omega, Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [h1, div_self]
        exact prod_ne_zero_iff.mpr (fun i _ => by positivity)
      calc _ ≤ (∏ i ∈ range r, (((r : ℝ) - i) / (i + 1))) * 1 :=
            mul_le_mul (prod_le_prod₀ (fun i _ => abs_nonneg _) hfac) hlast (abs_nonneg _)
              (prod_nonneg hnn)
        _ = 1 := by rw [hone, mul_one]

end SmallErrorSearch.UB
