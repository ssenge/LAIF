import ListUpdate.Model

/-!
# Two items: preference, lower bound for plans, potential of the marker rule
-/

set_option linter.unusedSectionVars false

namespace ListUpdate

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Items and markers have integer keys; a smaller key is further in front. `pf x y` is 1 if the
two-item problem of `x` and `y` is cheaper so far when it ends with `x` in front, 0 if both
orders cost the same, and -1 otherwise. -/
structure Data (α : Type*) where
  it : α → ℤ
  mr : α → ℤ
  pf : α → α → ℤ

/-- Preferences after a request to `z`: every preference moves one step towards `z`. -/
def pfNext (pf : α → α → ℤ) (z x y : α) : ℤ :=
  if x = z then (if y = z then 0 else min 1 (pf z y + 1))
  else if y = z then max (-1) (pf x z - 1) else pf x y

structure PfGood (pf : α → α → ℤ) : Prop where
  anti : ∀ x y, pf y x = -pf x y
  ub : ∀ x y, pf x y ≤ 1

theorem PfGood.next {pf : α → α → ℤ} (h : PfGood pf) (z : α) : PfGood (pfNext pf z) := by
  constructor
  · intro x y
    have h1 := h.anti x y
    have h2 := h.anti z y
    have h3 := h.anti x z
    unfold pfNext
    split_ifs <;> omega
  · intro x y
    have h1 := h.ub x y
    have h2 := h.ub x z
    have h3 := h.ub z y
    unfold pfNext
    split_ifs <;> omega

/-- Growth of the sum of the pair optima at a request to `z`. -/
noncomputable def inc (pf : α → α → ℤ) (z : α) : ℝ := ∑ y, if pf y z = 1 then (1 : ℝ) else 0

/-- Number of pairs whose order in `o` is worse than the preferred one. -/
noncomputable def lag (o : Order α) (pf : α → α → ℤ) : ℝ :=
  ∑ x, ∑ y, if o x < o y ∧ pf y x = 1 then (1 : ℝ) else 0

theorem lag_nonneg (o : Order α) (pf : α → α → ℤ) : 0 ≤ lag o pf :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem lag_move (o o' : Order α) (pf : α → α → ℤ) : lag o' pf ≤ lag o pf + swaps o o' := by
  rw [swaps_comm, swaps_eq_sum, lag, lag, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  have hne : o x ≠ o y := fun h => hxy (o.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, not_lt_of_gt h, true_and, false_and, ite_false, add_zero]
    split_ifs <;> simp_all
  · simp only [h, not_lt_of_gt h, and_true, false_and, ite_false, zero_add]
    split_ifs <;> simp_all

/-- One request, served in the order `o`: the pair optima grow by at most the access cost plus
the decrease of the lag. -/
theorem lag_serve (o : Order α) {pf : α → α → ℤ} (hp : PfGood pf) (z : α) :
    inc pf z + lag o (pfNext pf z) ≤ lag o pf + (o z : ℕ) := by
  have hzz : pf z z = 0 := by have := hp.anti z z; omega
  have h := sum_cross (fun x y => (if o x < o y ∧ pfNext pf z y x = 1 then (1 : ℝ) else 0)
    - (if o x < o y ∧ pf y x = 1 then (1 : ℝ) else 0)) z
    (by intro x y hx hy; simp [pfNext, hx, hy]) (by simp)
  simp only [Finset.sum_sub_distrib] at h
  have h' : ∑ y, (((if o z < o y ∧ pfNext pf z y z = 1 then (1 : ℝ) else 0)
      - (if o z < o y ∧ pf y z = 1 then (1 : ℝ) else 0))
      + ((if o y < o z ∧ pfNext pf z z y = 1 then (1 : ℝ) else 0)
      - (if o y < o z ∧ pf z y = 1 then (1 : ℝ) else 0)) + (if pf y z = 1 then (1 : ℝ) else 0))
      ≤ ∑ y, if o y < o z then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y = z
    · subst hy; simp [hzz]
    have hne : o y ≠ o z := fun h => hy (o.injective h)
    have h1 := hp.anti z y
    have h2 := hp.ub z y
    have h3 := hp.ub y z
    have hc : pf z y = -1 ∨ pf z y = 0 ∨ pf z y = 1 := by omega
    rcases hc with hc | hc | hc <;> rw [hc] at h1 <;> rcases lt_or_gt_of_ne hne with ho | ho <;>
      simp [pfNext, hy, h1, hc, ho, not_lt_of_gt ho]
  rw [pos_eq_sum, inc]
  unfold lag
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h h' ⊢
  linarith

/-- Potential of a pair with `x` in front of `y`, from the keys of the two items and the two
markers and the preference; 0 if `x` is behind `y`. -/
noncomputable def pot (u p : ℝ) (ix mx iy my a : ℤ) : ℝ :=
  if ix < iy then (if ix < my then 0 else if a = 0 ∧ mx < my then 2 + u + p else 1 + u) else 0

/-- What is known about a pair in the list of the rule: the markers are in front of their items,
and a pair with `x` in front is in one of five states. -/
def PairOK (ix mx iy my a : ℤ) : Prop :=
  ix ≠ iy ∧ mx ≠ my ∧ mx ≠ iy ∧ my ≠ ix ∧ mx < ix ∧ my < iy ∧
  (ix < iy → (ix < my → a = 1) ∧ (mx < my → 0 ≤ a) ∧ (my < mx → a ≤ 0)) ∧
  (iy < ix → (iy < mx → a = -1) ∧ (my < mx → a ≤ 0) ∧ (mx < my → 0 ≤ a))

theorem PairOK.symm {ix mx iy my a : ℤ} (h : PairOK ix mx iy my a) : PairOK iy my ix mx (-a) := by
  unfold PairOK at *; omega

/-- Request to `z` with new item key `iz'` (the old one or that of the marker) and new marker key
`L` in front of everything. -/
theorem PairOK.next {iz mz iy my a L iz' : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (h1 : L < iz) (h2 : L < mz) (h3 : L < iy) (h4 : L < my) (hz : iz' = iz ∨ iz' = mz) :
    PairOK iz' L iy my (min 1 (a + 1)) := by
  unfold PairOK at *; rcases hz with rfl | rfl <;> omega

/-- Pair cost plus change of the potential minus `R` times the growth of the pair optimum. -/
noncomputable def pairVal (u p : ℝ) (iz mz iy my a L iz' : ℤ) : ℝ :=
  (if iy < iz then 1 else 0)
  + ((if iz < iy ∧ iy < iz' then 1 else 0) + (if iy < iz ∧ iz' < iy then 1 else 0))
  + (pot u p iz' L iy my (min 1 (a + 1)) - pot u p iz mz iy my a)
  + (pot u p iy my iz' L (-(min 1 (a + 1))) - pot u p iy my iz mz (-a))
  - (2 + u) * (if -a = 1 then 1 else 0)

/-- Marks of the three counts of the rule for an item `y` in front of the requested item. -/
def isN (iz mz iy my : ℤ) : Prop := iy < iz ∧ mz < my
def isA (iz mz iy my a : ℤ) : Prop := iy < iz ∧ my < mz ∧ mz < iy ∧ -a = 1
def isB (iz mz iy my a : ℤ) : Prop := iy < iz ∧ my < mz ∧ mz < iy ∧ -a = 0

instance (iz mz iy my : ℤ) : Decidable (isN iz mz iy my) := by unfold isN; infer_instance
instance (iz mz iy my a : ℤ) : Decidable (isA iz mz iy my a) := by unfold isA; infer_instance
instance (iz mz iy my a : ℤ) : Decidable (isB iz mz iy my a) := by unfold isB; infer_instance

section
variable {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hp1 : p < 1)
include hp0 hu1 hp1

theorem stay_le {iz mz iy my a L : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (h1 : L < iz) (h2 : L < mz) (h3 : L < iy) (h4 : L < my) :
    pairVal u p iz mz iy my a L iz ≤ (if isN iz mz iy my then 1 else 0)
      - (1 + u) * (if isA iz mz iy my a then 1 else 0) - p * (if isB iz mz iy my a then 1 else 0) := by
  have hc : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  unfold PairOK at h
  unfold pairVal pot isN isA isB
  by_cases c1 : iy < iz <;> by_cases c2 : mz < my <;> by_cases c3 : iz < my <;>
    by_cases c4 : iy < mz <;> rcases hc with rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (have d1 : (iz < iy) = ¬ (iy < iz) := by apply propext; omega
       have d2 : (my < mz) = ¬ (mz < my) := by apply propext; omega
       have d3 : (mz < iy) = ¬ (iy < mz) := by apply propext; omega
       have d5 : ¬ iy < L := by omega
       have d6 : ¬ my < L := by omega
       have m1 : min (1 : ℤ) 0 = 0 := rfl
       have m2 : min (1 : ℤ) 2 = 1 := rfl
       simp [d1, d2, d3, d5, d6, m1, m2, c1, c2, c3, c4, h4] <;> linarith)

theorem move_le {iz mz iy my a L : ℤ} (h : PairOK iz mz iy my a) (hl : -1 ≤ a) (hu : a ≤ 1)
    (h1 : L < iz) (h2 : L < mz) (h3 : L < iy) (h4 : L < my) :
    pairVal u p iz mz iy my a L mz ≤ (1 - u) * (if isN iz mz iy my then 1 else 0)
      + (1 + p - u) * (if isA iz mz iy my a then 1 else 0)
      + (1 - p) * (if isB iz mz iy my a then 1 else 0) := by
  have hc : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  unfold PairOK at h
  unfold pairVal pot isN isA isB
  by_cases c1 : iy < iz <;> by_cases c2 : mz < my <;> by_cases c3 : iz < my <;>
    by_cases c4 : iy < mz <;> rcases hc with rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (have d1 : (iz < iy) = ¬ (iy < iz) := by apply propext; omega
       have d2 : (my < mz) = ¬ (mz < my) := by apply propext; omega
       have d3 : (mz < iy) = ¬ (iy < mz) := by apply propext; omega
       have d5 : ¬ iy < L := by omega
       have d6 : ¬ my < L := by omega
       have m1 : min (1 : ℤ) 0 = 0 := rfl
       have m2 : min (1 : ℤ) 2 = 1 := rfl
       simp [d1, d2, d3, d5, d6, m1, m2, c1, c2, c3, c4, h4] <;> linarith)

end

end ListUpdate
