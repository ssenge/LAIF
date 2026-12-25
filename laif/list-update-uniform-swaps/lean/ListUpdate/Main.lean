import ListUpdate.Pair

/-!
# The marker rule and its ratio 2 + 2 cos (2π/7)
-/

set_option linter.unusedSectionVars false

namespace ListUpdate

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The invariant of the rule. -/
structure Good (d : Data α) : Prop where
  pf : PfGood d.pf
  ok : ∀ x y, x ≠ y → PairOK (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)
  mlt : ∀ x, d.mr x < d.it x

theorem Good.inj {d : Data α} (h : Good d) : Function.Injective d.it := by
  intro x y hxy
  by_contra hne
  exact (h.ok x y hne).1 hxy

/-- A key in front of all items and markers. -/
def front (d : Data α) : ℤ := -(1 + ∑ y, (|d.it y| + |d.mr y|))

theorem front_lt (d : Data α) (x : α) : front d < d.it x ∧ front d < d.mr x := by
  have h : |d.it x| + |d.mr x| ≤ ∑ y, (|d.it y| + |d.mr y|) :=
    Finset.single_le_sum (f := fun y => |d.it y| + |d.mr y|) (fun y _ => by positivity) (mem_univ x)
  have h1 := neg_abs_le (d.it x)
  have h2 := neg_abs_le (d.mr x)
  have h3 := abs_nonneg (d.it x)
  have h4 := abs_nonneg (d.mr x)
  unfold front
  constructor <;> linarith

/-- One request to `z`: with `mv` the item goes to the place of its marker, otherwise it stays;
then its marker goes to the front. -/
def step (d : Data α) (z : α) (mv : Prop) [Decidable mv] : Data α where
  it := Function.update d.it z (if mv then d.mr z else d.it z)
  mr := Function.update d.mr z (front d)
  pf := pfNext d.pf z

theorem Good.step {d : Data α} (h : Good d) (z : α) (mv : Prop) [Decidable mv] :
    Good (step d z mv) := by
  have hz : (if mv then d.mr z else d.it z) = d.it z ∨ (if mv then d.mr z else d.it z) = d.mr z := by
    split_ifs <;> simp
  have key : ∀ y, y ≠ z → PairOK (if mv then d.mr z else d.it z) (front d) (d.it y) (d.mr y)
      (min 1 (d.pf z y + 1)) := by
    intro y hy
    have h1 := h.pf.anti z y
    have h2 := h.pf.ub y z
    exact (h.ok z y hy.symm).next (by omega) (h.pf.ub z y) (front_lt d z).1 (front_lt d z).2
      (front_lt d y).1 (front_lt d y).2 hz
  refine ⟨h.pf.next z, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = z
    · subst hx
      have hy : y ≠ x := fun e => hxy e.symm
      simpa [ListUpdate.step, pfNext, hy] using key y hy
    · by_cases hy : y = z
      · subst hy
        have := (key x hx).symm
        have e : -(min 1 (d.pf y x + 1)) = max (-1) (d.pf x y - 1) := by
          have := h.pf.anti y x; omega
        rw [e] at this
        simpa [ListUpdate.step, pfNext, hx] using this
      · simpa [ListUpdate.step, pfNext, hx, hy] using h.ok x y hxy
  · intro x
    by_cases hx : x = z
    · subst hx
      have h1 := front_lt d x
      simp only [ListUpdate.step, Function.update_self]
      split_ifs <;> omega
    · simpa [ListUpdate.step, hx] using h.mlt x

/-- The potential. -/
noncomputable def Phi (u p : ℝ) (d : Data α) : ℝ :=
  ∑ x, ∑ y, pot u p (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)

theorem Phi_nonneg {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (d : Data α) : 0 ≤ Phi u p d := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  unfold pot
  split_ifs <;> linarith

/-- The list of the items in a state of the rule. -/
noncomputable def Good.order {d : Data α} (h : Good d) : Order α := ofKeys d.it h.inj

/-- Cost of a step plus change of the potential, as a sum over the other items. -/
theorem step_eq (u p : ℝ) {d : Data α} (h : Good d) (z : α) (mv : Prop) [Decidable mv] :
    ((h.order z : ℕ) : ℝ) + swaps h.order (h.step z mv).order
      + (Phi u p (step d z mv) - Phi u p d) - (2 + u) * inc d.pf z
    = ∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (if mv then d.mr z else d.it z) := by
  have hzz : d.pf z z = 0 := by have := h.pf.anti z z; omega
  have h1 := sum_cross (fun x y => if d.it x < d.it y ∧ (step d z mv).it y < (step d z mv).it x
      then (1 : ℝ) else 0) z
    (by
      intro x y hx hy
      have : ¬ (d.it x < d.it y ∧ d.it y < d.it x) := by omega
      simp only [step, Function.update_of_ne hx, Function.update_of_ne hy, if_neg this])
    (by simp)
  have h2 := sum_cross (fun x y =>
      pot u p ((step d z mv).it x) ((step d z mv).mr x) ((step d z mv).it y) ((step d z mv).mr y)
        ((step d z mv).pf x y) - pot u p (d.it x) (d.mr x) (d.it y) (d.mr y) (d.pf x y)) z
    (by intro x y hx hy; simp [step, pfNext, hx, hy]) (by simp [pot])
  simp only [Finset.sum_sub_distrib] at h2
  rw [pos_eq_sum, swaps_eq_sum]
  simp only [Good.order, ofKeys_lt]
  unfold Phi inc
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = z
  · subst hy; simp [hzz, pot]
  · have e : d.pf y z = -d.pf z y := h.pf.anti z y
    have e' : max (-1) (-d.pf z y - 1) = -(min 1 (d.pf z y + 1)) := by omega
    simp only [hy, ite_false, step, pfNext, Function.update_self, Function.update_of_ne hy, ite_true,
      pairVal, e, e']
    ring

/-- `N`: items in front of `z` whose marker is behind that of `z`. -/
def cN (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isN (d.it z) (d.mr z) (d.it y) (d.mr y)).card
/-- `A`: items `y` with the order `m(y), m(z), y, z` that were preferred over `z`. -/
def cA (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isA (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)).card
/-- `B`: items `y` with the order `m(y), m(z), y, z` that were tied with `z`. -/
def cB (d : Data α) (z : α) : ℕ :=
  (univ.filter fun y => isB (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)).card

/-- The rule: move `z` to its marker if `u N ≥ (2 + p) A + B`. -/
def Moves (u p : ℝ) (d : Data α) (z : α) : Prop :=
  (2 + p) * (cA d z : ℝ) + cB d z ≤ u * cN d z

/-- The step inequality for the rule. -/
theorem step_le {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hpu : p * u = 1)
    (hu3 : u ^ 3 + u ^ 2 - 2 * u - 1 = 0) {d : Data α} (h : Good d) (z : α)
    [Decidable (Moves u p d z)] :
    ((h.order z : ℕ) : ℝ) + swaps h.order (h.step z (Moves u p d z)).order
      + Phi u p (step d z (Moves u p d z)) ≤ Phi u p d + (2 + u) * inc d.pf z := by
  have hp1 : p < 1 := by nlinarith
  have hp3 : (1 + p) ^ 2 = 2 + u := by
    have hu0 : u ≠ 0 := by linarith
    have e : p = 1 / u := by field_simp; linarith
    rw [e]; field_simp; linarith
  have hS := step_eq u p h z (Moves u p d z)
  have hcN : ((cN d z : ℕ) : ℝ) = ∑ y, if isN (d.it z) (d.mr z) (d.it y) (d.mr y) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; rfl
  have hcA : ((cA d z : ℕ) : ℝ) = ∑ y, if isA (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
      then (1 : ℝ) else 0 := by rw [Finset.sum_boole]; rfl
  have hcB : ((cB d z : ℕ) : ℝ) = ∑ y, if isB (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
      then (1 : ℝ) else 0 := by rw [Finset.sum_boole]; rfl
  have hl : ∀ y, -1 ≤ d.pf z y := fun y => by
    have h1 := h.pf.anti z y
    have h2 := h.pf.ub y z
    omega
  have hF := front_lt d
  have hNz : ¬ isN (d.it z) (d.mr z) (d.it z) (d.mr z) := fun h => lt_irrefl _ h.1
  have hAz : ¬ isA (d.it z) (d.mr z) (d.it z) (d.mr z) (d.pf z z) := fun h => lt_irrefl _ h.1
  have hBz : ¬ isB (d.it z) (d.mr z) (d.it z) (d.mr z) (d.pf z z) := fun h => lt_irrefl _ h.1
  by_cases hm : Moves u p d z
  · have hle : (∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (d.mr z)) ≤ (1 - u) * cN d z + (1 + p - u) * cA d z + (1 - p) * cB d z := by
      rw [hcN, hcA, hcB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = z
      · subst hy; simp [hNz, hAz, hBz]
      · rw [if_neg hy]
        exact move_le hp0 hu1 hp1 (h.ok z y (Ne.symm hy)) (hl y) (h.pf.ub z y) (hF z).1 (hF z).2
          (hF y).1 (hF y).2
    simp only [hm, ite_true] at hS hle ⊢
    have hm' : (2 + p) * (cA d z : ℝ) + cB d z ≤ u * cN d z := hm
    have h0 : (1 - u) * (cN d z : ℝ) + (1 + p - u) * cA d z + (1 - p) * cB d z
        = (1 - p) * ((2 + p) * (cA d z : ℝ) + cB d z - u * cN d z) := by
      linear_combination (-(cN d z : ℝ)) * hpu + (cA d z : ℝ) * hp3
    have h1 := mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hm')
    linarith
  · have hle : (∑ y, if y = z then 0 else pairVal u p (d.it z) (d.mr z) (d.it y) (d.mr y) (d.pf z y)
        (front d) (d.it z)) ≤ (cN d z : ℝ) - (1 + u) * cA d z - p * cB d z := by
      rw [hcN, hcA, hcB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y = z
      · subst hy; simp [hNz, hAz, hBz]
      · rw [if_neg hy]
        exact stay_le hp0 hu1 hp1 (h.ok z y (Ne.symm hy)) (hl y) (h.pf.ub z y) (hF z).1 (hF z).2
          (hF y).1 (hF y).2
    simp only [hm, ite_false] at hS hle ⊢
    have hm' : u * (cN d z : ℝ) < (2 + p) * (cA d z : ℝ) + cB d z := not_le.1 hm
    have h0 : (cN d z : ℝ) - (1 + u) * cA d z - p * cB d z
        = p * (u * cN d z - ((2 + p) * (cA d z : ℝ) + cB d z)) := by
      linear_combination (-(cN d z : ℝ)) * hpu + (cA d z : ℝ) * hp3
    have h1 := mul_nonneg hp0.le (sub_nonneg.2 hm'.le)
    linarith

/-- States of the rule. -/
abbrev State (α : Type*) [Fintype α] [DecidableEq α] := {d : Data α // Good d}

open Classical in
/-- One request, handled by the marker rule. -/
noncomputable def ruleStep (u p : ℝ) (s : State α) (z : α) : State α :=
  ⟨step s.1 z (Moves u p s.1 z), s.2.step z _⟩

/-- The marker rule as an online algorithm. -/
noncomputable def rule (u p : ℝ) (s : State α) (h : List α) : Order α :=
  (h.foldl (ruleStep u p) s).2.order

theorem rule_bound {u p : ℝ} (hp0 : 0 < p) (hu1 : 1 < u) (hpu : p * u = 1)
    (hu3 : u ^ 3 + u ^ 2 - 2 * u - 1 = 0) (σ : List α) : ∀ (s : State α) (B : ℕ → Order α),
    (algCost (rule u p s) σ : ℝ) ≤ Phi u p s.1 + (2 + u) * (servCost B σ + lag (B 0) s.1.pf) := by
  induction σ with
  | nil =>
    intro s B
    have h1 := Phi_nonneg (by linarith : 0 < u) hp0 s.1
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + u) (lag_nonneg (B 0) s.1.pf)
    simp only [algCost, servCost, Nat.cast_zero, zero_add]
    linarith
  | cons z σ ih =>
    intro s B
    classical
    have h1 := step_le hp0 hu1 hpu hu3 s.2 z
    have h2 := lag_serve (B 0) s.2.pf z
    have h3 := lag_move (B 0) (B 1) (pfNext s.1.pf z)
    have h4 := ih (ruleStep u p s z) (fun i => B (i + 1))
    have e1 : algCost (rule u p s) (z :: σ)
        = (s.2.order z : ℕ) + swaps s.2.order (ruleStep u p s z).2.order
          + algCost (rule u p (ruleStep u p s z)) σ := rfl
    have e2 : (ruleStep u p s z).1.pf = pfNext s.1.pf z := rfl
    have e3 : servCost B (z :: σ)
        = (B 0 z : ℕ) + swaps (B 0) (B 1) + servCost (fun i => B (i + 1)) σ := rfl
    have h1' : ((s.2.order z : ℕ) : ℝ) + swaps s.2.order (ruleStep u p s z).2.order
      + Phi u p (ruleStep u p s z).1 ≤ Phi u p s.1 + (2 + u) * inc s.1.pf z := h1
    rw [e2] at h4
    simp only [zero_add] at h4
    rw [e1, e3]
    push_cast
    have h5 : (2 + u) * (inc s.1.pf z + lag (B 1) (pfNext s.1.pf z))
        ≤ (2 + u) * (lag (B 0) s.1.pf + (B 0 z : ℕ) + swaps (B 0) (B 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- The start: every marker directly in front of its item. -/
def startData (o : Order α) : Data α where
  it x := 2 * ((o x : ℕ) : ℤ) + 1
  mr x := 2 * ((o x : ℕ) : ℤ)
  pf x y := if x = y then 0 else if o x < o y then 1 else -1

theorem startGood (o : Order α) : Good (startData o) := by
  have hne : ∀ x y, x ≠ y → (o x : ℕ) ≠ (o y : ℕ) := fun x y h e => h (o.injective (Fin.ext e))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst h; simp [startData]
    · have h1 := hne x y h
      simp only [startData, h, Ne.symm h, ite_false, Fin.lt_def]
      split_ifs <;> omega
  · intro x y
    simp only [startData]
    split_ifs <;> omega
  · intro x y h
    have h1 := hne x y h
    simp only [startData, h, ite_false, Fin.lt_def]
    unfold PairOK
    split_ifs <;> omega
  · intro x; simp only [startData]; omega

theorem Phi_start (u p : ℝ) (o : Order α) : Phi u p (startData o) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  change pot u p (2 * ((o x : ℕ) : ℤ) + 1) _ (2 * ((o y : ℕ) : ℤ) + 1) (2 * ((o y : ℕ) : ℤ)) _ = 0
  unfold pot
  by_cases h : (o x : ℕ) < o y
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega)]

theorem lag_start (o : Order α) : lag o (startData o).pf = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg ?_
  rintro ⟨h1, h2⟩
  by_cases e : y = x
  · simp [startData, e] at h2
  · simp [startData, e, not_lt_of_gt h1] at h2

theorem order_start (o : Order α) : (startGood o).order = o := by
  refine order_ext fun x y => ?_
  rw [Good.order, ofKeys_lt, Fin.lt_def]
  simp only [startData]
  omega

/-- The number `u = 2 cos (2π/7)` lies above 1 and is a root of `u³ + u² - 2u - 1`. -/
theorem cos_cubic : 1 < 2 * Real.cos (2 * Real.pi / 7) ∧
    (2 * Real.cos (2 * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * Real.pi / 7)) ^ 2
      - 2 * (2 * Real.cos (2 * Real.pi / 7)) - 1 = 0 := by
  have hπ := Real.pi_pos
  set c := Real.cos (2 * Real.pi / 7) with hc
  have h1 : 1 / 2 < c := by
    rw [← Real.cos_pi_div_three, hc]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)
  have h2 : c < 1 := by
    rw [← Real.cos_zero, hc]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) (by positivity)
  have h3 : Real.cos (4 * (2 * Real.pi / 7)) = Real.cos (3 * (2 * Real.pi / 7)) := by
    rw [← Real.cos_two_pi_sub]; congr 1; ring
  have h4 : Real.cos (4 * (2 * Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (2 * Real.pi / 7) = 2 * (2 * (2 * Real.pi / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  rw [h4, Real.cos_three_mul, ← hc] at h3
  refine ⟨by linarith, ?_⟩
  have h5 : (c - 1) * ((2 * c) ^ 3 + (2 * c) ^ 2 - 2 * (2 * c) - 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h5 with h | h
  · linarith
  · exact h

/-- **Main theorem.** For every start list there is a deterministic online algorithm for list
update with uniform swap cost whose cost is at most `2 + 2 cos (2π/7)` times the cost of every
offline plan, for every request sequence, with no additive constant. -/
theorem listUpdate_main (o₀ : Order α) : ∃ A : List α → Order α, A [] = o₀ ∧
    ∀ (σ : List α) (B : ℕ → Order α),
      (algCost A σ : ℝ) ≤ (2 + 2 * Real.cos (2 * Real.pi / 7)) * planCost o₀ B σ := by
  obtain ⟨hu1, hu3⟩ := cos_cubic
  set u := 2 * Real.cos (2 * Real.pi / 7) with hu
  have hu0 : u ≠ 0 := by linarith
  refine ⟨rule u (1 / u) ⟨startData o₀, startGood o₀⟩, order_start o₀, fun σ B => ?_⟩
  have h1 := rule_bound (p := 1 / u) (by positivity) hu1 (by field_simp) hu3 σ ⟨startData o₀, startGood o₀⟩ B
  have h2 := lag_move o₀ (B 0) (startData o₀).pf
  rw [lag_start] at h2
  rw [Phi_start] at h1
  have h3 : (2 + u) * ((servCost B σ : ℝ) + lag (B 0) (startData o₀).pf)
      ≤ (2 + u) * (servCost B σ + swaps o₀ (B 0)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold planCost
  push_cast
  linarith

/-- The same ratio when a request to the item at position `l`, counted from 1, costs `l`: both
costs grow by the number of requests. -/
theorem listUpdate_full (o₀ : Order α) : ∃ A : List α → Order α, A [] = o₀ ∧
    ∀ (σ : List α) (B : ℕ → Order α),
      ((algCost A σ + σ.length : ℕ) : ℝ)
        ≤ (2 + 2 * Real.cos (2 * Real.pi / 7)) * ((planCost o₀ B σ + σ.length : ℕ) : ℝ) := by
  obtain ⟨A, h0, h⟩ := listUpdate_main o₀
  refine ⟨A, h0, fun σ B => ?_⟩
  have h1 := h σ B
  have h2 := cos_cubic.1
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) σ.length]

/-- The ratio is below 3.24698. -/
theorem ratio_lt : 2 + 2 * Real.cos (2 * Real.pi / 7) < 3.24698 := by
  obtain ⟨h1, h3⟩ := cos_cubic
  by_contra h
  have h4 : (1.24698 : ℝ) ≤ 2 * Real.cos (2 * Real.pi / 7) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), mul_nonneg (mul_nonneg (sub_nonneg.2 h4)
    (sub_nonneg.2 h4)) (sub_nonneg.2 h4)]

end ListUpdate
