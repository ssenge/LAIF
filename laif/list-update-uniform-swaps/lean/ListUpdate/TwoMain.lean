import ListUpdate.Main
import ListUpdate.TwoPair

/-!
# The rule with two markers and one bit per item, and its ratio 3.2297
-/

set_option linter.unusedSectionVars false

namespace ListUpdate

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- State of the rule: `k x 0` is the key of the item `x`, `k x 1` and `k x 2` are the keys of its
markers; a smaller key is further in front. `pf` is the preference as in `Data`. -/
structure Data2 (α : Type*) where
  k : α → Fin 3 → ℤ
  bit : α → Bool
  pf : α → α → ℤ

/-- The state of the pair `x`, `y`. -/
def ps (d : Data2 α) (x y : α) : PS := ⟨fun i j => decide (d.k x i < d.k y j), d.pf x y, d.bit x, d.bit y⟩

/-- The invariant of the rule. -/
structure Good2 (d : Data2 α) : Prop where
  pf : PfGood d.pf
  dis : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j
  ok : ∀ x y, x ≠ y → ps d x y ∈ states

theorem Good2.inj {d : Data2 α} (h : Good2 d) : Function.Injective fun x => d.k x 0 := by
  intro x y hxy
  by_contra hne
  exact h.dis x y hne 0 0 hxy

theorem ps_flip {d : Data2 α} (hp : PfGood d.pf) (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j)
    {x y : α} (hxy : x ≠ y) : ps d y x = (ps d x y).flip := by
  refine PS.ext' (hp.anti x y) rfl rfl fun i j => ?_
  have h1 := hd x y hxy j i
  simp only [ps, PS.flip]
  rw [← decide_not, decide_eq_decide]
  omega

/-- A key in front of all objects. -/
def front2 (d : Data2 α) : ℤ := -(1 + ∑ y, ∑ i, |d.k y i|)

theorem front2_lt (d : Data2 α) (x : α) (i : Fin 3) : front2 d < d.k x i := by
  have h1 : |d.k x i| ≤ ∑ i, |d.k x i| :=
    Finset.single_le_sum (f := fun i => |d.k x i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have h2 : ∑ i, |d.k x i| ≤ ∑ y, ∑ i, |d.k y i| :=
    Finset.single_le_sum (f := fun y => ∑ i, |d.k y i|)
      (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (mem_univ x)
  have h3 := neg_abs_le (d.k x i)
  unfold front2
  linarith

/-- The new keys of the requested item `z` under the action `a`. -/
def newKey (d : Data2 α) (z : α) (a : Act) (i : Fin 3) : ℤ := (a.src i).elim (front2 d) (d.k z)

/-- One request to `z`, handled by the action `a`. -/
def step2 (d : Data2 α) (z : α) (a : Act) : Data2 α where
  k := Function.update d.k z (newKey d z a)
  bit := Function.update d.bit z a.b
  pf := pfNext d.pf z

theorem newKey_ne {d : Data2 α} (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) {z y : α}
    (hy : y ≠ z) (a : Act) (i j : Fin 3) : newKey d z a i ≠ d.k y j := by
  unfold newKey
  cases a.src i with
  | none => exact (front2_lt d y j).ne
  | some l => exact hd z y hy.symm l j

theorem ps_step (d : Data2 α) {z y : α} (hy : y ≠ z) (a : Act) :
    ps (step2 d z a) z y = (ps d z y).next a := by
  refine PS.ext' ?_ ?_ ?_ fun i j => ?_
  · simp [ps, step2, PS.next, pfNext, hy]
  · simp [ps, step2, PS.next]
  · simp [ps, step2, PS.next, hy]
  · simp only [ps, step2, PS.next, Function.update_self, Function.update_of_ne hy, newKey]
    cases a.src i with
    | none => exact decide_eq_true (front2_lt d y j)
    | some l => rfl

theorem dis_step {d : Data2 α} (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) (z : α) (a : Act) :
    ∀ x y, x ≠ y → ∀ i j, (step2 d z a).k x i ≠ (step2 d z a).k y j := by
  intro x y hxy i j
  by_cases hx : x = z
  · subst hx
    simp only [step2, Function.update_self, Function.update_of_ne hxy.symm]
    exact newKey_ne hd hxy.symm a i j
  · by_cases hy : y = z
    · subst hy
      simp only [step2, Function.update_self, Function.update_of_ne hx]
      exact (newKey_ne hd hx a j i).symm
    · simp only [step2, Function.update_of_ne hx, Function.update_of_ne hy]
      exact hd x y hxy i j

theorem Good2.step {d : Data2 α} (h : Good2 d) (z : α) (c : Fin 3) :
    Good2 (step2 d z (acts (d.bit z) c)) := by
  have hp : PfGood (step2 d z (acts (d.bit z) c)).pf := h.pf.next z
  have hd := dis_step h.dis z (acts (d.bit z) c)
  have key : ∀ y, y ≠ z → ps (step2 d z (acts (d.bit z) c)) z y ∈ states := by
    intro y hy
    rw [ps_step d hy]
    exact next_ok _ (h.ok z y hy.symm) c
  refine ⟨hp, hd, fun x y hxy => ?_⟩
  by_cases hx : x = z
  · subst hx; exact key y hxy.symm
  · by_cases hy : y = z
    · subst hy
      rw [ps_flip hp hd (Ne.symm hx)]
      exact (flip_ok _ (key x hx)).1
    · have e : ps (step2 d z (acts (d.bit z) c)) x y = ps d x y := by
        simp [ps, step2, pfNext, hx, hy]
      rw [e]; exact h.ok x y hxy

/-- The potential; every pair is counted in both orders. -/
noncomputable def Phi2 (d : Data2 α) : ℝ :=
  ∑ x, ∑ y, if x = y then 0 else ((ps d x y).pot : ℝ) / 20000

theorem Phi2_nonneg (d : Data2 α) : 0 ≤ Phi2 d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The list of the items in a state of the rule. -/
noncomputable def Good2.order {d : Data2 α} (h : Good2 d) : Order α := ofKeys (fun x => d.k x 0) h.inj

/-- Access cost and swaps of one pair. -/
theorem cost_eq (d : Data2 α) (hd : ∀ x y, x ≠ y → ∀ i j, d.k x i ≠ d.k y j) {z y : α} (hy : y ≠ z)
    (a : Act) : (((ps d z y).cost a : ℕ) : ℝ) = (if d.k y 0 < d.k z 0 then 1 else 0)
      + ((if d.k z 0 < d.k y 0 ∧ d.k y 0 < newKey d z a 0 then 1 else 0)
        + (if d.k y 0 < d.k z 0 ∧ newKey d z a 0 < d.k y 0 then 1 else 0)) := by
  have h1 := hd z y hy.symm 0 0
  have h2 := newKey_ne hd hy a 0 0
  have h3 : ((ps d z y).next a).m 0 0 = decide (newKey d z a 0 < d.k y 0) := by
    rw [← ps_step d hy a]
    simp only [ps, step2, Function.update_self, Function.update_of_ne hy]
  have h4 : (ps d z y).m 0 0 = decide (d.k z 0 < d.k y 0) := rfl
  rw [PS.cost, h3, h4]
  rcases lt_or_gt_of_ne h1 with h5 | h5 <;> rcases lt_or_gt_of_ne h2 with h6 | h6 <;>
    simp [h5, h6, not_lt_of_gt h5, not_lt_of_gt h6] <;> norm_num

/-- Cost of a step plus change of the potential, as a sum over the other items. -/
theorem step2_eq {d : Data2 α} (h : Good2 d) (z : α) (a : Act) (hG : Good2 (step2 d z a)) :
    ((h.order z : ℕ) : ℝ) + swaps h.order hG.order + (Phi2 (step2 d z a) - Phi2 d)
      - 3.2297 * inc d.pf z = ∑ y, if y = z then 0 else (ps d z y).val a := by
  have hzz : d.pf z z = 0 := by have := h.pf.anti z z; omega
  have h1 := sum_cross (fun x y => if d.k x 0 < d.k y 0 ∧ (step2 d z a).k y 0 < (step2 d z a).k x 0
      then (1 : ℝ) else 0) z
    (by
      intro x y hx hy
      have : ¬ (d.k x 0 < d.k y 0 ∧ d.k y 0 < d.k x 0) := by omega
      simp only [step2, Function.update_of_ne hx, Function.update_of_ne hy, if_neg this])
    (by simp)
  have h2 := sum_cross (fun x y =>
      (if x = y then 0 else ((ps (step2 d z a) x y).pot : ℝ) / 20000)
        - (if x = y then 0 else ((ps d x y).pot : ℝ) / 20000)) z
    (by
      intro x y hx hy
      have e : ps (step2 d z a) x y = ps d x y := by simp [ps, step2, pfNext, hx, hy]
      rw [e, sub_self]) (by simp)
  simp only [Finset.sum_sub_distrib] at h2
  rw [pos_eq_sum, swaps_eq_sum]
  simp only [Good2.order, ofKeys_lt]
  unfold Phi2 inc
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = z
  · subst hy; simp [hzz]
  · have e1 : (ps d y z).pot = (ps d z y).pot := by
      rw [ps_flip h.pf h.dis (Ne.symm hy)]; exact (flip_ok _ (h.ok z y (Ne.symm hy))).2
    have e2 : (ps (step2 d z a) y z).pot = ((ps d z y).next a).pot := by
      rw [ps_flip hG.pf hG.dis (Ne.symm hy), (flip_ok _ (hG.ok z y (Ne.symm hy))).2, ps_step d hy]
    have e3 : (d.pf y z = 1) = (d.pf z y = -1) := by
      have := h.pf.anti z y
      apply propext; omega
    have e4 : (ps d z y).a = d.pf z y := rfl
    rw [PS.val, cost_eq d h.dis hy a, e1, e2, ps_step d hy, e4]
    simp only [hy, Ne.symm hy, ite_false, e3, step2, Function.update_self, Function.update_of_ne hy]
    ring

/-- What the rule compares: swaps plus new potentials, up to terms that are the same for the
three actions. -/
noncomputable def value (d : Data2 α) (z : α) (c : Fin 3) : ℝ :=
  ∑ y, if y = z then 0 else (ps d z y).val (acts (d.bit z) c)

/-- The rule takes an action of least value. -/
noncomputable def choice (d : Data2 α) (z : α) : Fin 3 := (Finite.exists_min (value d z)).choose

theorem value_choice {d : Data2 α} (h : Good2 d) (z : α) : value d z (choice d z) ≤ 0 := by
  have hmin := (Finite.exists_min (value d z)).choose_spec
  change ∀ c, value d z (choice d z) ≤ value d z c at hmin
  obtain ⟨hw, hpos⟩ := weights (d.bit z)
  have hsum : ((acts (d.bit z) 0).w : ℝ) * value d z 0 + (acts (d.bit z) 1).w * value d z 1
      + (acts (d.bit z) 2).w * value d z 2 ≤ 0 := by
    unfold value
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun y _ => ?_
    by_cases hy : y = z
    · simp [hy]
    · simp only [hy, ite_false]
      exact mean_le (h.ok z y (Ne.symm hy))
  have hw' : ((acts (d.bit z) 0).w : ℝ) + (acts (d.bit z) 1).w + (acts (d.bit z) 2).w = 10000 := by
    exact_mod_cast hw
  have g : ∀ c, ((acts (d.bit z) c).w : ℝ) * value d z (choice d z)
      ≤ (acts (d.bit z) c).w * value d z c := fun c =>
    mul_le_mul_of_nonneg_left (hmin c) (Nat.cast_nonneg _)
  have h0 := g 0
  have h1 := g 1
  have h2 := g 2
  have h3 : (10000 : ℝ) * value d z (choice d z) ≤ 0 := by
    rw [← hw', add_mul, add_mul]; linarith
  linarith

/-- States of the rule. -/
abbrev State2 (α : Type*) [Fintype α] [DecidableEq α] := {d : Data2 α // Good2 d}

/-- One request, handled by the rule. -/
noncomputable def ruleStep2 (s : State2 α) (z : α) : State2 α :=
  ⟨step2 s.1 z (acts (s.1.bit z) (choice s.1 z)), s.2.step z _⟩

/-- The rule as an online algorithm. -/
noncomputable def rule2 (s : State2 α) (h : List α) : Order α := (h.foldl ruleStep2 s).2.order

theorem rule2_step (s : State2 α) (z : α) :
    ((s.2.order z : ℕ) : ℝ) + swaps s.2.order (ruleStep2 s z).2.order + Phi2 (ruleStep2 s z).1
      ≤ Phi2 s.1 + 3.2297 * inc s.1.pf z := by
  have h1 := step2_eq s.2 z _ (s.2.step z (choice s.1 z))
  have h2 := value_choice s.2 z
  unfold value at h2
  rw [← h1] at h2
  change ((s.2.order z : ℕ) : ℝ) + swaps s.2.order (ruleStep2 s z).2.order
    + (Phi2 (ruleStep2 s z).1 - Phi2 s.1) - 3.2297 * inc s.1.pf z ≤ 0 at h2
  linarith

theorem rule2_bound (σ : List α) : ∀ (s : State2 α) (B : ℕ → Order α),
    (algCost (rule2 s) σ : ℝ) ≤ Phi2 s.1 + 3.2297 * (servCost B σ + lag (B 0) s.1.pf) := by
  induction σ with
  | nil =>
    intro s B
    have h1 := Phi2_nonneg s.1
    have h2 := lag_nonneg (B 0) s.1.pf
    simp only [algCost, servCost, Nat.cast_zero, zero_add]
    linarith
  | cons z σ ih =>
    intro s B
    have h1 := rule2_step s z
    have h2 := lag_serve (B 0) s.2.pf z
    have h3 := lag_move (B 0) (B 1) (pfNext s.1.pf z)
    have h4 := ih (ruleStep2 s z) (fun i => B (i + 1))
    have e1 : algCost (rule2 s) (z :: σ)
        = (s.2.order z : ℕ) + swaps s.2.order (ruleStep2 s z).2.order
          + algCost (rule2 (ruleStep2 s z)) σ := rfl
    have e2 : (ruleStep2 s z).1.pf = pfNext s.1.pf z := rfl
    have e3 : servCost B (z :: σ)
        = (B 0 z : ℕ) + swaps (B 0) (B 1) + servCost (fun i => B (i + 1)) σ := rfl
    rw [e2] at h4
    simp only [zero_add] at h4
    rw [e1, e3]
    push_cast
    linarith

/-- The start: both markers of an item at the place of the item, every bit 1. -/
def startData2 (o : Order α) : Data2 α where
  k x _ := ((o x : ℕ) : ℤ)
  bit _ := true
  pf := (startData o).pf

theorem start_ps (o : Order α) {x y : α} (h : x ≠ y) :
    ps (startData2 o) x y = PS.start ∨ ps (startData2 o) x y = PS.start.flip := by
  have hne : (o x : ℕ) ≠ (o y : ℕ) := fun e => h (o.injective (Fin.ext e))
  rcases lt_or_gt_of_ne hne with h1 | h1
  · left
    have h2 : o x < o y := h1
    refine PS.ext' ?_ rfl rfl fun i j => ?_
    · simp [ps, startData2, startData, PS.start, h, h2]
    · change decide (((o x : ℕ) : ℤ) < ((o y : ℕ) : ℤ)) = true
      exact decide_eq_true (by omega)
  · right
    have h2 : ¬ o x < o y := not_lt_of_gt h1
    refine PS.ext' ?_ rfl rfl fun i j => ?_
    · simp [ps, startData2, startData, PS.start, PS.flip, h, h2]
    · change decide (((o x : ℕ) : ℤ) < ((o y : ℕ) : ℤ)) = false
      exact decide_eq_false (by omega)

theorem startGood2 (o : Order α) : Good2 (startData2 o) := by
  refine ⟨(startGood o).pf, fun x y h _ _ e => h (o.injective (Fin.ext ?_)), fun x y h => ?_⟩
  · simpa [startData2] using e
  · rcases start_ps o h with e | e <;> rw [e]
    · exact start_mem.1
    · exact start_mem.2.1

theorem Phi2_start (o : Order α) : Phi2 (startData2 o) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h]
    rcases start_ps o h with e | e <;> rw [e]
    · simp [start_mem.2.2.1]
    · simp [start_mem.2.2.2]

theorem order_start2 (o : Order α) : (startGood2 o).order = o := by
  refine order_ext fun x y => ?_
  rw [Good2.order, ofKeys_lt, Fin.lt_def]
  simp only [startData2]
  omega

/-- **Theorem 2.** For every start list there is a deterministic online algorithm for list update
with uniform swap cost whose cost is at most 3.2297 times the cost of every offline plan, for every
request sequence, with no additive constant. -/
theorem listUpdate_two (o₀ : Order α) : ∃ A : List α → Order α, A [] = o₀ ∧
    ∀ (σ : List α) (B : ℕ → Order α), (algCost A σ : ℝ) ≤ 3.2297 * planCost o₀ B σ := by
  refine ⟨rule2 ⟨startData2 o₀, startGood2 o₀⟩, order_start2 o₀, fun σ B => ?_⟩
  have h1 := rule2_bound σ ⟨startData2 o₀, startGood2 o₀⟩ B
  have h2 := lag_move o₀ (B 0) (startData o₀).pf
  rw [lag_start] at h2
  rw [Phi2_start] at h1
  change (algCost _ σ : ℝ) ≤ 0 + 3.2297 * (servCost B σ + lag (B 0) (startData o₀).pf) at h1
  unfold planCost
  push_cast
  linarith

/-- The same bound if a request at position `l` costs `l`. -/
theorem listUpdate_two_full (o₀ : Order α) : ∃ A : List α → Order α, A [] = o₀ ∧
    ∀ (σ : List α) (B : ℕ → Order α),
      ((algCost A σ + σ.length : ℕ) : ℝ) ≤ 3.2297 * ((planCost o₀ B σ + σ.length : ℕ) : ℝ) := by
  obtain ⟨A, h0, h⟩ := listUpdate_two o₀
  refine ⟨A, h0, fun σ B => ?_⟩
  have h1 := h σ B
  have h2 : (0 : ℝ) ≤ σ.length := Nat.cast_nonneg _
  push_cast
  linarith

end ListUpdate
