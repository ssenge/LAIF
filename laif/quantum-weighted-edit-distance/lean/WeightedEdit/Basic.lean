import Mathlib

/-!
# Weighted edit distance: the dynamic program, capping and comparison lemmas

Weights are a function `w : Option α → Option α → ℝ`, where `none` is the empty string: `w (some a) (some b)` is
the cost of substituting `a` by `b` (a match when `a = b`), `w (some a) none` of deleting `a`, `w none (some b)` of
inserting `b`. A weight function is normalized if matches cost `0` and every other operation costs at least `1`.

* `ed`: the weighted edit distance by its dynamic program; `ed_nonneg`, `ed_mono`, `ed_scale`.
* `Alignment`, `Alignment.cost`: an alignment as a list of operations; `cost_unit_le`, `cost_le_mul_unit`.
* `weighted_comparison` (Lemma 2 of the pattern-matching folder): if `X` is optimal for the capped weights then its
  unweighted cost is at most `W'` times the unweighted cost of any alignment of the same pair.
* `ed_cap_le`, `ed_eq_of_ed_cap_le`, `ed_le_iff_ed_cap_le`: capping the weights at `k + 1` does not change which
  pairs have distance at most `k`, nor the distance of such pairs.
* `ed_map_le` (first half of Lemma 3 of the pattern-matching folder): if the decoded weights are below the proxy
  weights then the proxy distance is at least the decoded distance.
* `unit_normalized`, `weighted_comparison_nonvacuous`, `cap_strict`: content lemmas.
-/

namespace WeightedEdit

variable {α β : Type*}

/-- Weighted edit distance by its dynamic program. -/
def ed (w : Option α → Option α → ℝ) : List α → List α → ℝ
  | [], [] => 0
  | x :: xs, [] => w (some x) none + ed w xs []
  | [], y :: ys => w none (some y) + ed w [] ys
  | x :: xs, y :: ys =>
    min (w (some x) (some y) + ed w xs ys)
      (min (w (some x) none + ed w xs (y :: ys)) (w none (some y) + ed w (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

/-- Induction along the dynamic program. -/
theorem ed_induction (P : List α → List α → Prop) (h00 : P [] [])
    (h10 : ∀ x xs, P xs [] → P (x :: xs) []) (h01 : ∀ y ys, P [] ys → P [] (y :: ys))
    (h11 : ∀ x xs y ys, P xs ys → P xs (y :: ys) → P (x :: xs) ys → P (x :: xs) (y :: ys)) :
    ∀ xs ys, P xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    induction ys with
    | nil => exact h00
    | cons y ys ih => exact h01 y ys ih
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil => exact h10 x xs (ihx [])
    | cons y ys ihy => exact h11 x xs y ys (ihx ys) (ihx (y :: ys)) ihy

theorem ed_nil_nil (w : Option α → Option α → ℝ) : ed w [] [] = 0 := by rw [ed]
theorem ed_cons_nil (w : Option α → Option α → ℝ) (x : α) (xs : List α) :
    ed w (x :: xs) [] = w (some x) none + ed w xs [] := by rw [ed]
theorem ed_nil_cons (w : Option α → Option α → ℝ) (y : α) (ys : List α) :
    ed w [] (y :: ys) = w none (some y) + ed w [] ys := by rw [ed]
theorem ed_cons_cons (w : Option α → Option α → ℝ) (x y : α) (xs ys : List α) :
    ed w (x :: xs) (y :: ys) = min (w (some x) (some y) + ed w xs ys)
      (min (w (some x) none + ed w xs (y :: ys)) (w none (some y) + ed w (x :: xs) ys)) := by rw [ed]

theorem ed_nonneg {w : Option α → Option α → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    ∀ xs ys, 0 ≤ ed w xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · rw [ed_nil_nil]
  · intro x xs h; rw [ed_cons_nil]; linarith [hw (some x) none]
  · intro y ys h; rw [ed_nil_cons]; linarith [hw none (some y)]
  · intro x xs y ys h1 h2 h3
    rw [ed_cons_cons]
    exact le_min (by linarith [hw (some x) (some y)])
      (le_min (by linarith [hw (some x) none]) (by linarith [hw none (some y)]))

theorem ed_mono {w w' : Option α → Option α → ℝ} (h : ∀ a b, w a b ≤ w' a b) :
    ∀ xs ys, ed w xs ys ≤ ed w' xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · rw [ed_nil_nil, ed_nil_nil]
  · intro x xs ih; rw [ed_cons_nil, ed_cons_nil]; linarith [h (some x) none]
  · intro y ys ih; rw [ed_nil_cons, ed_nil_cons]; linarith [h none (some y)]
  · intro x xs y ys h1 h2 h3
    rw [ed_cons_cons, ed_cons_cons]
    exact min_le_min (by linarith [h (some x) (some y)])
      (min_le_min (by linarith [h (some x) none]) (by linarith [h none (some y)]))

theorem ed_scale (w : Option α → Option α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ xs ys, ed (fun a b => c * w a b) xs ys = c * ed w xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · rw [ed_nil_nil, ed_nil_nil, mul_zero]
  · intro x xs ih; rw [ed_cons_nil, ed_cons_nil, ih]; ring
  · intro y ys ih; rw [ed_nil_cons, ed_nil_cons, ih]; ring
  · intro x xs y ys h1 h2 h3
    rw [ed_cons_cons, ed_cons_cons, h1, h2, h3, mul_min_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc]
    simp only [mul_add]

/-! ## Normalized weights, unit weights and capping -/

/-- Matches cost `0`, every other operation at least `1`. -/
def Normalized (w : Option α → Option α → ℝ) : Prop :=
  (∀ a, w a a = 0) ∧ ∀ a b, a ≠ b → 1 ≤ w a b

/-- Unit weights: the unweighted edit distance. -/
noncomputable def unit [DecidableEq α] : Option α → Option α → ℝ := fun a b => if a = b then 0 else 1

/-- Weights capped at `k + 1`. -/
noncomputable def cap (k : ℝ) (w : Option α → Option α → ℝ) : Option α → Option α → ℝ :=
  fun a b => min (w a b) (k + 1)

theorem unit_normalized [DecidableEq α] : Normalized (unit (α := α)) :=
  ⟨fun a => by simp [unit], fun a b h => by simp [unit, h]⟩

theorem cap_normalized {w : Option α → Option α → ℝ} (hw : Normalized w) {k : ℝ} (hk : 0 ≤ k) :
    Normalized (cap k w) :=
  ⟨fun a => by simp only [cap, hw.1 a]; exact min_eq_left (by linarith),
   fun a b h => le_min (hw.2 a b h) (by linarith)⟩

theorem unit_le_of_normalized [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w) :
    ∀ a b, unit a b ≤ w a b := by
  intro a b
  by_cases h : a = b
  · subst h; simp [unit, hw.1 a]
  · simp only [unit, h, if_false]; exact hw.2 a b h

theorem le_mul_unit [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w) {W : ℝ}
    (hW : ∀ a b, w a b ≤ W) : ∀ a b, w a b ≤ W * unit a b := by
  intro a b
  by_cases h : a = b
  · subst h; simp [unit, hw.1 a]
  · simp only [unit, h, if_false, mul_one]; exact hW a b

/-! ## Alignments as lists of operations -/

/-- An alignment: a list of operations `(a, b)` with `a, b : Option α`. -/
abbrev Alignment (α : Type*) := List (Option α × Option α)

/-- Cost of an alignment. -/
def Alignment.cost (w : Option α → Option α → ℝ) (A : Alignment α) : ℝ :=
  (A.map fun p => w p.1 p.2).sum

theorem cost_mono {w w' : Option α → Option α → ℝ} (h : ∀ a b, w a b ≤ w' a b) (A : Alignment α) :
    A.cost w ≤ A.cost w' := by
  unfold Alignment.cost
  induction A with
  | nil => simp
  | cons p A ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h _ _) ih

theorem cost_scale (w : Option α → Option α → ℝ) (c : ℝ) (A : Alignment α) :
    A.cost (fun a b => c * w a b) = c * A.cost w := by
  unfold Alignment.cost
  induction A with
  | nil => simp
  | cons p A ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Lemma 2 (weighted comparison).** For normalized `w`, capped weights `w̄ = min(w, k + 1)` bounded by `W'`,
and an alignment `X` that is `w̄`-optimal among the alignments `As` of the same pair, the unweighted cost of `X` is
at most `W'` times the unweighted cost of every `A ∈ As`. -/
theorem weighted_comparison [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w)
    {k W : ℝ} (hk : 0 ≤ k) (hW : ∀ a b, cap k w a b ≤ W) {X : Alignment α} {As : Set (Alignment α)}
    (hopt : ∀ A ∈ As, X.cost (cap k w) ≤ A.cost (cap k w)) :
    ∀ A ∈ As, X.cost unit ≤ W * A.cost unit := by
  intro A hA
  have hcn := cap_normalized hw hk
  calc X.cost unit ≤ X.cost (cap k w) := cost_mono (unit_le_of_normalized hcn) X
    _ ≤ A.cost (cap k w) := hopt A hA
    _ ≤ A.cost (fun a b => W * unit a b) := cost_mono (le_mul_unit hcn hW) A
    _ = W * A.cost unit := cost_scale _ _ _

/-! ## Capping keeps the distances up to `k` -/

theorem ed_cap_le (w : Option α → Option α → ℝ) (k : ℝ) (xs ys : List α) :
    ed (cap k w) xs ys ≤ ed w xs ys :=
  ed_mono (fun a b => min_le_left _ _) xs ys

/-- If the capped distance is at most `k`, the uncapped distance is at most the capped one. -/
theorem ed_le_of_ed_cap_le {w : Option α → Option α → ℝ} (hw : ∀ a b, 0 ≤ w a b) {k : ℝ} (hk : 0 ≤ k) :
    ∀ xs ys, ed (cap k w) xs ys ≤ k → ed w xs ys ≤ ed (cap k w) xs ys := by
  have hc : ∀ a b, 0 ≤ cap k w a b := fun a b => le_min (hw a b) (by linarith)
  -- an operation of capped cost at most `k` is not capped
  have uncap : ∀ a b, cap k w a b ≤ k → w a b = cap k w a b := by
    intro a b h
    simp only [cap] at h ⊢
    rcases le_total (w a b) (k + 1) with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h'] at h; linarith
  refine ed_induction _ ?_ ?_ ?_ ?_
  · intro _; rw [ed_nil_nil, ed_nil_nil]
  · intro x xs ih h
    rw [ed_cons_nil (cap k w)] at h
    rw [ed_cons_nil w, ed_cons_nil (cap k w)]
    have h0 := ed_nonneg hc xs []
    have h1 := hc (some x) none
    rw [uncap (some x) none (by linarith)]
    linarith [ih (by linarith)]
  · intro y ys ih h
    rw [ed_nil_cons (cap k w)] at h
    rw [ed_nil_cons w, ed_nil_cons (cap k w)]
    have h0 := ed_nonneg hc [] ys
    have h1 := hc none (some y)
    rw [uncap none (some y) (by linarith)]
    linarith [ih (by linarith)]
  · intro x xs y ys i1 i2 i3 h
    rw [ed_cons_cons (cap k w)] at h
    rw [ed_cons_cons w, ed_cons_cons (cap k w)]
    have n1 := ed_nonneg hc xs ys
    have n2 := ed_nonneg hc xs (y :: ys)
    have n3 := ed_nonneg hc (x :: xs) ys
    have c1 := hc (some x) (some y)
    have c2 := hc (some x) none
    have c3 := hc none (some y)
    -- the minimum is attained by one of the three branches
    rcases min_choice (cap k w (some x) (some y) + ed (cap k w) xs ys)
        (min (cap k w (some x) none + ed (cap k w) xs (y :: ys))
          (cap k w none (some y) + ed (cap k w) (x :: xs) ys)) with e | e
    · rw [e] at h ⊢
      have := uncap (some x) (some y) (by linarith)
      exact (min_le_left _ _).trans (by rw [this]; linarith [i1 (by linarith)])
    · rw [e] at h ⊢
      rcases min_choice (cap k w (some x) none + ed (cap k w) xs (y :: ys))
          (cap k w none (some y) + ed (cap k w) (x :: xs) ys) with e' | e'
      · rw [e'] at h ⊢
        have := uncap (some x) none (by linarith)
        refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        rw [this]; linarith [i2 (by linarith)]
      · rw [e'] at h ⊢
        have := uncap none (some y) (by linarith)
        refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
        rw [this]; linarith [i3 (by linarith)]

theorem ed_eq_of_ed_cap_le {w : Option α → Option α → ℝ} (hw : ∀ a b, 0 ≤ w a b) {k : ℝ} (hk : 0 ≤ k)
    {xs ys : List α} (h : ed (cap k w) xs ys ≤ k) : ed w xs ys = ed (cap k w) xs ys :=
  le_antisymm (ed_le_of_ed_cap_le hw hk xs ys h) (ed_cap_le w k xs ys)

/-- Capping does not change which pairs have distance at most `k`. -/
theorem ed_le_iff_ed_cap_le {w : Option α → Option α → ℝ} (hw : ∀ a b, 0 ≤ w a b) {k : ℝ} (hk : 0 ≤ k)
    (xs ys : List α) : ed w xs ys ≤ k ↔ ed (cap k w) xs ys ≤ k :=
  ⟨fun h => (ed_cap_le w k xs ys).trans h,
   fun h => (ed_le_of_ed_cap_le hw hk xs ys h).trans h⟩

/-! ## Proxy strings decode letter by letter -/

/-- **Lemma 3, first half.** Let `π` decode proxy letters (sentinels and ordinary letters) to letters, and suppose
every proxy operation costs at least the decoded operation. Then the proxy distance is at least the distance of the
decoded strings. -/
theorem ed_map_le (π : β → α) (wp : Option β → Option β → ℝ) (w : Option α → Option α → ℝ)
    (h : ∀ a b, w (a.map π) (b.map π) ≤ wp a b) :
    ∀ xs ys, ed w (xs.map π) (ys.map π) ≤ ed wp xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · simp only [List.map_nil, ed_nil_nil, le_refl]
  · intro x xs ih
    simp only [List.map_cons, List.map_nil, ed_cons_nil] at ih ⊢
    have := h (some x) none
    simp only [Option.map_some, Option.map_none] at this
    linarith
  · intro y ys ih
    simp only [List.map_cons, List.map_nil, ed_nil_cons] at ih ⊢
    have := h none (some y)
    simp only [Option.map_some, Option.map_none] at this
    linarith
  · intro x xs y ys i1 i2 i3
    simp only [List.map_cons] at i2 i3 ⊢
    rw [ed_cons_cons, ed_cons_cons]
    have e1 := h (some x) (some y)
    have e2 := h (some x) none
    have e3 := h none (some y)
    simp only [Option.map_some, Option.map_none] at e1 e2 e3
    exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))

/-! ## Content -/

/-- Lemma 2 is not vacuous: two alignments of `[0]` onto `[1]` over `ℕ` with unit weights capped at `k + 1 = 1`,
the substitution and the deletion-insertion pair, have unweighted costs `1` and `2`. -/
theorem weighted_comparison_nonvacuous :
    Alignment.cost unit ([(some 0, some 1)] : Alignment ℕ) = 1 ∧
    Alignment.cost unit ([(some 0, none), (none, some 1)] : Alignment ℕ) = 2 := by
  constructor <;> simp [Alignment.cost, unit] <;> norm_num

/-- Capping changes distances above `k`: for unit weights scaled by `3` and `k = 0`, the distance of `[0]` and
`[1]` drops from `3` to `1`. -/
theorem cap_strict :
    ed (fun a b => 3 * (unit (α := ℕ)) a b) [0] [1] = 3 ∧
    ed (cap 0 (fun a b => 3 * (unit (α := ℕ)) a b)) [0] [1] = 1 := by
  constructor
  · simp only [ed_cons_cons, ed_cons_nil, ed_nil_cons, ed_nil_nil]
    norm_num [unit]
  · simp only [ed_cons_cons, ed_cons_nil, ed_nil_cons, ed_nil_nil]
    norm_num [unit, cap]

end WeightedEdit
