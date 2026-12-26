import WeightedEdit.EDLemmas

/-!
# Pad blocks (fixed ends)

A pad block `h^p` is a run of a fresh letter `h` that costs `1` against every other letter and for deletion.
It absorbs `t ≤ p` letters at cost exactly `p`, and `t > p` letters at cost at least `t`.

* `pad_cost_le`, `pad_cost_ge`, `pad_cost_eq`, `pad_cost_ge_len`.
* `padWeights_unit`, `pad_cost_eq_example`: the hypotheses hold, and the equality is attained.
-/

namespace WeightedEdit

variable {α : Type*}

/-- The pad letter `h` costs `1` against every other letter and for deletion. -/
def PadWeights (w : Option α → Option α → ℝ) (h : α) : Prop :=
  (∀ c, c ≠ h → w (some h) (some c) = 1) ∧ w (some h) none = 1

theorem pad_del {w : Option α → Option α → ℝ} {h : α} (hp : PadWeights w h) (p : ℕ) :
    ed w (List.replicate p h) [] = p := by
  induction p with
  | zero => simp [ed_nil_nil]
  | succ n ih =>
    rw [List.replicate_succ, ed_cons_nil, hp.2, ih]
    push_cast
    ring

theorem pad_cost_le {w : Option α → Option α → ℝ} {h : α} (hp : PadWeights w h) :
    ∀ (ys : List α) (p : ℕ), (∀ y ∈ ys, y ≠ h) → ys.length ≤ p →
      ed w (List.replicate p h) ys ≤ p := by
  intro ys
  induction ys with
  | nil => intro p _ _; rw [pad_del hp]
  | cons y ys ih =>
    intro p hy hl
    cases p with
    | zero => exact absurd hl (by simp)
    | succ n =>
      have h1 := ih n (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (Nat.le_of_succ_le_succ hl)
      rw [List.replicate_succ, ed_cons_cons]
      refine le_trans (min_le_left _ _) ?_
      rw [hp.1 y (hy y (List.mem_cons_self ..))]
      push_cast
      linarith

theorem pad_cost_ge [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w) {h : α}
    (ys : List α) (p : ℕ) (hy : ∀ y ∈ ys, y ≠ h) :
    max (p : ℝ) ys.length ≤ ed w (List.replicate p h) ys := by
  have hu : max (((List.replicate p h).length : ℕ) : ℝ) ys.length ≤ ed unit (List.replicate p h) ys :=
    ed_unit_ge_max _ _ (fun x hx y hy' => by
      rw [List.eq_of_mem_replicate hx]; exact (hy y hy').symm)
  rw [List.length_replicate] at hu
  exact le_trans hu (ed_mono (unit_le_of_normalized hw) _ _)

theorem pad_cost_eq [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w) {h : α}
    (hp : PadWeights w h) (ys : List α) (p : ℕ) (hy : ∀ y ∈ ys, y ≠ h) (hl : ys.length ≤ p) :
    ed w (List.replicate p h) ys = p :=
  le_antisymm (pad_cost_le hp ys p hy hl)
    (le_trans (le_max_left _ _) (pad_cost_ge hw ys p hy))

theorem pad_cost_ge_len [DecidableEq α] {w : Option α → Option α → ℝ} (hw : Normalized w) {h : α}
    (ys : List α) (p : ℕ) (hy : ∀ y ∈ ys, y ≠ h) :
    (ys.length : ℝ) ≤ ed w (List.replicate p h) ys :=
  le_trans (le_max_right _ _) (pad_cost_ge hw ys p hy)

/-! ## Content -/

theorem padWeights_unit [DecidableEq α] (h : α) : PadWeights (unit (α := α)) h :=
  ⟨fun c hc => by simp [unit, Ne.symm hc], by simp [unit]⟩

/-- The pad block `0^3` absorbs the two letters `1, 1` at cost exactly `3`. -/
theorem pad_cost_eq_example :
    ed (unit (α := ℕ)) (List.replicate 3 0) [1, 1] = 3 := by
  have := pad_cost_eq (unit_normalized (α := ℕ)) (padWeights_unit (0 : ℕ)) [1, 1] 3
    (by simp) (by simp)
  simpa using this

/-- A text that is longer than the pad block costs at least its length, strictly more than `p`. -/
theorem pad_cost_excess_example :
    (3 : ℝ) ≤ ed (unit (α := ℕ)) (List.replicate 1 0) [1, 1, 1] := by
  have := pad_cost_ge_len (unit_normalized (α := ℕ)) (h := 0) [1, 1, 1] 1 (by simp)
  simpa using this

end WeightedEdit
