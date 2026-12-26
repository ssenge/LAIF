import WeightedEdit.Exchange

/-!
# Points on alignment paths

Facts about the lattice paths of `Exchange`: the points of a path, monotonicity, the offset (column minus row)
changes by at most the unweighted cost, and a path can be split at any column it reaches.

* `pts`, `mem_pts_append_left`, `mem_pts_append_right`, `pts_bounds`.
* `ustep`, `offset_le`: unweighted step cost and the offset bound.
* `cost_nonneg`, `cost_le_append_left`, `cost_le_append_right`.
* `exists_split_col`: split at a column.
-/

namespace WeightedEdit.Exchange

/-- The lattice points visited by the path from `p` along `ms`, including `p` and the end point. -/
def pts : ℕ × ℕ → List Move → List (ℕ × ℕ)
  | p, [] => [p]
  | p, m :: ms => p :: pts (step p m) ms

theorem self_mem_pts (p : ℕ × ℕ) (ms : List Move) : p ∈ pts p ms := by
  cases ms <;> simp [pts]

theorem step_ge (p : ℕ × ℕ) (m : Move) : p.1 ≤ (step p m).1 ∧ p.2 ≤ (step p m).2 := by
  rcases p with ⟨x, y⟩
  cases m <;> simp [step]

theorem step_col_le (p : ℕ × ℕ) (m : Move) : (step p m).2 ≤ p.2 + 1 := by
  rcases p with ⟨x, y⟩
  cases m <;> simp [step]

theorem endp_ge (ms : List Move) :
    ∀ p : ℕ × ℕ, p.1 ≤ (endp p ms).1 ∧ p.2 ≤ (endp p ms).2 := by
  induction ms with
  | nil => intro p; simp [endp]
  | cons m ms ih =>
    intro p
    have h1 := step_ge p m
    have h2 := ih (step p m)
    exact ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

theorem pts_bounds (ms : List Move) :
    ∀ (p q : ℕ × ℕ), q ∈ pts p ms →
      p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ q.1 ≤ (endp p ms).1 ∧ q.2 ≤ (endp p ms).2 := by
  induction ms with
  | nil =>
    intro p q hq
    simp only [pts, List.mem_singleton] at hq
    rw [hq]
    simp [endp]
  | cons m ms ih =>
    intro p q hq
    simp only [pts, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      have h1 := step_ge p m
      have h2 := endp_ge ms (step p m)
      exact ⟨le_refl _, le_refl _, by simpa [endp] using le_trans h1.1 h2.1,
        by simpa [endp] using le_trans h1.2 h2.2⟩
    · have h1 := step_ge p m
      have h2 := ih (step p m) q hq
      exact ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2.1, by simpa [endp] using h2.2.2.1,
        by simpa [endp] using h2.2.2.2⟩

theorem endp_mem_pts (ms : List Move) : ∀ p : ℕ × ℕ, endp p ms ∈ pts p ms := by
  induction ms with
  | nil => intro p; simp [endp, pts]
  | cons m ms ih =>
    intro p
    simp only [endp, pts, List.mem_cons]
    exact Or.inr (ih _)

theorem mem_pts_append_left (a b : List Move) :
    ∀ (p q : ℕ × ℕ), q ∈ pts p a → q ∈ pts p (a ++ b) := by
  induction a with
  | nil =>
    intro p q hq
    simp only [pts, List.mem_singleton] at hq
    rw [hq]
    simpa using self_mem_pts p b
  | cons m a ih =>
    intro p q hq
    simp only [pts, List.mem_cons, List.cons_append] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (ih _ q hq)

theorem mem_pts_append_right (a b : List Move) :
    ∀ (p q : ℕ × ℕ), q ∈ pts (endp p a) b → q ∈ pts p (a ++ b) := by
  induction a with
  | nil => intro p q hq; simpa [endp] using hq
  | cons m a ih =>
    intro p q hq
    simp only [pts, List.cons_append, List.mem_cons]
    exact Or.inr (ih (step p m) q hq)

theorem mem_pts_split (ms : List Move) :
    ∀ (p q : ℕ × ℕ), q ∈ pts p ms → ∃ a b, ms = a ++ b ∧ endp p a = q := by
  induction ms with
  | nil =>
    intro p q hq
    simp only [pts, List.mem_singleton] at hq
    exact ⟨[], [], rfl, by simp [endp, hq]⟩
  | cons m ms ih =>
    intro p q hq
    simp only [pts, List.mem_cons] at hq
    rcases hq with hq | hq
    · exact ⟨[], m :: ms, rfl, by simp [endp, hq]⟩
    · obtain ⟨a, b, hab, he⟩ := ih (step p m) q hq
      exact ⟨m :: a, b, by simp [hab], by simpa [endp] using he⟩

theorem mem_pts_append_cases (a b : List Move) :
    ∀ (p q : ℕ × ℕ), q ∈ pts p (a ++ b) → q ∈ pts p a ∨ q ∈ pts (endp p a) b := by
  induction a with
  | nil => intro p q hq; exact Or.inr (by simpa [endp] using hq)
  | cons m a ih =>
    intro p q hq
    simp only [pts, List.cons_append, List.mem_cons] at hq
    rcases hq with hq | hq
    · exact Or.inl (by simp [pts, hq])
    · rcases ih (step p m) q hq with h | h
      · exact Or.inl (by simp only [pts, List.mem_cons]; exact Or.inr h)
      · exact Or.inr h

/-! ## Unweighted cost and offsets -/

/-- Unweighted step cost for the strings `X` and `Y` (position `x` of `X` against position `y` of `Y`). -/
noncomputable def ustep {α : Type*} [DecidableEq α] (X Y : ℕ → α) : ℕ × ℕ → Move → ℝ
  | (x, y), .diag => if X x = Y y then 0 else 1
  | _, .del => 1
  | _, .ins => 1

theorem ustep_nonneg {α : Type*} [DecidableEq α] (X Y : ℕ → α) (p : ℕ × ℕ) (m : Move) :
    0 ≤ ustep X Y p m := by
  rcases p with ⟨x, y⟩
  cases m <;> simp only [ustep] <;> (try split_ifs) <;> norm_num

theorem cost_nonneg {c : ℕ × ℕ → Move → ℝ} (hc : ∀ p m, 0 ≤ c p m) :
    ∀ (ms : List Move) (p : ℕ × ℕ), 0 ≤ cost c p ms := by
  intro ms
  induction ms with
  | nil => intro p; simp [cost]
  | cons m ms ih => intro p; simp only [cost]; exact add_nonneg (hc p m) (ih _)

theorem cost_le_append_left {c : ℕ × ℕ → Move → ℝ} (hc : ∀ p m, 0 ≤ c p m) (p : ℕ × ℕ)
    (a b : List Move) : cost c p a ≤ cost c p (a ++ b) := by
  rw [cost_append]; linarith [cost_nonneg hc b (endp p a)]

theorem cost_le_append_right {c : ℕ × ℕ → Move → ℝ} (hc : ∀ p m, 0 ≤ c p m) (p : ℕ × ℕ)
    (a b : List Move) : cost c (endp p a) b ≤ cost c p (a ++ b) := by
  rw [cost_append]; linarith [cost_nonneg hc a p]

theorem cost_mono_step {c₀ c₁ : ℕ × ℕ → Move → ℝ} (h : ∀ p m, c₀ p m ≤ c₁ p m) :
    ∀ (ms : List Move) (p : ℕ × ℕ), cost c₀ p ms ≤ cost c₁ p ms := by
  intro ms
  induction ms with
  | nil => intro p; simp [cost]
  | cons m ms ih => intro p; simp only [cost]; exact add_le_add (h p m) (ih _)

theorem abs_sub_one_le' (a : ℝ) : |a - 1| ≤ |a| + 1 := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  rw [abs_le]; constructor <;> linarith

theorem abs_add_one_le' (a : ℝ) : |a + 1| ≤ |a| + 1 := by
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  rw [abs_le]; constructor <;> linarith

theorem offset_step {α : Type*} [DecidableEq α] (X Y : ℕ → α) (p : ℕ × ℕ) (m : Move) :
    |((step p m).2 : ℝ) - (step p m).1| ≤ |(p.2 : ℝ) - p.1| + ustep X Y p m := by
  rcases p with ⟨x, y⟩
  have h0 := ustep_nonneg X Y (x, y) m
  cases m with
  | diag =>
    simp only [step]
    push_cast
    have e : ((y : ℝ) + 1) - ((x : ℝ) + 1) = (y : ℝ) - x := by ring
    rw [e]; linarith
  | del =>
    simp only [step, ustep]
    push_cast
    have e : (y : ℝ) - ((x : ℝ) + 1) = ((y : ℝ) - x) - 1 := by ring
    rw [e]; exact abs_sub_one_le' _
  | ins =>
    simp only [step, ustep]
    push_cast
    have e : ((y : ℝ) + 1) - (x : ℝ) = ((y : ℝ) - x) + 1 := by ring
    rw [e]; exact abs_add_one_le' _

/-- Along a path the offset (column minus row) changes by at most the unweighted cost. -/
theorem offset_le {α : Type*} [DecidableEq α] (X Y : ℕ → α) (ms : List Move) :
    ∀ p : ℕ × ℕ, |((endp p ms).2 : ℝ) - (endp p ms).1| ≤ |(p.2 : ℝ) - p.1| + cost (ustep X Y) p ms := by
  induction ms with
  | nil => intro p; simp [endp, cost]
  | cons m ms ih =>
    intro p
    have h1 := offset_step X Y p m
    have h2 := ih (step p m)
    simp only [endp, cost]
    linarith

/-! ## Splitting at a column -/

theorem exists_split_col (ms : List Move) :
    ∀ (p : ℕ × ℕ) (c : ℕ), p.2 ≤ c → c ≤ (endp p ms).2 →
      ∃ a b, ms = a ++ b ∧ (endp p a).2 = c := by
  induction ms with
  | nil =>
    intro p c h1 h2
    have : c = p.2 := le_antisymm (by simpa [endp] using h2) h1
    exact ⟨[], [], rfl, by simp [endp, this]⟩
  | cons m ms ih =>
    intro p c h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨[], m :: ms, rfl, by simp [endp, h]⟩
    · have hs : (step p m).2 ≤ c := le_trans (step_col_le p m) h
      obtain ⟨a, b, hab, hc⟩ := ih (step p m) c hs (by simpa [endp] using h2)
      exact ⟨m :: a, b, by simp [hab], by simpa [endp] using hc⟩

end WeightedEdit.Exchange
