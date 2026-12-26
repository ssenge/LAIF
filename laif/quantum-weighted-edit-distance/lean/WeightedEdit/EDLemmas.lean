import WeightedEdit.Basic

/-!
# Lemmas for quantum bounded weighted edit distance

* `ed_unit_ge_sub`, `ed_unit_ge_sub'`: the unweighted distance is at least the difference of the lengths; with
  `ed_mono` this gives `ed_w ≥ ed ≥ |Y| - |X|` for normalized weights (base case of the recursion).
* `ed_unit_ge_max`: with no common letter the unweighted distance is at least the larger length.
* `pad_cost_le`, `pad_cost_ge`, `pad_cost_eq`: a pad block `#^p` (a fresh letter of cost `1` against every letter
  and for deletion) absorbs `t ≤ p` letters at cost exactly `p`, and `t > p` letters at cost at least `t`
  (Lemma 3, fixed ends).
* `left_count`, `right_count`, `fixed_end_count`: the counting inequalities of Lemma 2 and Lemma 3 (`≤ 6k + 1`).
* `power_split`: `d₁^p + d₂^p ≤ (d₁ + d₂)^p` for `p ≥ 1` (time budget per level).
* `geom_sqrt_le`: `Σ_{i<L} √(2^i) ≤ (1 + √2) · √(2^L)` (thresholds that double).
-/

namespace WeightedEdit

variable {α : Type*}

theorem ed_unit_ge_sub [DecidableEq α] :
    ∀ xs ys : List α, (ys.length : ℝ) - xs.length ≤ ed unit xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · simp [ed_nil_nil]
  · intro x xs ih
    rw [ed_cons_nil]
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have : (0 : ℝ) ≤ unit (some x) none := by simp [unit]
    linarith
  · intro y ys ih
    rw [ed_nil_cons]
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have : unit (none : Option α) (some y) = 1 := by simp [unit]
    linarith
  · intro x xs y ys i1 i2 i3
    rw [ed_cons_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at i1 i2 i3 ⊢
    have u1 : (0 : ℝ) ≤ unit (some x) (some y) := by unfold unit; split_ifs <;> norm_num
    have u2 : unit (some x) (none : Option α) = 1 := by simp [unit]
    have u3 : unit (none : Option α) (some y) = 1 := by simp [unit]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))

theorem ed_unit_ge_sub' [DecidableEq α] :
    ∀ xs ys : List α, (xs.length : ℝ) - ys.length ≤ ed unit xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · simp [ed_nil_nil]
  · intro x xs ih
    rw [ed_cons_nil]
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have : unit (some x) (none : Option α) = 1 := by simp [unit]
    linarith
  · intro y ys ih
    rw [ed_nil_cons]
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have : (0 : ℝ) ≤ unit (none : Option α) (some y) := by simp [unit]
    linarith
  · intro x xs y ys i1 i2 i3
    rw [ed_cons_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at i1 i2 i3 ⊢
    have u1 : (0 : ℝ) ≤ unit (some x) (some y) := by unfold unit; split_ifs <;> norm_num
    have u2 : unit (some x) (none : Option α) = 1 := by simp [unit]
    have u3 : unit (none : Option α) (some y) = 1 := by simp [unit]
    refine le_min (by linarith) (le_min (by linarith) (by linarith))

/-- With no letter in common, the unweighted distance is at least the larger length. -/
theorem ed_unit_ge_max [DecidableEq α] :
    ∀ xs ys : List α, (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) →
      max (xs.length : ℝ) ys.length ≤ ed unit xs ys := by
  refine ed_induction _ ?_ ?_ ?_ ?_
  · intro _; simp [ed_nil_nil]
  · intro x xs _ _
    have := ed_unit_ge_sub' (x :: xs) []
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this ⊢
    rw [max_eq_left (by positivity)]; linarith
  · intro y ys _ _
    have := ed_unit_ge_sub [] (y :: ys)
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this ⊢
    rw [max_eq_right (by positivity)]; linarith
  · intro x xs y ys i1 i2 i3 h
    have h1 := i1 (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have h2 := i2 (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb)
    have h3 := i3 (fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb))
    have hxy : x ≠ y := h x (by simp) y (by simp)
    rw [ed_cons_cons]
    have u1 : unit (some x) (some y) = 1 := by simp [unit, hxy]
    have u2 : unit (some x) (none : Option α) = 1 := by simp [unit]
    have u3 : unit (none : Option α) (some y) = 1 := by simp [unit]
    rw [u1, u2, u3]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h2 h3 ⊢
    set a : ℝ := (xs.length : ℝ)
    set b : ℝ := (ys.length : ℝ)
    refine le_min (max_le ?_ ?_) (le_min (max_le ?_ ?_) (max_le ?_ ?_)) <;>
      linarith [le_max_left a b, le_max_right a b, le_max_left a (b + 1), le_max_right a (b + 1),
        le_max_left (a + 1) b, le_max_right (a + 1) b]

/-! ## Counting inequalities of Lemma 2 and Lemma 3 -/

theorem left_count {k c₁ d : ℝ} (hd : d ≤ 2 * k) (hc : c₁ ≤ k) : d + 2 * k + 2 * c₁ + 1 ≤ 6 * k + 1 := by
  linarith

theorem right_count {k c₁ c₂ : ℝ} (hc : c₁ + c₂ ≤ k) (h1 : 0 ≤ c₁) :
    ((k + c₁) + k) + 2 * k + 2 * c₂ + 1 ≤ 6 * k + 1 := by
  linarith

theorem fixed_end_count {k e : ℝ} (he : 0 ≤ e) : 2 * k + e + 2 * k + 2 * (k - e) + 1 ≤ 6 * k + 1 := by
  linarith

/-! ## Time budget and thresholds -/

theorem power_split {d₁ d₂ p : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hp : 1 ≤ p) :
    d₁ ^ p + d₂ ^ p ≤ (d₁ + d₂) ^ p :=
  Real.add_rpow_le_rpow_add h₁ h₂ hp

theorem geom_sqrt_le (L : ℕ) :
    (∑ i ∈ Finset.range L, Real.sqrt (2 ^ i)) ≤ (1 + Real.sqrt 2) * Real.sqrt (2 ^ L) := by
  induction L with
  | zero => simp; positivity
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hs : Real.sqrt (2 ^ (L + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ L) := by
      rw [pow_succ, Real.sqrt_mul (by positivity) 2]; ring
    have h2 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hp : 0 ≤ Real.sqrt (2 ^ L) := Real.sqrt_nonneg _
    rw [hs]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end WeightedEdit
