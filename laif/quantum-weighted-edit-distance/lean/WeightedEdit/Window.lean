import WeightedEdit.LZ

/-!
# Local alignments in a window with free ends

* `offset_diff_le`: the offset (column minus row) changes by at most the unweighted cost.
* `exists_split_row`: split at a row.
* `LocalWin`: the allowed start and end points of a local alignment of `X(i..j]`.
* `restrict_through`: the part between rows `i` and `j` of an alignment of unweighted cost at most `k` is a local
  alignment, and it keeps every point between these rows.
* `exists_leastLocal`: a least-weight local alignment exists.
-/

namespace WeightedEdit.Exchange

variable {α : Type*} [DecidableEq α]

theorem offset_diff_le (X Y : ℕ → α) (ms : List Move) :
    ∀ p : ℕ × ℕ, |(((endp p ms).2 : ℝ) - (endp p ms).1) - ((p.2 : ℝ) - p.1)| ≤
      cost (ustep X Y) p ms := by
  induction ms with
  | nil => intro p; simp [endp, cost]
  | cons m ms ih =>
    intro p
    have h2 := ih (step p m)
    have h1 : |(((step p m).2 : ℝ) - (step p m).1) - ((p.2 : ℝ) - p.1)| ≤ ustep X Y p m := by
      have h0 := ustep_nonneg X Y p m
      rcases p with ⟨x, y⟩
      cases m with
      | diag =>
        simp only [step]
        push_cast
        rw [show ((y : ℝ) + 1 - (x + 1)) - (y - x) = 0 by ring, abs_zero]
        exact h0
      | del =>
        simp only [step, ustep]
        push_cast
        rw [show ((y : ℝ) - (x + 1)) - (y - x) = -1 by ring]
        norm_num
      | ins =>
        simp only [step, ustep]
        push_cast
        rw [show ((y : ℝ) + 1 - x) - (y - x) = 1 by ring]
        norm_num
    simp only [endp, cost]
    have h3 := abs_add_le ((((endp (step p m) ms).2 : ℝ) - (endp (step p m) ms).1) -
      (((step p m).2 : ℝ) - (step p m).1)) ((((step p m).2 : ℝ) - (step p m).1) - ((p.2 : ℝ) - p.1))
    rw [sub_add_sub_cancel] at h3
    linarith

theorem step_row_le (p : ℕ × ℕ) (m : Move) : (step p m).1 ≤ p.1 + 1 := by
  rcases p with ⟨x, y⟩
  cases m <;> simp [step]

theorem exists_split_row (ms : List Move) :
    ∀ (p : ℕ × ℕ) (c : ℕ), p.1 ≤ c → c ≤ (endp p ms).1 →
      ∃ a b, ms = a ++ b ∧ (endp p a).1 = c := by
  induction ms with
  | nil =>
    intro p c h1 h2
    have : c = p.1 := le_antisymm (by simpa [endp] using h2) h1
    exact ⟨[], [], rfl, by simp [endp, this]⟩
  | cons m ms ih =>
    intro p c h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨[], m :: ms, rfl, by simp [endp, h]⟩
    · have hs : (step p m).1 ≤ c := le_trans (step_row_le p m) h
      obtain ⟨a, b, hab, hc⟩ := ih (step p m) c hs (by simpa [endp] using h2)
      exact ⟨m :: a, b, by simp [hab], by simpa [endp] using hc⟩

/-- Start `s` and end `t` of a local alignment of `X(i..j]` onto a fragment of `Y`, for `X` of length `n` and `Y` of
length `m`: the start lies within `k` of the diagonal through `(0, 0)`, the end within `k` of the diagonal through
`(n, m)`, and both are fixed when the window touches the end of `X`. -/
def LocalWin (k : ℝ) (n m i j : ℕ) (s t : ℕ × ℕ) : Prop :=
  s.1 = i ∧ t.1 = j ∧ |(s.2 : ℝ) - i| ≤ k ∧ (i = 0 → s.2 = 0) ∧ t.2 ≤ m ∧
    |((m : ℝ) - t.2) - ((n : ℝ) - j)| ≤ k ∧ (j = n → t.2 = m)

theorem restrict_through (X Y : ℕ → α) {k : ℝ} {n m i j x y : ℕ} {α₁ α₂ : List Move}
    (h₁ : endp (0, 0) α₁ = (x, y)) (h₂ : endp (x, y) α₂ = (n, m))
    (hk₁ : cost (ustep X Y) (0, 0) α₁ ≤ k) (hk₂ : cost (ustep X Y) (x, y) α₂ ≤ k)
    (hix : i ≤ x) (hxj : x ≤ j) (hjn : j ≤ n) :
    ∃ a₁ b₁ b₂ a₃, α₁ = a₁ ++ b₁ ∧ α₂ = b₂ ++ a₃ ∧
      LocalWin k n m i j (endp (0, 0) a₁) (endp (x, y) b₂) := by
  have hu := ustep_nonneg X Y
  have hk : 0 ≤ k := le_trans (cost_nonneg hu _ _) hk₁
  have L : ∃ a₁ b₁, α₁ = a₁ ++ b₁ ∧ (endp (0, 0) a₁).1 = i ∧
      |((endp (0, 0) a₁).2 : ℝ) - i| ≤ k ∧ (i = 0 → (endp (0, 0) a₁).2 = 0) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact ⟨[], α₁, rfl, rfl, by simpa [endp] using hk, fun _ => rfl⟩
    · obtain ⟨a₁, b₁, e, hr⟩ := exists_split_row α₁ (0, 0) i (Nat.zero_le _) (by rw [h₁]; exact hix)
      refine ⟨a₁, b₁, e, hr, ?_, fun h => absurd h (by omega)⟩
      have h3 := offset_diff_le X Y a₁ (0, 0)
      have h4 := cost_le_append_left hu (0, 0) a₁ b₁
      rw [← e] at h4
      rw [hr] at h3
      simp only [Nat.cast_zero, sub_zero] at h3
      linarith
  have R : ∃ b₂ a₃, α₂ = b₂ ++ a₃ ∧ (endp (x, y) b₂).1 = j ∧ (endp (x, y) b₂).2 ≤ m ∧
      |((m : ℝ) - (endp (x, y) b₂).2) - ((n : ℝ) - j)| ≤ k ∧ (j = n → (endp (x, y) b₂).2 = m) := by
    rcases Nat.eq_or_lt_of_le hjn with h0 | hlt
    · refine ⟨α₂, [], by simp, by rw [h₂, h0], by rw [h₂], ?_, fun _ => by rw [h₂]⟩
      rw [h₂, h0]
      simpa using hk
    · obtain ⟨b₂, a₃, e, hr⟩ := exists_split_row α₂ (x, y) j hxj (by rw [h₂]; exact hjn)
      have he : endp (endp (x, y) b₂) a₃ = (n, m) := by rw [← endp_append, ← e, h₂]
      have hm := (endp_ge a₃ (endp (x, y) b₂)).2
      rw [he] at hm
      refine ⟨b₂, a₃, e, hr, hm, ?_, fun h => absurd h (by omega)⟩
      have h3 := offset_diff_le X Y a₃ (endp (x, y) b₂)
      have h4 := cost_le_append_right hu (x, y) b₂ a₃
      rw [← e] at h4
      rw [he, hr] at h3
      have e2 : ((m : ℝ) - (endp (x, y) b₂).2) - ((n : ℝ) - j) =
          ((m : ℝ) - n) - (((endp (x, y) b₂).2 : ℝ) - j) := by ring
      rw [e2]
      exact le_trans h3 (le_trans h4 hk₂)
  obtain ⟨a₁, b₁, e₁, p1, p2, p3⟩ := L
  obtain ⟨b₂, a₃, e₂, q1, q2, q3, q4⟩ := R
  exact ⟨a₁, b₁, b₂, a₃, e₁, e₂, p1, q1, p2, p3, q2, q3, q4⟩

/-! ## Least-weight local alignments -/

/-- `b`, started at `s`, is a local alignment of least weight. -/
def LeastLocal (c : ℕ × ℕ → Move → ℝ) (k : ℝ) (n m i j : ℕ) (s : ℕ × ℕ) (b : List Move) : Prop :=
  LocalWin k n m i j s (endp s b) ∧
    ∀ s' b', LocalWin k n m i j s' (endp s' b') → cost c s b ≤ cost c s' b'

/-- `A` is an optimal alignment of `X` (length `n`) onto `Y` (length `m`). -/
def OptAlign (c : ℕ × ℕ → Move → ℝ) (n m : ℕ) (A : List Move) : Prop :=
  endp (0, 0) A = (n, m) ∧ ∀ B, endp (0, 0) B = (n, m) → cost c (0, 0) A ≤ cost c (0, 0) B

theorem length_le (ms : List Move) :
    ∀ p : ℕ × ℕ, ms.length + p.1 + p.2 ≤ (endp p ms).1 + (endp p ms).2 := by
  induction ms with
  | nil => intro p; simp [endp]
  | cons m ms ih =>
    intro p
    have h := ih (step p m)
    have h1 : p.1 + p.2 + 1 ≤ (step p m).1 + (step p m).2 := by
      rcases p with ⟨x, y⟩
      cases m <;> simp only [step] <;> omega
    simp only [endp, List.length_cons]
    omega

instance : Fintype Move := ⟨{.diag, .del, .ins}, fun m => by cases m <;> simp⟩

theorem exists_leastLocal (c : ℕ × ℕ → Move → ℝ) {k : ℝ} {n m i j : ℕ}
    (h : ∃ s b, LocalWin k n m i j s (endp s b)) : ∃ s b, LeastLocal c k n m i j s b := by
  let S : Set ((ℕ × ℕ) × List Move) := {q | LocalWin k n m i j q.1 (endp q.1 q.2)}
  have hfin : S.Finite := by
    refine Set.Finite.subset (((Set.finite_Iic i).prod (Set.finite_Iic m)).prod
      (List.finite_length_le Move (j + m))) ?_
    rintro ⟨s, b⟩ hq
    have h1 : s.1 = i := hq.1
    have h2 : (endp s b).1 = j := hq.2.1
    have h3 : (endp s b).2 ≤ m := hq.2.2.2.2.1
    have h4 := (endp_ge b s).2
    have h5 := length_le b s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact le_of_eq h1
    · exact le_trans h4 h3
    · show b.length ≤ j + m
      omega
  obtain ⟨s₀, b₀, h₀⟩ := h
  obtain ⟨⟨s, b⟩, hs, hmin⟩ := Set.exists_min_image S (fun q => cost c q.1 q.2) hfin ⟨(s₀, b₀), h₀⟩
  exact ⟨s, b, hs, fun s' b' h' => hmin (s', b') h'⟩

end WeightedEdit.Exchange
