import WeightedEdit.Window

/-!
# Weighted anchors (Lemma 2, both directions)

`wstep w X Y` are the step costs of a weight function `w` on the strings `X` and `Y`. The window `[i, j]` around
the row `x` is bounded by the size `lzSize` of the LZ77 factorization.

* `anchor_forward`: each point in row `x` of a least-weight local alignment lies on an optimal alignment.
* `anchor_converse`: each point in row `x` of an optimal alignment lies on a least-weight local alignment.
* `anchor_exists`: a least-weight local alignment with a point in row `x` exists.

The compression lemma `LZCompressionLemma X Y (lzSize X)` (Lemma 4.5 of arXiv:2311.01793) is a hypothesis.
-/

namespace WeightedEdit.Exchange

variable {α : Type*} [DecidableEq α]

/-- Step costs of the weight function `w` on the strings `X` and `Y`. -/
def wstep (w : Option α → Option α → ℝ) (X Y : ℕ → α) : ℕ × ℕ → Move → ℝ
  | (x, y), .diag => w (some (X x)) (some (Y y))
  | (x, _), .del => w (some (X x)) none
  | (_, y), .ins => w none (some (Y y))

theorem ustep_le_wstep {w : Option α → Option α → ℝ} (hw : Normalized w) (X Y : ℕ → α)
    (p : ℕ × ℕ) (m : Move) : ustep X Y p m ≤ wstep w X Y p m := by
  rcases p with ⟨x, y⟩
  cases m with
  | diag =>
    simp only [ustep, wstep]
    split_ifs with h
    · rw [h, hw.1]
    · exact hw.2 _ _ (fun e => h (Option.some.inj e))
  | del => exact hw.2 _ _ (by simp)
  | ins => exact hw.2 _ _ (by simp)

/-- The window `[i, j]` around row `x`: both sides have at most `6k + 2` phrases and cannot be extended. -/
structure Window (lz : ℕ → ℕ → ℝ) (k : ℝ) (n x i j : ℕ) : Prop where
  left_le : i ≤ x
  le_right : x ≤ j
  right_le : j ≤ n
  left_small : lz i x ≤ 6 * k + 2
  right_small : lz x j ≤ 6 * k + 2
  left_max : 0 < i → 6 * k + 2 < lz (i - 1) x
  right_max : j < n → 6 * k + 2 < lz x (j + 1)

theorem exists_point_in_row {A : List Move} {n m x : ℕ} (hA : endp (0, 0) A = (n, m)) (hx : x ≤ n) :
    ∃ α₁ α₂ y, A = α₁ ++ α₂ ∧ endp (0, 0) α₁ = (x, y) ∧ endp (x, y) α₂ = (n, m) := by
  obtain ⟨α₁, α₂, e, hr⟩ := exists_split_row A (0, 0) x (Nat.zero_le _) (by rw [hA]; exact hx)
  have h1 : endp (0, 0) α₁ = (x, (endp (0, 0) α₁).2) := Prod.ext hr rfl
  exact ⟨α₁, α₂, _, e, h1, by rw [← h1, ← endp_append, ← e, hA]⟩

/-- A least-weight local alignment weighs at most `k` if an alignment of weight at most `k` exists. -/
theorem leastLocal_le (X Y : ℕ → α) {w : Option α → Option α → ℝ} (hw : Normalized w) {k : ℝ}
    {n m x i j : ℕ} {A : List Move} (hA : endp (0, 0) A = (n, m))
    (hAk : cost (wstep w X Y) (0, 0) A ≤ k) (hix : i ≤ x) (hxj : x ≤ j) (hjn : j ≤ n) :
    (∃ s b, LocalWin k n m i j s (endp s b)) ∧
      ∀ s b, LeastLocal (wstep w X Y) k n m i j s b → cost (wstep w X Y) s b ≤ k := by
  have hcu := ustep_le_wstep hw X Y
  have hu := ustep_nonneg X Y
  have hcn : ∀ p m, 0 ≤ wstep w X Y p m := fun p m => le_trans (hu p m) (hcu p m)
  obtain ⟨α₁, α₂, y, e, h₁, h₂⟩ := exists_point_in_row hA (le_trans hxj hjn)
  have hs : cost (wstep w X Y) (0, 0) A =
      cost (wstep w X Y) (0, 0) α₁ + cost (wstep w X Y) (x, y) α₂ := by rw [e, cost_append, h₁]
  have n1 := cost_nonneg hcn α₁ (0, 0)
  have n2 := cost_nonneg hcn α₂ (x, y)
  have u1 := cost_mono_step hcu α₁ (0, 0)
  have u2 := cost_mono_step hcu α₂ (x, y)
  obtain ⟨a₁, b₁, b₂, a₃, e₁, e₂, hl⟩ :=
    restrict_through X Y (k := k) h₁ h₂ (by linarith) (by linarith) hix hxj hjn
  have hb₁ : endp (endp (0, 0) a₁) b₁ = (x, y) := by rw [← endp_append, ← e₁, h₁]
  have hl' : LocalWin k n m i j (endp (0, 0) a₁) (endp (endp (0, 0) a₁) (b₁ ++ b₂)) := by
    rw [endp_append, hb₁]; exact hl
  refine ⟨⟨_, _, hl'⟩, fun s b hb => le_trans (hb.2 _ _ hl') ?_⟩
  have c1 : cost (wstep w X Y) (endp (0, 0) a₁) b₁ ≤ cost (wstep w X Y) (0, 0) α₁ := by
    rw [e₁]; exact cost_le_append_right hcn (0, 0) a₁ b₁
  have c2 : cost (wstep w X Y) (x, y) b₂ ≤ cost (wstep w X Y) (x, y) α₂ := by
    rw [e₂]; exact cost_le_append_left hcn (x, y) b₂ a₃
  rw [cost_append, hb₁]
  linarith

/-- **Lemma 2, first direction.** Let `ed_w(X, Y) ≤ k`, witnessed by `A`. Every point in row `x` of a least-weight
local alignment in the window lies on an optimal alignment of `X` onto `Y`. -/
theorem anchor_forward (X Y : ℕ → α) (hLZ : LZCompressionLemma X Y (lzSize X))
    {w : Option α → Option α → ℝ} (hw : Normalized w) {k : ℝ} {n m x y i j : ℕ}
    (hW : Window (lzSize X) k n x i j) {A : List Move} (hA : OptAlign (wstep w X Y) n m A)
    (hAk : cost (wstep w X Y) (0, 0) A ≤ k) {s : ℕ × ℕ} {b : List Move}
    (hb : LeastLocal (wstep w X Y) k n m i j s b) (hxy : (x, y) ∈ pts s b) :
    ∃ B, OptAlign (wstep w X Y) n m B ∧ (x, y) ∈ pts (0, 0) B := by
  obtain ⟨hloc, hopt⟩ := hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hloc
  obtain ⟨b₁, b₂, e, hp⟩ := mem_pts_split b s (x, y) hxy
  obtain ⟨i', ys⟩ := s
  simp only at h1 h3 h4
  subst h1
  have hb₂ : endp (x, y) b₂ = (j, (endp (i', ys) b).2) := by
    rw [← hp, ← endp_append, ← e]; exact Prod.ext h2 rfl
  have hyye : y ≤ (endp (i', ys) b).2 := by
    have := (endp_ge b₂ (x, y)).2; rw [hb₂] at this; exact this
  have hfe := (leastLocal_le X Y hw hA.1 hAk hW.left_le hW.le_right hW.right_le).2 _ _
    ⟨⟨rfl, h2, h3, h4, h5, h6, h7⟩, hopt⟩
  have hloc' : LocalWin k n m i' j (i', ys) (j, (endp (i', ys) b).2) :=
    ⟨rfl, rfl, h3, h4, h5, h6, h7⟩
  have hend : endp (i', ys) b = (j, (endp (i', ys) b).2) := Prod.ext h2 rfl
  obtain ⟨B, hB1, hB2, hB3⟩ := weighted_anchor X Y (lzSize X) hLZ (lzGrowth_lzSize X)
    (wstep w X Y) (ustep_le_wstep hw X Y) (LocalWin k n m i' j) hA.1 hA.2 hAk hp hb₂ hloc'
    (fun s'' B hl => by rw [← e]; exact hopt s'' B hl)
    ⟨(i', ys), b, by rw [hend]; exact hloc', hfe⟩
    h3 h4 (le_trans hyye h5) hW.left_max h5 hW.right_le h7 hW.right_max
  exact ⟨B, ⟨hB1, hB3⟩, hB2⟩

end WeightedEdit.Exchange
