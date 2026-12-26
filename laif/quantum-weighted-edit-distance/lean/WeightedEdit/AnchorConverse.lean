import WeightedEdit.AnchorWindow

/-!
# Weighted anchors, converse direction

* `converse_left`, `converse_right`: an alignment through `(x, y)` and a local alignment, both of unweighted cost at
  most `k`, share a point before and a point after `(x, y)`.
* `anchor_converse`: each point in row `x` of an optimal alignment lies on a least-weight local alignment.
* `anchor_exists`: a least-weight local alignment with a point in row `x` exists.
-/

namespace WeightedEdit.Exchange

variable {α : Type*} [DecidableEq α]

theorem converse_left (X Y : ℕ → α) (hLZ : LZCompressionLemma X Y (lzSize X)) {k : ℝ}
    {i j x y ys ye : ℕ} {α₁ b : List Move} (h₁ : endp (0, 0) α₁ = (x, y))
    (hk₁ : cost (ustep X Y) (0, 0) α₁ ≤ k) (hb : endp (i, ys) b = (j, ye))
    (hbk : cost (ustep X Y) (i, ys) b ≤ k) (hys : |(ys : ℝ) - i| ≤ k) (hi0 : i = 0 → ys = 0)
    (hix : i ≤ x) (hsy : 0 < i → ys ≤ y) (hye : y ≤ ye)
    (hmax : 0 < i → 6 * k + 2 < lzSize X (i - 1) x) :
    ∃ p, p ∈ pts (0, 0) α₁ ∧ p ∈ pts (i, ys) b := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · have hy0 := hi0 h0
    subst h0
    subst hy0
    exact ⟨(0, 0), self_mem_pts _ _, self_mem_pts _ _⟩
  · by_contra hno
    push_neg at hno
    have hu := ustep_nonneg X Y
    have hk : 0 ≤ k := le_trans (cost_nonneg hu _ _) hk₁
    obtain ⟨u₁, u₂, eu, hc1⟩ := exists_split_col α₁ (0, 0) ys (Nat.zero_le _)
      (by rw [h₁]; exact hsy hpos)
    obtain ⟨i', hi'⟩ : ∃ i', endp (0, 0) u₁ = (i', ys) := ⟨(endp (0, 0) u₁).1, Prod.ext rfl hc1⟩
    have hu₂ : endp (i', ys) u₂ = (x, y) := by rw [← hi', ← endp_append, ← eu, h₁]
    obtain ⟨v₁, v₂, ev, hc2⟩ := exists_split_col b (i, ys) y (hsy hpos) (by rw [hb]; exact hye)
    obtain ⟨x', hx'⟩ : ∃ x', endp (i, ys) v₁ = (x', y) := ⟨(endp (i, ys) v₁).1, Prod.ext rfl hc2⟩
    have hdisj : ∀ p, p ∈ pts (i, ys) v₁ → p ∉ pts (i', ys) u₂ := by
      intro p hp hq
      refine hno p ?_ ?_
      · rw [eu]; exact mem_pts_append_right u₁ u₂ (0, 0) p (by rw [hi']; exact hq)
      · rw [ev]; exact mem_pts_append_left v₁ v₂ _ p hp
    have hlz := hLZ i x' i' x ys y v₁ u₂ hx' hu₂ hdisj i x (min_le_left _ _) hix (le_max_right _ _)
    have hcu : cost (ustep X Y) (0, 0) α₁ =
        cost (ustep X Y) (0, 0) u₁ + cost (ustep X Y) (i', ys) u₂ := by rw [eu, cost_append, hi']
    have hcv : cost (ustep X Y) (i, ys) v₁ ≤ cost (ustep X Y) (i, ys) b := by
      rw [ev]; exact cost_le_append_left hu _ _ _
    have hoff := offset_diff_le X Y u₁ (0, 0)
    rw [hi'] at hoff
    simp only [Nat.cast_zero, sub_zero] at hoff
    have hd := abs_sub_le (i : ℝ) ys i'
    rw [abs_sub_comm (i : ℝ) ys] at hd
    have n1 := cost_nonneg hu u₁ (0, 0)
    have n2 := cost_nonneg hu u₂ (i', ys)
    have hg := (lzGrowth_lzSize X).1 (i - 1) x
    rw [Nat.sub_add_cancel hpos] at hg
    have := hmax hpos
    linarith

theorem converse_right (X Y : ℕ → α) (hLZ : LZCompressionLemma X Y (lzSize X)) {k c₁ c₂ : ℝ}
    {n m i j x y ys ye : ℕ} {α₁ α₂ b : List Move} (h₁ : endp (0, 0) α₁ = (x, y))
    (h₂ : endp (x, y) α₂ = (n, m)) (hc₁ : cost (ustep X Y) (0, 0) α₁ = c₁)
    (hc₂ : cost (ustep X Y) (x, y) α₂ = c₂) (hcc : c₁ + c₂ ≤ k)
    (hb : endp (i, ys) b = (j, ye)) (hbk : cost (ustep X Y) (i, ys) b ≤ k)
    (hys : |(ys : ℝ) - i| ≤ k) (hxj : x ≤ j) (hjn : j ≤ n) (hsy : ys ≤ y) (hye : y ≤ ye)
    (hyem : ye ≤ m) (hjm : j = n → ye = m) (hmax : j < n → 6 * k + 2 < lzSize X x (j + 1)) :
    ∃ q, q ∈ pts (x, y) α₂ ∧ q ∈ pts (i, ys) b := by
  rcases Nat.eq_or_lt_of_le hjn with h0 | hlt
  · have hm := hjm h0
    refine ⟨(n, m), by rw [← h₂]; exact endp_mem_pts _ _, ?_⟩
    rw [← h0, ← hm, ← hb]
    exact endp_mem_pts _ _
  · by_contra hno
    push_neg at hno
    have hu := ustep_nonneg X Y
    have nc₁ : 0 ≤ c₁ := by rw [← hc₁]; exact cost_nonneg hu _ _
    have nc₂ : 0 ≤ c₂ := by rw [← hc₂]; exact cost_nonneg hu _ _
    obtain ⟨u₁, u₂, eu, hc1⟩ := exists_split_col α₂ (x, y) ye hye (by rw [h₂]; exact hyem)
    obtain ⟨j', hj'⟩ : ∃ j', endp (x, y) u₁ = (j', ye) := ⟨(endp (x, y) u₁).1, Prod.ext rfl hc1⟩
    obtain ⟨v₁, v₂, ev, hc2⟩ := exists_split_col b (i, ys) y hsy (by rw [hb]; exact hye)
    obtain ⟨x', hx'⟩ : ∃ x', endp (i, ys) v₁ = (x', y) := ⟨(endp (i, ys) v₁).1, Prod.ext rfl hc2⟩
    have hv₂ : endp (x', y) v₂ = (j, ye) := by rw [← hx', ← endp_append, ← ev, hb]
    have hdisj : ∀ p, p ∈ pts (x, y) u₁ → p ∉ pts (x', y) v₂ := by
      intro p hp hq
      refine hno p ?_ ?_
      · rw [eu]; exact mem_pts_append_left u₁ u₂ _ p hp
      · rw [ev]; exact mem_pts_append_right v₁ v₂ (i, ys) p (by rw [hx']; exact hq)
    have hlz := hLZ x j' x' j y ye u₁ v₂ hj' hv₂ hdisj x j (min_le_left _ _) hxj (le_max_right _ _)
    have hcu : cost (ustep X Y) (x, y) u₁ ≤ c₂ := by
      rw [← hc₂, eu]; exact cost_le_append_left hu _ _ _
    have hcv : cost (ustep X Y) (i, ys) b =
        cost (ustep X Y) (i, ys) v₁ + cost (ustep X Y) (x', y) v₂ := by rw [ev, cost_append, hx']
    have o1 := offset_diff_le X Y α₁ (0, 0)
    rw [h₁, hc₁] at o1
    simp only [Nat.cast_zero, sub_zero] at o1
    have o2 := offset_le X Y v₁ (i, ys)
    rw [hx'] at o2
    simp only at o2
    have hd := abs_sub_le (x : ℝ) y x'
    rw [abs_sub_comm (x : ℝ) y] at hd
    have n1 := cost_nonneg hu v₁ (i, ys)
    have n2 := cost_nonneg hu v₂ (x', y)
    have hg := (lzGrowth_lzSize X).2 x j
    have := hmax hlt
    linarith

theorem mem_pts_tail {a r : List Move} {s p q : ℕ × ℕ} (ha : endp s a = p)
    (hq : q ∈ pts s (a ++ r)) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) : q ∈ pts p r := by
  rcases mem_pts_append_cases a r s q hq with h | h
  · have hb := pts_bounds a s q h
    rw [ha] at hb
    have : q = p := Prod.ext (le_antisymm hb.2.2.1 h1) (le_antisymm hb.2.2.2 h2)
    rw [this]; exact self_mem_pts _ _
  · rwa [ha] at h

/-- **Lemma 2, converse direction.** Let `A` be an optimal alignment of `X` onto `Y` of weight at most `k` and let
`(x, y)` lie on `A`. Every least-weight local alignment in the window can be changed, with the same ends, into a
least-weight local alignment through `(x, y)`. -/
theorem anchor_converse (X Y : ℕ → α) (hLZ : LZCompressionLemma X Y (lzSize X))
    {w : Option α → Option α → ℝ} (hw : Normalized w) {k : ℝ} {n m x y i j : ℕ}
    (hW : Window (lzSize X) k n x i j) {A : List Move} (hA : OptAlign (wstep w X Y) n m A)
    (hAk : cost (wstep w X Y) (0, 0) A ≤ k) (hxy : (x, y) ∈ pts (0, 0) A)
    {s : ℕ × ℕ} {b : List Move} (hb : LeastLocal (wstep w X Y) k n m i j s b) :
    ∃ b', LeastLocal (wstep w X Y) k n m i j s b' ∧ (x, y) ∈ pts s b' := by
  have hcu := ustep_le_wstep hw X Y
  have hu := ustep_nonneg X Y
  have hbw := (leastLocal_le X Y hw hA.1 hAk hW.left_le hW.le_right hW.right_le).2 _ _ hb
  have hbk := le_trans (cost_mono_step hcu b s) hbw
  obtain ⟨α₁, α₂, eA, h₁⟩ := mem_pts_split A (0, 0) (x, y) hxy
  have h₂ : endp (x, y) α₂ = (n, m) := by rw [← h₁, ← endp_append, ← eA]; exact hA.1
  have hAu := le_trans (cost_mono_step hcu A (0, 0)) hAk
  rw [eA, cost_append, h₁] at hAu
  have n1 := cost_nonneg hu α₁ (0, 0)
  have n2 := cost_nonneg hu α₂ (x, y)
  obtain ⟨hloc, hopt⟩ := hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := id hloc
  obtain ⟨i', ys⟩ := s
  simp only at l1 l3 l4
  subst l1
  obtain ⟨ye, hye⟩ : ∃ ye, endp (i', ys) b = (j, ye) := ⟨(endp (i', ys) b).2, Prod.ext l2 rfl⟩
  rw [hye] at l5 l6 l7
  simp only at l5 l6 l7
  have hyx := offset_diff_le X Y α₁ (0, 0)
  rw [h₁] at hyx
  simp only [Nat.cast_zero, sub_zero] at hyx
  have hyx' := abs_le.mp hyx
  have hend := offset_diff_le X Y α₂ (x, y)
  rw [h₂] at hend
  simp only at hend
  have hend' := abs_le.mp hend
  have l3' := abs_le.mp l3
  have l6' := abs_le.mp l6
  have hym : y ≤ m := by have := (endp_ge α₂ (x, y)).2; rw [h₂] at this; exact this
  -- the row of `(x, y)` is far from both ends of a proper window
  have hsy : ys ≤ y := by
    rcases Nat.eq_zero_or_pos i' with h0 | hpos
    · rw [l4 h0]; exact Nat.zero_le _
    · have a1 := hW.left_max hpos
      have a2 := lzSize_le_length X (show i' - 1 ≤ x from le_trans (Nat.sub_le _ _) hW.left_le)
      rw [Nat.cast_sub hpos, Nat.cast_one] at a2
      have : (ys : ℝ) ≤ y := by linarith
      exact_mod_cast this
  have hyye : y ≤ ye := by
    rcases Nat.eq_or_lt_of_le hW.right_le with h0 | hlt
    · rw [l7 h0]; exact hym
    · have a1 := hW.right_max hlt
      have a2 := lzSize_le_length X (show x ≤ j + 1 from le_trans hW.le_right (Nat.le_succ _))
      push_cast at a2
      have : (y : ℝ) ≤ ye := by linarith
      exact_mod_cast this
  obtain ⟨p, hpA, hpb⟩ := converse_left X Y hLZ h₁ (by linarith) hye hbk l3 l4 hW.left_le
    (fun _ => hsy) hyye hW.left_max
  obtain ⟨q, hqA, hqb⟩ := converse_right X Y hLZ h₁ h₂ rfl rfl hAu hye hbk l3 hW.le_right
    hW.right_le hsy hyye l5 l7 hW.right_max
  have bp := pts_bounds α₁ (0, 0) p hpA
  have bq := pts_bounds α₂ (x, y) q hqA
  rw [h₁] at bp
  obtain ⟨a₁, a₁', e₁, ha₁⟩ := mem_pts_split α₁ (0, 0) p hpA
  obtain ⟨a₂', a₃, e₂, ha₂⟩ := mem_pts_split α₂ (x, y) q hqA
  obtain ⟨β₁, r, e₃, hβ₁⟩ := mem_pts_split b (i', ys) p hpb
  have hqr : q ∈ pts p r := mem_pts_tail hβ₁ (by rw [← e₃]; exact hqb)
    (le_trans bp.2.2.1 bq.1) (le_trans bp.2.2.2 bq.2.1)
  obtain ⟨β₂, β₃, e₄, hβ₂⟩ := mem_pts_split r p q hqr
  have ha₁' : endp p a₁' = (x, y) := by rw [← ha₁, ← endp_append, ← e₁, h₁]
  have hmid : endp p (a₁' ++ a₂') = q := by rw [endp_append, ha₁', ha₂]
  have ha₃ : endp q a₃ = (n, m) := by rw [← ha₂, ← endp_append, ← e₂, h₂]
  have hβ₃ : endp q β₃ = (j, ye) := by
    rw [← hβ₂, ← endp_append, ← e₄, ← hβ₁, ← endp_append, ← e₃, hye]
  have eA' : A = a₁ ++ (a₁' ++ a₂') ++ a₃ := by rw [eA, e₁, e₂]; simp
  have eb : b = β₁ ++ β₂ ++ β₃ := by rw [e₃, e₄]; simp
  have hAopt : ∀ B, endp (0, 0) B = (n, m) →
      cost (wstep w X Y) (0, 0) (a₁ ++ (a₁' ++ a₂') ++ a₃) ≤ cost (wstep w X Y) (0, 0) B := by
    rw [← eA']; exact hA.2
  have hbopt : ∀ s'' B, LocalWin k n m i' j s'' (endp s'' B) →
      cost (wstep w X Y) (i', ys) (β₁ ++ β₂ ++ β₃) ≤ cost (wstep w X Y) s'' B := by
    rw [← eb]; exact hopt
  obtain ⟨heq, -⟩ := exchange (wstep w X Y) (LocalWin k n m i' j) ha₁ hmid ha₃ hβ₁ hβ₂ hAopt
    (by rw [hβ₃, ← hye]; exact hloc) hbopt
  have hnew : endp (i', ys) (β₁ ++ (a₁' ++ a₂') ++ β₃) = (j, ye) := by
    rw [endp_append, endp_append, hβ₁, hmid, hβ₃]
  have hcost : cost (wstep w X Y) (i', ys) (β₁ ++ (a₁' ++ a₂') ++ β₃) =
      cost (wstep w X Y) (i', ys) (β₁ ++ β₂ ++ β₃) := by
    have e1 : ∀ M : List Move, endp p M = q →
        cost (wstep w X Y) (i', ys) (β₁ ++ M ++ β₃) =
          cost (wstep w X Y) (i', ys) β₁ + cost (wstep w X Y) p M + cost (wstep w X Y) q β₃ := by
      intro M hM
      rw [cost_append, cost_append, endp_append, hβ₁, hM]
    rw [e1 _ hmid, e1 _ hβ₂, heq]
  refine ⟨β₁ ++ (a₁' ++ a₂') ++ β₃, ⟨by rw [hnew, ← hye]; exact hloc, fun s'' B hl => ?_⟩, ?_⟩
  · rw [hcost]; exact hbopt s'' B hl
  · have g1 : ((x, y) : ℕ × ℕ) ∈ pts p (a₁' ++ a₂') :=
      mem_pts_append_left _ _ _ _ (by rw [← ha₁']; exact endp_mem_pts _ _)
    exact mem_pts_append_left _ _ _ _ (mem_pts_append_right β₁ _ (i', ys) _ (by rw [hβ₁]; exact g1))

/-- If `ed_w(X, Y) ≤ k`, then a least-weight local alignment exists, it has a point in row `x`, and this point lies
on an optimal alignment of `X` onto `Y`: the search in the window always returns an anchor. -/
theorem anchor_exists (X Y : ℕ → α) (hLZ : LZCompressionLemma X Y (lzSize X))
    {w : Option α → Option α → ℝ} (hw : Normalized w) {k : ℝ} {n m x i j : ℕ}
    (hW : Window (lzSize X) k n x i j) {A : List Move} (hA : OptAlign (wstep w X Y) n m A)
    (hAk : cost (wstep w X Y) (0, 0) A ≤ k) :
    ∃ s b y, LeastLocal (wstep w X Y) k n m i j s b ∧ (x, y) ∈ pts s b ∧
      ∃ B, OptAlign (wstep w X Y) n m B ∧ (x, y) ∈ pts (0, 0) B := by
  obtain ⟨s, b, hb⟩ := exists_leastLocal (wstep w X Y)
    (leastLocal_le X Y hw hA.1 hAk hW.left_le hW.le_right hW.right_le).1
  obtain ⟨b₁, b₂, e, hr⟩ := exists_split_row b s x (by rw [hb.1.1]; exact hW.left_le)
    (by rw [hb.1.2.1]; exact hW.le_right)
  have hp : (x, (endp s b₁).2) ∈ pts s b := by
    have h1 : endp s b₁ = (x, (endp s b₁).2) := Prod.ext hr rfl
    rw [← h1, e]
    exact mem_pts_append_left _ _ _ _ (endp_mem_pts _ _)
  exact ⟨s, b, _, hb, hp, anchor_forward X Y hLZ hw hW hA hAk hb hp⟩

end WeightedEdit.Exchange
