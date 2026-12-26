import WeightedEdit.Paths
import WeightedEdit.EDLemmas

/-!
# Weighted anchors: the common points of the unweighted-compressibility argument

The compression lemma of the unit-weight algorithm (Lemma 4.5 there) is an assumed classical statement,
`LZCompressionLemma`, about unweighted costs of arbitrary alignments of fragments of the text `X` onto a
fragment of `Y`. Here `lz a b` stands for the size of the LZ77 factorization of `X(a..b]`, and `LZGrowth` says that
adding one character at either end adds at most one phrase.

* `left_common_point`: if `i` is the least start with `lz (i-1) x > 6k + 2` and the local alignment `b` starts
  within `k` of the diagonal, then an alignment of unweighted cost at most `k` and `b` share a point `≤ (x, y)`.
* `right_common_point`: the symmetric statement for a common point `≥ (x, y)`.
-/

namespace WeightedEdit.Exchange

variable {α : Type*} [DecidableEq α]

/-- Assumed: Lemma 4.5 of the quantum edit distance paper (unweighted costs of two point-disjoint alignments of
fragments of `X` onto fragments of `Y` starting in the same column and ending in the same column bound the
size of the LZ77 factorization of every fragment between them). Costs are the unweighted step costs `ustep`. -/
def LZCompressionLemma (X Y : ℕ → α) (lz : ℕ → ℕ → ℝ) : Prop :=
  ∀ (i j i' j' y0 y1 : ℕ) (A A' : List Move),
    endp (i, y0) A = (j, y1) → endp (i', y0) A' = (j', y1) →
    (∀ p, p ∈ pts (i, y0) A → p ∉ pts (i', y0) A') →
    ∀ a b : ℕ, min i i' ≤ a → a ≤ b → b ≤ max j j' →
      lz a b ≤ |(i : ℝ) - i'| + 2 * cost (ustep X Y) (i, y0) A + 2 * cost (ustep X Y) (i', y0) A' + 1

/-- Adding one character at either end of a fragment adds at most one LZ77 phrase. -/
def LZGrowth (lz : ℕ → ℕ → ℝ) : Prop :=
  (∀ a b, lz a b ≤ lz (a + 1) b + 1) ∧ (∀ a b, lz a (b + 1) ≤ lz a b + 1)

theorem left_common_point (X Y : ℕ → α) (lz : ℕ → ℕ → ℝ) (hLZ : LZCompressionLemma X Y lz)
    (hG : LZGrowth lz) {k : ℝ} {n m i ys x y : ℕ} {A b : List Move}
    (hA : endp (0, 0) A = (n, m)) (hAk : cost (ustep X Y) (0, 0) A ≤ k)
    (hb : endp (i, ys) b = (x, y)) (hbk : cost (ustep X Y) (i, ys) b ≤ k)
    (hys : |(ys : ℝ) - i| ≤ k) (hi0 : i = 0 → ys = 0) (hym : y ≤ m)
    (hmin : 0 < i → 6 * k + 2 < lz (i - 1) x) :
    ∃ p, p ∈ pts (0, 0) A ∧ p ∈ pts (i, ys) b ∧ p.1 ≤ x ∧ p.2 ≤ y := by
  by_contra hno
  push_neg at hno
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · have hy0 := hi0 h0
    have h := hno (0, 0) (self_mem_pts _ _) (by rw [h0, hy0]; exact self_mem_pts _ _) (Nat.zero_le _)
    simp at h
  · have hyy : ys ≤ y := by
      have := (endp_ge b (i, ys)).2; rw [hb] at this; exact this
    have hix : i ≤ x := by
      have := (endp_ge b (i, ys)).1; rw [hb] at this; exact this
    obtain ⟨a₁, r, hAr, hc1⟩ := exists_split_col A (0, 0) ys (Nat.zero_le _)
      (by rw [hA]; exact le_trans hyy hym)
    obtain ⟨i', hi'⟩ : ∃ i', endp (0, 0) a₁ = (i', ys) := ⟨(endp (0, 0) a₁).1, Prod.ext rfl hc1⟩
    have hr : endp (i', ys) r = (n, m) := by
      rw [← hi', ← endp_append, ← hAr, hA]
    obtain ⟨a₂, a₃, hra, hc2⟩ := exists_split_col r (i', ys) y hyy (by rw [hr]; exact hym)
    obtain ⟨x'', hx''⟩ : ∃ x'', endp (i', ys) a₂ = (x'', y) :=
      ⟨(endp (i', ys) a₂).1, Prod.ext rfl hc2⟩
    have hcA : cost (ustep X Y) (0, 0) A =
        cost (ustep X Y) (0, 0) a₁ + cost (ustep X Y) (i', ys) a₂ +
          cost (ustep X Y) (endp (i', ys) a₂) a₃ := by
      rw [hAr, hra, cost_append, hi', cost_append]; ring
    have hu := ustep_nonneg X Y
    have n1 := cost_nonneg hu a₁ (0, 0)
    have n2 := cost_nonneg hu a₂ (i', ys)
    have n3 := cost_nonneg hu a₃ (endp (i', ys) a₂)
    have hoff : |(ys : ℝ) - i'| ≤ cost (ustep X Y) (0, 0) a₁ := by
      have := offset_le X Y a₁ (0, 0)
      rw [hi'] at this
      simpa using this
    have hd : |(i : ℝ) - i'| ≤ 2 * k := by
      have := abs_sub_le (i : ℝ) ys i'
      rw [abs_sub_comm (i : ℝ) ys] at this
      linarith
    have hdisj : ∀ p, p ∈ pts (i, ys) b → p ∉ pts (i', ys) a₂ := by
      intro p hp hq
      have h1 : p ∈ pts (i', ys) r := by rw [hra]; exact mem_pts_append_left a₂ a₃ _ p hq
      have h2 : p ∈ pts (0, 0) A := by
        rw [hAr]; exact mem_pts_append_right a₁ r (0, 0) p (by rw [hi']; exact h1)
      have h3 := pts_bounds b (i, ys) p hp
      rw [hb] at h3
      have := hno p h2 hp h3.2.2.1
      have h4 : p.2 ≤ y := h3.2.2.2
      omega
    have hlz := hLZ i x i' x'' ys y b a₂ hb hx'' hdisj i x (min_le_left _ _) hix (le_max_left _ _)
    have e : i - 1 + 1 = i := Nat.sub_add_cancel hpos
    have hg := hG.1 (i - 1) x
    rw [e] at hg
    have := hmin hpos
    linarith

theorem right_common_point (X Y : ℕ → α) (lz : ℕ → ℕ → ℝ) (hLZ : LZCompressionLemma X Y lz)
    (hG : LZGrowth lz) {k c₁ c₂ : ℝ} {n m i ys x y j ye : ℕ} {A b₁ b₂ : List Move}
    (hA : endp (0, 0) A = (n, m)) (hAk : cost (ustep X Y) (0, 0) A ≤ k)
    (hb₁ : endp (i, ys) b₁ = (x, y)) (hb₂ : endp (x, y) b₂ = (j, ye))
    (hc₁ : cost (ustep X Y) (i, ys) b₁ = c₁) (hc₂ : cost (ustep X Y) (x, y) b₂ = c₂)
    (hcc : c₁ + c₂ ≤ k) (hys : |(ys : ℝ) - i| ≤ k) (hye : ye ≤ m)
    (hjle : j ≤ n) (hjn : j = n → ye = m)
    (hmax : j < n → 6 * k + 2 < lz x (j + 1)) :
    ∃ p, p ∈ pts (0, 0) A ∧ p ∈ pts (x, y) b₂ ∧ x ≤ p.1 ∧ y ≤ p.2 := by
  by_contra hno
  push_neg at hno
  have hu := ustep_nonneg X Y
  have nc₁ : 0 ≤ c₁ := by rw [← hc₁]; exact cost_nonneg hu b₁ (i, ys)
  have nc₂ : 0 ≤ c₂ := by rw [← hc₂]; exact cost_nonneg hu b₂ (x, y)
  have hxj : x ≤ j := by
    have := (endp_ge b₂ (x, y)).1; rw [hb₂] at this; exact this
  have hyye : y ≤ ye := by
    have := (endp_ge b₂ (x, y)).2; rw [hb₂] at this; exact this
  rcases Nat.lt_or_ge j n with hlt | hge
  · obtain ⟨a₁, r, hAr, hc1⟩ := exists_split_col A (0, 0) y (Nat.zero_le _)
      (by rw [hA]; exact le_trans hyye hye)
    obtain ⟨x'', hx''⟩ : ∃ x'', endp (0, 0) a₁ = (x'', y) := ⟨(endp (0, 0) a₁).1, Prod.ext rfl hc1⟩
    have hr : endp (x'', y) r = (n, m) := by
      rw [← hx'', ← endp_append, ← hAr, hA]
    obtain ⟨a₂, a₃, hra, hc2⟩ := exists_split_col r (x'', y) ye hyye (by rw [hr]; exact hye)
    obtain ⟨j'', hj''⟩ : ∃ j'', endp (x'', y) a₂ = (j'', ye) :=
      ⟨(endp (x'', y) a₂).1, Prod.ext rfl hc2⟩
    have hcA : cost (ustep X Y) (0, 0) A =
        cost (ustep X Y) (0, 0) a₁ + cost (ustep X Y) (x'', y) a₂ +
          cost (ustep X Y) (endp (x'', y) a₂) a₃ := by
      rw [hAr, hra, cost_append, hx'', cost_append]; ring
    have n1 := cost_nonneg hu a₁ (0, 0)
    have n2 := cost_nonneg hu a₂ (x'', y)
    have n3 := cost_nonneg hu a₃ (endp (x'', y) a₂)
    have hoffA : |(y : ℝ) - x''| ≤ cost (ustep X Y) (0, 0) a₁ := by
      have := offset_le X Y a₁ (0, 0)
      rw [hx''] at this
      simpa using this
    have hoffB : |(y : ℝ) - x| ≤ |(ys : ℝ) - i| + c₁ := by
      have := offset_le X Y b₁ (i, ys)
      rw [hb₁, hc₁] at this
      simpa using this
    have hd : |(x : ℝ) - x''| ≤ 2 * k + c₁ := by
      have := abs_sub_le (x : ℝ) y x''
      rw [abs_sub_comm (x : ℝ) y] at this
      linarith
    have hdisj : ∀ p, p ∈ pts (x, y) b₂ → p ∉ pts (x'', y) a₂ := by
      intro p hp hq
      have h1 : p ∈ pts (x'', y) r := by rw [hra]; exact mem_pts_append_left a₂ a₃ _ p hq
      have h2 : p ∈ pts (0, 0) A := by
        rw [hAr]; exact mem_pts_append_right a₁ r (0, 0) p (by rw [hx'']; exact h1)
      have h3 := pts_bounds b₂ (x, y) p hp
      have := hno p h2 hp h3.1
      have h4 : y ≤ p.2 := h3.2.1
      omega
    have hlz := hLZ x j x'' j'' y ye b₂ a₂ hb₂ hj'' hdisj x j (min_le_left _ _) hxj (le_max_left _ _)
    rw [hc₂] at hlz
    have hg := hG.2 x j
    have := hmax hlt
    linarith
  · have hjn' : j = n := le_antisymm hjle hge
    have hye' : ye = m := hjn hjn'
    have h1 : ((n, m) : ℕ × ℕ) ∈ pts (0, 0) A := by rw [← hA]; exact endp_mem_pts A (0, 0)
    have h2 : ((n, m) : ℕ × ℕ) ∈ pts (x, y) b₂ := by
      rw [← hjn', ← hye', ← hb₂]; exact endp_mem_pts b₂ (x, y)
    have := hno (n, m) h1 h2 (le_trans hxj (le_of_eq hjn'))
    have h4 : y ≤ m := by rw [← hye']; exact hyye
    have h5 : m < y := this
    omega

/-- Weighted anchors (Lemma 2). Let `A` be an optimal alignment of `X` onto `Y` of weight at most `k`, and `b₁ ++ b₂`
a least-weight local alignment among the paths satisfying `Local` (start within `k` of the diagonal, free ends),
passing through `(x, y)`. If the window `[i, j]` is the maximal one with at most `6k + 2` LZ77 phrases on each side,
then `(x, y)` lies on an optimal alignment of `X` onto `Y`. The weights `c` dominate the unit costs. -/
theorem weighted_anchor (X Y : ℕ → α) (lz : ℕ → ℕ → ℝ) (hLZ : LZCompressionLemma X Y lz)
    (hG : LZGrowth lz) (c : ℕ × ℕ → Move → ℝ) (hcu : ∀ p m, ustep X Y p m ≤ c p m)
    (Local : ℕ × ℕ → ℕ × ℕ → Prop)
    {k : ℝ} {n m i ys x y j ye : ℕ} {A b₁ b₂ : List Move}
    (hA : endp (0, 0) A = (n, m))
    (hAopt : ∀ B, endp (0, 0) B = (n, m) → cost c (0, 0) A ≤ cost c (0, 0) B)
    (hAk : cost c (0, 0) A ≤ k)
    (hb₁ : endp (i, ys) b₁ = (x, y)) (hb₂ : endp (x, y) b₂ = (j, ye))
    (hloc : Local (i, ys) (j, ye))
    (hopt : ∀ s'' B, Local s'' (endp s'' B) → cost c (i, ys) (b₁ ++ b₂) ≤ cost c s'' B)
    (hfeas : ∃ s'' B, Local s'' (endp s'' B) ∧ cost c s'' B ≤ k)
    (hys : |(ys : ℝ) - i| ≤ k) (hi0 : i = 0 → ys = 0) (hym : y ≤ m)
    (hmin : 0 < i → 6 * k + 2 < lz (i - 1) x)
    (hye : ye ≤ m) (hjle : j ≤ n) (hjn : j = n → ye = m)
    (hmax : j < n → 6 * k + 2 < lz x (j + 1)) :
    ∃ B, endp (0, 0) B = (n, m) ∧ (x, y) ∈ pts (0, 0) B ∧
      ∀ B', endp (0, 0) B' = (n, m) → cost c (0, 0) B ≤ cost c (0, 0) B' := by
  have hu := ustep_nonneg X Y
  have hcn : ∀ p m, 0 ≤ c p m := fun p m => le_trans (hu p m) (hcu p m)
  have hkk : cost c (i, ys) (b₁ ++ b₂) ≤ k := by
    obtain ⟨s'', B, hl, hB⟩ := hfeas
    exact le_trans (hopt s'' B hl) hB
  have hsplit : cost c (i, ys) (b₁ ++ b₂) = cost c (i, ys) b₁ + cost c (x, y) b₂ := by
    rw [cost_append, hb₁]
  have hw1 := cost_mono_step hcu b₁ (i, ys)
  have hw2 := cost_mono_step hcu b₂ (x, y)
  have hwA := cost_mono_step hcu A (0, 0)
  have n1 := cost_nonneg hu b₁ (i, ys)
  have n2 := cost_nonneg hu b₂ (x, y)
  have w1 := cost_nonneg hcn b₁ (i, ys)
  have w2 := cost_nonneg hcn b₂ (x, y)
  obtain ⟨p, hpA, hpb, hp1, hp2⟩ := left_common_point X Y lz hLZ hG hA (le_trans hwA hAk) hb₁
    (by linarith) hys hi0 hym hmin
  obtain ⟨q, hqA, hqb, hq1, hq2⟩ := right_common_point X Y lz hLZ hG hA (le_trans hwA hAk) hb₁ hb₂
    rfl rfl (by linarith) hys hye hjle hjn hmax
  -- cut `A` at `p` and `q`
  obtain ⟨a₁, r, hAr, hpa⟩ := mem_pts_split A (0, 0) p hpA
  have hqr : q ∈ pts p r := by
    have hq' : q ∈ pts (0, 0) (a₁ ++ r) := by rw [← hAr]; exact hqA
    rcases mem_pts_append_cases a₁ r (0, 0) q hq' with h | h
    · have hb := pts_bounds a₁ (0, 0) q h
      rw [hpa] at hb
      have hqp : q = p := Prod.ext (le_antisymm hb.2.2.1 (le_trans hp1 hq1))
        (le_antisymm hb.2.2.2 (le_trans hp2 hq2))
      rw [hqp]; exact self_mem_pts _ _
    · rwa [hpa] at h
  obtain ⟨a₂, a₃, hra, hqa⟩ := mem_pts_split r p q hqr
  have ha₃ : endp q a₃ = (n, m) := by
    rw [← hqa, ← endp_append, ← hra, ← hpa, ← endp_append, ← hAr, hA]
  -- cut the local alignment at `p` and `q`
  obtain ⟨β₁, β₁', hb₁e, hpβ⟩ := mem_pts_split b₁ (i, ys) p hpb
  obtain ⟨γ₂, γ₃, hb₂e, hqγ⟩ := mem_pts_split b₂ (x, y) q hqb
  have hβ' : endp p β₁' = (x, y) := by
    rw [← hpβ, ← endp_append, ← hb₁e, hb₁]
  have hγ₃ : endp q γ₃ = (j, ye) := by
    rw [← hqγ, ← endp_append, ← hb₂e, hb₂]
  have hmid : endp p (β₁' ++ γ₂) = q := by rw [endp_append, hβ', hqγ]
  have hAeq : A = a₁ ++ (a₂ ++ a₃) := by rw [hAr, hra]
  have hbeq : b₁ ++ b₂ = β₁ ++ (β₁' ++ γ₂) ++ γ₃ := by
    rw [hb₁e, hb₂e]; simp
  have hAopt' : ∀ B, endp (0, 0) B = (n, m) →
      cost c (0, 0) (a₁ ++ a₂ ++ a₃) ≤ cost c (0, 0) B := by
    intro B hB
    have := hAopt B hB
    rwa [hAeq, ← List.append_assoc] at this
  have hopt' : ∀ s'' B, Local s'' (endp s'' B) →
      cost c (i, ys) (β₁ ++ (β₁' ++ γ₂) ++ γ₃) ≤ cost c s'' B := by
    intro s'' B hl
    have := hopt s'' B hl
    rwa [hbeq] at this
  obtain ⟨_, hex⟩ := exchange c Local hpa hqa ha₃ hpβ hmid hAopt' (by rw [hγ₃]; exact hloc) hopt'
  refine ⟨a₁ ++ (β₁' ++ γ₂) ++ a₃, ?_, ?_, hex⟩
  · rw [endp_append, endp_append, hpa, hmid, ha₃]
  · have h1 : ((x, y) : ℕ × ℕ) ∈ pts p β₁' := by rw [← hβ']; exact endp_mem_pts β₁' p
    have h2 : ((x, y) : ℕ × ℕ) ∈ pts p (β₁' ++ γ₂) := mem_pts_append_left _ _ _ _ h1
    have h3 : ((x, y) : ℕ × ℕ) ∈ pts (0, 0) (a₁ ++ (β₁' ++ γ₂)) :=
      mem_pts_append_right a₁ _ (0, 0) _ (by rw [hpa]; exact h2)
    exact mem_pts_append_left _ _ _ _ h3

/-! ## Content: the hypotheses are satisfiable and `weighted_anchor` applies to a non-degenerate instance -/

theorem lzCompression_zero (X Y : ℕ → α) : LZCompressionLemma X Y (fun _ _ => 0) := by
  intro i j i' j' y0 y1 A A' _ _ _ a b _ _ _
  have hu := ustep_nonneg X Y
  have h1 := cost_nonneg hu A (i, y0)
  have h2 := cost_nonneg hu A' (i', y0)
  have h3 := abs_nonneg ((i : ℝ) - i')
  show (0 : ℝ) ≤ _
  linarith

theorem lzGrowth_zero : LZGrowth (fun _ _ => (0 : ℝ)) :=
  ⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩

/-- Two equal strings of length `2` with free ends only at the fixed corners: the diagonal alignment is optimal
and the middle point `(1, 1)` lies on it. -/
theorem weighted_anchor_instance :
    ∃ B, endp (0, 0) B = (2, 2) ∧ ((1, 1) : ℕ × ℕ) ∈ pts (0, 0) B ∧
      ∀ B', endp (0, 0) B' = (2, 2) →
        cost (ustep (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))) (0, 0) B ≤
          cost (ustep (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))) (0, 0) B' := by
  have hu := ustep_nonneg (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))
  have hz : cost (ustep (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))) (0, 0)
      [Move.diag, Move.diag] = 0 := by
    simp [cost, ustep, step]
  have hz1 : cost (ustep (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))) (0, 0) [Move.diag] = 0 := by
    simp [cost, ustep, step]
  exact weighted_anchor (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ)) (fun _ _ => 0)
    (lzCompression_zero _ _) lzGrowth_zero _ (fun _ _ => le_refl _)
    (fun _ _ => True) (k := 0) (n := 2) (m := 2) (i := 0) (ys := 0) (x := 1) (y := 1) (j := 2)
    (ye := 2) (A := [Move.diag, Move.diag]) (b₁ := [Move.diag]) (b₂ := [Move.diag])
    (by decide)
    (fun B _ => by rw [hz]; exact cost_nonneg hu B _)
    (by rw [hz])
    (by decide) (by decide) trivial
    (fun s'' B _ => by
      have : cost (ustep (fun _ : ℕ => (0 : ℕ)) (fun _ : ℕ => (0 : ℕ))) (0, 0) ([Move.diag] ++ [Move.diag]) = 0 :=
        hz
      rw [this]; exact cost_nonneg hu B _)
    ⟨(0, 0), [Move.diag, Move.diag], trivial, by rw [hz]⟩
    (by simp) (fun h => rfl) (by norm_num) (fun h => absurd h (lt_irrefl _))
    (by norm_num) (by norm_num) (fun _ => rfl) (fun h => absurd h (by norm_num))

end WeightedEdit.Exchange
