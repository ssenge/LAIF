import ListUpdate.Model

/-!
# The model says what it should

`swaps o o'` is the least number of swaps of neighbouring items that lead from `o` to `o'`, and on
every list with at least two items no online algorithm has a ratio below 2, so the ratio of the
main theorem is not met for trivial reasons.
-/

set_option linter.unusedSectionVars false

namespace ListUpdate

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `o'` arises from `o` by one swap of the items at the neighbouring positions `i` and `i + 1`. -/
def NSwap (o o' : Order α) : Prop :=
  ∃ i j : Fin (Fintype.card α), (j : ℕ) = i + 1 ∧ o' = o.trans (Equiv.swap i j)

/-- `k` swaps of neighbours lead from `o` to `o'`. -/
inductive SwapPath : ℕ → Order α → Order α → Prop
  | refl (o : Order α) : SwapPath 0 o o
  | cons {k : ℕ} {o o' o'' : Order α} : NSwap o o' → SwapPath k o' o'' → SwapPath (k + 1) o o''

theorem swap_flip {n : ℕ} {i j a b : Fin n} (hij : (j : ℕ) = i + 1) (hab : a < b)
    (h : Equiv.swap i j b < Equiv.swap i j a) : a = i ∧ b = j := by
  rw [Fin.lt_def] at hab
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at h ⊢
  split_ifs at h <;> omega

theorem mem_flips {o o' : Order α} {x y : α} :
    (x, y) ∈ (univ.filter fun q : α × α => o q.1 < o q.2 ∧ o' q.2 < o' q.1)
      ↔ o x < o y ∧ o' y < o' x := by simp

theorem swaps_triangle (o₁ o₂ o₃ : Order α) : swaps o₁ o₃ ≤ swaps o₁ o₂ + swaps o₂ o₃ := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  rintro ⟨x, y⟩ h
  simp only [mem_filter, mem_univ, true_and, mem_union] at h ⊢
  have hne : o₂ x ≠ o₂ y := fun e => by
    rw [o₂.injective e] at h; exact lt_irrefl _ h.1
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact Or.inr ⟨h1, h.2⟩
  · exact Or.inl ⟨h.1, h1⟩

theorem swaps_nswap {o o' : Order α} (h : NSwap o o') : swaps o o' ≤ 1 := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine Finset.card_le_one.2 ?_
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h'
  replace h := mem_flips.1 h
  replace h' := mem_flips.1 h'
  simp only [Equiv.trans_apply] at h h'
  obtain ⟨h1, h2⟩ := swap_flip hij h.1 h.2
  obtain ⟨h3, h4⟩ := swap_flip hij h'.1 h'.2
  rw [Prod.mk.injEq]
  exact ⟨o.injective (h1.trans h3.symm), o.injective (h2.trans h4.symm)⟩

theorem swaps_le_of_path {k : ℕ} {o o' : Order α} (h : SwapPath k o o') : swaps o o' ≤ k := by
  induction h with
  | refl o => simp
  | cons h _ ih =>
    have h1 := swaps_nswap h
    have h2 := swaps_triangle _ _ _ |>.trans (Nat.add_le_add h1 ih)
    omega

/-- If the orders differ, some neighbouring pair of `o` is in the other order in `o'`. -/
theorem exists_flipped {o o' : Order α} (h : o ≠ o') : ∃ i j : Fin (Fintype.card α),
    (j : ℕ) = i + 1 ∧ o' (o.symm j) < o' (o.symm i) := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ i j : Fin (Fintype.card α), (j : ℕ) = i + 1 → o' (o.symm i) < o' (o.symm j) := by
    intro i j hij
    refine lt_of_le_of_ne (hcon i j hij) fun e => ?_
    have := o.symm.injective (o'.injective e)
    rw [this] at hij; omega
  have hd : ∀ (d : ℕ) (a b : Fin (Fintype.card α)), (b : ℕ) = a + d + 1 →
      o' (o.symm a) < o' (o.symm b) := by
    intro d
    induction d with
    | zero => intro a b hab; exact hstep a b (by omega)
    | succ d ih =>
      intro a b hab
      have hb := b.isLt
      exact (ih a ⟨a + d + 1, by omega⟩ rfl).trans (hstep _ b (by simp; omega))
  have hmono : ∀ x y, o x < o y → o' x < o' y := by
    intro x y hxy
    have hv : (o x : ℕ) < o y := hxy
    have := hd ((o y : ℕ) - o x - 1) (o x) (o y) (by omega)
    simpa using this
  refine h (order_ext fun x y => ⟨hmono x y, fun h1 => ?_⟩)
  rcases lt_trichotomy (o x) (o y) with h2 | h2 | h2
  · exact h2
  · rw [o.injective h2] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd h1 (lt_asymm (hmono _ _ h2))

theorem exists_closer {o o' : Order α} (h : o ≠ o') :
    ∃ o₁, NSwap o o₁ ∧ swaps o₁ o' < swaps o o' := by
  obtain ⟨i, j, hij, hf⟩ := exists_flipped h
  have hlt : i < j := by rw [Fin.lt_def]; omega
  refine ⟨o.trans (Equiv.swap i j), ⟨i, j, hij, rfl⟩, Finset.card_lt_card ⟨?_, fun hs => ?_⟩⟩
  · rintro ⟨x, y⟩ h1
    replace h1 := mem_flips.1 h1
    simp only [Equiv.trans_apply] at h1
    refine mem_flips.2 ⟨?_, h1.2⟩
    rcases lt_trichotomy (o x) (o y) with h2 | h2 | h2
    · exact h2
    · rw [o.injective h2] at h1; exact absurd h1.1 (lt_irrefl _)
    · obtain ⟨h3, h4⟩ := swap_flip hij h2 h1.1
      rw [← h3, ← h4] at hf
      simp only [Equiv.symm_apply_apply] at hf
      exact absurd hf (lt_asymm h1.2)
  · have hm : (o.symm i, o.symm j) ∈
        (univ.filter fun q : α × α => o q.1 < o q.2 ∧ o' q.2 < o' q.1) :=
      mem_flips.2 ⟨by simpa using hlt, hf⟩
    have := mem_flips.1 (hs hm)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact lt_asymm hlt this.1

theorem exists_path (m : ℕ) : ∀ o o' : Order α, swaps o o' ≤ m →
    ∃ k ≤ swaps o o', SwapPath k o o' := by
  induction m with
  | zero =>
    intro o o' h
    by_cases e : o = o'
    · subst e; exact ⟨0, Nat.zero_le _, .refl _⟩
    · obtain ⟨o₁, _, h2⟩ := exists_closer e; omega
  | succ m ih =>
    intro o o' h
    by_cases e : o = o'
    · subst e; exact ⟨0, Nat.zero_le _, .refl _⟩
    · obtain ⟨o₁, h1, h2⟩ := exists_closer e
      obtain ⟨k, hk, hp⟩ := ih o₁ o' (by omega)
      exact ⟨k + 1, by omega, .cons h1 hp⟩

/-- `swaps o o'` is the least number of swaps of neighbouring items from `o` to `o'`. -/
theorem swaps_isLeast (o o' : Order α) : IsLeast {k | SwapPath k o o'} (swaps o o') := by
  obtain ⟨k, hk, hp⟩ := exists_path _ o o' le_rfl
  have := swaps_le_of_path hp
  have e : k = swaps o o' := by omega
  exact ⟨e ▸ hp, fun _ h => swaps_le_of_path h⟩

theorem pos_le_swaps (o o' : Order α) (y : α) : (o y : ℕ) ≤ swaps o o' + (o' y : ℕ) := by
  have h : ((o y : ℕ) : ℝ) ≤ swaps o o' + (o' y : ℕ) := by
    rw [pos_eq_sum, pos_eq_sum, swaps_eq_sum]
    have h1 : ∑ x, (if o x < o y ∧ o' y < o' x then (1 : ℝ) else 0)
        ≤ ∑ x, ∑ y, if o x < o y ∧ o' y < o' x then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Finset.single_le_sum (f := fun y => if o x < o y ∧ o' y < o' x then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (mem_univ y)
    refine le_trans ?_ (add_le_add_left h1 _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x = y
    · subst hx; simp
    rcases lt_or_gt_of_ne (fun e => hx (o'.injective e) : o' x ≠ o' y) with h2 | h2
    · simp only [h2, not_lt_of_gt h2, and_false, ite_false, ite_true, zero_add]
      split_ifs <;> norm_num
    · simp [h2, not_lt_of_gt h2]
  exact_mod_cast h

/-- On every list with at least two items, no deterministic online algorithm has a ratio
below 2, and the offline cost in the example is positive. -/
theorem two_le_ratio [Nontrivial α] (o₀ : Order α) (A : List α → Order α) (hA : A [] = o₀) (c : ℝ)
    (h : ∀ (σ : List α) (B : ℕ → Order α), (algCost A σ : ℝ) ≤ c * planCost o₀ B σ) : 2 ≤ c := by
  obtain ⟨y, hy⟩ : ∃ y, 0 < (o₀ y : ℕ) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    by_contra hcon
    push Not at hcon
    exact hab (o₀.injective (Fin.ext (by have := hcon a; have := hcon b; omega)))
  let f : α → ℤ := fun x => if x = y then -1 else ((o₀ x : ℕ) : ℤ)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases h1 : a = y <;> by_cases h2 : b = y <;>
      simp only [f, h1, h2, ite_true, ite_false] at hab
    · rw [h1, h2]
    · omega
    · omega
    · exact o₀.injective (Fin.ext (by exact_mod_cast hab))
  let B := ofKeys f hf
  have hB0 : (B y : ℕ) = 0 := by
    have h1 := pos_eq_sum B y
    have h2 : ∀ x, ¬ B x < B y := by
      intro x
      rw [ofKeys_lt]
      simp only [f, ite_true]
      split_ifs <;> omega
    simp only [h2, ite_false, Finset.sum_const_zero] at h1
    exact_mod_cast h1
  have hB1 : swaps o₀ B ≤ (o₀ y : ℕ) := by
    have h1 : ((swaps o₀ B : ℕ) : ℝ) ≤ (o₀ y : ℕ) := by
      rw [swaps_eq_sum, pos_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · split_ifs <;> simp_all
      · intro b _ hb
        refine if_neg ?_
        rintro ⟨h2, h3⟩
        rw [ofKeys_lt] at h3
        rw [Fin.lt_def] at h2
        simp only [f, hb, ite_false] at h3
        split_ifs at h3 <;> omega
      · simp
    exact_mod_cast h1
  have h1 := h [y, y] (fun _ => B)
  have h2 := pos_le_swaps (A []) (A [y]) y
  simp only [algCost, planCost, servCost, swaps_self, hB0, add_zero, Nat.cast_add] at h1
  rw [hA] at h1 h2
  have h2' : ((o₀ y : ℕ) : ℝ) ≤ swaps o₀ (A [y]) + (A [y] y : ℕ) := by exact_mod_cast h2
  have hB1' : ((swaps o₀ B : ℕ) : ℝ) ≤ (o₀ y : ℕ) := by exact_mod_cast hB1
  have hy' : (0 : ℝ) < (o₀ y : ℕ) := by exact_mod_cast hy
  have h3 : (0 : ℝ) ≤ swaps (A [y]) (A [y, y]) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ swaps o₀ B := Nat.cast_nonneg _
  by_contra hc
  push Not at hc
  have h5 : c * (swaps o₀ B : ℝ) ≤ 2 * swaps o₀ B := mul_le_mul_of_nonneg_right hc.le h4
  rcases eq_or_lt_of_le h4 with h6 | h6
  · rw [← h6, mul_zero] at h1; linarith
  · have h7 : c * (swaps o₀ B : ℝ) < 2 * swaps o₀ B := mul_lt_mul_of_pos_right hc h6
    linarith

end ListUpdate
