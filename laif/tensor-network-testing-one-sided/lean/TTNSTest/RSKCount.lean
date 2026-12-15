import TTNSTest.Shuffle

/-!
# Counting permutations without long decreasing subsequences

For a permutation `σ` of `Fin D`, `RejL r σ` says that the sequence `σ 0, ..., σ (D - 1)` has a
strictly decreasing subsequence of length `r + 1`.

Main result:
* `card_noRej_le`: at most `r ^ (2 * D)` permutations of `Fin D` have no strictly decreasing
  subsequence of length `r + 1`.

The proof colours each position `i` by `col σ r i`, one less than the length of the longest
strictly decreasing subsequence ending at `i`. Without a decreasing subsequence of length `r + 1`
the colours lie in `{0, ..., r - 1}` (`col_lt`), and positions of equal colour carry increasing
values (`lt_of_col_eq`). The colours of the positions together with the colours of the values
determine the permutation (`perm_eq_of_col`), which gives the bound `r ^ D * r ^ D`.

Content lemmas: `rejL_swap` (the swap of `Fin 2` has a decreasing subsequence of length 2) and
`card_noRej_two` (for `D = 2`, `r = 1` exactly one permutation, the identity, qualifies, so the
bound `1 ^ 4 = 1` is attained).
-/

namespace TTNSTest

open Finset
open Classical

variable {A : Type*} [LinearOrder A] {D : ℕ}

/-- `s` is a set of positions with largest element `i` on which `w` is strictly decreasing. -/
def DecChain (w : Fin D → A) (i : Fin D) (s : Finset (Fin D)) : Prop :=
  i ∈ s ∧ (∀ a ∈ s, a ≤ i) ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → w b < w a

/-- Colour of position `i`: the largest `k ≤ r` such that a strictly decreasing subsequence of
length `k + 1` ends at `i`. -/
noncomputable def col (w : Fin D → A) (r : ℕ) (i : Fin D) : ℕ :=
  Nat.findGreatest (fun k => ∃ s, DecChain w i s ∧ s.card = k + 1) r

/-- A set of at least `r + 1` positions on which `w` is strictly decreasing gives a pattern. -/
lemma rejL_of_chain {r : ℕ} {w : Fin D → A} {s : Finset (Fin D)}
    (hs : ∀ a ∈ s, ∀ b ∈ s, a < b → w b < w a) (hc : r + 1 ≤ s.card) : RejL r w := by
  refine ⟨fun t => s.orderEmbOfFin rfl (Fin.castLE hc t), fun a b hab => ?_, fun a b hab => ?_⟩
  · exact (s.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hab))
  · exact hs _ (s.orderEmbOfFin_mem rfl _) _ (s.orderEmbOfFin_mem rfl _)
      ((s.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hab)))

lemma col_spec (w : Fin D → A) (r : ℕ) (i : Fin D) :
    ∃ s, DecChain w i s ∧ s.card = col w r i + 1 := by
  unfold col
  refine Nat.findGreatest_spec (P := fun k => ∃ s, DecChain w i s ∧ s.card = k + 1)
    (Nat.zero_le r) ⟨{i}, ⟨mem_singleton_self i, fun a ha => (mem_singleton.mp ha).le,
      fun a ha b hb hab => ?_⟩, card_singleton i⟩
  rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab
  exact absurd hab (lt_irrefl i)

/-- Without a decreasing subsequence of length `r + 1`, every colour is below `r`. -/
lemma col_lt {r : ℕ} {w : Fin D → A} (hw : ¬ RejL r w) (i : Fin D) : col w r i < r := by
  obtain ⟨s, hs, hc⟩ := col_spec w r i
  by_contra h
  exact hw (rejL_of_chain hs.2.2 (by omega))

/-- A descent from position `i` to a later position `j` raises the colour. -/
lemma col_lt_col {r : ℕ} {w : Fin D → A} (hw : ¬ RejL r w) {i j : Fin D} (hij : i < j)
    (hw' : w j < w i) : col w r i < col w r j := by
  obtain ⟨s, ⟨his, hsi, hs⟩, hc⟩ := col_spec w r i
  have hj : j ∉ s := fun h => absurd (hsi j h) (not_le.mpr hij)
  have hch : DecChain w j (insert j s) := by
    refine ⟨mem_insert_self j s, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rcases mem_insert.mp ha with h | h
      · exact h.le
      · exact (hsi a h).trans hij.le
    · rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
      · rw [ha', hb'] at hab
        exact absurd hab (lt_irrefl _)
      · rw [ha'] at hab
        exact absurd ((hsi b hb').trans_lt hij) (not_lt.mpr hab.le)
      · rw [hb']
        rcases (hsi a ha').lt_or_eq with h | h
        · exact hw'.trans (hs a ha' i his h)
        · rw [h]; exact hw'
      · exact hs a ha' b hb' hab
  have h := Nat.le_findGreatest (P := fun k => ∃ s, DecChain w j s ∧ s.card = k + 1)
    (m := col w r i + 1) (col_lt hw i)
    ⟨insert j s, hch, by rw [card_insert_of_notMem hj, hc]⟩
  exact h

/-- Positions of equal colour carry increasing values. -/
lemma lt_of_col_eq {r : ℕ} {σ : Equiv.Perm (Fin D)} (hσ : ¬ RejL r (σ : Fin D → Fin D))
    {i j : Fin D} (hij : i < j)
    (hc : col (σ : Fin D → Fin D) r i = col (σ : Fin D → Fin D) r j) : σ i < σ j := by
  rcases lt_trichotomy (σ i) (σ j) with h | h | h
  · exact h
  · exact absurd (σ.injective h) hij.ne
  · exact absurd hc (col_lt_col hσ hij h).ne

/-- Two permutations that are increasing on every colour class of the positions, and that give
every value the same colour, are equal. -/
lemma perm_eq_of_col (c : Fin D → ℕ) (σ τ : Equiv.Perm (Fin D))
    (hσ : ∀ i j, i < j → c i = c j → σ i < σ j) (hτ : ∀ i j, i < j → c i = c j → τ i < τ j)
    (hd : ∀ v, c (σ.symm v) = c (τ.symm v)) : σ = τ := by
  have half : ∀ σ τ : Equiv.Perm (Fin D), (∀ i j, i < j → c i = c j → τ i < τ j) →
      (∀ v, c (σ.symm v) = c (τ.symm v)) → ∀ i, (∀ j < i, σ j = τ j) → ¬ σ i < τ i := by
    intro σ τ hτ hd i ih hlt
    obtain ⟨j, hj⟩ : ∃ j, j = τ.symm (σ i) := ⟨_, rfl⟩
    have hτj : τ j = σ i := by rw [hj, Equiv.apply_symm_apply]
    have hcj : c j = c i := by rw [hj, ← hd, Equiv.symm_apply_apply]
    rcases lt_trichotomy j i with h | h | h
    · have e := ih j h
      rw [hτj] at e
      exact absurd (σ.injective e) (ne_of_lt h)
    · rw [h] at hτj
      exact (ne_of_lt hlt) hτj.symm
    · have e := hτ i j h hcj.symm
      rw [hτj] at e
      exact lt_asymm hlt e
  suffices h : ∀ n, ∀ i : Fin D, i.val = n → σ i = τ i from Equiv.ext fun i => h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have ih' : ∀ j < i, σ j = τ j := fun j hj =>
      ih j.val (by rw [← hi]; exact Fin.lt_def.mp hj) j rfl
    rcases lt_trichotomy (σ i) (τ i) with h | h | h
    · exact absurd h (half σ τ hτ hd i ih')
    · exact h
    · exact absurd h (half τ σ hσ (fun v => (hd v).symm) i (fun j hj => (ih' j hj).symm))

/-- At most `r ^ (2 * D)` permutations of `Fin D` have no strictly decreasing subsequence of
length `r + 1`. -/
theorem card_noRej_le (D r : ℕ) :
    (univ.filter fun σ : Equiv.Perm (Fin D) => ¬ RejL r (σ : Fin D → Fin D)).card ≤
      r ^ (2 * D) := by
  have hT : ((Fintype.piFinset fun _ : Fin D => range r) ×ˢ
      (Fintype.piFinset fun _ : Fin D => range r)).card = r ^ (2 * D) := by
    rw [card_product, Fintype.card_piFinset_const, card_range, two_mul, pow_add]
  rw [← hT]
  apply card_le_card_of_injOn (fun σ : Equiv.Perm (Fin D) =>
    ((fun i => col (σ : Fin D → Fin D) r i, fun v => col (σ : Fin D → Fin D) r (σ.symm v)) :
      (Fin D → ℕ) × (Fin D → ℕ)))
  · intro σ hσ
    have hσ' := (mem_filter.mp hσ).2
    simp only [Finset.mem_coe, mem_product, Fintype.mem_piFinset, mem_range]
    exact ⟨fun i => col_lt hσ' i, fun v => col_lt hσ' _⟩
  · intro σ hσ τ hτ h
    have hσ' := (mem_filter.mp hσ).2
    have hτ' := (mem_filter.mp hτ).2
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have e : ∀ i, col (τ : Fin D → Fin D) r i = col (σ : Fin D → Fin D) r i :=
      fun i => (congrFun h1 i).symm
    have e2 : ∀ v, col (σ : Fin D → Fin D) r (σ.symm v) = col (τ : Fin D → Fin D) r (τ.symm v) :=
      fun v => congrFun h2 v
    exact perm_eq_of_col (col (σ : Fin D → Fin D) r) σ τ
      (fun i j hij hc => lt_of_col_eq hσ' hij hc)
      (fun i j hij hc => lt_of_col_eq hτ' hij ((e i).trans (hc.trans (e j).symm)))
      (fun v => (e2 v).trans (e _))

/-- The swap of `Fin 2` has a strictly decreasing subsequence of length 2. -/
theorem rejL_swap : RejL 1 (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) :=
  rejL_two.mpr (by rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; decide)

/-- For `D = 2` and `r = 1` exactly one permutation (the identity) has no strictly decreasing
subsequence of length 2, so `card_noRej_le` holds with equality `1 = 1 ^ (2 * 2)`. -/
theorem card_noRej_two :
    (univ.filter fun σ : Equiv.Perm (Fin 2) => ¬ RejL 1 (σ : Fin 2 → Fin 2)).card = 1 ^ (2 * 2) := by
  rw [one_pow, card_eq_one]
  refine ⟨1, ext fun σ => ?_⟩
  simp only [mem_filter, mem_univ, true_and, rejL_two, mem_singleton, not_lt]
  constructor
  · intro h
    have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
    have h0 : (σ 0).val < (σ 1).val :=
      lt_of_le_of_ne (Fin.le_iff_val_le_val.mp h) (fun e => hne (Fin.ext e))
    have h1 := (σ 1).isLt
    refine Equiv.ext (Fin.forall_fin_two.mpr ⟨Fin.ext ?_, Fin.ext ?_⟩) <;> simp <;> omega
  · rintro rfl
    simp

#print axioms card_noRej_le
#print axioms card_noRej_two

end TTNSTest
