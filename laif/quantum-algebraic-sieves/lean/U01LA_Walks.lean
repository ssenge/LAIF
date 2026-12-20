import Mathlib
import U01LA_Defs

/-!
Walks and simple paths: mirror symmetry of the arc weights and the structure of the walk weights.

A walk of `k + 1` edges whose interior vertex set `X` has exactly `k` elements and avoids both
ends is a simple path when its two ends differ.  Reversing a simple path through a set of vertices
that avoids the special vertex preserves the weight, because the edge variable of an arc between
two vertices different from the special vertex is symmetric.
-/

open Finset
open scoped Classical

namespace U01LA

variable {n : ℕ} [NeZero n]

theorem sOf_mem {S : Finset (Fin n)} (h : S.Nonempty) : sOf S ∈ S := by
  unfold sOf; rw [dif_pos h]; exact S.min'_mem h

/-- Every position of a vertex sequence is an end or an interior position. -/
theorem idx_cases {k : ℕ} (i : Fin (k + 2)) :
    i = 0 ∨ i = Fin.last _ ∨ ∃ j : Fin k, i = j.succ.castSucc := by
  induction i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i' =>
    induction i' using Fin.lastCases with
    | last => exact Or.inr (Or.inl (by simp))
    | cast j => exact Or.inr (Or.inr ⟨j, by simp⟩)

theorem mem_inner {k : ℕ} {p : Fin (k + 2) → Fin n} {x : Fin n} :
    x ∈ inner p ↔ ∃ j : Fin k, p j.succ.castSucc = x := by
  simp [inner]

/-- Walks through exactly `k` distinct interior vertices avoiding both ends are simple. -/
theorem injective_of_walk {G : SimpleGraph (Fin n)} {k : ℕ} {p : Fin (k + 2) → Fin n}
    {X : Finset (Fin n)} {u v : Fin n} (hX : X.card = k) (huv : u ≠ v) (hu : u ∉ X) (hv : v ∉ X)
    (hw : IsWalk G p u v) (hi : inner p = X) : Function.Injective p := by
  have himg : (univ : Finset (Fin (k + 2))).image p = insert u (insert v X) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      rcases idx_cases i with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inl hw.1
      · exact Or.inr (Or.inl hw.2.1)
      · exact Or.inr (Or.inr (hi ▸ mem_inner.2 ⟨j, rfl⟩))
    · rintro (rfl | rfl | hx)
      · exact ⟨0, hw.1⟩
      · exact ⟨Fin.last _, hw.2.1⟩
      · obtain ⟨j, hj⟩ := mem_inner.1 (hi ▸ hx)
        exact ⟨_, hj⟩
  have hcard : ((univ : Finset (Fin (k + 2))).image p).card = (univ : Finset (Fin (k + 2))).card := by
    rw [himg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv, hX]
    · simp
    · simp [huv, hu]
  have := Finset.card_image_iff.1 hcard
  intro a b hab
  exact this (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab

theorem walkSum_eq_pathSum {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {s : Fin n} {k : ℕ}
    {X : Finset (Fin n)} (hX : X.card = k) {u v : Fin n} (huv : u ≠ v) (hu : u ∉ X) (hv : v ∉ X) :
    walkSum G ℓ s k X u v = pathSum G ℓ s k X u v := by
  unfold walkSum pathSum
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : IsWalk G p u v ∧ inner p = X
  · rw [if_pos h, if_pos ⟨injective_of_walk hX huv hu hv h.1 h.2, h⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

theorem pathSum_eq_zero_of_eq {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {s : Fin n}
    {k : ℕ} {X : Finset (Fin n)} {u : Fin n} : pathSum G ℓ s k X u u = 0 := by
  unfold pathSum
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [if_neg]
  rintro ⟨hinj, hw, -⟩
  have : (0 : Fin (k + 2)) = Fin.last _ := hinj (hw.1.trans hw.2.1.symm)
  exact absurd this (by simp [Fin.ext_iff])

/-! ### Reversal -/

/-- Reversal of a vertex sequence. -/
def revEquiv (k n : ℕ) : (Fin (k + 2) → Fin n) ≃ (Fin (k + 2) → Fin n) where
  toFun p := p ∘ Fin.rev
  invFun p := p ∘ Fin.rev
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

theorem isWalk_rev {G : SimpleGraph (Fin n)} {k : ℕ} (p : Fin (k + 2) → Fin n) (u v : Fin n) :
    IsWalk G (p ∘ Fin.rev) v u ↔ IsWalk G p u v := by
  unfold IsWalk
  have h2 : (∀ i : Fin (k + 1), G.Adj ((p ∘ Fin.rev) i.castSucc) ((p ∘ Fin.rev) i.succ)) ↔
      ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ) := by
    constructor
    · intro h i
      have := h (Fin.rev i)
      simp only [Function.comp, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at this
      exact this.symm
    · intro h i
      have := h (Fin.rev i)
      simp only [Function.comp, Fin.rev_castSucc, Fin.rev_succ]
      exact this.symm
  simp only [Function.comp, Fin.rev_zero, Fin.rev_last, h2]
  tauto

theorem inner_rev {k : ℕ} (p : Fin (k + 2) → Fin n) : inner (p ∘ Fin.rev) = inner p := by
  ext x
  rw [mem_inner, mem_inner]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Fin.rev j, ?_⟩
    simpa [Function.comp, Fin.rev_castSucc, Fin.rev_succ] using hj
  · rintro ⟨j, hj⟩
    refine ⟨Fin.rev j, ?_⟩
    simpa [Function.comp, Fin.rev_castSucc, Fin.rev_succ] using hj

theorem ar_comm {s u v : Fin n} (hu : u ≠ s) (hv : v ≠ s) : ar s u v = ar s v u := by
  simp [ar, hu, hv, min_comm, max_comm]

theorem ew_comm {ℓ : Fin n → Fin n → ℕ} (hℓ : ∀ u v, ℓ u v = ℓ v u) {s u v : Fin n} (hu : u ≠ s)
    (hv : v ≠ s) : ew ℓ s u v = ew ℓ s v u := by
  unfold ew xv; rw [hℓ u v, ar_comm hu hv]

theorem ewd_comm {ℓ : Fin n → Fin n → ℕ} (hℓ : ∀ u v, ℓ u v = ℓ v u) {s u v : Fin n} (hu : u ≠ s)
    (hv : v ≠ s) (d : Fin (U01C2.mLab n)) : ewd ℓ s u v d = ewd ℓ s v u d := by
  unfold ewd xd; rw [hℓ u v, ar_comm hu hv]

theorem walkProd_rev {ℓ : Fin n → Fin n → ℕ} (hℓ : ∀ u v, ℓ u v = ℓ v u) {s : Fin n} {k : ℕ}
    (p : Fin (k + 2) → Fin n) (hp : ∀ i, p i ≠ s) :
    walkProd ℓ s (p ∘ Fin.rev) = walkProd ℓ s p := by
  unfold walkProd
  have h1 : ∀ i : Fin (k + 1), ew ℓ s ((p ∘ Fin.rev) i.castSucc) ((p ∘ Fin.rev) i.succ) =
      ew ℓ s (p (Fin.rev i).castSucc) (p (Fin.rev i).succ) := by
    intro i
    simp only [Function.comp, Fin.rev_castSucc, Fin.rev_succ]
    exact ew_comm hℓ (hp _) (hp _)
  rw [Finset.prod_congr rfl fun i _ => h1 i]
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin (k + 1) => ew ℓ s (p i.castSucc) (p i.succ))

theorem pathSum_mirror {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ}
    (hℓ : ∀ u v, ℓ u v = ℓ v u) {s : Fin n} {k : ℕ} {X : Finset (Fin n)} {u v : Fin n}
    (hu : u ≠ s) (hv : v ≠ s) (hX : s ∉ X) :
    pathSum G ℓ s k X u v = pathSum G ℓ s k X v u := by
  unfold pathSum
  refine Fintype.sum_equiv (revEquiv k n) _ _ ?_
  intro p
  have hrev : revEquiv k n p = p ∘ Fin.rev := rfl
  rw [hrev]
  by_cases h : Function.Injective p ∧ IsWalk G p u v ∧ inner p = X
  · have hp : ∀ i, p i ≠ s := by
      intro i
      rcases idx_cases i with rfl | rfl | ⟨j, rfl⟩
      · rw [h.2.1.1]; exact hu
      · rw [h.2.1.2.1]; exact hv
      · intro e
        apply hX
        rw [← h.2.2, ← e]
        exact mem_inner.2 ⟨j, rfl⟩
    have h' : Function.Injective (p ∘ Fin.rev) ∧ IsWalk G (p ∘ Fin.rev) v u ∧
        inner (p ∘ Fin.rev) = X :=
      ⟨h.1.comp Fin.rev_injective, (isWalk_rev p u v).2 h.2.1, by rw [inner_rev]; exact h.2.2⟩
    rw [if_pos h, if_pos h', walkProd_rev hℓ p hp]
  · have h' : ¬ (Function.Injective (p ∘ Fin.rev) ∧ IsWalk G (p ∘ Fin.rev) v u ∧
        inner (p ∘ Fin.rev) = X) := by
      rintro ⟨h1, h2, h3⟩
      apply h
      exact ⟨fun a b hab => by
          have := h1 (a₁ := Fin.rev a) (a₂ := Fin.rev b) (by simpa [Function.comp] using hab)
          simpa using this, (isWalk_rev p u v).1 h2,
        by rw [← inner_rev]; exact h3⟩
    rw [if_neg h, if_neg h']

/-! ### Shapes of label sets -/

theorem not_isL_inr {S : Finset (Fin n)} (d : Fin (U01C2.mLab n)) :
    ¬ IsL ({Sum.inr d} : Finset (Lb n S)) := by
  rintro ⟨h, -⟩
  have : d ∈ ({Sum.inr d} : Finset (Lb n S)).toRight := by simp
  rw [h] at this; simp at this

theorem ne_inr_of_isL {S : Finset (Fin n)} {Z : Finset (Lb n S)} (hZ : IsL Z)
    (d : Fin (U01C2.mLab n)) : Z ≠ {Sum.inr d} := fun h => not_isL_inr d (h ▸ hZ)

theorem card_of_isL {S : Finset (Fin n)} {Z : Finset (Lb n S)} (hZ : IsL Z) :
    Z.card = Z.toLeft.card := by
  have := Finset.card_toLeft_add_card_toRight (u := Z)
  rw [hZ.1] at this; simpa using this.symm

theorem card_leftSet {S : Finset (Fin n)} (Z : Finset (Lb n S)) :
    (leftSet Z).card = Z.toLeft.card := by simp [leftSet]

theorem not_mem_leftSet {S : Finset (Fin n)} (Z : Finset (Lb n S)) {x : Fin n}
    (hx : x ∈ S) : x ∉ leftSet Z := by
  simp only [leftSet, mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
  intro a _ ha
  exact a.2 (ha ▸ hx)

section fy

variable (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
  (u v : {x // x ∈ S}) (Z : Finset (Lb n S))

theorem fy_isL (hZ : IsL Z) :
    fy G ℓ S u v Z = pathSum G ℓ (sOf S) Z.toLeft.card (leftSet Z) u v := by
  unfold fy
  rw [if_pos hZ]
  simp only [ne_inr_of_isL hZ, if_false, Finset.sum_const_zero, add_zero]

theorem fy_inr (d : Fin (U01C2.mLab n)) :
    fy G ℓ S u v {Sum.inr d} = if G.Adj u v then ewd ℓ (sOf S) u v d else 0 := by
  unfold fy
  rw [if_neg (not_isL_inr d), zero_add, Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    rw [if_neg]
    simpa [eq_comm] using hb
  · simp

theorem fy_other (h1 : ¬ IsL Z) (h2 : ∀ d, Z ≠ {Sum.inr d}) : fy G ℓ S u v Z = 0 := by
  unfold fy
  rw [if_neg h1, zero_add]
  exact Finset.sum_eq_zero fun d _ => by rw [if_neg (h2 d)]

theorem gy_isL (hZ : IsL Z) (huv : u ≠ v) :
    gy G ℓ S u v Z = ∑ k ∈ Finset.Icc Z.toLeft.card n,
      Polynomial.C (walkSum G ℓ (sOf S) k (leftSet Z) u v) * Polynomial.X ^ k := by
  unfold gy
  rw [if_neg huv, if_pos hZ]
  simp only [ne_inr_of_isL hZ, if_false, Finset.sum_const_zero, add_zero]

theorem gy_inr (d : Fin (U01C2.mLab n)) (huv : u ≠ v) :
    gy G ℓ S u v {Sum.inr d} =
      if G.Adj u v then Polynomial.C (ewd ℓ (sOf S) u v d) * Polynomial.X else 0 := by
  unfold gy
  rw [if_neg huv, if_neg (not_isL_inr d), zero_add, Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    rw [if_neg]
    simpa [eq_comm] using hb
  · simp

theorem gy_other (h1 : ¬ IsL Z) (h2 : ∀ d, Z ≠ {Sum.inr d}) : gy G ℓ S u v Z = 0 := by
  unfold gy
  by_cases h : u = v
  · rw [if_pos h]
  · rw [if_neg h, if_neg h1]
    simp [h2]

theorem gy_diag : gy G ℓ S u u Z = 0 := by unfold gy; simp

/-- The arc weights are symmetric between vertices different from the special vertex. -/
theorem fy_mirror (hℓ : ∀ u v, ℓ u v = ℓ v u) (hu : (u : Fin n) ≠ sOf S) (hv : (v : Fin n) ≠ sOf S) :
    fy G ℓ S u v Z = fy G ℓ S v u Z := by
  have hne : S.Nonempty := ⟨u, u.2⟩
  have hs : sOf S ∈ S := sOf_mem hne
  unfold fy
  congr 1
  · by_cases hZ : IsL Z
    · rw [if_pos hZ, if_pos hZ]
      exact pathSum_mirror hℓ hu hv (not_mem_leftSet Z hs |> fun h => by simpa using h)
    · rw [if_neg hZ, if_neg hZ]
  · refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hZ : Z = {Sum.inr d}
    · rw [if_pos hZ, if_pos hZ]
      by_cases ha : G.Adj u v
      · rw [if_pos ha, if_pos ha.symm]; exact ewd_comm hℓ hu hv d
      · rw [if_neg ha, if_neg (fun h => ha h.symm)]
    · rw [if_neg hZ, if_neg hZ]

end fy

section good

variable (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))

theorem card_toLeft_le_n (Z : Finset (Lb n S)) : Z.toLeft.card ≤ n := by
  calc Z.toLeft.card ≤ Fintype.card {u : Fin n // u ∉ S} := Finset.card_le_univ _
    _ ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
    _ = n := Fintype.card_fin n

theorem coeff_gy_isL (u v : {x // x ∈ S}) (Z : Finset (Lb n S)) (hZ : IsL Z) (huv : u ≠ v)
    (e : ℕ) : (gy G ℓ S u v Z).coeff e =
      if Z.toLeft.card ≤ e ∧ e ≤ n then walkSum G ℓ (sOf S) e (leftSet Z) u v else 0 := by
  rw [gy_isL G ℓ S u v Z hZ huv, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc]

theorem coeff_gy_inr (u v : {x // x ∈ S}) (d : Fin (U01C2.mLab n)) (huv : u ≠ v) (e : ℕ) :
    (gy G ℓ S u v {Sum.inr d}).coeff e =
      if e = 1 then (if G.Adj u v then ewd ℓ (sOf S) u v d else 0) else 0 := by
  rw [gy_inr G ℓ S u v d huv]
  by_cases ha : G.Adj u v
  · rw [if_pos ha, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases he : e = 1
    · subst he; simp [ha]
    · rw [if_neg he, if_neg (fun h => he h.symm)]; simp
  · simp [ha]

/-- The walk weights are good weights for the arc weights. -/
theorem gy_good : U01C2.GoodWeights (fy G ℓ S) (gy G ℓ S) where
  empty u v := by
    by_cases huv : u = v
    · subst huv; exact gy_diag G ℓ S u ∅
    · refine gy_other G ℓ S u v ∅ ?_ ?_
      · rintro ⟨-, ⟨x, hx⟩⟩; simp at hx
      · intro d h; have : Sum.inr d ∈ (∅ : Finset (Lb n S)) := by rw [h]; simp
        simp at this
  low u v Z e he := by
    by_cases huv : u = v
    · subst huv; rw [gy_diag]; simp
    by_cases h1 : IsL Z
    · rw [coeff_gy_isL G ℓ S u v Z h1 huv, if_neg]
      rw [card_of_isL h1] at he
      omega
    by_cases h2 : ∃ d, Z = {Sum.inr d}
    · obtain ⟨d, rfl⟩ := h2
      rw [coeff_gy_inr G ℓ S u v d huv, if_neg]
      simp at he; omega
    · push_neg at h2
      rw [gy_other G ℓ S u v Z h1 h2]; simp
  top u v Z hZ := by
    by_cases h1 : IsL Z
    · by_cases huv : u = v
      · subst huv
        rw [gy_diag, fy_isL G ℓ S u u Z h1, pathSum_eq_zero_of_eq]; simp
      · rw [coeff_gy_isL G ℓ S u v Z h1 huv, fy_isL G ℓ S u v Z h1, card_of_isL h1,
          if_pos ⟨le_rfl, card_toLeft_le_n S Z⟩]
        exact walkSum_eq_pathSum (card_leftSet Z)
          (fun h => huv (Subtype.ext h)) (not_mem_leftSet Z u.2) (not_mem_leftSet Z v.2)
    by_cases h2 : ∃ d, Z = {Sum.inr d}
    · obtain ⟨d, rfl⟩ := h2
      rw [fy_inr G ℓ S u v d]
      by_cases huv : u = v
      · subst huv
        rw [gy_diag]; simp
      · rw [coeff_gy_inr G ℓ S u v d huv]; simp
    · push_neg at h2
      rw [fy_other G ℓ S u v Z h1 h2, gy_other G ℓ S u v Z h1 h2]; simp

end good

end U01LA
