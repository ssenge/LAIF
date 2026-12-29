import MinCutArray.Main

/-!
# Arrays built from neighbour listings

A family of graphs indexed by bit strings is given an adjacency array by listing, for each vertex, its neighbours
along a fixed finite index set, where each list entry depends on at most one bit.
-/

open Finset

namespace MinCutArray

variable {V ι : Type}

/-- A neighbour listing of a family of graphs: each list entry depends on at most one bit. -/
structure Listing [Fintype V] (G : (ι → Bool) → WGraph V) where
  K : V → Type
  [fin : ∀ v, Fintype (K v)]
  nb : (ι → Bool) → (v : V) → K v → V × ℕ
  bit : (v : V) → K v → Option ι
  weight : ∀ x v p, (G x).w v (nb x v p).1 = (nb x v p).2 ∧ 0 < (nb x v p).2
  inj : ∀ x v p p', (nb x v p).1 = (nb x v p').1 → p = p'
  surj : ∀ x v u, 0 < (G x).w v u → ∃ p, (nb x v p).1 = u
  dep : ∀ (x y : ι → Bool) v p, (∀ i, bit v p = some i → x i = y i) → nb x v p = nb y v p

attribute [instance] Listing.fin

variable [Fintype V] {G : (ι → Bool) → WGraph V} (L : Listing G)

noncomputable def Listing.equiv (v : V) : Fin (Fintype.card (L.K v)) ≃ L.K v := (Fintype.equivFin (L.K v)).symm

/-- The adjacency array of a listing. -/
noncomputable def Listing.arr (x : ι → Bool) : AdjArray V where
  deg v := Fintype.card (L.K v)
  nbr v i := if h : i < Fintype.card (L.K v) then some (L.nb x v (L.equiv v ⟨i, h⟩)) else none

/-- The bit read by a query, if any. -/
noncomputable def Listing.loc : QPos V → Option ι
  | .inl _ => none
  | .inr (v, i) => if h : i < Fintype.card (L.K v) then L.bit v (L.equiv v ⟨i, h⟩) else none

theorem Listing.loc_spec (p : QPos V) (x y : ι → Bool) (h : ∀ i, L.loc p = some i → x i = y i) :
    (L.arr x).entry p = (L.arr y).entry p := by
  rcases p with v | ⟨v, i⟩
  · rfl
  · simp only [AdjArray.entry, Listing.arr]
    by_cases hi : i < Fintype.card (L.K v)
    · simp only [hi, ↓reduceDIte]
      rw [L.dep x y v _ fun e he => h e (by simpa only [Listing.loc, hi, ↓reduceDIte] using he)]
    · simp only [hi, ↓reduceDIte]

theorem Listing.represents (x : ι → Bool) : (G x).Represents (L.arr x) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < Fintype.card (L.K v) := hi
    have hs := L.weight x v (L.equiv v ⟨i, hi'⟩)
    refine ⟨(L.nb x v (L.equiv v ⟨i, hi'⟩)).1, ?_, ?_⟩
    · simp only [Listing.arr, hi', ↓reduceDIte, hs.1]
    · rw [hs.1]
      exact hs.2
  · intro i hi
    have hi' : ¬ i < Fintype.card (L.K v) := Nat.not_lt.2 hi
    simp only [Listing.arr, hi', ↓reduceDIte]
  · intro i j u c d hi hj
    simp only [Listing.arr] at hi hj
    split_ifs at hi with h
    split_ifs at hj with h'
    have h1 := congrArg Prod.fst (Option.some.inj hi)
    have h2 := congrArg Prod.fst (Option.some.inj hj)
    have := L.inj x v _ _ (h1.trans h2.symm)
    exact congrArg Fin.val ((L.equiv v).injective this)
  · intro u hu
    obtain ⟨p, hp⟩ := L.surj x v u hu
    have hlt := ((L.equiv v).symm p).2
    refine ⟨((L.equiv v).symm p).1, (L.nb x v p).2, ?_⟩
    simp only [Listing.arr, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    exact congrArg some (Prod.ext hp rfl)

/-- The number of list entries with positive weight is at most the total length of the lists. -/
theorem Listing.card_edges_le [DecidableEq V] (x : ι → Bool) :
    (univ.filter fun p : V × V => (G x).w p.1 p.2 ≠ 0).card ≤ ∑ v, Fintype.card (L.K v) := by
  classical
  have hsub : (univ.filter fun p : V × V => (G x).w p.1 p.2 ≠ 0)
      ⊆ (univ : Finset (Σ v, L.K v)).image fun q => (q.1, (L.nb x q.1 q.2).1) := by
    intro p hp
    obtain ⟨k, hk⟩ := L.surj x p.1 p.2 (Nat.pos_of_ne_zero (mem_filter.1 hp).2)
    exact mem_image.2 ⟨⟨p.1, k⟩, mem_univ _, Prod.ext rfl hk⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_sigma]

/-- An algorithm whose success probability separates Hamming weight `k + 1` from `k - 1` on the arrays of a
listing needs `2T ≥ c √(N k)` queries. -/
theorem Listing.degree_bound [Fintype ι] [DecidableEq ι] {c : ℝ} (hdeg : CountDegreeWith c) {T : ℕ} {S : Type}
    [Fintype S] [DecidableEq S] (q : QAlg V T S) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) (hk : 1 ≤ k)
    (hN : 2 * k + 1 ≤ Fintype.card ι)
    (hhi : ∀ x : ι → Bool, (∑ e, ind (x e)) = k + 1 → 2 / 3 ≤ q.prob (L.arr x) P)
    (hlo : ∀ x : ι → Bool, (∑ e, ind (x e)) + 1 = k → q.prob (L.arr x) P ≤ 1 / 3) :
    c * Real.sqrt ((Fintype.card ι : ℝ) * k) ≤ ((2 * T : ℕ) : ℝ) :=
  hdeg ι k (2 * T) (fun x => q.prob (L.arr x) P) hk hN
    (q.isJuntaSum_prob (fun x => L.arr x) L.loc L.loc_spec P)
    (fun _ => ⟨q.prob_nonneg _ _, q.prob_le_one _ _⟩) hhi hlo

end MinCutArray
