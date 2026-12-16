import Mathlib

/-!
# Start-vertex cancellation for the k-path sieve in characteristic two

A path term of the sieve with `m + 1 = k` vertices is a triple `(w, f, g)`: a path
`w : Fin (m+1) → V` of an undirected graph, a labelling `f` of its positions in `V1`
by a bijection onto `[k1]` (value `0` marks positions outside `V1`), and a labelling `g`
of its steps with both ends in `V2` by a bijection onto `[l2]` (value `0` marks the other
steps).  Reversing the path and transporting the labels gives a term with the same weight,
and this map has no fixed point when `m ≥ 1`.  Hence, in a commutative ring of
characteristic two, the sum of the weights of all path terms over all start vertices is zero.
-/

open Finset

namespace U01C12

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(w, f, g)` is a path term: `w` is a path (injective, consecutive vertices adjacent),
`f` labels exactly the positions in `V1` bijectively by `[k1]` (label `j+1` for `j < k1`),
`g` labels exactly the steps with both ends outside `V1` bijectively by `[l2]`. -/
def IsTerm (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) (m k1 l2 : ℕ)
    (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) : Prop :=
  Function.Injective t.1 ∧
  (∀ i : Fin m, G.Adj (t.1 i.castSucc) (t.1 i.succ)) ∧
  (∀ i, t.2.1 i = 0 ↔ t.1 i ∉ V1) ∧
  (∀ i j, t.2.1 i ≠ 0 → t.2.1 i = t.2.1 j → i = j) ∧
  (∀ j : Fin k1, ∃ i, t.2.1 i = j.succ) ∧
  (∀ i : Fin m, t.2.2 i = 0 ↔ ¬ (t.1 i.castSucc ∉ V1 ∧ t.1 i.succ ∉ V1)) ∧
  (∀ i j, t.2.2 i ≠ 0 → t.2.2 i = t.2.2 j → i = j) ∧
  (∀ j : Fin l2, ∃ i, t.2.2 i = j.succ)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) (m k1 l2 : ℕ)
    (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) :
    Decidable (IsTerm G V1 m k1 l2 t) := by
  unfold IsTerm; infer_instance

variable {R : Type*} [CommRing R]

/-- The weight of a term for edge weights `x`, position weights `y` and step weights `z`. -/
def weight (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R) {m : ℕ}
    (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) : R :=
  (∏ i : Fin m, x s(t.1 i.castSucc, t.1 i.succ)) *
  (∏ i : Fin (m + 1), if h : t.2.1 i = 0 then 1 else y (t.1 i) ((t.2.1 i).pred h)) *
  (∏ i : Fin m, if h : t.2.2 i = 0 then 1 else
      z s(t.1 i.castSucc, t.1 i.succ) ((t.2.2 i).pred h))

/-- The sum of the weights of the path terms starting at `s`. -/
def startSum (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) (m k1 l2 : ℕ)
    (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R) (s : V) : R :=
  ∑ t ∈ univ.filter (fun t => IsTerm G V1 m k1 l2 t ∧ t.1 0 = s), weight x y z t

/-- Reversal of a term: reverse the path and transport the labels. -/
def revTerm {m k1 l2 : ℕ}
    (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) :
    (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1)) :=
  (t.1 ∘ Fin.rev, t.2.1 ∘ Fin.rev, t.2.2 ∘ Fin.rev)

theorem revTerm_revTerm {m k1 l2 : ℕ}
    (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) :
    revTerm (revTerm t) = t := by
  simp [revTerm, Function.comp_def]

theorem isTerm_revTerm (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) {m k1 l2 : ℕ}
    {t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))}
    (h : IsTerm G V1 m k1 l2 t) : IsTerm G V1 m k1 l2 (revTerm t) := by
  obtain ⟨hinj, hadj, hf0, hfi, hfs, hg0, hgi, hgs⟩ := h
  refine ⟨hinj.comp Fin.rev_injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [revTerm, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact (hadj (Fin.rev i)).symm
  · intro i; exact hf0 (Fin.rev i)
  · intro i j hne heq
    exact Fin.rev_injective (hfi _ _ hne heq)
  · intro j
    obtain ⟨i, hi⟩ := hfs j
    exact ⟨Fin.rev i, by simpa [revTerm] using hi⟩
  · intro i
    have := hg0 (Fin.rev i)
    simp only [revTerm, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    rw [this, and_comm]
  · intro i j hne heq
    exact Fin.rev_injective (hgi _ _ hne heq)
  · intro j
    obtain ⟨i, hi⟩ := hgs j
    exact ⟨Fin.rev i, by simpa [revTerm] using hi⟩

theorem weight_revTerm (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R)
    {m : ℕ} (t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))) :
    weight x y z (revTerm t) = weight x y z t := by
  unfold weight revTerm
  simp only [Function.comp_apply]
  have e1 : (∏ i : Fin m, x s(t.1 i.castSucc.rev, t.1 i.succ.rev)) =
      ∏ i : Fin m, x s(t.1 i.castSucc, t.1 i.succ) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin m => x s(t.1 i.castSucc, t.1 i.succ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.rev_castSucc, Fin.rev_succ, Sym2.eq_swap]
  have e2 : (∏ i : Fin (m + 1), if h : t.2.1 i.rev = 0 then 1 else
      y (t.1 i.rev) ((t.2.1 i.rev).pred h)) =
      ∏ i : Fin (m + 1), if h : t.2.1 i = 0 then 1 else y (t.1 i) ((t.2.1 i).pred h) :=
    Equiv.prod_comp Fin.revPerm (fun i : Fin (m + 1) =>
      if h : t.2.1 i = 0 then 1 else y (t.1 i) ((t.2.1 i).pred h))
  have e3 : (∏ i : Fin m, if h : t.2.2 i.rev = 0 then 1 else
      z s(t.1 i.castSucc.rev, t.1 i.succ.rev) ((t.2.2 i.rev).pred h)) =
      ∏ i : Fin m, if h : t.2.2 i = 0 then 1 else
        z s(t.1 i.castSucc, t.1 i.succ) ((t.2.2 i).pred h) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin m => if h : t.2.2 i = 0 then 1 else
        z s(t.1 i.castSucc, t.1 i.succ) ((t.2.2 i).pred h))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
    by_cases h : t.2.2 i.rev = 0
    · simp [h]
    · simp only [h, dite_false, Sym2.eq_swap]
  rw [e1, e2, e3]

theorem revTerm_ne {m k1 l2 : ℕ} (hm : 1 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj]
    {V1 : Finset V}
    {t : (Fin (m + 1) → V) × (Fin (m + 1) → Fin (k1 + 1)) × (Fin m → Fin (l2 + 1))}
    (h : IsTerm G V1 m k1 l2 t) : revTerm t ≠ t := by
  intro heq
  have h1 : t.1 (Fin.rev 0) = t.1 0 := congrFun (congrArg Prod.fst heq) 0
  have := h.1 h1
  have h2 := congrArg Fin.val this
  simp [Fin.val_rev] at h2
  omega

/-- The sum over all start vertices of the path-term weights vanishes in characteristic two. -/
theorem sum_startSum_eq_zero [CharP R 2] (G : SimpleGraph V) [DecidableRel G.Adj]
    (V1 : Finset V) {m : ℕ} (hm : 1 ≤ m) (k1 l2 : ℕ)
    (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R) :
    ∑ s : V, startSum G V1 m k1 l2 x y z s = 0 := by
  classical
  have hfib : ∑ s : V, startSum G V1 m k1 l2 x y z s =
      ∑ t ∈ univ.filter (fun t => IsTerm G V1 m k1 l2 t), weight x y z t := by
    unfold startSum
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun t => IsTerm G V1 m k1 l2 t))
      (t := (univ : Finset V)) (g := fun t => t.1 0) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t; simp [and_comm]
  rw [hfib]
  refine Finset.sum_involution (fun t _ => revTerm t) ?_ ?_ ?_ ?_
  · intro t _
    rw [weight_revTerm, ← two_mul, CharP.ofNat_eq_zero R 2, zero_mul]
  · intro t ht _
    exact revTerm_ne hm (by simpa using ht)
  · intro t ht
    simpa using isTerm_revTerm G V1 (by simpa using ht)
  · intro t _
    exact revTerm_revTerm t

/-- The variables of the sieve polynomial: one per edge, one per vertex and label,
one per edge and step label. -/
abbrev SieveVar (V : Type*) (k1 l2 : ℕ) := Sym2 V ⊕ (V × Fin k1) ⊕ (Sym2 V × Fin l2)

/-- The polynomial of the sieve over all start vertices, in independent indeterminates over
`F` of characteristic two, is zero: every path cancels with its reversal. -/
theorem sieve_polynomial_all_starts_zero (F : Type*) [Field F] [CharP F 2]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) {m : ℕ} (hm : 1 ≤ m) (k1 l2 : ℕ) :
    ∑ s : V, startSum G V1 m k1 l2
      (fun e => (MvPolynomial.X (Sum.inl e) : MvPolynomial (SieveVar V k1 l2) F))
      (fun v j => MvPolynomial.X (Sum.inr (Sum.inl (v, j))))
      (fun e j => MvPolynomial.X (Sum.inr (Sum.inr (e, j)))) s = 0 :=
  sum_startSum_eq_zero G V1 hm k1 l2 _ _ _

end U01C12
