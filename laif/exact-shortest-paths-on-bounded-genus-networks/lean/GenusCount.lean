import Mathlib

/-!
# Counting and iteration for exact shortest paths on bounded-genus networks

The arithmetic and the iteration behind the Genus SSSP Theorem, in abstract form.

* `card_leftover_eq`: with Euler's formula `n - m + f = 2 - 2g` for a cellular embedding,
  a spanning tree (`n - 1` edges) and a dual spanning tree (`f - 1` edges) leave `2g` edges.
* `card_union_paths_le`: a union of `4g` paths of at most `D` edges has at most `4gD` edges.
* `runs_le`: the cut graph `Z` is a tree plus the `2g` leftover edges, with at most
  `2g + 4gD` edges, so `R = |V(Z)| + 1 ≤ 4gD + 2`.
* `iterate_le`, `iterate_exact`: runs of an oracle that never decreases values, never
  undercuts the true distance, and relaxes every piece of a path between consecutive cut
  points give the exact distance once the number of runs reaches the number of pieces. A
  shortest path with distinct cut points in `Z` has at most `|Z| + 1` pieces
  (`pieces_le_card`).
-/

namespace GenusCount

open Finset

/-- **Lemma 1.** Euler's formula `n - m + f = 2 - 2g`, a spanning tree with `n - 1` edges
and a spanning tree of the dual with `f - 1` edges leave exactly `2g` edges. -/
theorem card_leftover_eq (n m f g t c : ℤ) (heuler : n - m + f = 2 - 2 * g)
    (ht : t = n - 1) (hc : c = f - 1) : m - t - c = 2 * g := by
  subst ht hc; linarith

/-- A union of `k` edge sets of at most `D` edges each has at most `k * D` edges. -/
theorem card_union_paths_le {E : Type*} [DecidableEq E] (k D : ℕ) (paths : Fin k → Finset E)
    (h : ∀ i, (paths i).card ≤ D) : (univ.biUnion paths).card ≤ k * D := by
  calc (univ.biUnion paths).card ≤ ∑ i, (paths i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin k, D := sum_le_sum fun i _ => h i
    _ = k * D := by simp

/-- **Rounds.** `Z` is a tree with `vZ` vertices plus `2g` more edges, so it has
`eZ = vZ - 1 + 2g` edges; with `eZ ≤ 2g + 4gD` the number of runs `R = vZ + 1` is at most
`4gD + 2`. -/
theorem runs_le (vZ eZ g D : ℕ) (hv : 0 < vZ) (hcyc : eZ = vZ - 1 + 2 * g)
    (hle : eZ ≤ 2 * g + 4 * g * D) : vZ + 1 ≤ 4 * g * D + 2 := by
  omega

/-- The hypotheses of `runs_le` hold with equality in the bound (`vZ = 5`, `eZ = 6`,
`g = D = 1`), and without the edge bound `eZ ≤ 2g + 4gD` the conclusion fails. -/
theorem runs_le_nonvacuous :
    (∃ vZ eZ g D : ℕ, 0 < vZ ∧ eZ = vZ - 1 + 2 * g ∧ eZ ≤ 2 * g + 4 * g * D ∧
      vZ + 1 = 4 * g * D + 2) ∧
    ¬ (∀ vZ eZ g D : ℕ, 0 < vZ → eZ = vZ - 1 + 2 * g → vZ + 1 ≤ 4 * g * D + 2) := by
  refine ⟨⟨5, 6, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro h
  have := h 10 11 1 1 (by norm_num) (by norm_num)
  omega

variable {V : Type*}

/-- **Lemma 4, iteration.** `runs k v` is the value of `v` after `k` runs. The path is cut
at the points `z 0 = s, z 1, …, z m = v`, with pieces of lengths `ℓ i`. If the start has
value at most `0`, values never increase, and every run relaxes every piece, then after
`R ≥ m` runs the end has value at most the length of the path. -/
theorem iterate_le (runs : ℕ → V → ℝ) (m : ℕ) (z : ℕ → V) (ℓ : ℕ → ℝ)
    (h0 : runs 0 (z 0) ≤ 0)
    (hstep : ∀ k, ∀ i < m, runs (k + 1) (z (i + 1)) ≤ runs k (z i) + ℓ i)
    (hmono : ∀ k v, runs (k + 1) v ≤ runs k v) :
    ∀ R, m ≤ R → runs R (z m) ≤ ∑ i ∈ range m, ℓ i := by
  have hle : ∀ j ≤ m, runs j (z j) ≤ ∑ i ∈ range j, ℓ i := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      calc runs (j + 1) (z (j + 1)) ≤ runs j (z j) + ℓ j := hstep j j (by omega)
        _ ≤ (∑ i ∈ range j, ℓ i) + ℓ j := by linarith [ih (by omega)]
        _ = ∑ i ∈ range (j + 1), ℓ i := (sum_range_succ _ _).symm
  have hanti : ∀ a b v, a ≤ b → runs b v ≤ runs a v := by
    intro a b v hab
    induction b, hab using Nat.le_induction with
    | base => exact le_refl _
    | succ b _ ih => exact (hmono b v).trans ih
  intro R hR
  exact (hanti m R (z m) hR).trans (hle m le_rfl)

/-- **Count of pieces.** If the inner cut points `z 1, …, z (m-1)` are distinct points of
`Z`, then `m ≤ |Z| + 1`. -/
theorem pieces_le_card [DecidableEq V] (Z : Finset V) (m : ℕ) (z : ℕ → V)
    (hz : ∀ i, 0 < i → i < m → z i ∈ Z) (hinj : Set.InjOn z (Set.Ioo 0 m)) :
    m ≤ Z.card + 1 := by
  have hsub : (Ioo 0 m).image z ⊆ Z := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [mem_Ioo] at hi
    exact hz i hi.1 hi.2
  have hcard : ((Ioo 0 m).image z).card = (Ioo 0 m).card :=
    card_image_of_injOn (fun a ha b hb hab => hinj (by simpa using ha) (by simpa using hb) hab)
  have := card_le_card hsub
  rw [hcard, Nat.card_Ioo] at this
  omega

/-- **Lemma 4.** Values never undercut the distances `d`, and a shortest path to `z m` of
length `d (z m)` is cut at distinct inner points of `Z`. Then after `|Z| + 1` runs the value
of `z m` is exactly `d (z m)`. -/
theorem iterate_exact [DecidableEq V] (Z : Finset V) (d : V → ℝ) (runs : ℕ → V → ℝ) (m : ℕ)
    (z : ℕ → V) (ℓ : ℕ → ℝ)
    (hsound : ∀ k v, d v ≤ runs k v)
    (h0 : runs 0 (z 0) ≤ 0)
    (hstep : ∀ k, ∀ i < m, runs (k + 1) (z (i + 1)) ≤ runs k (z i) + ℓ i)
    (hmono : ∀ k v, runs (k + 1) v ≤ runs k v)
    (hshort : ∑ i ∈ range m, ℓ i = d (z m))
    (hz : ∀ i, 0 < i → i < m → z i ∈ Z) (hinj : Set.InjOn z (Set.Ioo 0 m)) :
    runs (Z.card + 1) (z m) = d (z m) := by
  refine le_antisymm ?_ (hsound _ _)
  rw [← hshort]
  exact iterate_le runs m z ℓ h0 hstep hmono _ (pieces_le_card Z m z hz hinj)

/-- The hypotheses of `iterate_exact` hold on a path `0 → 1 → 2` with the inner point `1`
in `Z`, and fewer runs than pieces do not suffice: after one run the end still has a value
above its distance. -/
theorem iterate_exact_nonvacuous :
    ∃ (Z : Finset ℕ) (d : ℕ → ℝ) (runs : ℕ → ℕ → ℝ) (z : ℕ → ℕ) (ℓ : ℕ → ℝ),
      (∀ k v, d v ≤ runs k v) ∧ runs 0 (z 0) ≤ 0 ∧
      (∀ k, ∀ i < 2, runs (k + 1) (z (i + 1)) ≤ runs k (z i) + ℓ i) ∧
      (∀ k v, runs (k + 1) v ≤ runs k v) ∧ ∑ i ∈ range 2, ℓ i = d (z 2) ∧
      (∀ i, 0 < i → i < 2 → z i ∈ Z) ∧ Set.InjOn z (Set.Ioo 0 2) ∧
      d (z 2) < runs 1 (z 2) := by
  refine ⟨{1}, fun v => (v : ℝ), fun k v => if v ≤ k then (v : ℝ) else v + 10, id,
    fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v; simp only; split_ifs <;> linarith
  · simp
  · intro k i _
    simp only [id]
    split_ifs with h1 h2 h2 <;> push_cast <;> linarith
  · intro k v
    simp only
    split_ifs with h1 h2 <;> linarith
  · simp
  · intro i h1 h2; simp; omega
  · intro a _ b _ h; exact h
  · norm_num

end GenusCount
