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

/-- **The tree part of `Z`.** A tree edge is named by its lower end `u` (the edge from `u` to
its parent `par u`). An edge lies in the smallest subtree that holds all ends only if the
subtree of `u` holds some end `e`, that is, `u = par^[k] e` for some `k` below the depth of
`e`. With ends of depth at most `D`, the tree part has at most `|ends| * D` edges. -/
theorem card_steiner_le [DecidableEq V] (par : V → V) (dep : V → ℕ) (D : ℕ) (ends ZT : Finset V)
    (hZ : ∀ u ∈ ZT, ∃ e ∈ ends, ∃ k < dep e, par^[k] e = u)
    (hdep : ∀ e ∈ ends, dep e ≤ D) : ZT.card ≤ ends.card * D := by
  have hsub : ZT ⊆ ends.biUnion fun e => (range (dep e)).image fun k => par^[k] e := by
    intro u hu
    obtain ⟨e, he, k, hk, rfl⟩ := hZ u hu
    exact mem_biUnion.2 ⟨e, he, mem_image.2 ⟨k, mem_range.2 hk, rfl⟩⟩
  calc ZT.card ≤ _ := card_le_card hsub
    _ ≤ ∑ e ∈ ends, ((range (dep e)).image fun k => par^[k] e).card := card_biUnion_le
    _ ≤ ∑ e ∈ ends, dep e := sum_le_sum fun e _ => card_image_le.trans (by simp)
    _ ≤ ∑ _e ∈ ends, D := sum_le_sum hdep
    _ = ends.card * D := by simp

/-- **Size of `Z`.** With `|L| = 2g`, at most `2|L|` ends of depth at most `D`, and the tree
part as in `card_steiner_le`, the cut graph has at most `2g + 4gD` edges. -/
theorem card_cut_le [DecidableEq V] (par : V → V) (dep : V → ℕ) (D g nL : ℕ) (ends ZT : Finset V)
    (hL : nL = 2 * g) (hends : ends.card ≤ 2 * nL)
    (hZ : ∀ u ∈ ZT, ∃ e ∈ ends, ∃ k < dep e, par^[k] e = u)
    (hdep : ∀ e ∈ ends, dep e ≤ D) : nL + ZT.card ≤ 2 * g + 4 * g * D := by
  have h := card_steiner_le par dep D ends ZT hZ hdep
  have h2 : ends.card * D ≤ 4 * g * D := Nat.mul_le_mul_right D (by omega)
  omega

/-- The hypotheses of `card_steiner_le` hold with equality for a path `3 → 2 → 1 → 0` with one
end of depth `3` (`D = 3`, tree part `{1, 2, 3}`), and the tree part may not contain a
vertex above no end. -/
theorem card_steiner_le_nonvacuous :
    (∀ u ∈ ({1, 2, 3} : Finset ℕ), ∃ e ∈ ({3} : Finset ℕ), ∃ k < (fun v : ℕ => v) e,
      (fun v : ℕ => v - 1)^[k] e = u) ∧
    ({1, 2, 3} : Finset ℕ).card = ({3} : Finset ℕ).card * 3 ∧
    ¬ ∃ e ∈ ({3} : Finset ℕ), ∃ k < (fun v : ℕ => v) e, (fun v : ℕ => v - 1)^[k] e = 4 := by
  refine ⟨?_, by decide, ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    refine ⟨3, by simp, 3 - u, show 3 - u < 3 by omega, ?_⟩
    rcases hu with rfl | rfl | rfl <;> rfl
  · rintro ⟨e, he, k, hk, h⟩
    simp only [mem_singleton] at he
    subst he
    interval_cases k <;> simp_all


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

section Oracle

variable {C : Type*} [Fintype C] [DecidableEq V]

/-- One run of the planar oracle with copies: every copy `c` of `G_Z` (of the vertex `π c`)
learns the least `φ (π u) + dH u c` over all copies `u`, and every vertex takes the least
value over its copies. -/
noncomputable def oracleNext (π : C → V) (hπ : Function.Surjective π) (dH : C → C → ℝ)
    (φ : V → ℝ) (v : V) : ℝ := by
  classical
  exact (univ.filter fun p : C × C => π p.2 = v).inf'
    (by obtain ⟨c, hc⟩ := hπ v; exact ⟨(c, c), by simp [hc]⟩)
    (fun p => φ (π p.1) + dH p.1 p.2)

theorem oracleNext_le (π : C → V) (hπ : Function.Surjective π) (dH : C → C → ℝ)
    (φ : V → ℝ) (u c : C) : oracleNext π hπ dH φ (π c) ≤ φ (π u) + dH u c := by
  classical
  unfold oracleNext
  have hm : (u, c) ∈ univ.filter fun p : C × C => π p.2 = π c := mem_filter.2 ⟨mem_univ _, rfl⟩
  exact inf'_le (fun p : C × C => φ (π p.1) + dH p.1 p.2) hm

theorem oracleNext_attained (π : C → V) (hπ : Function.Surjective π) (dH : C → C → ℝ)
    (φ : V → ℝ) (v : V) : ∃ u c, π c = v ∧ oracleNext π hπ dH φ v = φ (π u) + dH u c := by
  classical
  unfold oracleNext
  obtain ⟨p, hp, hp'⟩ := exists_mem_eq_inf' (s := univ.filter fun p : C × C => π p.2 = v)
    (by obtain ⟨c, hc⟩ := hπ v; exact ⟨(c, c), by simp [hc]⟩)
    (fun p => φ (π p.1) + dH p.1 p.2)
  exact ⟨p.1, p.2, (mem_filter.1 hp).2, hp'⟩

/-- **Lemma 4 with the oracle.** Runs of `oracleNext` from start values `φ0` with
`φ0 (z 0) ≤ 0` and `d ≤ φ0`, where every path of `G_Z` maps to a walk of `G`
(`d (π c) ≤ d (π u) + dH u c`), each copy is at distance `0` from itself, and each piece of a
shortest path to `z m` joins a copy of `z i` to a copy of `z (i+1)` within its length. If the
inner cut points are distinct points of `Z`, then after `|Z| + 1` runs the value of `z m` is
`d (z m)`. -/
theorem oracle_iterate_exact (π : C → V) (hπ : Function.Surjective π) (dH : C → C → ℝ)
    (d φ0 : V → ℝ) (Z : Finset V) (m : ℕ) (z : ℕ → V) (ℓ : ℕ → ℝ)
    (htri : ∀ u c, d (π c) ≤ d (π u) + dH u c) (hself : ∀ c, dH c c = 0)
    (hsound0 : ∀ v, d v ≤ φ0 v) (h0 : φ0 (z 0) ≤ 0)
    (a b : ℕ → C) (ha : ∀ i < m, π (a i) = z i) (hb : ∀ i < m, π (b i) = z (i + 1))
    (hpiece : ∀ i < m, dH (a i) (b i) ≤ ℓ i)
    (hshort : ∑ i ∈ range m, ℓ i = d (z m))
    (hz : ∀ i, 0 < i → i < m → z i ∈ Z) (hinj : Set.InjOn z (Set.Ioo 0 m)) :
    (oracleNext π hπ dH)^[Z.card + 1] φ0 (z m) = d (z m) := by
  set runs : ℕ → V → ℝ := fun k => (oracleNext π hπ dH)^[k] φ0 with hruns
  have hsucc : ∀ k, runs (k + 1) = oracleNext π hπ dH (runs k) := by
    intro k; simp only [hruns]; rw [Function.iterate_succ_apply']
  have hsound : ∀ k v, d v ≤ runs k v := by
    intro k
    induction k with
    | zero => exact hsound0
    | succ k ih =>
      intro v
      obtain ⟨u, c, rfl, h⟩ := oracleNext_attained π hπ dH (runs k) v
      rw [hsucc, h]
      linarith [htri u c, ih (π u)]
  have hmono : ∀ k v, runs (k + 1) v ≤ runs k v := by
    intro k v
    obtain ⟨c, rfl⟩ := hπ v
    rw [hsucc]
    have := oracleNext_le π hπ dH (runs k) c c
    rw [hself] at this; linarith
  have hstep : ∀ k, ∀ i < m, runs (k + 1) (z (i + 1)) ≤ runs k (z i) + ℓ i := by
    intro k i hi
    rw [hsucc, ← hb i hi]
    have := oracleNext_le π hπ dH (runs k) (a i) (b i)
    rw [ha i hi] at this
    linarith [hpiece i hi]
  exact iterate_exact Z d runs m z ℓ hsound (by simpa [hruns] using h0) hstep hmono hshort hz hinj

/-- The hypotheses of `oracle_iterate_exact` hold on the path `0 → 1 → 2` cut at `Z = {1}`:
vertex `1` has two copies `1` and `2`, `G_Z` has the edges `0 → 1` and `2 → 3` of length `1`
and no path from `0` to `3`, and the shortest path has two pieces. One run is not enough. -/
theorem oracle_iterate_exact_nonvacuous :
    ∃ (π : Fin 4 → Fin 3) (hπ : Function.Surjective π) (dH : Fin 4 → Fin 4 → ℝ)
      (d φ0 : Fin 3 → ℝ) (Z : Finset (Fin 3)) (z : ℕ → Fin 3) (ℓ : ℕ → ℝ) (a b : ℕ → Fin 4),
      (∀ u c, d (π c) ≤ d (π u) + dH u c) ∧ (∀ c, dH c c = 0) ∧ (∀ v, d v ≤ φ0 v) ∧
      φ0 (z 0) ≤ 0 ∧ (∀ i < 2, π (a i) = z i) ∧ (∀ i < 2, π (b i) = z (i + 1)) ∧
      (∀ i < 2, dH (a i) (b i) ≤ ℓ i) ∧ ∑ i ∈ range 2, ℓ i = d (z 2) ∧
      (∀ i, 0 < i → i < 2 → z i ∈ Z) ∧ Set.InjOn z (Set.Ioo 0 2) ∧
      π 1 = π 2 ∧ d (z 2) < oracleNext π hπ dH φ0 (z 2) := by
  have hπ : Function.Surjective (![0, 1, 1, 2] : Fin 4 → Fin 3) := by
    intro v; fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  refine ⟨![0, 1, 1, 2], hπ,
    fun u c => if u = c then 0 else if (u = 0 ∧ c = 1) ∨ (u = 2 ∧ c = 3) then 1 else 10,
    fun v => ((v : ℕ) : ℝ), fun v => if v = 0 then 0 else 10, {1},
    fun i => if i = 0 then 0 else if i = 1 then 1 else 2, fun _ => 1,
    fun i => if i = 0 then 0 else 2, fun i => if i = 0 then 1 else 3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro u c; fin_cases u <;> fin_cases c <;> norm_num
  · intro c; simp
  · intro v; fin_cases v <;> norm_num
  · simp
  · intro i hi; interval_cases i <;> rfl
  · intro i hi; interval_cases i <;> rfl
  · intro i hi; interval_cases i <;> norm_num
  · simp
  · intro i h1 h2; interval_cases i; simp
  · intro x hx y hy _
    simp only [Set.mem_Ioo] at hx hy; omega
  · obtain ⟨u, c, hc, h⟩ := oracleNext_attained _ hπ
      (fun u c : Fin 4 => if u = c then (0 : ℝ) else
        if (u = 0 ∧ c = 1) ∨ (u = 2 ∧ c = 3) then 1 else 10)
      (fun v : Fin 3 => if v = 0 then (0 : ℝ) else 10) 2
    simp only [show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, ite_false]
    rw [h]
    fin_cases c <;> simp at hc
    fin_cases u <;> norm_num

end Oracle

end GenusCount
