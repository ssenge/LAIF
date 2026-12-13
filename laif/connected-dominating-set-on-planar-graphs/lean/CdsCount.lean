import Mathlib

/-!
# Counting steps for connected dominating sets of planar graphs

The connection step turns a total dominating set `T` into a connected dominating set `S`.

* `two_mul_card_image_le`: if every element of `T` shares its label with another element of `T`,
  then there are at most `|T| / 2` labels.
* `two_mul_card_components_le`: if every vertex of `T` has a neighbour in `T`, the induced subgraph
  on `T` has at most `|T| / 2` connected components (`components_surj` shows that the image counts
  all of them).
* `card_union_biUnion_le`: adding the ends of the edges of `K` to `T` adds at most the number of
  ends outside `T`, summed over the edges.
* `size_bound`: with `t = |T|` vertices, `c` components of `G[T]`, a spanning tree of cost at most
  `2 (c - 1)` and `x` further edges of cost at most `2` each, where `x = 0` or Euler's bound for
  girth larger than `L` holds, `|S| ≤ (2 + 4 / (L - 1)) t`.
* `ratio_total`, `ratio_dom`, `ratio_rand`: the constants `12 + ε`, `21 + ε` and `2 + ε`.
-/

namespace CdsCount

open Finset

/-- If every element of `T` shares its label `f` with another element of `T`, then `T` has at
most `|T| / 2` labels. -/
theorem two_mul_card_image_le {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset α)
    (f : α → β) (h : ∀ t ∈ T, ∃ u ∈ T, u ≠ t ∧ f u = f t) :
    2 * (T.image f).card ≤ T.card := by
  calc 2 * (T.image f).card = ∑ _b ∈ T.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ b ∈ T.image f, (T.filter (fun a => f a = b)).card := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨u, hu, hne, hfu⟩ := h t ht
        have hsub : ({t, u} : Finset α) ⊆ T.filter (fun a => f a = f t) := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
          · rw [Finset.mem_singleton.mp ha]; exact Finset.mem_filter.mpr ⟨hu, hfu⟩
        have h2 : ({t, u} : Finset α).card = 2 := Finset.card_pair (Ne.symm hne)
        rw [← h2]; exact Finset.card_le_card hsub
    _ = T.card := (Finset.card_eq_sum_card_image f T).symm

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : Finset V)

/-- The connected component of the induced subgraph on `T` that contains a member of `T`. -/
noncomputable def comp (t : {x // x ∈ T}) : (G.induce (T : Set V)).ConnectedComponent :=
  (G.induce (T : Set V)).connectedComponentMk ⟨t.1, by simp⟩

/-- Every component of `G[T]` is the component of some member of `T`. -/
theorem components_surj (C : (G.induce (T : Set V)).ConnectedComponent) :
    ∃ t ∈ T.attach, comp G T t = C := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨⟨v.1, by simpa using v.2⟩, Finset.mem_attach _ _, rfl⟩

/-- If every member of `T` has a neighbour in `T`, the induced subgraph on `T` has at most
`|T| / 2` connected components. -/
theorem two_mul_card_components_le [DecidableEq (G.induce (T : Set V)).ConnectedComponent]
    (h : ∀ t ∈ T, ∃ u ∈ T, G.Adj t u) :
    2 * (T.attach.image (comp G T)).card ≤ T.card := by
  rw [← Finset.card_attach (s := T)]
  refine two_mul_card_image_le _ _ (fun t _ => ?_)
  obtain ⟨u, hu, hadj⟩ := h t.1 t.2
  refine ⟨⟨u, hu⟩, Finset.mem_attach _ _, ?_, ?_⟩
  · intro heq
    have : u = t.1 := congrArg Subtype.val heq
    exact G.irrefl (this ▸ hadj)
  · unfold comp
    symm
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    simpa using hadj

/-- Adding the ends of the edges in `K` to `T` adds at most the ends outside `T`. -/
theorem card_union_biUnion_le {ι : Type*} (K : Finset ι) (ends : ι → Finset V) :
    (T ∪ K.biUnion ends).card ≤ T.card + ∑ e ∈ K, (ends e \ T).card := by
  have heq : T ∪ K.biUnion ends = T ∪ K.biUnion (fun e => ends e \ T) := by
    ext a; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨e, he, ha⟩)
      · exact Or.inl h
      · by_cases hT : a ∈ T
        · exact Or.inl hT
        · exact Or.inr ⟨e, he, ha, hT⟩
    · rintro (h | ⟨e, he, ha, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, ha⟩
  rw [heq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)

/-- The size bound of the connection step. `t` members of `T`, `c` components of `G[T]`, a
spanning tree of cost `costM ≤ 2 (c - 1)` (written `costM + 2 ≤ 2 c`), and `x` further edges of `K`
of total cost `costRest ≤ 2 x`. Either `x = 0` (`K` is a tree), or Euler's bound for a connected
planar graph of girth larger than `L` holds for the `t - 1 + x` edges of `K`. -/
theorem size_bound (t c x L S costM costRest : ℕ) (hL : 3 ≤ L) (hS : S ≤ t + costM + costRest)
    (hM : costM + 2 ≤ 2 * c) (hc : 2 * c ≤ t) (hRest : costRest ≤ 2 * x)
    (hE : x = 0 ∨ ((L : ℝ) - 1) * ((t : ℝ) - 1 + x) ≤ ((L : ℝ) + 1) * ((t : ℝ) - 2)) :
    (S : ℝ) ≤ (2 + 4 / ((L : ℝ) - 1)) * t := by
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hx : (x : ℝ) * ((L : ℝ) - 1) ≤ 2 * t := by
    rcases hE with h0 | hE
    · subst h0; simp
    · have : (3 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
  have hx' : (x : ℝ) ≤ 2 * t / ((L : ℝ) - 1) := by rw [le_div_iff₀ hL1]; exact hx
  have hSr : (S : ℝ) + 2 ≤ 2 * t + 2 * x := by
    have : S + 2 ≤ 2 * t + 2 * x := by omega
    exact_mod_cast this
  have hexp : (2 + 4 / ((L : ℝ) - 1)) * t = 2 * t + 2 * (2 * t / ((L : ℝ) - 1)) := by ring
  rw [hexp]; linarith

/-- Theorem 1: `6 (2 + 4 / (L - 1)) ≤ 12 + ε` once `L - 1 ≥ 24 / ε`. -/
theorem ratio_total (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 24 / ε ≤ L - 1) :
    6 * (2 + 4 / (L - 1)) ≤ 12 + ε := by
  have hpos : 0 < 24 / ε := by positivity
  have h : 4 / (L - 1) ≤ 4 / (24 / ε) := div_le_div_of_nonneg_left (by norm_num) hpos hL
  have h' : 4 / (24 / ε) = ε / 6 := by field_simp; ring
  linarith

/-- Theorem 2: `7 (3 + 4 / (L - 1)) ≤ 21 + ε` once `L - 1 ≥ 28 / ε`. -/
theorem ratio_dom (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 28 / ε ≤ L - 1) :
    7 * (3 + 4 / (L - 1)) ≤ 21 + ε := by
  have hpos : 0 < 28 / ε := by positivity
  have h : 4 / (L - 1) ≤ 4 / (28 / ε) := div_le_div_of_nonneg_left (by norm_num) hpos hL
  have h' : 4 / (28 / ε) = ε / 7 := by field_simp; ring
  linarith

/-- Corollary 3: `(2 + 4 / (L - 1)) (1 + ε / 6) ≤ 2 + ε` once `L - 1 ≥ 12 / ε`, for `ε ≤ 1`. -/
theorem ratio_rand (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (L : ℝ) (hL : 12 / ε ≤ L - 1) :
    (2 + 4 / (L - 1)) * (1 + ε / 6) ≤ 2 + ε := by
  have hpos : 0 < 12 / ε := by positivity
  have h : 4 / (L - 1) ≤ 4 / (12 / ε) := div_le_div_of_nonneg_left (by norm_num) hpos hL
  have h' : 4 / (12 / ε) = ε / 3 := by field_simp; ring
  have hq : 0 ≤ 4 / (L - 1) := div_nonneg (by norm_num) (by linarith)
  nlinarith

/-- The choice `L = ⌈k / ε⌉₊ + 1` gives `L - 1 ≥ k / ε`. -/
theorem choice_L (k ε : ℝ) : k / ε ≤ ((⌈k / ε⌉₊ + 1 : ℕ) : ℝ) - 1 := by
  push_cast; simpa using Nat.le_ceil (k / ε)

/-! ## Non-vacuity -/

/-- The hypotheses of `size_bound` hold together with one extra edge and the girth inequality
(`t = 4`, `c = 2`, `x = 1`, `L = 3`, `S = 8`). -/
theorem size_bound_nonvacuous : (8 : ℝ) ≤ (2 + 4 / ((3 : ℕ) - 1 : ℝ)) * (4 : ℕ) :=
  size_bound 4 2 1 3 8 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num))

/-- The label bound has content: without a partner for every element it fails. -/
theorem label_bound_content : ¬ (2 * (({0} : Finset ℕ).image (fun _ => (0 : ℕ))).card ≤ ({0} : Finset ℕ).card) := by
  decide

open Classical in
/-- The component bound applies: on the path `0 - 1`, `T = {0, 1}` has at most one component. -/
theorem components_nonvacuous : 2 * (({0, 1} : Finset (Fin 2)).attach.image
    (comp (SimpleGraph.pathGraph 2) {0, 1})).card ≤ 2 := by
  classical
  have := two_mul_card_components_le (SimpleGraph.pathGraph 2) ({0, 1} : Finset (Fin 2))
    (fun t ht => by
      fin_cases t
      · exact ⟨1, by simp, by simp [SimpleGraph.pathGraph_adj]⟩
      · exact ⟨0, by simp, by simp [SimpleGraph.pathGraph_adj]⟩)
  simpa using this

/-- The constants are attained: `ε = 1`, `L = 25` gives exactly `12 + 1`. -/
theorem ratio_total_attained : 6 * (2 + 4 / ((25 : ℝ) - 1)) = 12 + 1 := by norm_num

/-- The bound of `ratio_dom` is met with equality at `ε = 1`, `L = 29`. -/
theorem ratio_dom_attained : 7 * (3 + 4 / ((29 : ℝ) - 1)) = 21 + 1 := by norm_num

/-- The hypotheses of `ratio_rand` hold at `ε = 1`, `L = 13`, where the left side is `49 / 18`. -/
theorem ratio_rand_instance : (2 + 4 / ((13 : ℝ) - 1)) * (1 + 1 / 6) = 49 / 18 ∧
    (2 + 4 / ((13 : ℝ) - 1)) * (1 + 1 / 6) ≤ 2 + 1 :=
  ⟨by norm_num, ratio_rand 1 one_pos le_rfl 13 (by norm_num)⟩

end CdsCount
