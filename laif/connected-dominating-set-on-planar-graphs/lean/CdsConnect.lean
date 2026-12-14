import Mathlib

/-!
# The connection step for connected dominating sets

Part 1 works in an arbitrary finite graph `H` whose edges carry keys that are distinct on the
edges of `H`. An edge is deleted when it is the edge of largest key of a cycle of `H` with at
most `L` edges, and `kept H key L` is the graph of the remaining edges.

* `kept_reach`: the ends of every edge `e` of `H` are joined in the kept graph by edges of key
  at most the key of `e`.
* `kept_connected`: if `H` is connected, so is the kept graph.
* `kept_girth`: every cycle of the kept graph has more than `L` edges.
* `kept_edges`: under Euler's edge bound for subgraphs of girth at least `L + 1`
  (`GirthEdgeBound`), the kept graph on `n` vertices has at most `n - 1 + 2 n / (L - 1)` edges.

Part 2 builds the cluster graph of a dominating set `T` of a graph `G` with cells given by
`ctr`, the keys `(cost, max id, min id)` in lexicographic order, the realizing edges and the
output set `S = T ∪ {ends of the realizing edges of kept edges}`.

* `connection_total`: for a total dominating set `T`, `S` is a connected dominating set with
  `|S| < (2 + 4 / (L - 1)) |T|`.
* `connection_dom`: for a dominating set `T`, `S` is a connected dominating set with
  `|S| ≤ (3 + 4 / (L - 1)) |T|`.

Euler's bound enters as the hypothesis `GirthEdgeBound` on the cluster graph, which holds when
the cluster graph is planar. `girthEdgeBound_bot` shows that it can hold and
`not_girthEdgeBound_top` that it can fail.
-/

namespace CdsConnect

open SimpleGraph Finset

section Walks

variable {W : Type*}

/-- Along a walk whose edges all join related vertices, the ends are related. -/
theorem rel_of_walk {A : SimpleGraph W} (R : W → W → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {u v : W} (p : A.Walk u v), (∀ a b, s(a, b) ∈ p.edges → R a b) → R u v
  | _, _, .nil, _ => hrefl _
  | _, _, .cons _ q, hp => htrans _ _ _ (hp _ _ (by simp))
      (rel_of_walk R hrefl htrans q (fun a b hab => hp a b (by simp [hab])))

/-- If the edge `s(x, y)` occurs exactly once on a walk from `u` to `v` and all other edges join
related vertices, then `u, x` and `y, v` are related, or `u, y` and `x, v` are. -/
theorem rel_of_walk_once [DecidableEq W] {A : SimpleGraph W} (R : W → W → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (x y : W) :
    ∀ {u v : W} (p : A.Walk u v), p.edges.count s(x, y) = 1 →
      (∀ a b, s(a, b) ∈ p.edges → s(a, b) ≠ s(x, y) → R a b) →
      (R u x ∧ R y v) ∨ (R u y ∧ R x v)
  | _, _, .nil, h1, _ => by simp at h1
  | u, _, .cons (v := w) _ q, h1, hp => by
    by_cases he : s(u, w) = s(x, y)
    · have h0 : s(x, y) ∉ q.edges := by
        intro hm
        have hpos := List.count_pos_iff.mpr hm
        simp [he] at h1
        first | omega | exact h1 hm | simp_all
      have hq : R w _ := rel_of_walk R hrefl htrans q (fun a b hab => hp a b (by simp [hab])
        (fun h => h0 (h ▸ hab)))
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hrefl _, hq⟩
      · exact Or.inr ⟨hrefl _, hq⟩
    · have h1' : q.edges.count s(x, y) = 1 := by simpa [he] using h1
      have huw : R u w := hp u w (by simp) he
      rcases rel_of_walk_once R hrefl htrans x y q h1'
          (fun a b hab hne => hp a b (by simp [hab]) hne) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨htrans _ _ _ huw h2, h3⟩
      · exact Or.inr ⟨htrans _ _ _ huw h2, h3⟩

/-- A cycle has at least one edge. -/
theorem cycle_edges_ne_nil {A : SimpleGraph W} {u : W} {c : A.Walk u u} (hc : c.IsCycle) :
    c.edges ≠ [] := by
  have h3 := hc.isCircuit.three_le_length
  apply List.ne_nil_of_length_pos
  rw [Walk.length_edges]
  omega

end Walks

section Abstract

variable {W : Type*} {κ : Type*} [LinearOrder κ]
variable (H : SimpleGraph W) (key : Sym2 W → κ) (L : ℕ)

/-- An edge is deleted when it is the edge of largest key of a cycle of `H` with at most `L`
edges. -/
def IsDeleted (e : Sym2 W) : Prop :=
  ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ c.length ≤ L ∧ e ∈ c.edges ∧
    ∀ f ∈ c.edges, key f ≤ key e

/-- The graph of the edges of `H` that are not deleted. -/
def kept : SimpleGraph W := H.deleteEdges {e | IsDeleted H key L e}

/-- The edges of a graph `G` with key at most `k`. -/
def below (G : SimpleGraph W) (k : κ) : SimpleGraph W := G.deleteEdges {e | ¬ key e ≤ k}

theorem below_mono (G : SimpleGraph W) {k k' : κ} (hk : k ≤ k') : below key G k ≤ below key G k' := by
  intro a b h
  simp only [below, deleteEdges_adj, Set.mem_setOf_eq, not_not] at h ⊢
  exact ⟨h.1, le_trans h.2 hk⟩

theorem below_le (G : SimpleGraph W) (k : κ) : below key G k ≤ G := deleteEdges_le _

theorem kept_le : kept H key L ≤ H := deleteEdges_le _

/-- The ends of every edge of `H` are joined in the kept graph by edges of key at most its own
key. In particular no edge of the minimum spanning forest is needed outside the kept graph. -/
theorem kept_reach [Finite W] (hinj : Set.InjOn key H.edgeSet) :
    ∀ e : Sym2 W, ∀ x y, e = s(x, y) → H.Adj x y →
      (below key (kept H key L) (key s(x, y))).Reachable x y := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let r : Sym2 W → Sym2 W → Prop := fun e f => key e < key f
  have : IsTrans (Sym2 W) r := ⟨fun _ _ _ h1 h2 => lt_trans h1 h2⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  intro e
  refine hwf.induction (C := fun e => ∀ x y, e = s(x, y) → H.Adj x y →
      (below key (kept H key L) (key s(x, y))).Reachable x y) e ?_
  intro e ih x y hexy hadj
  subst hexy
  by_cases hd : IsDeleted H key L s(x, y)
  · obtain ⟨u, c, hc, -, hmem, hmax⟩ := hd
    have hlt : ∀ a b, s(a, b) ∈ c.edges → s(a, b) ≠ s(x, y) → key s(a, b) < key s(x, y) := by
      intro a b hab hne
      exact lt_of_le_of_ne (hmax _ hab)
        (fun h => hne (hinj (c.edges_subset_edgeSet hab) (c.edges_subset_edgeSet hmem) h))
    have hR := rel_of_walk_once (A := H) (below key (kept H key L) (key s(x, y))).Reachable
      (fun a => Reachable.refl a) (fun _ _ _ h1 h2 => h1.trans h2) x y c
      (List.count_eq_one_of_mem hc.isCircuit.isTrail.edges_nodup hmem)
      (fun a b hab hne => by
        have h := ih s(a, b) (hlt a b hab hne) a b rfl (H.mem_edgeSet.mp (c.edges_subset_edgeSet hab))
        exact h.mono (below_mono key _ (le_of_lt (hlt a b hab hne))))
    rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2.symm
    · exact h2.trans h1
  · apply Adj.reachable
    simp only [below, kept, deleteEdges_adj, Set.mem_setOf_eq, not_not]
    exact ⟨⟨hadj, hd⟩, le_rfl⟩

/-- The ends of every edge of `H` are joined in the kept graph. -/
theorem kept_reach' [Finite W] (hinj : Set.InjOn key H.edgeSet) {x y : W} (hadj : H.Adj x y) :
    (kept H key L).Reachable x y :=
  (kept_reach H key L hinj _ x y rfl hadj).mono (below_le key _ _)

/-- If `H` is connected, so is the kept graph. -/
theorem kept_connected [Finite W] (hinj : Set.InjOn key H.edgeSet) (hH : H.Connected) :
    (kept H key L).Connected := by
  have := hH.nonempty
  refine { preconnected := fun a b => ?_ }
  obtain ⟨p⟩ := hH.preconnected a b
  exact rel_of_walk (kept H key L).Reachable (fun a => Reachable.refl a)
    (fun _ _ _ h1 h2 => h1.trans h2) p
    (fun x y hxy => kept_reach' H key L hinj (H.mem_edgeSet.mp (p.edges_subset_edgeSet hxy)))

/-- Every cycle of the kept graph has more than `L` edges. -/
theorem kept_girth {u : W} (c : (kept H key L).Walk u u) (hc : c.IsCycle) : L < c.length := by
  classical
  by_contra hlen
  push_neg at hlen
  have hne : c.edges.toFinset.Nonempty :=
    List.toFinset_nonempty_iff _ |>.mpr (cycle_edges_ne_nil hc)
  obtain ⟨e, he, hmax⟩ := c.edges.toFinset.exists_max_image key hne
  have he' : e ∈ c.edges := List.mem_toFinset.mp he
  have hp : ∀ f ∈ c.edges, f ∈ H.edgeSet :=
    fun f hf => edgeSet_mono (kept_le H key L) (c.edges_subset_edgeSet hf)
  have hdel : IsDeleted H key L e := by
    refine ⟨u, c.transfer H hp, hc.transfer hp, ?_, ?_, ?_⟩
    · rw [Walk.length_transfer]; exact hlen
    · rw [Walk.edges_transfer]; exact he'
    · rw [Walk.edges_transfer]
      exact fun f hf => hmax f (List.mem_toFinset.mpr hf)
  have hk := c.edges_subset_edgeSet he'
  rw [kept, edgeSet_deleteEdges] at hk
  exact hk.2 hdel

/-- Euler's edge bound for graphs of girth at least `g`, for the connected subgraphs of `H`
that contain a cycle: at most `g (n - 2) / (g - 2)` edges on the `n` vertices of `H`. It holds
for every planar graph `H` and `g ≥ 3`, by Euler's formula. -/
def GirthEdgeBound (H : SimpleGraph W) (g : ℕ) : Prop :=
  ∀ K : SimpleGraph W, K ≤ H → K.Connected → (∃ (u : W) (c : K.Walk u u), c.IsCycle) →
    (∀ (u : W) (c : K.Walk u u), c.IsCycle → g ≤ c.length) →
    K.edgeSet.ncard * (g - 2) ≤ g * (Nat.card W - 2)

/-- The kept graph on `n` vertices has at most `n - 1 + 2 n / (L - 1)` edges. -/
theorem kept_edges [Finite W] (hinj : Set.InjOn key H.edgeSet) (hH : H.Connected) (hL : 3 ≤ L)
    (hE : GirthEdgeBound H (L + 1)) :
    ((kept H key L).edgeSet.ncard : ℝ) ≤
      (Nat.card W : ℝ) - 1 + 2 * Nat.card W / ((L : ℝ) - 1) := by
  have hK := kept_connected H key L hinj hH
  have : Nonempty W := hK.nonempty
  have hn1 : 1 ≤ Nat.card W := Nat.card_pos
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) ≤ 2 * Nat.card W / ((L : ℝ) - 1) := by positivity
  set m := (kept H key L).edgeSet.ncard with hm
  set n := Nat.card W with hn
  by_cases hacyc : (kept H key L).IsAcyclic
  · have htree : (kept H key L).IsTree := ⟨hK, hacyc⟩
    have h1 : (m : ℝ) + 1 = n := by exact_mod_cast htree.ncard_edgeSet_add_one
    linarith
  · have hb := hE (kept H key L) (kept_le H key L) hK
      (not_isAcyclic_iff_exists_isCycle.mp hacyc)
      (fun u c hc => Nat.succ_le_of_lt (kept_girth H key L c hc))
    rw [← hm] at hb
    have hL2 : L + 1 - 2 = L - 1 := by omega
    rw [hL2] at hb
    by_cases hn2 : 2 ≤ n
    · have hr : (m : ℝ) * ((L : ℝ) - 1) ≤ ((L : ℝ) + 1) * ((n : ℝ) - 2) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hb
        push_cast [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub (hn ▸ hn2 : 2 ≤ Nat.card W)] at h
        rw [← hn] at h
        linarith
      have h2 : (m : ℝ) * ((L : ℝ) - 1) ≤
          ((n : ℝ) - 1 + 2 * n / ((L : ℝ) - 1)) * ((L : ℝ) - 1) := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hL1)]
        nlinarith
      exact le_of_mul_le_mul_right h2 hL1
    · have h3 : n - 2 = 0 := by omega
      rw [h3, mul_zero] at hb
      have hm0 : m = 0 := by
        have : L - 1 ≠ 0 := by omega
        exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hb)).resolve_right this
      rw [hm0]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      push_cast
      linarith

/-- `GirthEdgeBound` can hold: the edgeless graph satisfies it for every `g`. -/
theorem girthEdgeBound_bot (g : ℕ) : GirthEdgeBound (⊥ : SimpleGraph W) g := by
  classical
  intro K hK _ ⟨u, c, hc⟩ _
  exfalso
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (cycle_edges_ne_nil hc)
  have := edgeSet_mono hK (c.edges_subset_edgeSet he)
  simp at this

/-- `GirthEdgeBound` can fail: the complete graph on five vertices violates it for `g = 3`. -/
theorem not_girthEdgeBound_top : ¬ GirthEdgeBound (⊤ : SimpleGraph (Fin 5)) 3 := by
  intro h
  have h10 : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    simp [Nat.choose]
  have hcyc : ∃ (u : Fin 5) (c : (⊤ : SimpleGraph (Fin 5)).Walk u u), c.IsCycle :=
    exists_isCycle_of_card_le (by rw [h10]; simp)
  have hb := h ⊤ le_rfl connected_top hcyc (fun u c hc => hc.isCircuit.three_le_length)
  rw [h10] at hb
  simp at hb

/-- `GirthEdgeBound` holds with content: the triangle has a cycle and meets the bound for
`g = 3` with equality. -/
theorem girthEdgeBound_top_three : GirthEdgeBound (⊤ : SimpleGraph (Fin 3)) 3 ∧
    ∃ (u : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk u u), c.IsCycle := by
  have h3 : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    simp [Nat.choose]
  refine ⟨fun K hK _ _ _ => ?_, exists_isCycle_of_card_le (by rw [h3]; simp)⟩
  have hle : K.edgeSet.ncard ≤ 3 :=
    (Set.ncard_le_ncard (edgeSet_mono hK) (Set.toFinite _)).trans h3.le
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

end Abstract

section Cells

open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ)

/-- The cluster graph `H` on `T`: two members are adjacent when an edge of `G` joins their
cells, the cell of `v` being that of `ctr v`. -/
def clusterGraph : SimpleGraph (T : Set V) :=
  SimpleGraph.fromRel (fun a b => ∃ x y, G.Adj x y ∧ ctr x = a.1 ∧ ctr y = b.1)

/-- The edges of `G` that join the cells of `a` and `b`, in either orientation. -/
noncomputable def realSet (a b : V) : Finset (V × V) :=
  Finset.univ.filter
    (fun p => G.Adj p.1 p.2 ∧ ((ctr p.1 = a ∧ ctr p.2 = b) ∨ (ctr p.1 = b ∧ ctr p.2 = a)))

/-- The cost of an edge: the number of its ends outside `T`. -/
noncomputable def cost (p : V × V) : ℕ := (if p.1 ∈ T then 0 else 1) + (if p.2 ∈ T then 0 else 1)

/-- The smallest cost of an edge joining the cells of `a` and `b`. -/
noncomputable def minCost (a b : V) : ℕ := sInf (cost T '' (realSet G ctr a b : Set (V × V)))

theorem realSet_comm (a b : V) : realSet G ctr a b = realSet G ctr b a := by
  ext p
  simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem minCost_comm (a b : V) : minCost G T ctr a b = minCost G T ctr b a := by
  unfold minCost; rw [realSet_comm]

theorem cost_le_two (p : V × V) : cost T p ≤ 2 := by
  unfold cost; split_ifs <;> omega

theorem minCost_le_two (a b : V) : minCost G T ctr a b ≤ 2 := by
  unfold minCost
  rcases (cost T '' (realSet G ctr a b : Set (V × V))).eq_empty_or_nonempty with h | h
  · rw [h, Nat.sInf_empty]; omega
  · obtain ⟨p, -, hp⟩ := Nat.sInf_mem h
    rw [← hp]; exact cost_le_two T p

/-- The key `(cost, max id, min id)` of a pair of members, in lexicographic order. -/
noncomputable def keyOf (a b : V) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (minCost G T ctr a b, toLex (max (id a) (id b), min (id a) (id b)))

/-- The key of an edge of the cluster graph. -/
noncomputable def key : Sym2 (T : Set V) → ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  Sym2.lift ⟨fun a b => keyOf G T ctr id a.1 b.1, fun a b => by
    show keyOf G T ctr id a.1 b.1 = keyOf G T ctr id b.1 a.1
    unfold keyOf
    rw [minCost_comm, max_comm, min_comm]⟩

theorem key_mk (a b : (T : Set V)) :
    key G T ctr id s(a, b) = keyOf G T ctr id a.1 b.1 := rfl

theorem maxmin_eq {p q r s : ℕ} (h1 : max p q = max r s) (h2 : min p q = min r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  rcases le_total p q with h | h <;> rcases le_total r s with h' | h' <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h'] at h1 h2 <;> omega

/-- Distinct edges of the cluster graph have distinct keys. -/
theorem key_injOn (hid : Function.Injective id) :
    Set.InjOn (key G T ctr id) (clusterGraph G T ctr).edgeSet := by
  intro e1 _ e2 _ h
  induction e1 using Sym2.ind with | _ a b => ?_
  induction e2 using Sym2.ind with | _ c d => ?_
  simp only [key_mk, keyOf, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨-, hmax, hmin⟩ := h
  rcases maxmin_eq hmax hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Subtype.ext (hid h1), Subtype.ext (hid h2)]
  · rw [Subtype.ext (hid h1), Subtype.ext (hid h2), Sym2.eq_swap]

/-- If `G` is connected and the cells are well formed, the cluster graph is connected. -/
theorem cluster_connected (hG : G.Connected) (hctr : ∀ v, ctr v ∈ T)
    (hfix : ∀ v ∈ T, ctr v = v) : (clusterGraph G T ctr).Connected := by
  obtain ⟨v⟩ := hG.nonempty
  have : Nonempty (T : Set V) := ⟨⟨ctr v, Finset.mem_coe.mpr (hctr v)⟩⟩
  refine { preconnected := fun a b => ?_ }
  obtain ⟨p⟩ := hG.preconnected a.1 b.1
  let c : V → (T : Set V) := fun x => ⟨ctr x, Finset.mem_coe.mpr (hctr x)⟩
  have hca : ∀ a : (T : Set V), c a.1 = a := fun a => Subtype.ext (hfix a.1 (Finset.mem_coe.mp a.2))
  have h := rel_of_walk (fun x y => (clusterGraph G T ctr).Reachable (c x) (c y))
    (fun _ => Reachable.refl _) (fun _ _ _ h1 h2 => h1.trans h2) p (fun x y hxy => by
      have hadj := G.mem_edgeSet.mp (p.edges_subset_edgeSet hxy)
      by_cases hc : c x = c y
      · exact hc ▸ Reachable.refl _
      · apply Adj.reachable
        rw [clusterGraph, fromRel_adj]
        exact ⟨hc, Or.inl ⟨x, y, hadj, rfl, rfl⟩⟩)
  rwa [hca, hca] at h

/-- A realizing edge of the pair `a, b`: an edge joining the two cells of smallest cost. -/
noncomputable def real [Nonempty V] (a b : V) : V × V :=
  Classical.epsilon (fun p => p ∈ realSet G ctr a b ∧ cost T p = minCost G T ctr a b)

theorem real_comm [Nonempty V] (a b : V) : real G T ctr a b = real G T ctr b a := by
  unfold real; rw [realSet_comm, minCost_comm]

theorem real_spec [Nonempty V] {a b : V} (h : (realSet G ctr a b).Nonempty) :
    real G T ctr a b ∈ realSet G ctr a b ∧ cost T (real G T ctr a b) = minCost G T ctr a b := by
  obtain ⟨q, hq⟩ := h
  have hne : (cost T '' (realSet G ctr a b : Set (V × V))).Nonempty := ⟨_, q, hq, rfl⟩
  obtain ⟨q0, hq0, hq0c⟩ := Nat.sInf_mem hne
  exact Classical.epsilon_spec
    (p := fun z => z ∈ realSet G ctr a b ∧ cost T z = minCost G T ctr a b) ⟨q0, hq0, hq0c⟩

/-- The realizing edge of an edge of the cluster graph. -/
noncomputable def realE [Nonempty V] : Sym2 (T : Set V) → V × V :=
  Sym2.lift ⟨fun a b => real G T ctr a.1 b.1, fun a b => real_comm G T ctr a.1 b.1⟩

/-- `rp` chooses for every edge `ab` of the cluster graph a realizing edge: an edge of `G`
joining the cells of `a` and `b` of smallest cost. Any rule for breaking ties is allowed. -/
def IsRealizing (rp : Sym2 (T : Set V) → V × V) : Prop :=
  ∀ a b : (T : Set V), (clusterGraph G T ctr).Adj a b →
    rp s(a, b) ∈ realSet G ctr a.1 b.1 ∧ cost T (rp s(a, b)) = minCost G T ctr a.1 b.1

/-- The two ends of the chosen realizing edge. -/
noncomputable def ends (rp : Sym2 (T : Set V) → V × V) (e : Sym2 (T : Set V)) : Finset V :=
  {(rp e).1, (rp e).2}

/-- The output of the connection step: `T` and the ends of the realizing edges of the kept
edges. -/
noncomputable def connSet (L : ℕ) (rp : Sym2 (T : Set V) → V × V) : Finset V :=
  T ∪ (kept (clusterGraph G T ctr) (key G T ctr id) L).edgeFinset.biUnion (ends T rp)

/-- `S` is a connected dominating set of `G`: every vertex lies in `S` or has a neighbour in
`S`, and any two vertices of `S` are joined by a walk of `G` inside `S`. -/
def IsCDS (S : Finset V) : Prop :=
  (∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w) ∧
    ∀ u ∈ S, ∀ v ∈ S, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S

/-- Two vertices joined by a walk of `G` inside `S`. -/
def InS (S : Finset V) (u v : V) : Prop := ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S

theorem inS_refl {S : Finset V} {u : V} (hu : u ∈ S) : InS G S u u :=
  ⟨Walk.nil, by simp [hu]⟩

theorem inS_trans {S : Finset V} {u v w : V} (h1 : InS G S u v) (h2 : InS G S v w) :
    InS G S u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun z hz => ?_⟩
  rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with h | h
  · exact hp z h
  · exact hq z (List.mem_of_mem_tail h)

theorem inS_symm {S : Finset V} {u v : V} (h : InS G S u v) : InS G S v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz => hp z (by simpa [Walk.support_reverse] using hz)⟩

theorem inS_adj {S : Finset V} {u v : V} (h : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) :
    InS G S u v :=
  ⟨Walk.cons h Walk.nil, by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl <;> assumption⟩

/-- A vertex of `S` and its centre are joined inside `S`. -/
theorem inS_ctr {S : Finset V} (hTS : T ⊆ S) (hctr : ∀ v, ctr v ∈ T) (hfix : ∀ v ∈ T, ctr v = v)
    (hadj : ∀ v, v ∉ T → G.Adj v (ctr v)) {v : V} (hv : v ∈ S) : InS G S v (ctr v) := by
  by_cases hvT : v ∈ T
  · rw [hfix v hvT]; exact inS_refl G hv
  · exact inS_adj G (hadj v hvT) hv (hTS (hctr v))

variable [Nonempty V] (L : ℕ) (rp : Sym2 (T : Set V) → V × V)

theorem realSet_nonempty {a b : (T : Set V)} (h : (clusterGraph G T ctr).Adj a b) :
    (realSet G ctr a.1 b.1).Nonempty := by
  rw [clusterGraph, fromRel_adj] at h
  rcases h.2 with ⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩
  · exact ⟨(x, y), by simp [realSet, hxy, hx, hy]⟩
  · exact ⟨(x, y), by simp [realSet, hxy, hx, hy]⟩

/-- A realizing rule exists: `realE` takes some edge of smallest cost. -/
theorem realE_isRealizing : IsRealizing G T ctr (realE G T ctr) :=
  fun _ _ h => real_spec G T ctr (realSet_nonempty G T ctr h)

theorem T_subset_connSet : T ⊆ connSet G T ctr id L rp := Finset.subset_union_left

theorem ends_subset_connSet {e : Sym2 (T : Set V)}
    (he : e ∈ (kept (clusterGraph G T ctr) (key G T ctr id) L).edgeSet) :
    ends T rp e ⊆ connSet G T ctr id L rp := by
  intro v hv
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨e, (mem_edgeFinset).mpr he, hv⟩

/-- The output is a connected dominating set. -/
theorem connSet_isCDS (hG : G.Connected) (hid : Function.Injective id)
    (hctr : ∀ v, ctr v ∈ T) (hfix : ∀ v ∈ T, ctr v = v) (hadj : ∀ v, v ∉ T → G.Adj v (ctr v))
    (hrp : IsRealizing G T ctr rp) :
    IsCDS G (connSet G T ctr id L rp) := by
  let S := connSet G T ctr id L rp
  let K := kept (clusterGraph G T ctr) (key G T ctr id) L
  have hTS : T ⊆ S := T_subset_connSet G T ctr id L rp
  refine ⟨fun v => ?_, ?_⟩
  · by_cases hv : v ∈ T
    · exact Or.inl (hTS hv)
    · exact Or.inr ⟨ctr v, hTS (hctr v), hadj v hv⟩
  -- members of `T` adjacent in `K` are joined inside `S`
  have hedge : ∀ a b : (T : Set V), K.Adj a b → InS G S a.1 b.1 := by
    intro a b hab
    have hH : (clusterGraph G T ctr).Adj a b := kept_le _ _ _ hab
    obtain ⟨hmem, -⟩ := hrp a b hH
    have hends := ends_subset_connSet G T ctr id L rp (e := s(a, b)) (K.mem_edgeSet.mpr hab)
    have hp1 : (rp s(a, b)).1 ∈ S := hends (by simp [ends])
    have hp2 : (rp s(a, b)).2 ∈ S := hends (by simp [ends])
    simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨hadj12, hc | hc⟩ := hmem
    · have h1 := inS_ctr G T ctr hTS hctr hfix hadj hp1
      have h2 := inS_ctr G T ctr hTS hctr hfix hadj hp2
      rw [hc.1] at h1; rw [hc.2] at h2
      exact inS_trans G (inS_symm G h1) (inS_trans G (inS_adj G hadj12 hp1 hp2) h2)
    · have h1 := inS_ctr G T ctr hTS hctr hfix hadj hp1
      have h2 := inS_ctr G T ctr hTS hctr hfix hadj hp2
      rw [hc.1] at h1; rw [hc.2] at h2
      exact inS_trans G (inS_symm G h2) (inS_trans G (inS_symm G (inS_adj G hadj12 hp1 hp2)) h1)
  have hKc : K.Connected := kept_connected _ _ L (key_injOn G T ctr id hid)
    (cluster_connected G T ctr hG hctr hfix)
  have hT : ∀ a b : (T : Set V), InS G S a.1 b.1 := by
    intro a b
    obtain ⟨q⟩ := hKc.preconnected a b
    exact rel_of_walk (fun x y : (T : Set V) => InS G S x.1 y.1)
      (fun x => inS_refl G (hTS (Finset.mem_coe.mp x.2)))
      (fun _ _ _ h1 h2 => inS_trans G h1 h2) q
      (fun x y hxy => hedge x y (K.mem_edgeSet.mp (q.edges_subset_edgeSet hxy)))
  intro u hu v hv
  have hu' := inS_ctr G T ctr hTS hctr hfix hadj hu
  have hv' := inS_ctr G T ctr hTS hctr hfix hadj hv
  have hm := hT ⟨ctr u, Finset.mem_coe.mpr (hctr u)⟩ ⟨ctr v, Finset.mem_coe.mpr (hctr v)⟩
  exact inS_trans G hu' (inS_trans G hm (inS_symm G hv'))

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

theorem card_pair_sdiff_le (x y : V) : (({x, y} : Finset V) \ T).card ≤ cost T (x, y) := by
  have hs : ∀ z : V, (({z} : Finset V) \ T).card ≤ if z ∈ T then 0 else 1 := by
    intro z
    split_ifs with hz
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hz)]; simp
    · exact (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  have hu : ({x, y} : Finset V) \ T = ({x} \ T) ∪ ({y} \ T) := by
    rw [Finset.insert_eq, Finset.union_sdiff_distrib]
  rw [hu, cost]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hs x) (hs y))

/-- The cost component of a key. -/
noncomputable def keyCost (e : Sym2 (T : Set V)) : ℕ := (ofLex (key G T ctr id e)).1

theorem keyCost_mk (a b : (T : Set V)) : keyCost G T ctr id s(a, b) = minCost G T ctr a.1 b.1 :=
  rfl

/-- Every kept edge adds at most its cost to `S`. -/
theorem ends_sdiff_le (hrp : IsRealizing G T ctr rp) {e : Sym2 (T : Set V)}
    (he : e ∈ (clusterGraph G T ctr).edgeSet) :
    (ends T rp e \ T).card ≤ keyCost G T ctr id e := by
  induction e using Sym2.ind with | _ a b => ?_
  obtain ⟨-, hc⟩ := hrp a b ((clusterGraph G T ctr).mem_edgeSet.mp he)
  have := card_pair_sdiff_le T (rp s(a, b)).1 (rp s(a, b)).2
  rw [keyCost_mk, ← hc]
  exact this

theorem card_connSet_le (hrp : IsRealizing G T ctr rp) :
    (connSet G T ctr id L rp).card ≤ T.card +
      ∑ e ∈ (kept (clusterGraph G T ctr) (key G T ctr id) L).edgeFinset, keyCost G T ctr id e := by
  refine (card_union_biUnion_le T _ _).trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
  intro e he
  exact ends_sdiff_le G T ctr id rp hrp
    (edgeSet_mono (kept_le _ _ _) ((mem_edgeFinset).mp he))

theorem sum_keyCost_le :
    ∑ e ∈ (kept (clusterGraph G T ctr) (key G T ctr id) L).edgeFinset, keyCost G T ctr id e ≤
      2 * ((kept (clusterGraph G T ctr) (key G T ctr id) L).edgeFinset.filter
        (fun e => 0 < keyCost G T ctr id e)).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum (fun e _ => ?_)
  induction e using Sym2.ind with | _ a b => ?_
  have := minCost_le_two G T ctr a.1 b.1
  rw [keyCost_mk]
  split_ifs with h <;> omega

theorem nat_card_T : Nat.card (T : Set V) = T.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem ncard_eq_card_edgeFinset (K : SimpleGraph (T : Set V)) :
    K.edgeSet.ncard = K.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

theorem two_mul_card_image_le {α β : Type*} [DecidableEq β] (T : Finset α)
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

/-- If every member of `T` has a neighbour in `T`, then `G[T]` has at most `|T| / 2`
components. -/
theorem two_mul_card_components_le (htot : ∀ a ∈ T, ∃ b ∈ T, G.Adj a b) :
    2 * Nat.card (G.induce (T : Set V)).ConnectedComponent ≤ T.card := by
  have : Fintype (G.induce (T : Set V)).ConnectedComponent := Fintype.ofFinite _
  let f : ↥(T : Set V) → (G.induce (T : Set V)).ConnectedComponent :=
    (G.induce (T : Set V)).connectedComponentMk
  have hsurj : Function.Surjective f := by
    intro C
    induction C using ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩
  have himg : Finset.univ.image f = Finset.univ := Finset.image_univ_of_surjective hsurj
  have h := two_mul_card_image_le (Finset.univ : Finset (T : Set V)) f (fun t _ => by
    obtain ⟨u, hu, hadj⟩ := htot t.1 (Finset.mem_coe.mp t.2)
    refine ⟨⟨u, Finset.mem_coe.mpr hu⟩, Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      have : u = t.1 := congrArg Subtype.val heq
      exact G.irrefl (this ▸ hadj)
    · symm
      exact ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr hadj))
  rw [himg, Finset.card_univ, Finset.card_univ, Fintype.card_eq_nat_card,
    Fintype.card_eq_nat_card, nat_card_T] at h
  exact h

/-- The kept edges of cost zero join each component of `G[T]`: a spanning forest of them has at
least `|T| - c` edges, where `c` is the number of components of `G[T]`. -/
theorem card_zero_edges (hid : Function.Injective id) (hfix : ∀ v ∈ T, ctr v = v) :
    T.card ≤ ((kept (clusterGraph G T ctr) (key G T ctr id) L).edgeFinset.filter
        (fun e => ¬ 0 < keyCost G T ctr id e)).card +
      Nat.card (G.induce (T : Set V)).ConnectedComponent := by
  set K := kept (clusterGraph G T ctr) (key G T ctr id) L with hK
  set K0 := K.deleteEdges {e | 0 < keyCost G T ctr id e} with hK0
  obtain ⟨F, hFle, hFac, hFr⟩ := K0.exists_isAcyclic_reachable_eq_le
  have hcount := hFac.ncard_edgeSet_add_card_connectedComponent
  rw [nat_card_T] at hcount
  -- edges of `F` are kept edges of cost zero
  have hFE : F.edgeSet.ncard ≤ (K.edgeFinset.filter (fun e => ¬ 0 < keyCost G T ctr id e)).card := by
    rw [ncard_eq_card_edgeFinset]
    apply Finset.card_le_card
    intro e he
    have he' := edgeSet_mono hFle ((mem_edgeFinset).mp he)
    rw [hK0, edgeSet_deleteEdges] at he'
    exact Finset.mem_filter.mpr ⟨(mem_edgeFinset).mpr he'.1, he'.2⟩
  -- components of `F` are at most those of `G[T]`
  have hcomp : Nat.card F.ConnectedComponent ≤ Nat.card (G.induce (T : Set V)).ConnectedComponent := by
    have hreach : ∀ a b : (T : Set V), (G.induce (T : Set V)).Adj a b → F.Reachable a b := by
      intro a b hab
      have hab' : G.Adj a.1 b.1 := induce_adj.mp hab
      have hH : (clusterGraph G T ctr).Adj a b := by
        rw [clusterGraph, fromRel_adj]
        refine ⟨fun h => by subst h; exact G.irrefl hab', Or.inl ⟨a.1, b.1, hab', ?_, ?_⟩⟩
        · exact hfix a.1 (Finset.mem_coe.mp a.2)
        · exact hfix b.1 (Finset.mem_coe.mp b.2)
      have hzero : keyCost G T ctr id s(a, b) = 0 := by
        rw [keyCost_mk]
        apply Nat.eq_zero_of_le_zero
        apply Nat.sInf_le
        refine ⟨(a.1, b.1), ?_, ?_⟩
        · rw [Finset.mem_coe]
          simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hab', Or.inl ⟨hfix a.1 (Finset.mem_coe.mp a.2), hfix b.1 (Finset.mem_coe.mp b.2)⟩⟩
        · simp [cost, Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2]
      have hr := kept_reach (clusterGraph G T ctr) (key G T ctr id) L (key_injOn G T ctr id hid)
        _ a b rfl hH
      have hle : below (key G T ctr id) K (key G T ctr id s(a, b)) ≤ K0 := by
        intro x y hxy
        simp only [below, deleteEdges_adj, Set.mem_setOf_eq, not_not] at hxy
        simp only [hK0, deleteEdges_adj, Set.mem_setOf_eq, not_lt]
        refine ⟨hxy.1, ?_⟩
        exact (Prod.Lex.monotone_fst _ _ hxy.2).trans hzero.le
      have h0 : K0.Reachable a b := hr.mono hle
      rw [← hFr] at h0
      exact h0
    have : Finite F.ConnectedComponent := inferInstance
    let φ : (G.induce (T : Set V)).ConnectedComponent → F.ConnectedComponent :=
      ConnectedComponent.lift (fun v => F.connectedComponentMk v) (fun v w p _ => by
        apply ConnectedComponent.eq.mpr
        exact rel_of_walk (fun x y => F.Reachable x y) (fun _ => Reachable.refl _)
          (fun _ _ _ h1 h2 => h1.trans h2) p
          (fun x y hxy => hreach x y ((G.induce (T : Set V)).mem_edgeSet.mp
            (p.edges_subset_edgeSet hxy))))
    have hsurj : Function.Surjective φ := by
      intro C
      induction C using ConnectedComponent.ind with
      | h v => exact ⟨(G.induce (T : Set V)).connectedComponentMk v, rfl⟩
    exact Nat.card_le_card_of_surjective φ hsurj
  omega

/-- **Connection step for a total dominating set.** If `T` is a total dominating set of a
connected graph `G`, every vertex lies in the cell of `ctr v ∈ T` (itself for members of `T`,
a neighbour otherwise), the identifiers are distinct, `L ≥ 3`, and the cluster graph satisfies
Euler's edge bound for girth at least `L + 1`, then for every choice `rp` of realizing edges of
smallest cost the output `S` is a connected dominating set with `|S| < (2 + 4 / (L - 1)) |T|`. -/
theorem connection_total (hG : G.Connected) (hid : Function.Injective id)
    (hctr : ∀ v, ctr v ∈ T) (hfix : ∀ v ∈ T, ctr v = v) (hadj : ∀ v, v ∉ T → G.Adj v (ctr v))
    (htot : ∀ a ∈ T, ∃ b ∈ T, G.Adj a b) (hL : 3 ≤ L)
    (hE : GirthEdgeBound (clusterGraph G T ctr) (L + 1)) (hrp : IsRealizing G T ctr rp) :
    IsCDS G (connSet G T ctr id L rp) ∧
      ((connSet G T ctr id L rp).card : ℝ) < (2 + 4 / ((L : ℝ) - 1)) * T.card := by
  refine ⟨connSet_isCDS G T ctr id L rp hG hid hctr hfix hadj hrp, ?_⟩
  have hS := card_connSet_le G T ctr id L rp hrp
  have hsum := sum_keyCost_le G T ctr id L
  have hzero := card_zero_edges G T ctr id L hid hfix
  have hc := two_mul_card_components_le G T htot
  have hsplit : (((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.filter (fun e => 0 < keyCost G T ctr id e)).card +
      (((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.filter (fun e => ¬ 0 < keyCost G T ctr id e)).card =
      ((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hm := kept_edges (clusterGraph G T ctr) (key G T ctr id) L (key_injOn G T ctr id hid)
    (cluster_connected G T ctr hG hctr hfix) hL hE
  rw [ncard_eq_card_edgeFinset, nat_card_T] at hm
  have hnat : ((connSet G T ctr id L rp).card : ℝ) ≤ 2 * (((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card : ℝ) := by
    have : (connSet G T ctr id L rp).card ≤ 2 * ((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card := by omega
    exact_mod_cast this
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hexp : (2 + 4 / ((L : ℝ) - 1)) * T.card =
      2 * T.card + 2 * (2 * T.card / ((L : ℝ) - 1)) := by ring
  rw [hexp]
  linarith

/-- **Connection step for a dominating set.** With a dominating set `T` in place of a total
dominating set, the output is a connected dominating set with `|S| ≤ (3 + 4 / (L - 1)) |T|`. -/
theorem connection_dom (hG : G.Connected) (hid : Function.Injective id)
    (hctr : ∀ v, ctr v ∈ T) (hfix : ∀ v ∈ T, ctr v = v) (hadj : ∀ v, v ∉ T → G.Adj v (ctr v))
    (hL : 3 ≤ L) (hE : GirthEdgeBound (clusterGraph G T ctr) (L + 1))
    (hrp : IsRealizing G T ctr rp) :
    IsCDS G (connSet G T ctr id L rp) ∧
      ((connSet G T ctr id L rp).card : ℝ) ≤ (3 + 4 / ((L : ℝ) - 1)) * T.card := by
  refine ⟨connSet_isCDS G T ctr id L rp hG hid hctr hfix hadj hrp, ?_⟩
  have hS := card_connSet_le G T ctr id L rp hrp
  have hsum := sum_keyCost_le G T ctr id L
  have hfilt : (((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.filter (fun e => 0 < keyCost G T ctr id e)).card ≤
      ((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card := Finset.card_filter_le _ _
  have hm := kept_edges (clusterGraph G T ctr) (key G T ctr id) L (key_injOn G T ctr id hid)
    (cluster_connected G T ctr hG hctr hfix) hL hE
  rw [ncard_eq_card_edgeFinset, nat_card_T] at hm
  have hnat : ((connSet G T ctr id L rp).card : ℝ) ≤
      T.card + 2 * (((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card : ℝ) := by
    have : (connSet G T ctr id L rp).card ≤ T.card + 2 * ((kept (clusterGraph G T ctr) (key G T ctr id) L)).edgeFinset.card := by
      omega
    exact_mod_cast this
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hexp : (3 + 4 / ((L : ℝ) - 1)) * T.card =
      3 * T.card + 2 * (2 * T.card / ((L : ℝ) - 1)) := by ring
  rw [hexp]
  linarith

end Cells

section Content

/-- A graph with fewer than three vertices has no cycle, so it satisfies `GirthEdgeBound`. -/
theorem girthEdgeBound_of_card_lt {W : Type*} [Finite W] (H : SimpleGraph W) (g : ℕ)
    (h : Nat.card W < 3) : GirthEdgeBound H g := by
  intro K _ _ ⟨u, c, hc⟩ _
  exfalso
  have : Fintype W := Fintype.ofFinite W
  have h3 := hc.isCircuit.three_le_length
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hle := hc.support_nodup.length_le_card
  rw [hlen, ← Nat.card_eq_fintype_card] at hle
  omega

/-- The hypotheses of `connection_total` hold together: `G` the edge on two vertices,
`T` both vertices, each its own centre, identifiers `0, 1`, `L = 3`. -/
theorem connection_total_nonvacuous :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧ Function.Injective (fun v : Fin 2 => (v : ℕ)) ∧
      (∀ v : Fin 2, _root_.id v ∈ (Finset.univ : Finset (Fin 2))) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin 2)), _root_.id v = v) ∧
      (∀ v : Fin 2, v ∉ (Finset.univ : Finset (Fin 2)) →
        (⊤ : SimpleGraph (Fin 2)).Adj v (_root_.id v)) ∧
      (∀ a ∈ (Finset.univ : Finset (Fin 2)), ∃ b ∈ (Finset.univ : Finset (Fin 2)),
        (⊤ : SimpleGraph (Fin 2)).Adj a b) ∧
      3 ≤ 3 ∧ GirthEdgeBound (clusterGraph (⊤ : SimpleGraph (Fin 2)) Finset.univ _root_.id) (3 + 1) := by
  refine ⟨connected_top, Fin.val_injective, fun v => Finset.mem_univ _, fun v _ => rfl,
    fun v hv => absurd (Finset.mem_univ v) hv, fun a _ => ⟨a + 1, Finset.mem_univ _, ?_⟩, le_rfl,
    girthEdgeBound_of_card_lt _ _ (by rw [nat_card_T]; simp)⟩
  fin_cases a <;> decide

/-- Being a connected dominating set has content: the empty set is not one. -/
theorem not_isCDS_empty : ¬ IsCDS (⊤ : SimpleGraph (Fin 1)) ∅ := by
  intro h
  rcases h.1 0 with h0 | ⟨w, hw, _⟩
  · simp at h0
  · simp at hw

end Content

end CdsConnect
