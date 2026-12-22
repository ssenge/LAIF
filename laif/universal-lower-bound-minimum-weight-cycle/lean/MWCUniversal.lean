import Mathlib
import Cslib.Computability.Distributed.Congest.LowerBound
import CycleGadget
import CongestTools
import LocalGather

/-!
# A universal lower bound for approximating the minimum weight cycle

Model: `Cslib.Congest.Algorithm V I σ B` (synchronous rounds, `B`-bit messages per edge,
direction and round, unbounded local computation). The algorithm is quantified after the network
`G` and the gadget, so it may depend on them (supported CONGEST, which contains CONGEST).
Randomness: a shared random seed `ρ` drawn uniformly from a finite type `Ω`, given to every node as
part of its input; private coins are the special case `Ω = V → Ω'`. Error at most `1/3` means that
the event "every node is correct" fails for at most a third of the seeds (`ErrLe`).

Weighted input: node `v` gets the weights of its incident edges (`wInput`).
-/

namespace MWCUniversal

open Cslib.Congest SimpleGraph
open Cslib.CommunicationComplexity.Protocol (disj)

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

/-- Weight of a walk: the sum of `w` over its edges. -/
def walkWeight {G : SimpleGraph V} (w : Sym2 V → ℕ) {u v : V} (p : G.Walk u v) : ℕ :=
  (p.edges.map w).sum

/-- `g` is an `α`-approximation of the minimum weight `OPT` of a cycle of `(G, w)`, that is
`OPT ≤ g ≤ α · OPT`, written without `OPT`: some cycle has weight at most `g`, and
`g ≤ α · w(C)` for every cycle `C`. (On a forest this is `False`; the theorems assume a cycle.) -/
def ApxOK (G : SimpleGraph V) (w : Sym2 V → ℕ) (α : ℝ) (g : ℕ) : Prop :=
  (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ walkWeight w c ≤ g) ∧
    ∀ (u : V) (c : G.Walk u u), c.IsCycle → (g : ℝ) ≤ α * walkWeight w c

/-- Input of node `v`: the weights of its incident edges (`0` at non-neighbours). -/
def wInput (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : V → ℕ :=
  fun u => if G.Adj v u then w s(v, u) else 0

open Classical in
/-- Error probability at most `1/3` under a uniform seed `ρ : Ω`: the event `good` fails for at
most a third of the seeds. -/
def ErrLe (Ω : Type) [Fintype Ω] (good : Ω → Prop) : Prop :=
  3 * (Finset.univ.filter (fun ρ => ¬ good ρ)).card ≤ Fintype.card Ω

/-- `A`, with output `est`, solves `α`-Apx-MWC on `G` within `T` rounds with error at most `1/3`,
for every weight function with values in `{1, W}` (a weaker requirement than correctness for all
positive weights, so the lower bounds below are stronger). -/
def SolvesApxMWC (G : SimpleGraph V) [DecidableRel G.Adj] {Ω σ : Type} [Fintype Ω] {B : ℕ}
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (α : ℝ) (W T : ℕ) : Prop :=
  ∀ w : Sym2 V → ℕ, (∀ e, w e = 1 ∨ w e = W) →
    ErrLe Ω (fun ρ => ∀ v, ApxOK G w α (est v (A.run G (fun u => (wInput G w u, ρ)) T v)))

open Classical in
/-- Node inputs of distributed disjointness: the first bit of `v` is `x i` if `v = s i`, the second
bit is `y i` if `v = t i` (for injective `s`, `t`). -/
noncomputable def bitInput {ι : Type} (s t : ι → V) (x y : ι → Bool) (v : V) : Bool × Bool :=
  (decide (∃ i, s i = v ∧ x i = true), decide (∃ i, t i = v ∧ y i = true))

/-- Every algorithm that, with error at most `1/3` and for all `x, y`, lets every node learn
`disj x y` within `T` rounds has `L ≤ T`. -/
def DisjLowerBound (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type} [Fintype ι]
    (s t : ι → V) (B : ℕ) (L : ℝ) : Prop :=
  ∀ (Ω σ : Type) [Fintype Ω] [Nonempty Ω] (A : Algorithm V ((Bool × Bool) × Ω) σ B) (T : ℕ),
    (∀ x y : ι → Bool, ErrLe Ω (fun ρ =>
        ∀ v, A.out v (A.run G (fun u => (bitInput s t x y u, ρ)) T v) = disj x y)) →
      L ≤ T

/-- A moving cut [2, Definition 2.4] for the pairs `(s i, t i)` with capacity less than the number
of pairs: lengths `ℓ e ≥ 1` on the edges, capacity `∑ (ℓ e - 1) < |ι|`, and `ℓ`-distance at least
`β` between every source `s i` and every sink `t j`. -/
def IsMovingCut (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type} [Fintype ι] (s t : ι → V)
    (ℓ : Sym2 V → ℕ) (β : ℕ) : Prop :=
  (∀ e ∈ G.edgeFinset, 1 ≤ ℓ e) ∧ (∑ e ∈ G.edgeFinset, (ℓ e - 1)) < Fintype.card ι ∧
    ∀ i j (q : G.Walk (s i) (t j)), β ≤ walkWeight ℓ q

/-- The paths and the tree of a disjointness gadget [2, Definition 5.2]: vertex disjoint paths
`p i` from `s i` to `t i` with at least three edges, and a tree `T ≤ G` on the vertex set `Tv` that
meets each path exactly in its two endpoints. (The moving cut is the separate `IsMovingCut`.) -/
structure DisjGadget (G : SimpleGraph V) (ι : Type) where
  s : ι → V
  t : ι → V
  p : ∀ i, G.Walk (s i) (t i)
  isPath : ∀ i, (p i).IsPath
  three_le : ∀ i, 3 ≤ (p i).length
  vdisj : ∀ i j, i ≠ j → (p i).support.Disjoint (p j).support
  T : SimpleGraph V
  T_le : T ≤ G
  Tv : Set V
  T_sub : ∀ u v, T.Adj u v → u ∈ Tv
  T_conn : ∀ u ∈ Tv, ∀ v ∈ Tv, T.Reachable u v
  T_acyc : T.IsAcyclic
  meet : ∀ i, ∀ v ∈ (p i).support, v ∈ Tv ↔ (v = s i ∨ v = t i)

/-! ## Cited results (hypotheses, never axioms) -/

/-- [2, Lemma 2.5] (Haeupler, Wajc, Zuzic, STOC 2021, arXiv:2104.03932), for sets of pairs: if `G`
has a moving cut of capacity less than `k` and distance `β` for `k` pairs, then distributed
computation of `disj` between the `s i` and the `t i` takes `Ω̃(β)` rounds, also for bounded-error
randomized algorithms with shared coins that know `G` and the pairs. `κ` is the polylogarithmic
factor hidden in `Ω̃` (bandwidth `B = O(log n)`). -/
def HWZLemma25 (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (κ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (s t : ι → V), Function.Injective s → Function.Injective t →
    ∀ (ℓ : Sym2 V → ℕ) (β : ℕ), IsMovingCut G s t ℓ β → DisjLowerBound G s t B ((β : ℝ) / κ)

/-- The direction `ShortcutQuality(G) ≤ κ · (WCsubnetwork(G) + D)` of [2, Lemma 4.2] (proved there
from Theorem 5.4 and Lemmas 2.6, 2.7, 2.8, 5.5). `sq` stands for `ShortcutQuality(G)`,
defined as `shortcutQuality G` in `MWCShortcutQuality.lean`; `WCsubnetwork(G)` is the largest `β` of a `β`-disjointness gadget
[2, Definition 5.2], or `0` if there is none; `κ` is the polylogarithmic factor. -/
def HWZLemma42 (G : SimpleGraph V) [DecidableRel G.Adj] (sq κ : ℝ) : Prop :=
  ∃ β : ℕ, (β = 0 ∨ ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (Γ : DisjGadget G ι)
      (ℓ : Sym2 V → ℕ), IsMovingCut G Γ.s Γ.t ℓ β) ∧ sq ≤ κ * (β + G.diam)

/-! ## Proofs of the main theorems: helper lemmas -/


theorem run_local {I σ : Type} {B : ℕ} (A : Algorithm V I σ B) (G : SimpleGraph V)
    [DecidableRel G.Adj] (inp inp' : V → I) :
    ∀ (t : ℕ) (v : V), (∀ u, LocalGather.Within G t u v → inp u = inp' u) →
      A.run G inp t v = A.run G inp' t v
  | 0, v, h => by
    have := h v (LocalGather.within_zero.2 rfl)
    simp [Algorithm.run, this]
  | t + 1, v, h => by
    have h1 : A.run G inp t v = A.run G inp' t v :=
      run_local A G inp inp' t v (fun u hu => h u (LocalGather.within_mono (Nat.le_succ t) hu))
    have h2 : ∀ w, G.Adj w v → A.run G inp t w = A.run G inp' t w := fun w hw =>
      run_local A G inp inp' t w (fun u hu => h u (LocalGather.within_succ'.2 (Or.inr ⟨w, hw, hu⟩)))
    simp only [Algorithm.run]
    rw [h1]
    congr 1
    funext w
    by_cases hw : G.Adj w v
    · simp [hw, h2 w hw]
    · simp [hw]

theorem errLe_disjoint {Ω : Type} [Fintype Ω] [Nonempty Ω] {g1 g2 : Ω → Prop}
    (h : ∀ ρ, ¬ (g1 ρ ∧ g2 ρ)) (h1 : ErrLe Ω g1) (h2 : ErrLe Ω g2) : False := by
  classical
  unfold ErrLe at h1 h2
  have hsub : (Finset.univ : Finset Ω) ⊆
      Finset.univ.filter (fun ρ => ¬ g1 ρ) ∪ Finset.univ.filter (fun ρ => ¬ g2 ρ) := by
    intro ρ _
    have := h ρ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 : 0 < Fintype.card Ω := Fintype.card_pos
  rw [Finset.card_univ] at h3
  convert_to False using 0
  omega

theorem errLe_mono {Ω : Type} [Fintype Ω] {g1 g2 : Ω → Prop} (h : ∀ ρ, g1 ρ → g2 ρ)
    (h1 : ErrLe Ω g1) : ErrLe Ω g2 := by
  classical
  unfold ErrLe at *
  refine le_trans ?_ h1
  exact Nat.mul_le_mul_left 3 (Finset.card_le_card (fun ρ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun hn hg => hn (h ρ hg)))

open Classical in
/-- weights `1` on `S`, `W` elsewhere -/
noncomputable def wS (S : Set (Sym2 V)) (W : ℕ) : Sym2 V → ℕ := fun e => if e ∈ S then 1 else W

theorem wS_val (S : Set (Sym2 V)) (W : ℕ) (e : Sym2 V) : wS S W e = 1 ∨ wS S W e = W := by
  unfold wS; split_ifs <;> simp

theorem sep1 (G : SimpleGraph V) (S : Set (Sym2 V)) (W : ℕ) (α : ℝ) (hα : 0 ≤ α) (g : ℕ)
    (hc : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ e ∈ c.edges, e ∈ S)
    (hok : ApxOK G (wS S W) α g) : (g : ℝ) ≤ α * Fintype.card V := by
  obtain ⟨u, c, hc, hS⟩ := hc
  have h1 := hok.2 u c hc
  have hw : walkWeight (wS S W) c = c.length := by
    unfold walkWeight
    have : c.edges.map (wS S W) = c.edges.map (fun _ => 1) :=
      List.map_congr_left (fun e he => by simp [wS, hS e he])
    rw [this]; simp [Walk.length_edges]
  have hlen : c.length ≤ Fintype.card V := by
    have hnd := hc.support_nodup
    have := hnd.length_le_card
    simpa using this
  rw [hw] at h1
  calc (g : ℝ) ≤ α * c.length := h1
    _ ≤ α * Fintype.card V := by
      apply mul_le_mul_of_nonneg_left _ hα; exact_mod_cast hlen

theorem sep2 (G : SimpleGraph V) (S : Set (Sym2 V)) (α : ℝ) (g : ℕ)
    (hall : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ e ∈ c.edges, e ∉ S)
    (hok : ApxOK G (wS S (⌈α * Fintype.card V⌉₊ + 1)) α g) :
    α * Fintype.card V < g := by
  obtain ⟨u, c, hc, hle⟩ := hok.1
  obtain ⟨e, he, heS⟩ := hall u c hc
  have h1 : wS S (⌈α * Fintype.card V⌉₊ + 1) e = ⌈α * Fintype.card V⌉₊ + 1 := by simp [wS, heS]
  have h2 : (⌈α * Fintype.card V⌉₊ + 1) ≤ walkWeight (wS S (⌈α * Fintype.card V⌉₊ + 1)) c := by
    unfold walkWeight
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := wS S (⌈α * Fintype.card V⌉₊ + 1)) he)
    rwa [h1] at this
  have h3 : (⌈α * Fintype.card V⌉₊ + 1 : ℕ) ≤ g := h2.trans hle
  have h4 := Nat.le_ceil (α * Fintype.card V)
  have h5 : ((⌈α * Fintype.card V⌉₊ + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast h3
  push_cast at h5
  linarith



/-- The graph whose edges are the edges of a path is acyclic. -/
theorem pathGraph_acyclic {G : SimpleGraph V} : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
    (SimpleGraph.fromEdgeSet {e | e ∈ p.edges}).IsAcyclic
  | _, _, .nil, _ => by
    simp
  | a, _, .cons (v := c) h q, hp => by
    rw [Walk.cons_isPath_iff] at hp
    have ih := pathGraph_acyclic q hp.1
    have heq : (SimpleGraph.fromEdgeSet {e | e ∈ (Walk.cons h q).edges}) =
        SimpleGraph.fromEdgeSet {e | e ∈ q.edges} ⊔ SimpleGraph.edge a c := by
      ext x y
      simp only [Walk.edges_cons, List.mem_cons, fromEdgeSet_adj, Set.mem_setOf_eq, sup_adj,
        edge_adj, Sym2.eq_iff]
      tauto
    rw [heq, isAcyclic_sup_fromEdgeSet_iff]
    refine ⟨ih, fun hr => ?_⟩
    left
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hh _ =>
      exfalso
      rw [fromEdgeSet_adj] at hh
      exact hp.2 (Walk.fst_mem_support_of_mem_edges q hh.1)

theorem no_cycle_in_path {G H : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath) {u : V}
    (c : H.Walk u u) (hc : c.IsCycle) (h : ∀ e ∈ c.edges, e ∈ p.edges) : False := by
  have hac := pathGraph_acyclic p hp
  have hmem : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet {e | e ∈ p.edges}).edgeSet := by
    intro e he
    have h1 := h e he
    have h2 : e ∉ Sym2.diagSet := by
      have := c.edges_subset_edgeSet he
      exact H.not_isDiag_of_mem_edgeSet this
    rw [edgeSet_fromEdgeSet]
    exact ⟨h1, h2⟩
  exact (isAcyclic_iff_forall_not_isCycle.1 hac) (c.transfer _ hmem) (hc.transfer hmem)

theorem cycle_of_not_acyclic_le {G H : SimpleGraph V} (hle : H ≤ G) (h : ¬ H.IsAcyclic) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ e ∈ c.edges, e ∈ H.edgeSet := by
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.1 h
  refine ⟨u, c.mapLe hle, hc.mapLe hle, ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  exact fun e he => c.edges_subset_edgeSet he

theorem cycle_leaves_of_acyclic {G H : SimpleGraph V} (h : H.IsAcyclic) :
    ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ e ∈ c.edges, e ∉ H.edgeSet := by
  intro u c hc
  by_contra hcon
  push_neg at hcon
  exact (isAcyclic_iff_forall_not_isCycle.1 h) (c.transfer H hcon) (hc.transfer hcon)

theorem diameter_term' (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (B : ℕ) (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    G.diam ≤ 2 * T + 2 := by
  classical
  by_contra hD
  push_neg at hD
  obtain ⟨u, C, hC⟩ := not_isAcyclic_iff_exists_isCycle.1 hcyc
  cases C with
  | nil => exact absurd hC (by simp)
  | @cons _ v _ h p =>
    rw [Walk.cons_isCycle_iff] at hC
    set W := ⌈α * Fintype.card V⌉₊ + 1 with hW
    set S2 : Set (Sym2 V) := {e | e ∈ p.edges} with hS2
    set S1 : Set (Sym2 V) := insert s(u, v) S2 with hS1
    -- far vertex
    haveI : Nonempty V := hconn.nonempty
    obtain ⟨p0, q0, hpq⟩ := G.exists_dist_eq_diam
    have htri := hconn.dist_triangle (u := p0) (v := u) (w := q0)
    have hz : ∃ z, T + 2 ≤ G.dist u z := by
      by_contra hno
      push_neg at hno
      have h1 := hno p0
      have h2 := hno q0
      have e1 := G.dist_comm (u := p0) (v := u)
      omega
    obtain ⟨z, hz⟩ := hz
    have huv : G.dist u v = 1 := G.dist_eq_one_iff_adj.2 h
    have hz2 : T + 1 ≤ G.dist v z := by
      have := hconn.dist_triangle (u := u) (v := v) (w := z)
      omega
    have hnear : ∀ x, LocalGather.Within G T x z → x ≠ u ∧ x ≠ v := by
      intro x ⟨q, hq⟩
      have hd : G.dist x z ≤ T := (SimpleGraph.dist_le q).trans hq
      constructor
      · rintro rfl; omega
      · rintro rfl; omega
    have hw : ∀ x, x ≠ u → x ≠ v → wInput G (wS S1 W) x = wInput G (wS S2 W) x := by
      intro x hxu hxv
      funext y
      unfold wInput
      split_ifs with hxy
      · have : s(x, y) ≠ s(u, v) := by
          intro he
          rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxu h1
          · exact hxv h1
        simp [wS, hS1, this]
      · rfl
    have hstate : ∀ ρ : Ω, A.run G (fun x => (wInput G (wS S1 W) x, ρ)) T z =
        A.run G (fun x => (wInput G (wS S2 W) x, ρ)) T z := by
      intro ρ
      apply run_local
      intro x hx
      obtain ⟨h1, h2⟩ := hnear x hx
      simp [hw x h1 h2]
    have h1 := hA (wS S1 W) (wS_val S1 W)
    have h2 := hA (wS S2 W) (wS_val S2 W)
    refine errLe_disjoint (g1 := fun ρ => ∀ v', ApxOK G (wS S1 W) α
        (est v' (A.run G (fun u => (wInput G (wS S1 W) u, ρ)) T v')))
      (g2 := fun ρ => ∀ v', ApxOK G (wS S2 W) α
        (est v' (A.run G (fun u => (wInput G (wS S2 W) u, ρ)) T v'))) ?_ h1 h2
    rintro ρ ⟨g1, g2⟩
    have hcy : ∃ (u' : V) (c : G.Walk u' u'), c.IsCycle ∧ ∀ e ∈ c.edges, e ∈ S1 :=
      ⟨u, Walk.cons h p, (Walk.cons_isCycle_iff p h).2 hC, by
        intro e he
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ he⟩
    have a1 := sep1 G S1 W α (by linarith) _ hcy (g1 z)
    have a2 := sep2 G S2 α _ (by
      intro u' c hc
      by_contra hno
      push_neg at hno
      exact no_cycle_in_path p hC.1 c hc hno) (g2 z)
    rw [← hstate ρ] at a2
    linarith



namespace DisjGadget
variable {G : SimpleGraph V} {ι : Type} (Γ : DisjGadget G ι)

/-- The second vertex of the path `p i`. -/
def a (i : ι) : V := (Γ.p i).getVert 1
/-- The second-to-last vertex of the path `p i`. -/
def b (i : ι) : V := (Γ.p i).getVert ((Γ.p i).length - 1)

/-- The edges of the paths without the first and the last edge. -/
def interior : Set (Sym2 V) :=
  {e | ∃ i k, 1 ≤ k ∧ k + 2 ≤ (Γ.p i).length ∧
    e = s((Γ.p i).getVert k, (Γ.p i).getVert (k + 1))}

/-- The forest of the gadget: the tree and the interior edges of the paths. -/
def Bg : SimpleGraph V := Γ.T ⊔ SimpleGraph.fromEdgeSet Γ.interior

variable {Γ}

theorem s_inj : Function.Injective Γ.s := by
  intro i j hij
  by_contra hne
  have h1 : Γ.s i ∈ (Γ.p i).support := Walk.start_mem_support _
  have h2 : Γ.s j ∈ (Γ.p j).support := Walk.start_mem_support _
  exact Γ.vdisj i j hne h1 (by rw [hij]; exact h2)

theorem t_inj : Function.Injective Γ.t := by
  intro i j hij
  by_contra hne
  have h1 : Γ.t i ∈ (Γ.p i).support := Walk.end_mem_support _
  have h2 : Γ.t j ∈ (Γ.p j).support := Walk.end_mem_support _
  exact Γ.vdisj i j hne h1 (by rw [hij]; exact h2)

theorem getVert_ne_s (i : ι) {k : ℕ} (hk : 0 < k) (hk' : k ≤ (Γ.p i).length) :
    (Γ.p i).getVert k ≠ Γ.s i := by
  intro h
  have := (Γ.isPath i).getVert_injOn (by simp : 0 ≤ (Γ.p i).length) hk' (by simpa using h.symm)
  omega

theorem getVert_ne_t (i : ι) {k : ℕ} (hk : k < (Γ.p i).length) :
    (Γ.p i).getVert k ≠ Γ.t i := by
  intro h
  have := (Γ.isPath i).getVert_injOn (Set.mem_setOf.2 (le_of_lt hk)) (Set.mem_setOf.2 le_rfl)
    (h.trans (Walk.getVert_length _).symm)
  omega

theorem s_ne_t (i j : ι) : Γ.s i ≠ Γ.t j := by
  by_cases hij : i = j
  · subst hij
    have := getVert_ne_t (Γ := Γ) i (k := 0) (by have := Γ.three_le i; omega)
    simpa using this
  · intro h
    have h1 : Γ.s i ∈ (Γ.p i).support := Walk.start_mem_support _
    have h2 : Γ.t j ∈ (Γ.p j).support := Walk.end_mem_support _
    exact Γ.vdisj i j hij h1 (by rw [h]; exact h2)

theorem s_mem_Tv (i : ι) : Γ.s i ∈ Γ.Tv := (Γ.meet i _ (Walk.start_mem_support _)).2 (Or.inl rfl)
theorem t_mem_Tv (i : ι) : Γ.t i ∈ Γ.Tv := (Γ.meet i _ (Walk.end_mem_support _)).2 (Or.inr rfl)

/-- A vertex of the path `p i` that is neither endpoint. -/
def IntV (i : ι) (x : V) : Prop :=
  ∃ k, 1 ≤ k ∧ k + 1 ≤ (Γ.p i).length ∧ x = (Γ.p i).getVert k

theorem IntV.mem_support {i : ι} {x : V} (h : IntV (Γ := Γ) i x) : x ∈ (Γ.p i).support := by
  obtain ⟨k, hk, hk', rfl⟩ := h
  exact Walk.getVert_mem_support _ _

theorem IntV.not_mem_Tv {i : ι} {x : V} (h : IntV (Γ := Γ) i x) : x ∉ Γ.Tv := by
  intro hx
  have hs := h.mem_support
  obtain ⟨k, hk, hk', rfl⟩ := h
  rcases (Γ.meet i _ hs).1 hx with h1 | h1
  · exact getVert_ne_s i (by omega) (by omega) h1
  · exact getVert_ne_t i (by omega) h1

open Classical in
/-- Colour of a vertex: `none` on the tree vertices, `some i` on the path `p i` otherwise. -/
noncomputable def col (Γ : DisjGadget G ι) (v : V) : Option ι :=
  if v ∈ Γ.Tv then none else if h : ∃ i, v ∈ (Γ.p i).support then some h.choose else none

theorem col_of_Tv {v : V} (h : v ∈ Γ.Tv) : Γ.col v = none := by
  unfold col; simp [h]

theorem col_of_IntV {i : ι} {v : V} (h : IntV (Γ := Γ) i v) : Γ.col v = some i := by
  classical
  have hs := h.mem_support
  have hn := h.not_mem_Tv
  have hex : ∃ j, v ∈ (Γ.p j).support := ⟨i, hs⟩
  unfold col
  rw [if_neg hn, dif_pos hex]
  congr 1
  by_contra hne
  exact Γ.vdisj _ _ hne hex.choose_spec hs

theorem interior_cases {u v : V} (h : s(u, v) ∈ Γ.interior) :
    ∃ i, s(u, v) ∈ (Γ.p i).edges ∧ IntV (Γ := Γ) i u ∧ IntV (Γ := Γ) i v := by
  obtain ⟨i, k, hk, hk2, he⟩ := h
  refine ⟨i, ?_, ?_⟩
  · rw [he]
    exact (Walk.mk_mem_edges_iff_exists _).2 ⟨k, by omega, rfl⟩
  · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨k, hk, by omega, rfl⟩, ⟨k + 1, by omega, by omega, rfl⟩⟩
    · exact ⟨⟨k + 1, by omega, by omega, rfl⟩, ⟨k, hk, by omega, rfl⟩⟩

theorem Bg_adj_cases {u v : V} (h : (Bg Γ).Adj u v) :
    Γ.T.Adj u v ∨ ∃ i, s(u, v) ∈ (Γ.p i).edges ∧ IntV (Γ := Γ) i u ∧ IntV (Γ := Γ) i v := by
  simp only [Bg, sup_adj, fromEdgeSet_adj] at h
  rcases h with h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (interior_cases h)

theorem col_Bg {u v : V} (h : (Bg Γ).Adj u v) : Γ.col u = Γ.col v := by
  rcases Bg_adj_cases h with h | ⟨i, _, h1, h2⟩
  · rw [col_of_Tv (Γ.T_sub _ _ h), col_of_Tv (Γ.T_sub _ _ h.symm)]
  · rw [col_of_IntV h1, col_of_IntV h2]

theorem col_const {u v : V} (h : (Bg Γ).Reachable u v) : Γ.col u = Γ.col v :=
  CycleGadget.reach_const Γ.col (fun _ _ h => col_Bg h) h

theorem Bg_acyclic : (Bg Γ).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  have hcol : ∀ x ∈ c.support, Γ.col x = Γ.col u := by
    intro x hx
    exact col_const ((c.takeUntil x hx).reachable.symm)
  cases hcu : Γ.col u with
  | none =>
    have hmem : ∀ e ∈ c.edges, e ∈ Γ.T.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxs := c.fst_mem_support_of_mem_edges he
        have hadj := c.adj_of_mem_edges he
        rcases Bg_adj_cases hadj with h | ⟨i, _, h1, _⟩
        · exact h
        · have := hcol x hxs
          rw [col_of_IntV h1, hcu] at this
          cases this
    exact (isAcyclic_iff_forall_not_isCycle.1 Γ.T_acyc) (c.transfer Γ.T hmem) (hc.transfer hmem)
  | some i =>
    have hmem : ∀ e ∈ c.edges, e ∈ (Γ.p i).edges := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxs := c.fst_mem_support_of_mem_edges he
        have hadj := c.adj_of_mem_edges he
        rcases Bg_adj_cases hadj with h | ⟨j, hj, h1, _⟩
        · have := hcol x hxs
          rw [col_of_Tv (Γ.T_sub _ _ h), hcu] at this
          cases this
        · have := hcol x hxs
          rw [col_of_IntV h1, hcu] at this
          have hji : j = i := Option.some.inj this
          subst hji; exact hj
    exact no_cycle_in_path (Γ.p i) (Γ.isPath i) c hc hmem

theorem Bg_le : Bg Γ ≤ G := by
  intro u v h
  rcases Bg_adj_cases h with h | ⟨i, hi, _, _⟩
  · exact Γ.T_le h
  · exact (Γ.p i).adj_of_mem_edges hi

theorem len_pos (i : ι) : 0 < (Γ.p i).length := by have := Γ.three_le i; omega

theorem adj_sa (i : ι) : G.Adj (Γ.s i) (a Γ i) := by
  have := (Γ.p i).adj_getVert_succ (i := 0) (len_pos i)
  simpa [a] using this

theorem adj_bt (i : ι) : G.Adj (b Γ i) (Γ.t i) := by
  have h3 := Γ.three_le i
  have := (Γ.p i).adj_getVert_succ (i := (Γ.p i).length - 1) (by omega)
  have e : (Γ.p i).length - 1 + 1 = (Γ.p i).length := by omega
  rw [e, Walk.getVert_length] at this
  exact this

theorem a_intV (i : ι) : IntV (Γ := Γ) i (a Γ i) := ⟨1, le_refl _, by have := Γ.three_le i; omega, rfl⟩
theorem b_intV (i : ι) : IntV (Γ := Γ) i (b Γ i) :=
  ⟨(Γ.p i).length - 1, by have := Γ.three_le i; omega, by have := Γ.three_le i; omega, rfl⟩

theorem reach_ab (i : ι) : (Bg Γ).Reachable (a Γ i) (b Γ i) := by
  have h3 := Γ.three_le i
  have key : ∀ m, 1 ≤ m → m + 1 ≤ (Γ.p i).length →
      (Bg Γ).Reachable ((Γ.p i).getVert 1) ((Γ.p i).getVert m) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm hm2
      by_cases hm0 : m = 0
      · subst hm0; exact Reachable.refl _
      · refine (ih (by omega) (by omega)).trans (Adj.reachable ?_)
        have hadj := (Γ.p i).adj_getVert_succ (i := m) (by omega)
        simp only [Bg, sup_adj, fromEdgeSet_adj]
        exact Or.inr ⟨⟨i, m, by omega, by omega, rfl⟩, hadj.ne⟩
  exact key _ (by omega) (by omega)

/-- The hypotheses of the cycle gadget theorem. -/
theorem hyp (i₀ : ι) : CycleGadget.Hyp (Bg Γ) (Γ.s i₀) Γ.s Γ.t (a Γ) (b Γ) where
  acyc := Bg_acyclic
  rs i := (Γ.T_conn _ (s_mem_Tv i₀) _ (s_mem_Tv i)).mono (le_sup_left : Γ.T ≤ Bg Γ)
  rt i := (Γ.T_conn _ (s_mem_Tv i₀) _ (t_mem_Tv i)).mono (le_sup_left : Γ.T ≤ Bg Γ)
  ab := reach_ab
  ra i h := by
    have := col_const h
    rw [col_of_Tv (s_mem_Tv i₀), col_of_IntV (a_intV i)] at this
    cases this
  aa i j hij h := by
    have := col_const h
    rw [col_of_IntV (a_intV i), col_of_IntV (a_intV j)] at this
    exact hij (Option.some.inj this)
  st i := s_ne_t i i
end DisjGadget



namespace DisjGadget
variable {G : SimpleGraph V} {ι : Type} [Fintype ι] (Γ : DisjGadget G ι)

/-- `v` is the second vertex of the path starting at `u`. -/
def xe (u v : V) : Prop := ∃ i, Γ.s i = u ∧ a Γ i = v
/-- `v` is the second-to-last vertex of the path ending at `u`. -/
def ye (u v : V) : Prop := ∃ i, Γ.t i = u ∧ b Γ i = v

open Classical in
/-- The bit that `u` sends to `v`. -/
noncomputable def bitOf (u v : V) (bb : Bool × Bool) : Bool :=
  if Γ.xe u v then bb.1 else if Γ.ye u v then bb.2 else false

variable {Γ}

theorem bitOf_input (x y : ι → Bool) (u v : V) :
    bitOf Γ u v (bitInput Γ.s Γ.t x y u) = true ↔
      (∃ i, x i = true ∧ Γ.s i = u ∧ a Γ i = v) ∨ (∃ i, y i = true ∧ Γ.t i = u ∧ b Γ i = v) := by
  classical
  unfold bitOf
  by_cases hx : Γ.xe u v
  · obtain ⟨i0, hs, ha⟩ := hx
    have hx' : Γ.xe u v := ⟨i0, hs, ha⟩
    rw [if_pos hx']
    simp only [bitInput, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hxj⟩
      left
      have : j = i0 := s_inj (hj.trans hs.symm)
      subst this
      exact ⟨j, hxj, hj, ha⟩
    · rintro (⟨j, hxj, hj, _⟩ | ⟨j, _, hj, _⟩)
      · exact ⟨j, hj, hxj⟩
      · exact absurd (hs.trans hj.symm) (s_ne_t _ _)
  · by_cases hy : Γ.ye u v
    · obtain ⟨i0, hs, ha⟩ := hy
      have hy' : Γ.ye u v := ⟨i0, hs, ha⟩
      rw [if_neg hx, if_pos hy']
      simp only [bitInput, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hxj⟩
        right
        have : j = i0 := t_inj (hj.trans hs.symm)
        subst this
        exact ⟨j, hxj, hj, ha⟩
      · rintro (⟨j, _, hj, hja⟩ | ⟨j, hxj, hj, _⟩)
        · exact absurd ⟨j, hj, hja⟩ hx
        · exact ⟨j, hj, hxj⟩
    · rw [if_neg hx, if_neg hy]
      simp only [Bool.false_eq_true, false_iff]
      rintro (⟨j, _, hj, hja⟩ | ⟨j, _, hj, hja⟩)
      · exact hx ⟨j, hj, hja⟩
      · exact hy ⟨j, hj, hja⟩

theorem gadget_adj (x y : ι → Bool) (u v : V) :
    (CycleGadget.gadget (Bg Γ) Γ.s Γ.t (a Γ) (b Γ) x y Finset.univ).Adj u v ↔
      (Bg Γ).Adj u v ∨ (∃ i, x i = true ∧ ((u = Γ.s i ∧ v = a Γ i) ∨ (u = a Γ i ∧ v = Γ.s i))) ∨
        (∃ i, y i = true ∧ ((u = Γ.t i ∧ v = b Γ i) ∨ (u = b Γ i ∧ v = Γ.t i))) := by
  simp only [CycleGadget.gadget, CycleGadget.piece, sup_adj, iSup_adj, Finset.mem_univ,
    iSup_pos]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h
    · right
      rcases h with h | h
      · by_cases hx : x i = true
        · left
          simp only [hx, if_true, edge_adj] at h
          exact ⟨i, hx, h.1⟩
        · simp [hx] at h
      · by_cases hy : y i = true
        · right
          simp only [hy, if_true, edge_adj] at h
          exact ⟨i, hy, h.1⟩
        · simp [hy] at h
  · rintro (h | ⟨i, hx, h⟩ | ⟨i, hy, h⟩)
    · exact Or.inl h
    · right
      refine ⟨i, Or.inl ?_⟩
      simp only [hx, if_true, edge_adj]
      refine ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (adj_sa i).ne
      · exact (adj_sa i).ne.symm
    · right
      refine ⟨i, Or.inr ?_⟩
      simp only [hy, if_true, edge_adj]
      refine ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (adj_bt i).ne.symm
      · exact (adj_bt i).ne

theorem gadget_adj_iff (x y : ι → Bool) (u v : V) :
    (CycleGadget.gadget (Bg Γ) Γ.s Γ.t (a Γ) (b Γ) x y Finset.univ).Adj u v ↔
      (Bg Γ).Adj u v ∨ bitOf Γ u v (bitInput Γ.s Γ.t x y u) = true ∨
        bitOf Γ v u (bitInput Γ.s Γ.t x y v) = true := by
  rw [gadget_adj, bitOf_input, bitOf_input]
  constructor
  · rintro (h | ⟨i, hx, h | h⟩ | ⟨i, hy, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl ⟨i, hx, h.1.symm, h.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hx, h.2.symm, h.1.symm⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨i, hy, h.1.symm, h.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hy, h.2.symm, h.1.symm⟩))
  · rintro (h | (⟨i, hx, h1, h2⟩ | ⟨i, hy, h1, h2⟩) | (⟨i, hx, h1, h2⟩ | ⟨i, hy, h1, h2⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hx, Or.inl ⟨h1.symm, h2.symm⟩⟩)
    · exact Or.inr (Or.inr ⟨i, hy, Or.inl ⟨h1.symm, h2.symm⟩⟩)
    · exact Or.inr (Or.inl ⟨i, hx, Or.inr ⟨h2.symm, h1.symm⟩⟩)
    · exact Or.inr (Or.inr ⟨i, hy, Or.inr ⟨h2.symm, h1.symm⟩⟩)

theorem gadget_le (x y : ι → Bool) :
    CycleGadget.gadget (Bg Γ) Γ.s Γ.t (a Γ) (b Γ) x y Finset.univ ≤ G := by
  intro u v h
  rw [gadget_adj] at h
  rcases h with h | ⟨i, _, h | h⟩ | ⟨i, _, h | h⟩
  · exact Bg_le h
  · rw [h.1, h.2]; exact adj_sa i
  · rw [h.1, h.2]; exact (adj_sa i).symm
  · rw [h.1, h.2]; exact (adj_bt i).symm
  · rw [h.1, h.2]; exact adj_bt i

end DisjGadget



theorem run_with_out {I σ : Type} {B : ℕ} (A : Algorithm V I σ B) (o : V → σ → Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → I) :
    ∀ t v, ({ A with out := o } : Algorithm V I σ B).run G inp t v = A.run G inp t v
  | 0, v => rfl
  | t + 1, v => by
    simp only [Algorithm.run]
    rw [run_with_out A o G inp t v]
    congr 1
    funext w
    by_cases hw : G.Adj w v
    · simp [hw, run_with_out A o G inp t w]
    · simp [hw]

namespace DisjGadget
variable {G : SimpleGraph V} {ι : Type} [Fintype ι] (Γ : DisjGadget G ι)

/-- First round of the disjointness algorithm: the endpoints send their bit to the neighbour on
the path. -/
noncomputable def A0 (B : ℕ) (Ω : Type) :
    Algorithm V ((Bool × Bool) × Ω) (((Bool × Bool) × Ω) × (V → Option (Msg B))) B where
  init _ i := (i, fun _ => none)
  send u st v := fun _ => bitOf Γ u v st.1.1
  step _ st m := (st.1, m)
  out _ _ := true

open Classical in
/-- The weights of the incident edges computed from the state after round one. -/
noncomputable def gW [DecidableRel G.Adj] (B : ℕ) (hB : 1 ≤ B) (Ω : Type) (W : ℕ) (v : V)
    (st : ((Bool × Bool) × Ω) × (V → Option (Msg B))) : (V → ℕ) × Ω :=
  (fun u => if G.Adj v u then
      (if (Bg Γ).Adj v u ∨ bitOf Γ v u st.1.1 = true ∨
          (∃ m, st.2 u = some m ∧ m ⟨0, hB⟩ = true) then 1 else W) else 0, st.1.2)

variable {Γ}

theorem gW_run [DecidableRel G.Adj] (B : ℕ) (hB : 1 ≤ B) (Ω : Type) (W : ℕ) (x y : ι → Bool)
    (ρ : Ω) (v : V) :
    gW Γ B hB Ω W v ((A0 Γ B Ω).run G (fun u => (bitInput Γ.s Γ.t x y u, ρ)) 1 v) =
      (wInput G (wS (CycleGadget.gadget (Bg Γ) Γ.s Γ.t (a Γ) (b Γ) x y Finset.univ).edgeSet W) v,
        ρ) := by
  classical
  simp only [Algorithm.run, A0, gW]
  refine Prod.ext ?_ rfl
  funext u
  simp only [wInput]
  by_cases hadj : G.Adj v u
  · simp only [hadj, if_true, wS, mem_edgeSet, gadget_adj_iff]
    have : (∃ m, (if G.Adj u v then some (fun _ : Fin B => bitOf Γ u v (bitInput Γ.s Γ.t x y u))
        else none) = some m ∧ m ⟨0, hB⟩ = true) ↔ bitOf Γ u v (bitInput Γ.s Γ.t x y u) = true := by
      rw [if_pos hadj.symm]; simp
    simp only [this]
  · simp [hadj]

end DisjGadget


/-- The algorithm that does nothing and always outputs `true`. -/
def trivAlg (B : ℕ) : Algorithm V ((Bool × Bool) × Unit) Unit B :=
  ⟨fun _ _ => (), fun _ _ _ _ => false, fun _ _ _ => (), fun _ _ => true⟩

theorem disj_empty_lb {ι : Type} [Fintype ι] [IsEmpty ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : ι → V) (B : ℕ) (L : ℝ) (hL : DisjLowerBound G s t B L) : L ≤ 0 := by
  have h := hL Unit Unit (trivAlg B) 0 (fun x y => by
    have hd : disj x y = true := by simp [disj]
    have hgood : ∀ ρ : Unit, ∀ v, (trivAlg (V := V) B).out v
        ((trivAlg (V := V) B).run G (fun u => (bitInput s t x y u, ρ)) 0 v) = disj x y := by
      intro ρ v; simp [trivAlg, hd]
    unfold ErrLe
    simp [hgood])
  simpa using h


theorem gadget_term' {ι : Type} [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : DisjGadget G ι) (B : ℕ) (hB : 1 ≤ B) (L : ℝ) (hL : DisjLowerBound G Γ.s Γ.t B L)
    (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    L ≤ (T : ℝ) + 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have := disj_empty_lb G Γ.s Γ.t B L hL
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  set W := ⌈α * Fintype.card V⌉₊ + 1 with hW
  let A₁ : Algorithm V ((V → ℕ) × Ω) σ B :=
    { A with out := fun v s => decide (¬ ((est v s : ℕ) : ℝ) ≤ α * Fintype.card V) }
  have key := hL Ω _ (CongestTools.seq (DisjGadget.A0 Γ B Ω) 1 (DisjGadget.gW Γ B hB Ω W) A₁)
    (1 + T) (by
      intro x y
      set H := CycleGadget.gadget (DisjGadget.Bg Γ) Γ.s Γ.t (DisjGadget.a Γ) (DisjGadget.b Γ) x y
        Finset.univ with hH
      refine errLe_mono (fun ρ hρ => ?_) (hA (wS H.edgeSet W) (wS_val _ _))
      intro v
      rw [CongestTools.seq_out]
      have hfun : (fun u => DisjGadget.gW Γ B hB Ω W u
          ((DisjGadget.A0 Γ B Ω).run G (fun u => (bitInput Γ.s Γ.t x y u, ρ)) 1 u)) =
          fun u => (wInput G (wS H.edgeSet W) u, ρ) := by
        funext u; exact DisjGadget.gW_run B hB Ω W x y ρ u
      rw [hfun]
      show decide (¬ ((est v ((A₁.run G (fun u => (wInput G (wS H.edgeSet W) u, ρ)) T v)) : ℕ) : ℝ) ≤ _) = _
      have hr : A₁.run G (fun u => (wInput G (wS H.edgeSet W) u, ρ)) T v =
          A.run G (fun u => (wInput G (wS H.edgeSet W) u, ρ)) T v := run_with_out A _ G _ T v
      rw [hr]
      have hiff := CycleGadget.gadget_acyclic_iff (DisjGadget.hyp (Γ := Γ) i₀) x y
      by_cases hac : H.IsAcyclic
      · have h1 := sep2 G H.edgeSet α _ (cycle_leaves_of_acyclic hac) (hρ v)
        have h2 : disj x y = true := by
          simp only [disj, decide_eq_true_eq]
          exact hiff.1 hac
        rw [h2]
        simp only [decide_eq_true_eq]
        linarith
      · have h1 := sep1 G H.edgeSet W α (by linarith) _
          (cycle_of_not_acyclic_le (DisjGadget.gadget_le (Γ := Γ) x y) hac) (hρ v)
        have h2 : disj x y = false := by
          simp only [disj, decide_eq_false_iff_not]
          exact fun h => hac (hiff.2 h)
        rw [h2]
        simp only [decide_eq_false_iff_not, not_not]
        exact h1)
  have : ((1 + T : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
  rw [this] at key
  exact key




theorem mwc' (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (B : ℕ) (hB : 1 ≤ B) (κ₁ κ₂ sq : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂)
    (h25 : HWZLemma25 G B κ₁) (h42 : HWZLemma42 G sq κ₂)
    (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    sq ≤ κ₂ * (κ₁ * (T + 1) + 2 * T + 2) := by
  have hD := diameter_term' G hconn hcyc B α hα A est T hA
  have hD' : (G.diam : ℝ) ≤ 2 * T + 2 := by exact_mod_cast hD
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  obtain ⟨β, hβ, hsq⟩ := h42
  have hβ' : (β : ℝ) ≤ κ₁ * (T + 1) := by
    rcases hβ with rfl | ⟨ι, hfin, hne, Γ, ℓ, hmc⟩
    · simp; positivity
    · have h1 := h25 ι Γ.s Γ.t DisjGadget.s_inj DisjGadget.t_inj ℓ β hmc
      have h2 := gadget_term' G Γ B hB _ h1 α hα A est T hA
      rw [div_le_iff₀ hκ₁] at h2
      linarith
  calc sq ≤ κ₂ * (β + G.diam) := hsq
    _ ≤ κ₂ * (κ₁ * (T + 1) + 2 * T + 2) := by
      apply mul_le_mul_of_nonneg_left _ hκ₂
      linarith


/-! ## Main theorems (our claims) -/

/-- Theorem 1, gadget term: hard weights `1` on `H` and `W = ⌈α n⌉ + 1` elsewhere turn an
`α`-Apx-MWC algorithm into a disjointness algorithm with one extra round, so any disjointness
lower bound `L` on the gadget pairs bounds its rounds. -/
theorem gadget_term {ι : Type} [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Γ : DisjGadget G ι) (B : ℕ) (hB : 1 ≤ B) (L : ℝ) (hL : DisjLowerBound G Γ.s Γ.t B L)
    (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    L ≤ (T : ℝ) + 1 :=
  gadget_term' G Γ B hB L hL α hα A est T hA

/-- Theorem 1, diameter term: on a connected network with a cycle, every `α`-Apx-MWC algorithm
with error at most `1/3` needs at least `D/2 - 1` rounds. -/
theorem diameter_term (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (B : ℕ) (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    G.diam ≤ 2 * T + 2 :=
  diameter_term' G hconn hcyc B α hα A est T hA

/-- Theorem 1: on every connected network with a cycle, every `α`-Apx-MWC algorithm with error at
most `1/3` needs `Ω̃(ShortcutQuality(G))` rounds, with the polylogarithmic factors `κ₁`, `κ₂` of
[2, Lemma 2.5] and [2, Lemma 4.2] explicit. Only weights `1` and `⌈α n⌉ + 1` are used. -/
theorem mwc_universal_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) (B : ℕ) (hB : 1 ≤ B) (κ₁ κ₂ sq : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂)
    (h25 : HWZLemma25 G B κ₁) (h42 : HWZLemma42 G sq κ₂)
    (α : ℝ) (hα : 1 ≤ α) {Ω σ : Type} [Fintype Ω] [Nonempty Ω]
    (A : Algorithm V ((V → ℕ) × Ω) σ B) (est : V → σ → ℕ) (T : ℕ)
    (hA : SolvesApxMWC G A est α (⌈α * Fintype.card V⌉₊ + 1) T) :
    sq ≤ κ₂ * (κ₁ * (T + 1) + 2 * T + 2) :=
  mwc' G hconn hcyc B hB κ₁ κ₂ sq hκ₁ hκ₂ h25 h42 α hα A est T hA

/-! ## Non-vacuity -/

/-- The cycle `0 - 1 - 2 - 3 - 0`. -/
def C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v => v.val = (u.val + 1) % 4

instance : DecidableRel C4.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ (v.val = (u.val + 1) % 4 ∨ u.val = (v.val + 1) % 4)) (by simp [C4])


/-! Non-vacuity of the main theorems on the four-cycle. -/

/-- The four edges of `C4`. -/
theorem C4_edges : C4.edgeFinset = {s(0,1), s(1,2), s(2,3), s(3,0)} := by decide

/-- `C4` has four edges. -/
theorem C4_card : C4.edgeFinset.card = 4 := by decide

/-- `C4` has no triangle. -/
theorem C4_no_tri : ∀ a b c : Fin 4, ¬ (C4.Adj a b ∧ C4.Adj b c ∧ C4.Adj c a) := by decide

/-- `C4` has no closed walk of length three. -/
theorem C4_len3 {u : Fin 4} (c : C4.Walk u u) (h : c.length = 3) : False := by
  cases c with
  | nil => simp at h
  | cons h1 q =>
    cases q with
    | nil => simp at h
    | cons h2 q' =>
      cases q' with
      | nil => simp at h
      | cons h3 q'' =>
        cases q'' with
        | nil => exact C4_no_tri _ _ _ ⟨h1, h2, h3⟩
        | cons h4 q''' => simp at h

/-- Every cycle of `C4` has length four. -/
theorem C4_cycle_len {u : Fin 4} (c : C4.Walk u u) (hc : c.IsCycle) : c.length = 4 := by
  have h3 := hc.three_le_length
  have h4 : c.length ≤ 4 := by
    have := hc.support_nodup
    have h' := this.length_le_card
    simp at h'
    exact h'
  rcases Nat.lt_or_ge c.length 4 with h | h
  · exact (C4_len3 c (by omega)).elim
  · omega

/-- Every cycle of `C4` has weight the total weight of all four edges. -/
theorem C4_cycle_weight (w : Sym2 (Fin 4) → ℕ) {u : Fin 4} (c : C4.Walk u u) (hc : c.IsCycle) :
    walkWeight w c = ∑ e ∈ C4.edgeFinset, w e := by
  have hlen := C4_cycle_len c hc
  have hnd := hc.edges_nodup
  have hsub : c.edges.toFinset ⊆ C4.edgeFinset := by
    intro e he
    simpa using c.edges_subset_edgeSet (List.mem_toFinset.1 he)
  have hcard : c.edges.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]; simpa using hlen
  have heq : c.edges.toFinset = C4.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, C4_card])
  unfold walkWeight
  rw [← List.sum_toFinset w hnd, heq]

/-- The explicit cycle `0 1 2 3 0`. -/
def c4cyc : C4.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 0) (by decide) .nil)))

theorem c4cyc_isCycle : c4cyc.IsCycle := by
  simp [c4cyc, Walk.cons_isCycle_iff]

theorem C4_apxOK_iff (w : Sym2 (Fin 4) → ℕ) (g : ℕ) :
    ApxOK C4 w 1 g ↔ g = ∑ e ∈ C4.edgeFinset, w e := by
  constructor
  · rintro ⟨⟨u, c, hc, hle⟩, h2⟩
    have h3 := h2 0 c4cyc c4cyc_isCycle
    rw [C4_cycle_weight w c hc] at hle
    rw [C4_cycle_weight w c4cyc c4cyc_isCycle] at h3
    have : (g : ℝ) ≤ ((∑ e ∈ C4.edgeFinset, w e : ℕ) : ℝ) := by simpa using h3
    have := Nat.cast_le.1 this
    omega
  · rintro rfl
    refine ⟨⟨0, c4cyc, c4cyc_isCycle, (C4_cycle_weight w _ c4cyc_isCycle).le⟩, ?_⟩
    intro u c hc
    rw [C4_cycle_weight w c hc]; simp

/-- Sum over the edge set of `C4`. -/
theorem C4_sum (w : Sym2 (Fin 4) → ℕ) :
    ∑ e ∈ C4.edgeFinset, w e = w s(0,1) + w s(1,2) + w s(2,3) + w s(3,0) := by
  rw [C4_edges]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- Exact algorithm in one round: each node tells its two neighbours (one bit each) whether its
other incident edge has weight `5`; the weights are in `{1, 5}`, so every node learns all four
edge weights and outputs their sum. -/
def algC : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) ((Fin 4 → ℕ) × ℕ) 1 where
  init _ i := (i.1, 0)
  send v s w := fun _ => decide (s.1 (if w = v + 1 then v + 3 else v + 1) = 5)
  step v s m := (s.1, s.1 (v + 1) + s.1 (v + 3) +
    (m (v + 1)).elim 0 (fun b => if b 0 = true then 5 else 1) +
    (m (v + 3)).elim 0 (fun b => if b 0 = true then 5 else 1))
  out _ _ := true

/-- Output of `algC`: the computed total weight. -/
def estC : Fin 4 → (Fin 4 → ℕ) × ℕ → ℕ := fun _ s => s.2

/-- After one round every node holds the total weight of the four edges. -/
theorem algC_correct (w : Sym2 (Fin 4) → ℕ) (hw : ∀ e, w e = 1 ∨ w e = 5) (v : Fin 4) :
    estC v (algC.run C4 (fun u => (wInput C4 w u, ())) 1 v) = ∑ e ∈ C4.edgeFinset, w e := by
  have h5 : ∀ e, (if w e = 5 then 5 else 1) = w e := by
    intro e; rcases hw e with h | h <;> simp [h]
  rw [C4_sum]
  have a01 : C4.Adj 0 1 := by decide
  have a10 : C4.Adj 1 0 := by decide
  have a12 : C4.Adj 1 2 := by decide
  have a21 : C4.Adj 2 1 := by decide
  have a23 : C4.Adj 2 3 := by decide
  have a32 : C4.Adj 3 2 := by decide
  have a30 : C4.Adj 3 0 := by decide
  have a03 : C4.Adj 0 3 := by decide
  have e10 : s((1:Fin 4), 0) = s(0, 1) := Sym2.eq_swap
  have e21 : s((2:Fin 4), 1) = s(1, 2) := Sym2.eq_swap
  have e32 : s((3:Fin 4), 2) = s(2, 3) := Sym2.eq_swap
  have e03 : s((0:Fin 4), 3) = s(3, 0) := Sym2.eq_swap
  fin_cases v <;> simp [estC, algC, Algorithm.run, wInput, h5, a01, a10, a12, a21, a23, a32, a30, a03,
    e10, e21, e32, e03] <;> ring

/-- The one-round algorithm is exact for all weights in `{1, 5}`, with error `0`. -/
theorem solves_algC : SolvesApxMWC C4 algC estC 1 5 1 := by
  intro w hw
  have hgood : ∀ ρ : Unit, ∀ v, ApxOK C4 w 1
      (estC v (algC.run C4 (fun u => (wInput C4 w u, ρ)) 1 v)) := by
    intro ρ v
    rw [C4_apxOK_iff]
    exact algC_correct w hw v
  simp [ErrLe, hgood]

/-- The gadget with the single path `0 1 2 3` and the tree `{0 3}`. -/
def gamC : DisjGadget C4 Unit where
  s _ := 0
  t _ := 3
  p _ := .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide) .nil))
  isPath _ := by simp [Walk.cons_isPath_iff]
  three_le _ := by simp
  vdisj i j h := absurd (Subsingleton.elim i j) h
  T := fromEdgeSet {s(0,3)}
  T_le := by
    intro u v h
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at h
    obtain ⟨h, _⟩ := h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  Tv := {0, 3}
  T_sub := by
    intro u v h
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at h
    obtain ⟨h, _⟩ := h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  T_conn := by
    have h03 : (fromEdgeSet {s((0:Fin 4), 3)}).Adj 0 3 := by simp
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Reachable.refl _
    · exact h03.reachable
    · exact h03.symm.reachable
    · exact Reachable.refl _
  T_acyc := by
    intro u c hc
    have hnd := hc.edges_nodup
    have hsub : c.edges.toFinset ⊆ {s((0:Fin 4), 3)} := by
      intro e he
      have := c.edges_subset_edgeSet (List.mem_toFinset.1 he)
      simp at this ⊢
      exact this.1
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at h1
    have := hc.three_le_length
    simp at h1
    omega
  meet := by
    intro i v hv
    simp at hv ⊢


/-- A node that cannot distinguish two inputs with different `disj` cannot be correct for both. -/
theorem disj_contra {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type} [Fintype ι] (s t : ι → V) {B : ℕ}
    {Ω σ : Type} [Fintype Ω] [Nonempty Ω] (A : Algorithm V ((Bool × Bool) × Ω) σ B) (T : ℕ)
    (x y1 y2 : ι → Bool) (z : V)
    (hd : Cslib.CommunicationComplexity.Protocol.disj x y1 ≠
      Cslib.CommunicationComplexity.Protocol.disj x y2)
    (hloc : ∀ u, LocalGather.Within G T u z → bitInput s t x y1 u = bitInput s t x y2 u)
    (h1 : ErrLe Ω (fun ρ => ∀ v, A.out v (A.run G (fun u => (bitInput s t x y1 u, ρ)) T v) =
      Cslib.CommunicationComplexity.Protocol.disj x y1))
    (h2 : ErrLe Ω (fun ρ => ∀ v, A.out v (A.run G (fun u => (bitInput s t x y2 u, ρ)) T v) =
      Cslib.CommunicationComplexity.Protocol.disj x y2)) : False := by
  refine errLe_disjoint (fun ρ ⟨g1, g2⟩ => hd ?_) h1 h2
  have := run_local A G (fun u => (bitInput s t x y1 u, ρ)) (fun u => (bitInput s t x y2 u, ρ))
    T z (fun u hu => by simp [hloc u hu])
  rw [← g1 z, ← g2 z, this]

/-- Disjointness on the gadget needs two rounds: after one round the middle node cannot see the
sink. -/
theorem gamC_lb : DisjLowerBound C4 gamC.s gamC.t 1 2 := by
  intro Ω σ _ _ A T h
  by_contra hT
  have hT1 : T ≤ 1 := by
    have : (T : ℝ) < 2 := not_le.1 hT
    have : T < 2 := by exact_mod_cast this
    omega
  refine disj_contra C4 gamC.s gamC.t A T (fun _ => true) (fun _ => false) (fun _ => true) 1
    (by simp [Cslib.CommunicationComplexity.Protocol.disj]) ?_ (h _ _) (h _ _)
  intro u hu
  have hu1 : LocalGather.Within C4 1 u 1 := LocalGather.within_mono hT1 hu
  have hu3 : u ≠ 3 := by
    rintro rfl
    rw [LocalGather.within_succ] at hu1
    rcases hu1 with h | ⟨w, hw, hw0⟩
    · exact absurd h (by decide)
    · rw [LocalGather.within_zero] at hw0
      subst hw0
      exact absurd hw (by decide)
  simp only [bitInput, gamC]
  have h3u : (3 : Fin 4) ≠ u := Ne.symm hu3
  simp [h3u]


/-- `C4` is connected. -/
theorem C4_connected : C4.Connected := by
  have h01 : C4.Reachable 0 1 := Adj.reachable (by decide)
  have h12 : C4.Reachable 1 2 := Adj.reachable (by decide)
  have h03 : C4.Reachable 0 3 := Adj.reachable (by decide)
  have h : ∀ v, C4.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl _
    · exact h01
    · exact h01.trans h12
    · exact h03
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- `C4` contains a cycle. -/
theorem C4_not_acyclic : ¬ C4.IsAcyclic := fun h => h c4cyc c4cyc_isCycle

/-- Two distinct vertices of `C4` are joined by a path with at most two edges. -/
theorem C4_short_path : ∀ a b : Fin 4, a ≠ b → ∃ q : C4.Walk a b, q.IsPath ∧ q.length ≤ 2 := by
  intro a b hab
  by_cases hadj : C4.Adj a b
  · exact ⟨.cons hadj .nil, by simp [Walk.cons_isPath_iff, hab], by simp⟩
  · have key : ∀ a b : Fin 4, a ≠ b → ¬ C4.Adj a b → C4.Adj a (a + 1) ∧ C4.Adj (a + 1) b := by
      decide
    obtain ⟨h1, h2⟩ := key a b hab hadj
    refine ⟨.cons h1 (.cons h2 .nil), ?_, by simp⟩
    have key2 : ∀ a b : Fin 4, a ≠ b → ¬ C4.Adj a b → a ≠ a + 1 ∧ a + 1 ≠ b := by decide
    have := key2 a b hab hadj
    simp [Walk.cons_isPath_iff, hab, this.1, this.2]

/-- Weight of a trail in terms of its length and the total excess of the lengths. -/
theorem C4_trail_weight (ℓ : Sym2 (Fin 4) → ℕ) (hpos : ∀ e ∈ C4.edgeFinset, 1 ≤ ℓ e)
    {a b : Fin 4} (q : C4.Walk a b) (hq : q.IsTrail) :
    walkWeight ℓ q ≤ q.length + ∑ e ∈ C4.edgeFinset, (ℓ e - 1) := by
  have hnd := hq.edges_nodup
  have hmem : ∀ e ∈ q.edges, e ∈ C4.edgeFinset := fun e he => by
    simpa using q.edges_subset_edgeSet he
  have h1 : (q.edges.map ℓ).sum = (q.edges.map (fun e => 1 + (ℓ e - 1))).sum := by
    congr 1
    exact List.map_congr_left (fun e he => by have := hpos e (hmem e he); omega)
  have h2 : (q.edges.map (fun e => 1 + (ℓ e - 1))).sum
      = q.length + (q.edges.map (fun e => ℓ e - 1)).sum := by
    rw [List.sum_map_add]; simp
  have h3 : (q.edges.map (fun e => ℓ e - 1)).sum ≤ ∑ e ∈ C4.edgeFinset, (ℓ e - 1) := by
    rw [← List.sum_toFinset (fun e => ℓ e - 1) hnd]
    exact Finset.sum_le_sum_of_subset (fun e he => hmem e (List.mem_toFinset.1 he))
  unfold walkWeight
  omega

/-- Equal endpoints give a walk of weight zero. -/
theorem walk_eq_weight_zero (ℓ : Sym2 (Fin 4) → ℕ) {a b : Fin 4} (h : a = b) :
    ∃ q : C4.Walk a b, walkWeight ℓ q = 0 := by
  subst h; exact ⟨.nil, rfl⟩

/-- The cited lower bound statement holds on `C4` with `B = 1`, `κ = 3`: the distance `β` of a
moving cut is at most `3`, and no algorithm solves disjointness in `0` rounds. -/
theorem hwz25_C4 : HWZLemma25 C4 1 3 := by
  intro ι _ s t hs ht ℓ β hcut
  obtain ⟨hpos, hcap, hdist⟩ := hcut
  have hι : Nonempty ι := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨i0⟩ := hι
  intro Ω σ _ _ A T h
  rcases Nat.eq_zero_or_pos β with hβ | hβ
  · simp [hβ]
  have hne : ∀ i j, s i ≠ t j := by
    intro i j hij
    obtain ⟨q, hq⟩ := walk_eq_weight_zero ℓ hij
    have := hdist i j q
    omega
  have hcard : Fintype.card ι ≤ 2 := by
    have hdis : Disjoint (Finset.univ.image s) (Finset.univ.image t) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact hne i j hj.symm
    have h1 := Finset.card_le_univ (Finset.univ.image s ∪ Finset.univ.image t)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hs,
      Finset.card_image_of_injective _ ht] at h1
    simp at h1
    omega
  have hβ3 : β ≤ 3 := by
    obtain ⟨q, hqp, hql⟩ := C4_short_path (s i0) (t i0) (hne i0 i0)
    have h1 := C4_trail_weight ℓ hpos q hqp.isTrail
    have h2 := hdist i0 i0 q
    omega
  have hT : 1 ≤ T := by
    by_contra hT0
    have hT0 : T = 0 := by omega
    subst hT0
    have hne' : ∀ i, t i ≠ s i0 := fun i => (hne i0 i).symm
    refine disj_contra C4 s t A 0 (fun _ => true) (fun _ => false) (fun _ => true) (s i0) ?_ ?_
      (h _ _) (h _ _)
    · simp [Cslib.CommunicationComplexity.Protocol.disj]
      exact ⟨i0⟩
    · intro u hu
      rw [LocalGather.within_zero] at hu
      subst hu
      simp [bitInput, hne']
  rw [div_le_iff₀ (by norm_num)]
  have : (β : ℝ) ≤ 3 := by exact_mod_cast hβ3
  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  linarith

/-- The gadget `gamC` has a moving cut with lengths `1` and distance `1`. -/
theorem gamC_cut : IsMovingCut C4 gamC.s gamC.t (fun _ => 1) 1 := by
  refine ⟨fun _ _ => le_rfl, by simp, ?_⟩
  intro i j q
  have hne : gamC.s i ≠ gamC.t j := by simp [gamC]
  have : 0 < q.length := by
    rcases Nat.eq_zero_or_pos q.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) hne
    · exact h
  simp [walkWeight, Walk.length_edges]
  omega

/-- `HWZLemma42` holds on `C4` for the value `sq = 1`, with the gadget of distance `1`; the case
`sq = shortcutQuality C4` is in `MWCShortcutQuality.lean`. -/
theorem hwz42_C4 : HWZLemma42 C4 1 1 := by
  refine ⟨1, Or.inr ⟨Unit, inferInstance, ⟨()⟩, gamC, fun _ => 1, gamC_cut⟩, ?_⟩
  simp


/-- `ApxOK` has content: with all weights `1` on `C4` (so `OPT = 4`), the value `4` is a
`1`-approximation, while `3` and `5` are not. -/
theorem apxOK_content :
    ApxOK C4 (fun _ => 1) 1 4 ∧ ¬ ApxOK C4 (fun _ => 1) 1 3 ∧ ¬ ApxOK C4 (fun _ => 1) 1 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [C4_apxOK_iff, C4_card]

/-- Non-vacuity of `gadget_term`: on `C4` there is a gadget (one path `0 1 2 3`, tree the edge
`0 3`) whose pair needs 2 rounds for disjointness, an exact (`α = 1`, `W = ⌈1 · 4⌉ + 1 = 5`)
algorithm in 1 round exists, and no algorithm works in 0 rounds. -/
theorem gadget_term_nonvacuous :
    ∃ Γ : DisjGadget C4 Unit, DisjLowerBound C4 Γ.s Γ.t 1 2 ∧
      (∃ (σ : Type) (A : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) σ 1) (est : Fin 4 → σ → ℕ),
        SolvesApxMWC C4 A est 1 5 1) ∧
      ∀ (σ : Type) (A : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) σ 1) (est : Fin 4 → σ → ℕ),
        ¬ SolvesApxMWC C4 A est 1 5 0 := by
  refine ⟨gamC, gamC_lb, ⟨_, algC, estC, solves_algC⟩, ?_⟩
  intro σ A est hA
  have h5 : ⌈(1 : ℝ) * Fintype.card (Fin 4)⌉₊ + 1 = 5 := by simp
  have hA' : SolvesApxMWC C4 A est 1 (⌈(1 : ℝ) * Fintype.card (Fin 4)⌉₊ + 1) 0 := by
    rw [h5]; exact hA
  have := gadget_term (ι := Unit) C4 gamC 1 le_rfl 2 gamC_lb 1 le_rfl A est 0 hA'
  norm_num at this

/-- Non-vacuity of `diameter_term`: its hypotheses hold together on `C4`. -/
theorem diameter_term_nonvacuous :
    C4.Connected ∧ ¬ C4.IsAcyclic ∧
      ∃ (σ : Type) (A : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) σ 1) (est : Fin 4 → σ → ℕ),
        SolvesApxMWC C4 A est 1 5 1 :=
  ⟨C4_connected, C4_not_acyclic, _, algC, estC, solves_algC⟩

/-- Non-vacuity of `mwc_universal_lower_bound`: all its hypotheses, including both cited ones,
hold together on `C4` with `B = 1`, `κ₁ = 3`, `κ₂ = 1`, `sq = 1`, `α = 1`, `T = 1`; the cited
`HWZLemma42` is met by the gadget of distance `β = 1`, not by `β = 0`. -/
theorem mwc_universal_lower_bound_nonvacuous :
    C4.Connected ∧ ¬ C4.IsAcyclic ∧ HWZLemma25 C4 1 3 ∧
      (∃ (Γ : DisjGadget C4 Unit) (ℓ : Sym2 (Fin 4) → ℕ), IsMovingCut C4 Γ.s Γ.t ℓ 1) ∧
      HWZLemma42 C4 1 1 ∧
      ∃ (σ : Type) (A : Algorithm (Fin 4) ((Fin 4 → ℕ) × Unit) σ 1) (est : Fin 4 → σ → ℕ),
        SolvesApxMWC C4 A est 1 5 1 :=
  ⟨C4_connected, C4_not_acyclic, hwz25_C4, ⟨gamC, _, gamC_cut⟩, hwz42_C4, _, algC, estC,
    solves_algC⟩

end MWCUniversal
