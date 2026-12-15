import Row.Main

/-!
# Failover routing from edge-disjoint 2-edge-connected spanning subgraphs

If a graph `G` on a finite vertex set contains `m ≥ 1` pairwise edge-disjoint 2-edge-connected
spanning subgraphs `H 0, ..., H (m-1)`, then every `H j` carries two arc-disjoint spanning
arborescences rooted at `d` (each using edges of `H j` in some direction). Ordering them as
`2j, 2j+1` gives `2m` arc-disjoint arborescences in which only cyclically consecutive ones share
an undirected edge, so circular routing tolerates `2m - 1` failed edges (for `m = 1` by a direct
argument on two arborescences).
-/

namespace CyclicRouting

open Fin.NatCast

/-- A graph is 2-edge-connected: it is connected and stays connected after deleting any one
edge. -/
def TwoEdgeConnected {V : Type*} (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ v w, H.Adj v w → (H.deleteEdges {s(v, w)}).Connected

/-- Two arc-disjoint spanning arborescences in a 2-edge-connected finite graph (Edmonds, Edge-disjoint
branchings, 1973, Theorem 1, applied to the digraph with both orientations of every edge, which has
at least two arcs leaving every vertex set avoiding the root): for every 2-edge-connected graph `H`
on `V` and every root `d` there are two parent maps forming arc-disjoint spanning arborescences
rooted at `d` whose arcs are edges of `H`. -/
def EdmondsTwoBranchings (V : Type*) [DecidableEq V] [Finite V] : Prop :=
  ∀ (H : SimpleGraph V) (d : V), TwoEdgeConnected H →
    ∃ Q : Fin 2 → V → V, IsArborescenceFamily Q d ∧ ArcDisjoint Q d ∧
      ∀ b v, v ≠ d → H.Adj v (Q b v)

variable {V : Type*} [DecidableEq V]

lemma fin_consecutive {m : ℕ} [NeZero m] (i j : Fin (2 * m)) (hij : i ≠ j)
    (h : i.val / 2 = j.val / 2) : j = i + 1 ∨ i = j + 1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · left
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Circular routing along two arc-disjoint spanning arborescences rooted at `d` tolerates one
failed edge. The hypotheses on `Fin k` say that `k = 2`. -/
theorem resilient_one_failure {k : ℕ} [NeZero k] (h2 : ∀ a : Fin k, a + 1 + 1 = a)
    (h1 : ∀ a : Fin k, a + 1 ≠ a) (P : Fin k → V → V) (d : V) (F : Finset (Sym2 V))
    (hA : IsArborescenceFamily P d) (hD : ArcDisjoint P d) (hF : F.card ≤ 1) (v : V)
    (i : Fin k) : ∃ n, ((step P d F)^[n] (v, i)).1 = d := by
  have lift : ∀ s a, (∃ n, ((step P d F)^[n] ((step P d F)^[a] s)).1 = d) →
      ∃ n, ((step P d F)^[n] s).1 = d := fun s a ⟨n, hn⟩ =>
    ⟨n + a, by rw [Function.iterate_add_apply]; exact hn⟩
  have hF1 := Finset.card_le_one.1 hF
  obtain ⟨N0, hN0⟩ := hA.2 i v
  rcases climb P d F i N0 v hN0 with h | ⟨j0, a0, b0, c0⟩
  · exact h
  apply lift _ (j0 + 1)
  rw [c0]
  obtain ⟨N1, hN1⟩ := hA.2 (i + 1) ((P i)^[j0] v)
  rcases climb P d F (i + 1) N1 _ hN1 with h | ⟨j1, a1, b1, c1⟩
  · exact h
  apply lift _ (j1 + 1)
  rw [c1, h2]
  generalize hx0 : (P i)^[j0] v = x0 at a0 b0 a1 b1
  generalize hx1 : (P (i + 1))^[j1] x0 = x1 at a1 b1
  have e01 := hF1 _ b0 _ b1
  rcases Sym2.eq_iff.1 e01 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · subst f1
    exact absurd (hD x0 a0 i (i + 1) f2).symm (h1 i)
  obtain ⟨N2, hN2⟩ := hA.2 i x1
  rcases climb P d F i N2 x1 hN2 with h | ⟨j2, a2, b2, c2⟩
  · exact h
  exfalso
  generalize hx2 : (P i)^[j2] x1 = x2 at a2 b2
  have e02 := hF1 _ b0 _ b2
  rcases Sym2.eq_iff.1 e02 with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · apply a0
    apply cycle_root hA i x0 j2
    rw [Function.iterate_succ_apply, f2, hx2, g1]
  · apply a0
    apply cycle_root hA i x0 1
    have hx21 : x2 = x1 := g2.symm.trans f2
    show P i (P i x0) = x0
    rw [f2, ← hx21, ← g1]

/-- A graph containing `m ≥ 1` pairwise edge-disjoint 2-edge-connected spanning subgraphs admits
`2m` spanning arborescences rooted at `d` inside it such that circular routing along them delivers
every packet to `d` whenever at most `2m - 1` edges fail. -/
theorem two_edge_connected_resilient [Finite V] (hE : EdmondsTwoBranchings V) (m : ℕ) [NeZero m]
    (hm : 1 ≤ m) (G : SimpleGraph V) (H : Fin m → SimpleGraph V) (hHG : ∀ j, H j ≤ G)
    (hC : ∀ j, TwoEdgeConnected (H j))
    (hdisj : ∀ j j', j ≠ j' → ∀ v w, (H j).Adj v w → ¬ (H j').Adj v w) (d : V) :
    ∃ P : Fin (2 * m) → V → V, IsArborescenceFamily P d ∧ ArcDisjoint P d ∧
      SharedEdgesConsecutive P d ∧ (∀ i v, v ≠ d → G.Adj v (P i v)) ∧
      ∀ F : Finset (Sym2 V), F.card ≤ 2 * m - 1 → ∀ v i,
        ∃ n, ((step P d F)^[n] (v, i)).1 = d := by
  have hQ := fun j => hE (H j) d (hC j)
  choose Q hQA hQD hQadj using hQ
  let J : Fin (2 * m) → Fin m := fun i => ⟨i.val / 2, by have := i.isLt; omega⟩
  let B : Fin (2 * m) → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
  let P : Fin (2 * m) → V → V := fun i => Q (J i) (B i)
  have hadj : ∀ i v, v ≠ d → (H (J i)).Adj v (P i v) := fun i v hv => hQadj (J i) (B i) v hv
  have hA : IsArborescenceFamily P d := ⟨fun i => (hQA (J i)).1 (B i), fun i => (hQA (J i)).2 (B i)⟩
  have hJB : ∀ i j : Fin (2 * m), J i = J j → B i = B j → i = j := by
    intro i j h1 h2
    have e1 : i.val / 2 = j.val / 2 := congrArg Fin.val h1
    have e2 : i.val % 2 = j.val % 2 := congrArg Fin.val h2
    apply Fin.ext
    rw [← Nat.div_add_mod i.val 2, ← Nat.div_add_mod j.val 2, e1, e2]
  have hD : ArcDisjoint P d := by
    intro v hv i j hij
    by_cases hJ : J i = J j
    · apply hJB i j hJ
      have := hQD (J i) v hv (B i) (B j)
      apply this
      have hij' : Q (J i) (B i) v = Q (J j) (B j) v := hij
      rw [← hJ] at hij'
      exact hij'
    · exfalso
      exact hdisj (J i) (J j) hJ v (P i v) (hadj i v hv) (hij ▸ hadj j v hv)
  have hS : SharedEdgesConsecutive P d := by
    intro i j v w hv hw hij he
    apply fin_consecutive i j hij
    by_contra hne
    have h1 : s(v, P i v) ∈ (H (J i)).edgeSet := (SimpleGraph.mem_edgeSet _).2 (hadj i v hv)
    have h2 : s(w, P j w) ∈ (H (J j)).edgeSet := (SimpleGraph.mem_edgeSet _).2 (hadj j w hw)
    rw [← he] at h2
    have hJ : J i ≠ J j := fun e => hne (congrArg Fin.val e)
    exact hdisj (J i) (J j) hJ v (P i v) ((SimpleGraph.mem_edgeSet _).1 h1)
      ((SimpleGraph.mem_edgeSet _).1 h2)
  refine ⟨P, hA, hD, hS, fun i v hv => hHG (J i) (hadj i v hv), ?_⟩
  intro F hF v i
  rcases (by omega : m = 1 ∨ 2 ≤ m) with hm1 | hm2
  · subst hm1
    refine resilient_one_failure (fun a => ?_) (fun a => ?_) P d F hA hD hF v i
    · have := a.isLt
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, Fin.val_one']
      omega
    · intro e
      have := a.isLt
      have e' := congrArg Fin.val e
      rw [Fin.val_add, Fin.val_one'] at e'
      omega
  · exact circular_routing_resilient (by omega) P d F hA hD hS hF v i

/-- Concrete instance of the hypotheses: on five vertices the two Hamiltonian cycles
`0-1-2-3-4-0` and `0-2-4-1-3-0` are edge-disjoint 2-edge-connected spanning subgraphs of the
complete graph. -/
def cyc (a : ℕ) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => y.val = (x.val + a) % 5

instance (a : ℕ) : DecidableRel (cyc a).Adj := by
  unfold cyc; infer_instance

lemma nonvacuous_two_edge :
    (∀ a ∈ ({1, 2} : Finset ℕ), TwoEdgeConnected (cyc a)) ∧
    (∀ v w, (cyc 1).Adj v w → ¬ (cyc 2).Adj v w) ∧
    (∀ a, cyc a ≤ (⊤ : SimpleGraph (Fin 5))) := by
  refine ⟨?_, by decide, fun a => le_top⟩
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

end CyclicRouting
