import Mathlib

/-!
# A cycle containment gadget

`B` is a forest with a vertex `r`. For each index `i` the vertices `s i` and `t i` lie in the
component of `r`, and `a i`, `b i` lie in one further component, different from that of `r` and
from those of the other indices. For bits `x i` and `y i`, the graph `gadget ... Finset.univ`
adds the edge `s i a i` when `x i` is set and the edge `t i b i` when `y i` is set.

Main statement: the resulting graph is acyclic if and only if no index has both bits set.

In a disjointness gadget (a tree `T` and vertex disjoint paths from `s i` to `t i` that meet
`T` only at their endpoints), `B` is `T` together with the interior edges of the paths, and
`a i`, `b i` are the neighbours of `s i` and `t i` on the `i`-th path.
-/

namespace CycleGadget

open SimpleGraph

variable {V ι : Type*}

/-- The edges added for index `i`. -/
def piece (s t a b : ι → V) (x y : ι → Bool) (i : ι) : SimpleGraph V :=
  (if x i then edge (s i) (a i) else ⊥) ⊔ (if y i then edge (t i) (b i) else ⊥)

/-- The forest `B` together with the added edges of the indices in `I`. -/
def gadget (B : SimpleGraph V) (s t a b : ι → V) (x y : ι → Bool) (I : Finset ι) :
    SimpleGraph V :=
  B ⊔ ⨆ i ∈ I, piece s t a b x y i

/-- The conditions on the forest and the marked vertices. -/
structure Hyp (B : SimpleGraph V) (r : V) (s t a b : ι → V) : Prop where
  acyc : B.IsAcyclic
  rs : ∀ i, B.Reachable r (s i)
  rt : ∀ i, B.Reachable r (t i)
  ab : ∀ i, B.Reachable (a i) (b i)
  ra : ∀ i, ¬ B.Reachable r (a i)
  aa : ∀ i j, i ≠ j → ¬ B.Reachable (a i) (a j)
  st : ∀ i, s i ≠ t i

/-- A function that is constant along edges is constant along walks. -/
theorem reach_const {H : SimpleGraph V} {β : Type*} (f : V → β)
    (hf : ∀ u v, H.Adj u v → f u = f v) {u v : V} (h : H.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (hf _ _ ha).trans ih

open Classical in
/-- Colour of a vertex: the component of `r` if the vertex is joined in `B` to an active piece
of `I`, and its own component of `B` otherwise. -/
noncomputable def col (B : SimpleGraph V) (r : V) (a : ι → V) (x y : ι → Bool) (I : Finset ι)
    (v : V) : B.ConnectedComponent :=
  if ∃ j ∈ I, (x j || y j) = true ∧ B.Reachable v (a j) then B.connectedComponentMk r
  else B.connectedComponentMk v

theorem col_of_reach_r {B : SimpleGraph V} {r : V} {s t a b : ι → V} (_h : Hyp B r s t a b)
    (x y : ι → Bool) (I : Finset ι) {v : V} (hv : B.Reachable r v) :
    col B r a x y I v = B.connectedComponentMk r := by
  classical
  unfold col
  split_ifs with hc
  · rfl
  · exact (ConnectedComponent.eq.mpr hv).symm

theorem col_of_active {B : SimpleGraph V} {r : V} {a : ι → V} {x y : ι → Bool} {I : Finset ι}
    {i : ι} (hi : i ∈ I) (hact : (x i || y i) = true) {v : V} (hv : B.Reachable v (a i)) :
    col B r a x y I v = B.connectedComponentMk r := by
  classical
  unfold col
  rw [ite_eq_left ⟨i, hi, hact, hv⟩]

theorem col_adj {B : SimpleGraph V} {r : V} {s t a b : ι → V} (h : Hyp B r s t a b)
    (x y : ι → Bool) (I : Finset ι) (u v : V) (huv : (gadget B s t a b x y I).Adj u v) :
    col B r a x y I u = col B r a x y I v := by
  classical
  simp only [gadget, sup_adj, iSup_adj] at huv
  rcases huv with hB | ⟨i, hi, hp⟩
  · have hr : B.Reachable u v := hB.reachable
    unfold col
    have hiff : (∃ j ∈ I, (x j || y j) = true ∧ B.Reachable u (a j)) ↔
        (∃ j ∈ I, (x j || y j) = true ∧ B.Reachable v (a j)) := by
      constructor
      · rintro ⟨j, hj, ha, hu⟩; exact ⟨j, hj, ha, hr.symm.trans hu⟩
      · rintro ⟨j, hj, ha, hv⟩; exact ⟨j, hj, ha, hr.trans hv⟩
    by_cases hc : ∃ j ∈ I, (x j || y j) = true ∧ B.Reachable u (a j)
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]
      exact ConnectedComponent.eq.mpr hr
  · simp only [piece, sup_adj] at hp
    rcases hp with hp | hp
    · cases hx : x i
      · simp [hx] at hp
      · simp only [hx, ite_true, edge_adj] at hp
        have hact : (x i || y i) = true := by simp [hx]
        rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rw [col_of_reach_r h x y I (h.rs i), col_of_active hi hact (Reachable.refl _)]
        · rw [col_of_reach_r h x y I (h.rs i), col_of_active hi hact (Reachable.refl _)]
    · cases hy : y i
      · simp [hy] at hp
      · simp only [hy, ite_true, edge_adj] at hp
        have hact : (x i || y i) = true := by simp [hy]
        rcases hp with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rw [col_of_reach_r h x y I (h.rt i), col_of_active hi hact (h.ab i).symm]
        · rw [col_of_reach_r h x y I (h.rt i), col_of_active hi hact (h.ab i).symm]

/-- For an index outside `I`, neither added edge of that index closes a path of `gadget I`. -/
theorem not_reach_of_not_mem {B : SimpleGraph V} {r : V} {s t a b : ι → V}
    (h : Hyp B r s t a b) (x y : ι → Bool) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    ¬ (gadget B s t a b x y I).Reachable (s i) (a i) ∧
      ¬ (gadget B s t a b x y I).Reachable (t i) (b i) := by
  classical
  have hcol : ∀ v, B.Reachable v (a i) →
      col B r a x y I v = B.connectedComponentMk v := by
    intro v hv
    unfold col
    rw [ite_eq_right]
    rintro ⟨j, hj, -, hvj⟩
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    exact h.aa i j hij (hv.symm.trans hvj)
  have hne : ∀ v, B.Reachable v (a i) →
      B.connectedComponentMk r ≠ B.connectedComponentMk v := by
    intro v hv e
    exact h.ra i ((ConnectedComponent.eq.mp e).trans hv)
  constructor
  · intro hR
    have := reach_const _ (col_adj h x y I) hR
    rw [col_of_reach_r h x y I (h.rs i), hcol _ (Reachable.refl _)] at this
    exact hne _ (Reachable.refl _) this
  · intro hR
    have := reach_const _ (col_adj h x y I) hR
    rw [col_of_reach_r h x y I (h.rt i), hcol _ (h.ab i).symm] at this
    exact hne _ (h.ab i).symm this

theorem gadget_insert (B : SimpleGraph V) (s t a b : ι → V) (x y : ι → Bool) [DecidableEq ι]
    (I : Finset ι) (i : ι) :
    gadget B s t a b x y (insert i I) = gadget B s t a b x y I ⊔ piece s t a b x y i := by
  simp only [gadget, Finset.iSup_insert]
  rw [sup_comm (piece s t a b x y i), sup_assoc]

/-- With at most one bit per index, `gadget I` is acyclic. -/
theorem gadget_acyclic {B : SimpleGraph V} {r : V} {s t a b : ι → V} (h : Hyp B r s t a b)
    (x y : ι → Bool) (I : Finset ι) (hI : ∀ i ∈ I, ¬ (x i = true ∧ y i = true)) :
    (gadget B s t a b x y I).IsAcyclic := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa [gadget] using h.acyc
  | insert i I hi ih =>
    have ih' := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
    have hnr := not_reach_of_not_mem h x y hi
    rw [gadget_insert]
    have hii := hI i (Finset.mem_insert_self i I)
    cases hx : x i <;> cases hy : y i
    · simpa [piece, hx, hy] using ih'
    · simpa [piece, hx, hy] using ih'.sup_edge_of_not_reachable hnr.2
    · simpa [piece, hx, hy] using ih'.sup_edge_of_not_reachable hnr.1
    · exact absurd ⟨hx, hy⟩ hii

/-- The gadget graph is acyclic if and only if no index has both bits set. -/
theorem gadget_acyclic_iff [Fintype ι] {B : SimpleGraph V} {r : V} {s t a b : ι → V}
    (h : Hyp B r s t a b) (x y : ι → Bool) :
    (gadget B s t a b x y Finset.univ).IsAcyclic ↔ ∀ i, ¬ (x i = true ∧ y i = true) := by
  classical
  constructor
  · rintro hacyc i ⟨hx, hy⟩
    set H := gadget B s t a b x y Finset.univ
    have hpiece : ∀ u v, (piece s t a b x y i).Adj u v → H.Adj u v := by
      intro u v huv
      simp only [H, gadget, sup_adj, iSup_adj]
      exact Or.inr ⟨i, Finset.mem_univ i, huv⟩
    have hsa : H.Adj (s i) (a i) := by
      apply hpiece
      have hne : s i ≠ a i := fun e => h.ra i (e ▸ h.rs i)
      simp [piece, hx, edge_adj, hne]
    have htb : H.Adj (t i) (b i) := by
      apply hpiece
      have hne : t i ≠ b i := fun e => h.ra i ((e ▸ h.rt i).trans (h.ab i).symm)
      simp [piece, hy, edge_adj, hne]
    have hbr := (isAcyclic_iff_forall_adj_isBridge.mp hacyc) hsa
    rw [isBridge_iff] at hbr
    apply hbr
    have hle : B ≤ H.deleteEdges {s(s i, a i)} := by
      intro u v huv
      rw [deleteEdges_adj]
      refine ⟨by simp only [H, gadget, sup_adj]; exact Or.inl huv, ?_⟩
      intro he
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.ra i ((h.rs i).trans huv.reachable)
      · exact h.ra i ((h.rs i).trans huv.reachable.symm)
    have htb' : (H.deleteEdges {s(s i, a i)}).Adj (t i) (b i) := by
      rw [deleteEdges_adj]
      refine ⟨htb, ?_⟩
      intro he
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact h.st i e1.symm
      · exact h.ra i (e1 ▸ h.rt i)
    exact ((((h.rs i).symm.trans (h.rt i)).mono hle).trans htb'.reachable).trans
      ((h.ab i).symm.mono hle)
  · intro hall
    exact gadget_acyclic h x y _ (fun i _ => hall i)

/-! ## A concrete instance -/

/-- The forest with edges `0 3` and `1 2` on four vertices. -/
def B4 : SimpleGraph (Fin 4) := edge 0 3 ⊔ edge 1 2

theorem B4_col (u v : Fin 4) (huv : B4.Adj u v) :
    decide (u = 1 ∨ u = 2) = decide (v = 1 ∨ v = 2) := by
  simp only [B4, sup_adj, edge_adj] at huv
  rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> decide

theorem hyp_B4 : Hyp (ι := Unit) B4 0 (fun _ => 0) (fun _ => 3) (fun _ => 1) (fun _ => 2) where
  acyc := by
    have h03 : (edge (0 : Fin 4) 3).IsAcyclic := by
      have := (isAcyclic_bot (V := Fin 4)).sup_edge_of_not_reachable
        (u := 0) (v := 3) (by rw [reachable_bot]; decide)
      simpa using this
    apply h03.sup_edge_of_not_reachable
    intro hR
    have := reach_const (fun v : Fin 4 => decide (v = 1)) (by
      intro u v huv
      simp only [edge_adj] at huv
      rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> decide) hR
    exact absurd this (by decide)
  rs := fun _ => Reachable.refl _
  rt := fun _ => Adj.reachable (by simp [B4, edge_adj])
  ab := fun _ => Adj.reachable (by simp [B4, edge_adj])
  ra := fun _ hR => absurd (reach_const _ B4_col hR) (by decide)
  aa := fun i j hij => absurd (Subsingleton.elim i j) hij
  st := fun _ => by decide

/-- Non-vacuity: the hypotheses hold for a concrete forest, and both sides of
`gadget_acyclic_iff` occur. With both bits set the gadget has a cycle, with one bit set it is
acyclic. -/
theorem cycleGadget_nonvacuous :
    Hyp (ι := Unit) B4 0 (fun _ => 0) (fun _ => 3) (fun _ => 1) (fun _ => 2) ∧
    ¬ (gadget B4 (fun _ : Unit => (0 : Fin 4)) (fun _ => 3) (fun _ => 1) (fun _ => 2)
        (fun _ => true) (fun _ => true) Finset.univ).IsAcyclic ∧
    (gadget B4 (fun _ : Unit => (0 : Fin 4)) (fun _ => 3) (fun _ => 1) (fun _ => 2)
        (fun _ => true) (fun _ => false) Finset.univ).IsAcyclic := by
  refine ⟨hyp_B4, ?_, ?_⟩
  · rw [gadget_acyclic_iff hyp_B4]
    simp
  · rw [gadget_acyclic_iff hyp_B4]
    simp

end CycleGadget
