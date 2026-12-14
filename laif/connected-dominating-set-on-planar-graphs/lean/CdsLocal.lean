import Mathlib
import CdsConnect
import LocalGather

/-!
# The connection step in the message model

Every node gets one input bit, whether it belongs to the set `T`. The cells, the cluster graph,
the keys, the deletion of edges on short cycles and the realizing edges are all decided by the
nodes near an edge, so membership in the output set `S` of the connection step depends only on
the inputs and neighbour sets of the nodes within distance `3 L + 5`.

* `memV_agree`: if two graphs with input sets agree on the ball of radius `3 L + 5` around `v`,
  then `v` lies in `S` for one exactly when it lies in `S` for the other.
* `mem_connSet_iff`: for a dominating set `T`, membership in `connSet` with the centres `ctrL`
  and the realizing edges `realE` is the local condition `memV`.
* `cds_local_total`: one algorithm in the message model, fixed before the graph, outputs after
  `3 L + 6` rounds the set `S`; for a total dominating set `T` of a connected graph whose cluster
  graph satisfies Euler's edge bound, `S` is a connected dominating set with
  `|S| < (2 + 4 / (L - 1)) |T|`.
* `cds_local_dom`: the same for a dominating set `T`, with `|S| ≤ (3 + 4 / (L - 1)) |T|`.
-/

namespace CdsLocal

open SimpleGraph Finset CdsConnect LocalGather Cslib.Congest
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Balls -/

theorem within_refl (G : SimpleGraph V) (t : ℕ) (x : V) : Within G t x x := ⟨Walk.nil, by simp⟩

theorem within_one_of_adj {G : SimpleGraph V} {a x : V} (h : G.Adj a x) : Within G 1 a x :=
  ⟨Walk.cons h Walk.nil, by simp⟩

theorem within_trans {G : SimpleGraph V} {s t : ℕ} {w u v : V} (h1 : Within G s w u)
    (h2 : Within G t u v) : Within G (s + t) w v := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [Walk.length_append]; omega⟩

/-- `G, T` and `G', T'` agree on the ball of radius `R` around `v`: the nodes within distance
`R` of `v` in `G` have the same membership in `T` and `T'` and the same neighbours. -/
def Agree (G G' : SimpleGraph V) (T T' : Finset V) (R : ℕ) (v : V) : Prop :=
  ∀ u, Within G R u v → (u ∈ T ↔ u ∈ T') ∧ ∀ w, (G.Adj u w ↔ G'.Adj u w)

variable {G G' : SimpleGraph V} {T T' : Finset V}

theorem agree_mono {R r s : ℕ} {u v : V} (h : Agree G G' T T' R v) (hu : Within G s u v)
    (hrs : r + s ≤ R) : Agree G G' T T' r u :=
  fun w hw => h w (within_mono hrs (within_trans hw hu))

theorem within_of_agree {R : ℕ} {v : V} (h : Agree G G' T T' R v) :
    ∀ k ≤ R, ∀ u, Within G' k u v → Within G k u v := by
  intro k
  induction k with
  | zero =>
    intro _ u hu
    rw [within_zero] at hu ⊢
    exact hu
  | succ k ih =>
    intro hk u hu
    rw [within_succ] at hu ⊢
    rcases hu with rfl | ⟨w, huw, hw⟩
    · exact Or.inl rfl
    · have hw' := ih (by omega) w hw
      have hadj := ((h w (within_mono (by omega) hw')).2 u).mpr huw.symm
      exact Or.inr ⟨w, hadj.symm, hw'⟩

theorem agree_symm {R : ℕ} {v : V} (h : Agree G G' T T' R v) : Agree G' G T' T R v := by
  intro u hu
  have hu' := within_of_agree h R le_rfl u hu
  exact ⟨(h u hu').1.symm, fun w => ((h u hu').2 w).symm⟩

/-- The set of nodes with input `true`. -/
def tset (inp : V → Bool) : Finset V := Finset.univ.filter (fun u => inp u = true)

theorem agree_of_ballData {inp inp' : V → Bool}
    {R : ℕ} {v : V} (hb : ballData G inp R v = ballData G' inp' R v) :
    Agree G G' (tset inp) (tset inp') R v := by
  intro u hu
  have h := congrFun hb u
  unfold ballData at h
  rw [if_pos hu] at h
  by_cases hu' : Within G' R u v
  · rw [if_pos hu'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by simp [tset, h1], fun w => ?_⟩
    have := congrArg (w ∈ ·) h2
    simpa using this
  · rw [if_neg hu'] at h
    exact absurd h (by simp)

/-! ## Local centres -/

variable [Nonempty V]

/-- The centre of a cell: a member of `T` is its own centre; any other node takes some
neighbour in `T` if it has one, and itself otherwise. -/
noncomputable def ctrL (G : SimpleGraph V) (T : Finset V) (x : V) : V :=
  if x ∈ T then x
  else if ∃ a, a ∈ T ∧ G.Adj x a then Classical.epsilon (fun a => a ∈ T ∧ G.Adj x a) else x

theorem ctrL_fix {x : V} (hx : x ∈ T) : ctrL G T x = x := by
  unfold ctrL; rw [if_pos hx]

theorem ctrL_spec {x : V} (hx : x ∉ T) (hd : ∃ a, a ∈ T ∧ G.Adj x a) :
    ctrL G T x ∈ T ∧ G.Adj x (ctrL G T x) := by
  unfold ctrL
  rw [if_neg hx, if_pos hd]
  exact Classical.epsilon_spec hd

theorem ctrL_near (x : V) : ctrL G T x = x ∨ G.Adj x (ctrL G T x) := by
  by_cases hx : x ∈ T
  · exact Or.inl (ctrL_fix hx)
  · by_cases hd : ∃ a, a ∈ T ∧ G.Adj x a
    · exact Or.inr (ctrL_spec hx hd).2
    · left; unfold ctrL; rw [if_neg hx, if_neg hd]

theorem within_ctrL (x : V) : Within G 1 x (ctrL G T x) := by
  rcases ctrL_near (G := G) (T := T) x with h | h
  · rw [h]; exact within_refl G 1 x
  · exact within_one_of_adj h

theorem ctrL_agree {x : V} (h : Agree G G' T T' 1 x) : ctrL G T x = ctrL G' T' x := by
  have hx0 := h x (within_refl G 1 x)
  have hP : (fun a => a ∈ T ∧ G.Adj x a) = (fun a => a ∈ T' ∧ G'.Adj x a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha, hxa⟩
      exact ⟨(h a (within_one_of_adj hxa.symm)).1.mp ha, (hx0.2 a).mp hxa⟩
    · rintro ⟨ha, hxa⟩
      have hxa' : G.Adj x a := (hx0.2 a).mpr hxa
      exact ⟨(h a (within_one_of_adj hxa'.symm)).1.mpr ha, hxa'⟩
  have hE : (∃ a, a ∈ T ∧ G.Adj x a) = (∃ a, a ∈ T' ∧ G'.Adj x a) := congrArg Exists hP
  unfold ctrL
  by_cases hxT : x ∈ T
  · rw [if_pos hxT, if_pos (hx0.1.mp hxT)]
  · rw [if_neg hxT, if_neg (fun h' => hxT (hx0.1.mpr h'))]
    by_cases hd : ∃ a, a ∈ T ∧ G.Adj x a
    · have hd' : ∃ a, a ∈ T' ∧ G'.Adj x a := hE ▸ hd
      rw [if_pos hd, if_pos hd']
      exact congrArg (@Classical.epsilon V _) hP
    · have hd' : ¬ ∃ a, a ∈ T' ∧ G'.Adj x a := hE ▸ hd
      rw [if_neg hd, if_neg hd']

/-! ## The cluster graph on all nodes -/

/-- The cluster graph on all nodes: `a` and `b` are adjacent when an edge of `G` joins their
cells. -/
def HV (G : SimpleGraph V) (ctr : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ x y, G.Adj x y ∧ ctr x = a ∧ ctr y = b)

theorem hv_adj_iff {ctr : V → V} {a b : V} :
    (HV G ctr).Adj a b ↔ a ≠ b ∧ ∃ x y, G.Adj x y ∧ ctr x = a ∧ ctr y = b := by
  rw [HV, fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨x, y, hxy, hx, hy⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, y, x, hxy.symm, hy, hx⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem clusterGraph_eq (ctr : V → V) :
    clusterGraph G T ctr = (HV G ctr).induce (T : Set V) := by
  ext a b
  simp only [clusterGraph, HV, comap_adj, fromRel_adj, Function.Embedding.coe_subtype, ne_eq,
    Subtype.ext_iff]

theorem mem_of_hv_adj {ctr : V → V} (hctr : ∀ v, ctr v ∈ T) {a b : V}
    (h : (HV G ctr).Adj a b) : a ∈ T := by
  obtain ⟨-, x, -, -, rfl, -⟩ := hv_adj_iff.mp h
  exact hctr x

theorem hv_within {a b : V} (h : (HV G (ctrL G T)).Adj a b) : Within G 3 b a := by
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := hv_adj_iff.mp h
  have h1 : Within G 1 (ctrL G T y) y := within_symm (within_ctrL y)
  have h2 : Within G 2 (ctrL G T y) x := within_trans h1 (within_one_of_adj hxy.symm)
  exact within_trans h2 (within_ctrL x)

theorem hv_walk_within : ∀ {a w : V} (p : (HV G (ctrL G T)).Walk a w),
    Within G (3 * p.length) w a
  | _, _, .nil => within_refl G _ _
  | _, _, .cons h q => by
    have := within_trans (hv_walk_within q) (hv_within h)
    rw [Walk.length_cons]
    exact within_mono (by omega) this

theorem hv_adj_imp {a b : V} (h : Agree G G' T T' 3 a) (hab : (HV G (ctrL G T)).Adj a b) :
    (HV G' (ctrL G' T')).Adj a b := by
  obtain ⟨hne, x, y, hxy, hx, hy⟩ := hv_adj_iff.mp hab
  have hxa : Within G 1 x a := hx ▸ within_ctrL x
  have hya : Within G 2 y a := within_trans (within_one_of_adj hxy.symm) hxa
  have hcx := ctrL_agree (agree_mono h hxa (by norm_num))
  have hcy := ctrL_agree (agree_mono h hya (by norm_num))
  have hxy' : G'.Adj x y := ((h x (within_mono (by norm_num) hxa)).2 y).mp hxy
  exact hv_adj_iff.mpr ⟨hne, x, y, hxy', hcx.symm.trans hx, hcy.symm.trans hy⟩

/-! ## Realizing edges and keys are local -/

theorem realSet_near {a b : V} {p : V × V} (hp : p ∈ realSet G (ctrL G T) a b) :
    Within G 2 p.1 a ∧ Within G 2 p.2 a := by
  simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hadj, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := hp
  · have h1' : Within G 1 p.1 a := h1 ▸ within_ctrL p.1
    exact ⟨within_mono (by norm_num) h1', within_trans (within_one_of_adj hadj.symm) h1'⟩
  · have h2' : Within G 1 p.2 a := h2 ▸ within_ctrL p.2
    exact ⟨within_trans (within_one_of_adj hadj) h2', within_mono (by norm_num) h2'⟩

theorem realSet_sub {a b : V} (h : Agree G G' T T' 3 a) :
    realSet G (ctrL G T) a b ⊆ realSet G' (ctrL G' T') a b := by
  intro p hp
  obtain ⟨h1, h2⟩ := realSet_near hp
  have hc1 := ctrL_agree (agree_mono h h1 (by norm_num))
  have hc2 := ctrL_agree (agree_mono h h2 (by norm_num))
  simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rw [← hc1, ← hc2]
  exact ⟨((h p.1 (within_mono (by norm_num) h1)).2 p.2).mp hp.1, hp.2⟩

theorem realSet_agree {a b : V} (h : Agree G G' T T' 3 a) :
    realSet G (ctrL G T) a b = realSet G' (ctrL G' T') a b :=
  Finset.Subset.antisymm (realSet_sub h) (realSet_sub (agree_symm h))

theorem cost_agree {a b : V} (h : Agree G G' T T' 3 a) {p : V × V}
    (hp : p ∈ realSet G (ctrL G T) a b) : cost T p = cost T' p := by
  obtain ⟨h1, h2⟩ := realSet_near hp
  have e1 := (h p.1 (within_mono (by norm_num) h1)).1
  have e2 := (h p.2 (within_mono (by norm_num) h2)).1
  clear h hp h1 h2
  unfold cost
  split_ifs <;> simp_all

theorem minCost_agree {a b : V} (h : Agree G G' T T' 3 a) :
    minCost G T (ctrL G T) a b = minCost G' T' (ctrL G' T') a b := by
  unfold minCost
  rw [← realSet_agree h]
  congr 1
  exact Set.image_congr fun p hp => cost_agree h hp

theorem real_agree {a b : V} (h : Agree G G' T T' 3 a) :
    real G T (ctrL G T) a b = real G' T' (ctrL G' T') a b := by
  unfold real
  congr 1
  funext p
  rw [← realSet_agree h, ← minCost_agree h]
  apply propext
  constructor
  · rintro ⟨hp, hc⟩; exact ⟨hp, (cost_agree h hp).symm.trans hc⟩
  · rintro ⟨hp, hc⟩; exact ⟨hp, (cost_agree h hp).trans hc⟩

/-- The key of a pair of nodes as a function on `Sym2 V`. -/
noncomputable def keyV (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ) :
    Sym2 V → ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  Sym2.lift ⟨fun a b => keyOf G T ctr id a b, fun a b => by
    show keyOf G T ctr id a b = keyOf G T ctr id b a
    unfold keyOf
    rw [minCost_comm, max_comm, min_comm]⟩

theorem keyV_mk (ctr : V → V) (id : V → ℕ) (a b : V) :
    keyV G T ctr id s(a, b) = keyOf G T ctr id a b := rfl

theorem key_eq_keyV (ctr : V → V) (id : V → ℕ) (e : Sym2 (T : Set V)) :
    key G T ctr id e = keyV G T ctr id (e.map Subtype.val) := by
  induction e using Sym2.ind with | _ a b => rfl

theorem keyV_agree (id : V → ℕ) {a b : V} (h : Agree G G' T T' 3 a) :
    keyV G T (ctrL G T) id s(a, b) = keyV G' T' (ctrL G' T') id s(a, b) := by
  simp only [keyV_mk, keyOf, minCost_agree h]

/-! ## Deletion on short cycles is local -/

/-- `s(a, b)` is the edge of largest key of a cycle through `a` of the cluster graph on all
nodes with at most `L` edges. -/
def DeletedV (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ) (L : ℕ)
    (a b : V) : Prop :=
  ∃ c : (HV G ctr).Walk a a, c.IsCycle ∧ c.length ≤ L ∧ s(a, b) ∈ c.edges ∧
    ∀ f ∈ c.edges, keyV G T ctr id f ≤ keyV G T ctr id s(a, b)

theorem deletedV_imp (id : V → ℕ) (L : ℕ) {a b : V} (h : Agree G G' T T' (3 * L + 3) a)
    (hd : DeletedV G T (ctrL G T) id L a b) : DeletedV G' T' (ctrL G' T') id L a b := by
  obtain ⟨c, hc, hlen, hab, hmax⟩ := hd
  have hnear : ∀ w ∈ c.support, Agree G G' T T' 3 w := by
    intro w hw
    have := hv_walk_within (c.takeUntil w hw)
    have hl := Walk.length_takeUntil_le_length c hw
    exact agree_mono h this (by omega)
  have hkey : ∀ f ∈ c.edges, keyV G T (ctrL G T) id f = keyV G' T' (ctrL G' T') id f := by
    intro f hf
    induction f using Sym2.ind with
    | _ x y => exact keyV_agree id (hnear x (Walk.fst_mem_support_of_mem_edges c hf))
  have hedge : ∀ e ∈ c.edges, e ∈ (HV G' (ctrL G' T')).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      exact hv_adj_imp (hnear x (Walk.fst_mem_support_of_mem_edges c he))
        (Walk.adj_of_mem_edges c he)
  refine ⟨c.transfer _ hedge, hc.transfer hedge, by rw [Walk.length_transfer]; exact hlen,
    by rw [Walk.edges_transfer]; exact hab, ?_⟩
  intro f hf
  rw [Walk.edges_transfer] at hf
  rw [← hkey f hf, ← hkey _ hab]
  exact hmax f hf

theorem deletedV_agree (id : V → ℕ) (L : ℕ) {a b : V} (h : Agree G G' T T' (3 * L + 3) a) :
    DeletedV G T (ctrL G T) id L a b ↔ DeletedV G' T' (ctrL G' T') id L a b :=
  ⟨deletedV_imp id L h, deletedV_imp id L (agree_symm h)⟩

/-! ## Membership in the output -/

/-- The local membership test for the output: `v` is in `T`, or `v` is an end of the realizing
edge of an edge of the cluster graph that is not deleted. -/
def memV (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ) (L : ℕ) (v : V) : Prop :=
  v ∈ T ∨ ∃ a b, (HV G ctr).Adj a b ∧ ¬ DeletedV G T ctr id L a b ∧
    (v = (real G T ctr a b).1 ∨ v = (real G T ctr a b).2)

theorem realSet_nonempty_hv {ctr : V → V} {a b : V} (h : (HV G ctr).Adj a b) :
    (realSet G ctr a b).Nonempty := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := hv_adj_iff.mp h
  exact ⟨(x, y), by simp [realSet, hxy, hx, hy]⟩

theorem memV_imp (id : V → ℕ) (L : ℕ) {v : V} (h : Agree G G' T T' (3 * L + 5) v)
    (hm : memV G T (ctrL G T) id L v) : memV G' T' (ctrL G' T') id L v := by
  rcases hm with hT | ⟨a, b, hab, hdel, hv⟩
  · exact Or.inl ((h v (within_refl G _ v)).1.mp hT)
  · have hp := (real_spec G T (ctrL G T) (realSet_nonempty_hv hab)).1
    obtain ⟨h1, h2⟩ := realSet_near hp
    have hva : Within G 2 v a := by rcases hv with rfl | rfl <;> assumption
    have ha : Agree G G' T T' (3 * L + 3) a := agree_mono h (within_symm hva) (by omega)
    have ha3 : Agree G G' T T' 3 a := agree_mono ha (within_refl G 0 a) (by omega)
    refine Or.inr ⟨a, b, hv_adj_imp ha3 hab, fun hd => hdel ((deletedV_agree id L ha).mpr hd),
      ?_⟩
    rw [← real_agree ha3]
    exact hv

theorem memV_agree (id : V → ℕ) (L : ℕ) {v : V} (h : Agree G G' T T' (3 * L + 5) v) :
    memV G T (ctrL G T) id L v ↔ memV G' T' (ctrL G' T') id L v :=
  ⟨memV_imp id L h, memV_imp id L (agree_symm h)⟩

/-! ## The bridge to `connSet` -/

theorem support_mem_of_adj {H : SimpleGraph V} {P : V → Prop} (hP : ∀ a b, H.Adj a b → P a) :
    ∀ {u w : V} (c : H.Walk u w), ¬ c.Nil → ∀ x ∈ c.support, P x
  | _, _, .nil, hn, _, _ => absurd Walk.Nil.nil hn
  | _, _, .cons h .nil, _, x, hx => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact hP _ _ h
    · exact hP _ _ h.symm
  | _, _, .cons h (.cons h' p), _, x, hx => by
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ h
    · exact support_mem_of_adj hP (.cons h' p) (by simp) x (by simpa using hx)

theorem isDeleted_iff (id : V → ℕ) (L : ℕ) {ctr : V → V} (hctr : ∀ v, ctr v ∈ T)
    (a b : (T : Set V)) :
    IsDeleted (clusterGraph G T ctr) (key G T ctr id) L s(a, b) ↔
      DeletedV G T ctr id L a.1 b.1 := by
  rw [clusterGraph_eq]
  set f := (Embedding.induce (G := HV G ctr) (T : Set V)).toHom with hf
  have hfv : ∀ x, f x = x.1 := fun _ => rfl
  have hinj : Function.Injective f := (Embedding.induce (G := HV G ctr) (T : Set V)).injective
  constructor
  · rintro ⟨u, c, hc, hlen, hab, hmax⟩
    have hc' : (c.map f).IsCycle := (Walk.isCycle_map_iff_of_injective hinj).mpr hc
    have hab' : s(a.1, b.1) ∈ (c.map f).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem hab
    have ha : a.1 ∈ (c.map f).support := Walk.fst_mem_support_of_mem_edges _ hab'
    refine ⟨(c.map f).rotate a.1 ha, hc'.rotate ha, ?_, ?_, ?_⟩
    · rw [← Walk.length_edges, ((c.map f).rotate_edges a.1 ha).perm.length_eq, Walk.length_edges,
        Walk.length_map]
      exact hlen
    · exact ((c.map f).rotate_edges a.1 ha).mem_iff.mpr hab'
    · intro e he
      have he' := ((c.map f).rotate_edges a.1 ha).mem_iff.mp he
      rw [Walk.edges_map, List.mem_map] at he'
      obtain ⟨e0, he0, rfl⟩ := he'
      have h1 := hmax e0 he0
      rw [key_eq_keyV, key_eq_keyV] at h1
      have hm : ∀ e1 : Sym2 (T : Set V), e1.map f = e1.map Subtype.val := fun e1 => rfl
      rw [hm]
      simpa using h1
  · rintro ⟨c, hc, hlen, hab, hmax⟩
    have hsupp : ∀ x ∈ c.support, x ∈ (T : Set V) :=
      support_mem_of_adj (fun a b h => mem_of_hv_adj hctr h) c hc.not_nil
    set c' := c.induce (T : Set V) hsupp with hc'
    have hmap : c'.map f = c := Walk.map_induce c hsupp
    have hedges : c'.edges.map (Sym2.map Subtype.val) = c.edges := by
      have h0 := congrArg Walk.edges hmap
      rw [Walk.edges_map] at h0
      exact h0
    refine ⟨⟨a.1, hsupp _ c.start_mem_support⟩, c', ?_, ?_, ?_, ?_⟩
    · have : (c'.map f).IsCycle := by rw [hmap]; exact hc
      exact (Walk.isCycle_map_iff_of_injective hinj).mp this
    · have := congrArg Walk.length hmap
      rw [Walk.length_map] at this
      exact this.le.trans hlen
    · rw [← hedges, List.mem_map] at hab
      obtain ⟨e, he, hee⟩ := hab
      have : e = s(a, b) := by
        apply Sym2.map.injective Subtype.val_injective
        rw [hee]; rfl
      exact this ▸ he
    · intro e he
      rw [key_eq_keyV, key_eq_keyV]
      have hm : Sym2.map Subtype.val e ∈ c.edges := by
        rw [← hedges]; exact List.mem_map_of_mem he
      have := hmax _ hm
      simpa using this

theorem mem_connSet_iff (id : V → ℕ) (L : ℕ) {ctr : V → V} (hctr : ∀ v, ctr v ∈ T) (v : V) :
    v ∈ connSet G T ctr id L (realE G T ctr) ↔ memV G T ctr id L v := by
  simp only [connSet, Finset.mem_union, Finset.mem_biUnion, mem_edgeFinset, memV]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨e, he, hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, kept, deleteEdges_adj] at he
      obtain ⟨hab, hdel⟩ := he
      rw [clusterGraph_eq] at hab
      refine ⟨a.1, b.1, hab, fun hd => hdel ((isDeleted_iff id L hctr a b).mpr hd), ?_⟩
      simpa [ends, realE] using hv
  · rintro ⟨a, b, hab, hdel, hv⟩
    have ha := mem_of_hv_adj hctr hab
    have hb := mem_of_hv_adj hctr hab.symm
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
    · rw [mem_edgeSet, kept, deleteEdges_adj]
      refine ⟨?_, fun hd => hdel ((isDeleted_iff id L hctr _ _).mp hd)⟩
      rw [clusterGraph_eq]
      exact hab
    · simpa [ends, realE] using hv

/-! ## The algorithm -/

/-- One algorithm, fixed before the graph, decides membership in the output in `3 L + 6`
rounds. -/
theorem cds_local_alg (id : V → ℕ) (L : ℕ) :
    ∃ A : Algorithm V Bool (St V Bool) (bits V Bool), ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (inp : V → Bool) (v : V),
      A.out v (A.run G inp (3 * L + 6) v) =
        decide (memV G (tset inp) (ctrL G (tset inp)) id L v) := by
  obtain ⟨A, hA⟩ := local_of_ball
    (fun G inp v => decide (memV G (tset inp) (ctrL G (tset inp)) id L v)) (3 * L + 5)
    (fun G G' inp inp' v hb => by
      simp only [decide_eq_decide]
      exact memV_agree id L (agree_of_ballData hb))
  exact ⟨A, fun G _ inp v => hA G inp v⟩

/-- The output set of an algorithm after `t` rounds. -/
noncomputable def outSet {σ : Type} {B : ℕ} (A : Algorithm V Bool σ B) (G : SimpleGraph V)
    [DecidableRel G.Adj] (inp : V → Bool) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun v => A.out v (A.run G inp t v) = true)

theorem outSet_eq (id : V → ℕ) (L : ℕ) {σ : Type} {B : ℕ} (A : Algorithm V Bool σ B)
    (hA : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → Bool) (v : V),
      A.out v (A.run G inp (3 * L + 6) v) =
        decide (memV G (tset inp) (ctrL G (tset inp)) id L v))
    (G : SimpleGraph V) [DecidableRel G.Adj] (inp : V → Bool)
    (hdom : ∀ x, x ∉ tset inp → ∃ a, a ∈ tset inp ∧ G.Adj x a) :
    outSet A G inp (3 * L + 6) =
      connSet G (tset inp) (ctrL G (tset inp)) id L (realE G (tset inp) (ctrL G (tset inp))) := by
  have hctr : ∀ x, ctrL G (tset inp) x ∈ tset inp := fun x => by
    by_cases hx : x ∈ tset inp
    · rw [ctrL_fix hx]; exact hx
    · exact (ctrL_spec hx (hdom x hx)).1
  ext v
  rw [mem_connSet_iff id L hctr, outSet, Finset.mem_filter, hA]
  simp

/-- The connection step in the LOCAL model, for a total dominating set given as input. -/
theorem cds_local_total (id : V → ℕ) (hid : Function.Injective id) (L : ℕ) (hL : 3 ≤ L) :
    ∃ A : Algorithm V Bool (St V Bool) (bits V Bool), ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (inp : V → Bool), G.Connected →
      (∀ x, ∃ a, a ∈ tset inp ∧ G.Adj x a) →
      GirthEdgeBound (clusterGraph G (tset inp) (ctrL G (tset inp))) (L + 1) →
      IsCDS G (outSet A G inp (3 * L + 6)) ∧
        ((outSet A G inp (3 * L + 6)).card : ℝ) < (2 + 4 / ((L : ℝ) - 1)) * (tset inp).card := by
  obtain ⟨A, hA⟩ := cds_local_alg (V := V) id L
  refine ⟨A, fun G _ inp hG htot hE => ?_⟩
  have hdom : ∀ x, x ∉ tset inp → ∃ a, a ∈ tset inp ∧ G.Adj x a := fun x _ => htot x
  rw [outSet_eq id L A hA G inp hdom]
  exact connection_total G (tset inp) (ctrL G (tset inp)) id L _ hG hid
    (fun x => by
      by_cases hx : x ∈ tset inp
      · rw [ctrL_fix hx]; exact hx
      · exact (ctrL_spec hx (hdom x hx)).1)
    (fun x hx => ctrL_fix hx) (fun x hx => (ctrL_spec hx (hdom x hx)).2)
    (fun a _ => by obtain ⟨b, hb, hab⟩ := htot a; exact ⟨b, hb, hab⟩) hL hE
    (realE_isRealizing G (tset inp) (ctrL G (tset inp)))

/-- The connection step in the LOCAL model, for a dominating set given as input. -/
theorem cds_local_dom (id : V → ℕ) (hid : Function.Injective id) (L : ℕ) (hL : 3 ≤ L) :
    ∃ A : Algorithm V Bool (St V Bool) (bits V Bool), ∀ (G : SimpleGraph V) [DecidableRel G.Adj]
      (inp : V → Bool), G.Connected →
      (∀ x, x ∉ tset inp → ∃ a, a ∈ tset inp ∧ G.Adj x a) →
      GirthEdgeBound (clusterGraph G (tset inp) (ctrL G (tset inp))) (L + 1) →
      IsCDS G (outSet A G inp (3 * L + 6)) ∧
        ((outSet A G inp (3 * L + 6)).card : ℝ) ≤ (3 + 4 / ((L : ℝ) - 1)) * (tset inp).card := by
  obtain ⟨A, hA⟩ := cds_local_alg (V := V) id L
  refine ⟨A, fun G _ inp hG hdom hE => ?_⟩
  rw [outSet_eq id L A hA G inp hdom]
  exact connection_dom G (tset inp) (ctrL G (tset inp)) id L _ hG hid
    (fun x => by
      by_cases hx : x ∈ tset inp
      · rw [ctrL_fix hx]; exact hx
      · exact (ctrL_spec hx (hdom x hx)).1)
    (fun x hx => ctrL_fix hx) (fun x hx => (ctrL_spec hx (hdom x hx)).2) hL hE
    (realE_isRealizing G (tset inp) (ctrL G (tset inp)))

/-! ## Non-vacuity -/

/-- The hypotheses of `cds_local_total` hold on the edge between two nodes with both nodes in
`T` and `L = 3`. -/
theorem cds_local_total_nonvacuous :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (∀ x, ∃ a, a ∈ tset (fun _ : Fin 2 => true) ∧ (⊤ : SimpleGraph (Fin 2)).Adj x a) ∧
      GirthEdgeBound (clusterGraph (⊤ : SimpleGraph (Fin 2)) (tset fun _ => true)
        (ctrL ⊤ (tset fun _ => true))) (3 + 1) := by
  refine ⟨connected_top, fun x => ⟨x + 1, by simp [tset], by fin_cases x <;> decide⟩, ?_⟩
  apply girthEdgeBound_of_card_lt
  simp [tset]

/-- `memV` has content: on the path on three nodes with only the middle node in `T`, the end
nodes are not in the output for `L = 3`. -/
theorem memV_content :
    ¬ memV (pathGraph 3) (tset fun v : Fin 3 => decide (v = 1))
      (ctrL (pathGraph 3) (tset fun v : Fin 3 => decide (v = 1))) (fun v => (v : ℕ)) 3 0 := by
  rintro (h | ⟨a, b, hab, -, -⟩)
  · simp [tset] at h
  · obtain ⟨hne, x, y, hxy, hx, hy⟩ := hv_adj_iff.mp hab
    have hc : ∀ z : Fin 3, ctrL (pathGraph 3) (tset fun v : Fin 3 => decide (v = 1)) z = 1 := by
      intro z
      by_cases hz : z ∈ tset fun v : Fin 3 => decide (v = 1)
      · rw [ctrL_fix hz]; simpa [tset] using hz
      · have hd : ∃ a, a ∈ (tset fun v : Fin 3 => decide (v = 1)) ∧ (pathGraph 3).Adj z a := by
          refine ⟨1, by simp [tset], ?_⟩
          have : z ≠ 1 := by simpa [tset] using hz
          fin_cases z <;> simp_all [pathGraph_adj]
        have := (ctrL_spec hz hd).1
        simpa [tset] using this
    rw [hc] at hx hy
    exact hne (hx.symm.trans hy)

end CdsLocal
