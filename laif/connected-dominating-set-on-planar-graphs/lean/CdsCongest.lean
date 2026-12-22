import Mathlib
import CdsLocal

/-!
# The deletion rule on crossing edges

An edge `xy` of `G` with `x` and `y` in different cells is a crossing edge. Its key is
`((cost, max id of the centres, min id of the centres), (min id x y, max id x y))` in
lexicographic order. A crossing edge is deleted (`DelC`) when a walk of crossing edges from the
cell of `x` to the cell of `y` with at most `L - 1` edges has all keys smaller.

* `delC_iff`: a crossing edge is kept exactly when it is the crossing edge of smallest key
  between its two cells (`IsReal`) and its edge of the cluster graph is not the edge of largest
  key of a cycle with at most `L` edges.
* `sC_eq_connSet`: `T` together with the ends of the kept crossing edges is the output `connSet`
  of the connection step, for the realizing rule `rpK` that takes the crossing edge of smallest
  key, which is a realizing rule (`rpK_isRealizing`).
-/

namespace CdsCongest

open SimpleGraph Finset CdsConnect CdsLocal
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ)

/-! ## Crossing edges and their keys -/

/-- A crossing edge: an edge of `G` whose ends lie in different cells. -/
def Crossing (p : V × V) : Prop := G.Adj p.1 p.2 ∧ ctr p.1 ≠ ctr p.2

/-- The first part of the key: cost and the identifiers of the two centres. -/
noncomputable def tri (p : V × V) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (cost T p, toLex (max (id (ctr p.1)) (id (ctr p.2)), min (id (ctr p.1)) (id (ctr p.2))))

/-- The key of a crossing edge. -/
noncomputable def key5 (p : V × V) : (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (tri T ctr id p, toLex (min (id p.1) (id p.2), max (id p.1) (id p.2)))

theorem crossing_swap {p : V × V} (h : Crossing G ctr p) : Crossing G ctr p.swap :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

theorem cost_swap (p : V × V) : cost T p.swap = cost T p := by
  unfold cost; simp only [Prod.fst_swap, Prod.snd_swap]; omega

theorem tri_swap (p : V × V) : tri T ctr id p.swap = tri T ctr id p := by
  simp only [tri, Prod.fst_swap, Prod.snd_swap, cost_swap, max_comm, min_comm]

theorem key5_swap (p : V × V) : key5 T ctr id p.swap = key5 T ctr id p := by
  simp only [key5, tri_swap, Prod.fst_swap, Prod.snd_swap, max_comm, min_comm]

theorem lex_fst_le {α β : Type*} [Preorder α] [Preorder β] {x y : α × β}
    (h : toLex x ≤ toLex y) : x.1 ≤ y.1 := by
  rcases (Prod.Lex.le_iff).mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem lex_fst_le' {α β : Type*} [Preorder α] [Preorder β] {x y : α × β}
    (h : toLex x < toLex y) : x.1 ≤ y.1 := lex_fst_le h.le

theorem cost_le_of_key5_le {p q : V × V} (h : key5 T ctr id p ≤ key5 T ctr id q) :
    cost T p ≤ cost T q :=
  lex_fst_le (lex_fst_le h)

/-! ## Walks of crossing edges -/

/-- A walk of crossing edges from the cell of `a` to the cell of `b`. -/
def CWalk : V → V → List (V × V) → Prop
  | a, b, [] => a = b
  | a, b, e :: l => Crossing G ctr e ∧ ctr e.1 = a ∧ CWalk (ctr e.2) b l

/-- A crossing edge is deleted when a walk of crossing edges between the cells of its ends
with at most `L - 1` edges has all keys smaller. -/
def DelC (L : ℕ) (p : V × V) : Prop :=
  ∃ l : List (V × V), CWalk G ctr (ctr p.1) (ctr p.2) l ∧ l.length + 1 ≤ L ∧
    ∀ e ∈ l, key5 T ctr id e < key5 T ctr id p

/-- `p` has the smallest key among the crossing edges between its two cells. -/
def IsReal (p : V × V) : Prop :=
  ∀ q, Crossing G ctr q → s(ctr q.1, ctr q.2) = s(ctr p.1, ctr p.2) →
    key5 T ctr id p ≤ key5 T ctr id q

theorem crossing_hv {p : V × V} (h : Crossing G ctr p) : (HV G ctr).Adj (ctr p.1) (ctr p.2) :=
  hv_adj_iff.mpr ⟨h.2, p.1, p.2, h.1, rfl, rfl⟩

theorem mem_realSet_of_crossing {p : V × V} (h : Crossing G ctr p) :
    p ∈ realSet G ctr (ctr p.1) (ctr p.2) := by
  simp [realSet, h.1]

theorem crossing_of_mem_realSet {a b : V} (hab : a ≠ b) {p : V × V}
    (hp : p ∈ realSet G ctr a b) : Crossing G ctr p ∧ s(ctr p.1, ctr p.2) = s(a, b) := by
  simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hp
  · exact ⟨⟨hadj, by rw [h1, h2]; exact hab⟩, by rw [h1, h2]⟩
  · exact ⟨⟨hadj, by rw [h1, h2]; exact hab.symm⟩, by rw [h1, h2, Sym2.eq_swap]⟩

theorem mem_realSet_of_eq {p : V × V} (hp : Crossing G ctr p) {a b : V}
    (h : s(ctr p.1, ctr p.2) = s(a, b)) : p ∈ realSet G ctr a b := by
  simp only [realSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hp.1, ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem minCost_le_cost {a b : V} {p : V × V} (hp : p ∈ realSet G ctr a b) :
    minCost G T ctr a b ≤ cost T p :=
  Nat.sInf_le ⟨p, hp, rfl⟩

theorem keyOf_eq_of_sym2 {a b c d : V} (h : s(c, d) = s(a, b)) (m : ℕ) :
    toLex (m, toLex (max (id c) (id d), min (id c) (id d))) =
      toLex (m, toLex (max (id a) (id b), min (id a) (id b))) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [max_comm, min_comm]

/-- The key of an edge of the cluster graph is at most the first part of the key of every
crossing edge between its cells. -/
theorem keyV_le_tri {a b : V} {p : V × V} (hp : p ∈ realSet G ctr a b) (hpc : Crossing G ctr p)
    (hpe : s(ctr p.1, ctr p.2) = s(a, b)) :
    keyV G T ctr id s(a, b) ≤ tri T ctr id p := by
  rw [keyV_mk, keyOf, tri, keyOf_eq_of_sym2 id hpe]
  rcases (minCost_le_cost G T ctr hp).lt_or_eq with h | h
  · exact Prod.Lex.lt_iff.mpr (Or.inl h) |>.le
  · rw [h]

theorem minCost_mem {a b : V} (h : (realSet G ctr a b).Nonempty) :
    ∃ q ∈ realSet G ctr a b, cost T q = minCost G T ctr a b := by
  have hne : (cost T '' (realSet G ctr a b : Set (V × V))).Nonempty := by
    obtain ⟨q, hq⟩ := h; exact ⟨_, q, hq, rfl⟩
  obtain ⟨q, hq, hc⟩ := Nat.sInf_mem hne
  exact ⟨q, hq, hc⟩

theorem cost_eq_of_isReal {p : V × V} (hp : Crossing G ctr p) (hr : IsReal G T ctr id p) :
    cost T p = minCost G T ctr (ctr p.1) (ctr p.2) := by
  refine le_antisymm ?_ (minCost_le_cost G T ctr (mem_realSet_of_crossing G ctr hp))
  obtain ⟨q, hq, hc⟩ := minCost_mem G T ctr ⟨p, mem_realSet_of_crossing G ctr hp⟩
  obtain ⟨hqc, hqe⟩ := crossing_of_mem_realSet G ctr hp.2 hq
  rw [← hc]
  exact cost_le_of_key5_le T ctr id (hr q hqc hqe)

theorem tri_eq_of_isReal {p : V × V} (hp : Crossing G ctr p) (hr : IsReal G T ctr id p) :
    tri T ctr id p = keyV G T ctr id s(ctr p.1, ctr p.2) := by
  rw [keyV_mk, keyOf, tri, cost_eq_of_isReal G T ctr id hp hr]

theorem keyV_inj (hid : Function.Injective id) {a b c d : V}
    (h : keyV G T ctr id s(a, b) = keyV G T ctr id s(c, d)) : s(a, b) = s(c, d) := by
  rw [keyV_mk, keyV_mk, keyOf, keyOf] at h
  simp only [toLex_inj, Prod.mk.injEq] at h
  rcases maxmin_eq h.2.1 h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hid h1, hid h2]
  · rw [hid h1, hid h2, Sym2.eq_swap]

/-! ## From walks of crossing edges to walks of the cluster graph and back -/

theorem cwalk_proj : ∀ {u w : V} {l : List (V × V)}, CWalk G ctr u w l →
    ∃ W : (HV G ctr).Walk u w, W.length = l.length ∧
      ∀ f ∈ W.edges, ∃ e ∈ l, Crossing G ctr e ∧ f = s(ctr e.1, ctr e.2)
  | _, _, [], h => by
    cases h
    exact ⟨Walk.nil, rfl, by simp⟩
  | u, w, e :: l, h => by
    obtain ⟨he, h1, hl⟩ := h
    obtain ⟨W, hW, hWe⟩ := cwalk_proj hl
    have hadj : (HV G ctr).Adj u (ctr e.2) := h1 ▸ crossing_hv G ctr he
    refine ⟨Walk.cons hadj W, by simp [hW], ?_⟩
    intro f hf
    simp only [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨e, List.mem_cons_self .., he, by rw [h1]⟩
    · obtain ⟨e', he', h'⟩ := hWe f hf
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- The crossing edge of smallest key between the cells of `a` and `b`. -/
noncomputable def realK (a b : V) : V × V :=
  Classical.epsilon (fun p => p ∈ realSet G ctr a b ∧
    ∀ q ∈ realSet G ctr a b, key5 T ctr id p ≤ key5 T ctr id q)

theorem realK_spec {a b : V} (h : (realSet G ctr a b).Nonempty) :
    realK G T ctr id a b ∈ realSet G ctr a b ∧
      ∀ q ∈ realSet G ctr a b, key5 T ctr id (realK G T ctr id a b) ≤ key5 T ctr id q := by
  obtain ⟨p, hp, hmin⟩ := (realSet G ctr a b).exists_min_image (key5 T ctr id) h
  have hex : ∃ p, p ∈ realSet G ctr a b ∧
      ∀ q ∈ realSet G ctr a b, key5 T ctr id p ≤ key5 T ctr id q := ⟨p, hp, hmin⟩
  exact Classical.epsilon_spec hex

theorem realK_comm (a b : V) : realK G T ctr id a b = realK G T ctr id b a := by
  unfold realK; rw [realSet_comm]

/-- The crossing edge of smallest key of an edge of the cluster graph, oriented from `a`. -/
noncomputable def orientK (a b : V) : V × V :=
  if ctr (realK G T ctr id a b).1 = a then realK G T ctr id a b else (realK G T ctr id a b).swap

theorem orientK_spec {a b : V} (hab : (HV G ctr).Adj a b) :
    Crossing G ctr (orientK G T ctr id a b) ∧ ctr (orientK G T ctr id a b).1 = a ∧
      ctr (orientK G T ctr id a b).2 = b ∧
      tri T ctr id (orientK G T ctr id a b) = keyV G T ctr id s(a, b) := by
  have hne : a ≠ b := hab.ne
  obtain ⟨hr, hmin⟩ := realK_spec G T ctr id (realSet_nonempty_hv hab)
  obtain ⟨hc, he⟩ := crossing_of_mem_realSet G ctr hne hr
  have htri : tri T ctr id (realK G T ctr id a b) = keyV G T ctr id s(a, b) := by
    have hreal : IsReal G T ctr id (realK G T ctr id a b) := fun q hq hqe =>
      hmin q (mem_realSet_of_eq G ctr hq (hqe.trans he))
    rw [tri_eq_of_isReal G T ctr id hc hreal, he]
  unfold orientK
  split_ifs with h1
  · have h2 : ctr (realK G T ctr id a b).2 = b := by
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (h1.symm.trans h) hne
    exact ⟨hc, h1, h2, htri⟩
  · have h2 : ctr (realK G T ctr id a b).1 = b ∧ ctr (realK G T ctr id a b).2 = a := by
      rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, h'⟩
      · exact absurd h h1
      · exact ⟨h, h'⟩
    exact ⟨crossing_swap G ctr hc, h2.2, h2.1, by rw [tri_swap, htri]⟩

theorem cwalk_lift {k : ℕ ×ₗ (ℕ ×ₗ ℕ)} : ∀ {u w : V} (W : (HV G ctr).Walk u w),
    (∀ f ∈ W.edges, keyV G T ctr id f < k) →
    ∃ l : List (V × V), CWalk G ctr u w l ∧ l.length = W.length ∧ ∀ e ∈ l, tri T ctr id e < k
  | _, _, .nil, _ => ⟨[], rfl, rfl, by simp⟩
  | u, w, .cons (v := v) h W, hk => by
    obtain ⟨l, hl, hlen, hlk⟩ := cwalk_lift W (fun f hf => hk f (by simp [hf]))
    obtain ⟨hc, h1, h2, ht⟩ := orientK_spec G T ctr id h
    refine ⟨orientK G T ctr id u v :: l, ⟨hc, h1, by rw [h2]; exact hl⟩, by simp [hlen], ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rw [ht]; exact hk _ (by simp)
    · exact hlk e he

/-! ## The deletion rule -/

theorem key5_lt_of_tri_lt {p q : V × V} (h : tri T ctr id p < tri T ctr id q) :
    key5 T ctr id p < key5 T ctr id q :=
  Prod.Lex.lt_iff.mpr (Or.inl h)

/-- A cycle through `ab` with at most `L` edges leaves a walk from `a` to `b` with at most
`L - 1` edges that avoids `ab`. -/
theorem split_cycle {L : ℕ} {a b : V} {c : (HV G ctr).Walk a a} (hc : c.IsCycle)
    (hlen : c.length ≤ L) (hab : s(a, b) ∈ c.edges) :
    ∃ W : (HV G ctr).Walk a b, W.length + 1 ≤ L ∧ s(a, b) ∉ W.edges ∧
      ∀ f ∈ W.edges, f ∈ c.edges := by
  have hb : b ∈ c.support := Walk.snd_mem_support_of_mem_edges c hab
  set c1 := c.takeUntil b hb
  set c2 := c.dropUntil b hb
  have hspec : c1.append c2 = c := Walk.take_spec c hb
  have hnd : (c1.edges ++ c2.edges).Nodup := by
    rw [← Walk.edges_append, hspec]; exact hc.edges_nodup
  have hlen' : c1.length + c2.length ≤ L := by
    rw [← Walk.length_append, hspec]; exact hlen
  have hmem : s(a, b) ∈ c1.edges ++ c2.edges := by rw [← Walk.edges_append, hspec]; exact hab
  have hsub : ∀ f, f ∈ c1.edges ∨ f ∈ c2.edges → f ∈ c.edges := by
    intro f hf
    rw [← hspec, Walk.edges_append, List.mem_append]; exact hf
  rcases List.mem_append.mp hmem with h1 | h2
  · have hn2 : s(a, b) ∉ c2.edges := fun h2 => (List.nodup_append.mp hnd).2.2 _ h1 _ h2 rfl
    have hpos : 0 < c1.length := by
      rw [← Walk.length_edges]; exact List.length_pos_of_mem h1
    refine ⟨c2.reverse, by rw [Walk.length_reverse]; omega, ?_, ?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse]; exact hn2
    · intro f hf
      rw [Walk.edges_reverse, List.mem_reverse] at hf
      exact hsub f (Or.inr hf)
  · have hn1 : s(a, b) ∉ c1.edges := fun h1 => (List.nodup_append.mp hnd).2.2 _ h1 _ h2 rfl
    have hpos : 0 < c2.length := by
      rw [← Walk.length_edges]; exact List.length_pos_of_mem h2
    exact ⟨c1, by omega, hn1, fun f hf => hsub f (Or.inl hf)⟩

theorem delC_iff (hid : Function.Injective id) (hctr : ∀ v, ctr v ∈ T) {L : ℕ} (hL : 2 ≤ L)
    {p : V × V} (hp : Crossing G ctr p) :
    ¬ DelC G T ctr id L p ↔
      IsReal G T ctr id p ∧ ¬ DeletedV G T ctr id L (ctr p.1) (ctr p.2) := by
  have hab : (HV G ctr).Adj (ctr p.1) (ctr p.2) := crossing_hv G ctr hp
  constructor
  · intro hnd
    have hreal : IsReal G T ctr id p := by
      intro q hq hqe
      by_contra hlt
      rw [not_le] at hlt
      apply hnd
      by_cases h1 : ctr q.1 = ctr p.1
      · have h2 : ctr q.2 = ctr p.2 := by
          rcases Sym2.eq_iff.mp hqe with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd (h1.symm.trans h) hp.2
        exact ⟨[q], ⟨hq, h1, h2⟩, by simp; omega, by simpa using hlt⟩
      · have h2 : ctr q.1 = ctr p.2 ∧ ctr q.2 = ctr p.1 := by
          rcases Sym2.eq_iff.mp hqe with ⟨h, -⟩ | ⟨h, h'⟩
          · exact absurd h h1
          · exact ⟨h, h'⟩
        refine ⟨[q.swap], ⟨crossing_swap G ctr hq, h2.2, h2.1⟩, by simp; omega, ?_⟩
        simpa [key5_swap] using hlt
    refine ⟨hreal, fun hdel => hnd ?_⟩
    obtain ⟨c, hc, hlen, habc, hmax⟩ := hdel
    obtain ⟨W, hWlen, hWab, hWsub⟩ := split_cycle G ctr hc hlen habc
    have hlt : ∀ f ∈ W.edges, keyV G T ctr id f < keyV G T ctr id s(ctr p.1, ctr p.2) := by
      intro f hf
      refine lt_of_le_of_ne (hmax f (hWsub f hf)) ?_
      intro heq
      induction f using Sym2.ind with
      | _ u w => exact hWab (keyV_inj G T ctr id hid heq ▸ hf)
    obtain ⟨l, hl, hllen, hlk⟩ := cwalk_lift G T ctr id W hlt
    refine ⟨l, hl, by omega, fun e he => key5_lt_of_tri_lt T ctr id ?_⟩
    rw [tri_eq_of_isReal G T ctr id hp hreal]
    exact hlk e he
  · rintro ⟨hreal, hndel⟩ ⟨l, hl, hllen, hlk⟩
    apply hndel
    obtain ⟨W, hWlen, hWe⟩ := cwalk_proj G ctr hl
    have hWk : ∀ f ∈ W.edges, keyV G T ctr id f ≤ keyV G T ctr id s(ctr p.1, ctr p.2) ∧
        f ≠ s(ctr p.1, ctr p.2) := by
      intro f hf
      obtain ⟨e, he, hec, rfl⟩ := hWe f hf
      have hlt := hlk e he
      refine ⟨?_, fun heq => ?_⟩
      · calc keyV G T ctr id s(ctr e.1, ctr e.2)
            ≤ tri T ctr id e := keyV_le_tri G T ctr id (mem_realSet_of_crossing G ctr hec) hec rfl
          _ ≤ tri T ctr id p := lex_fst_le' hlt
          _ = keyV G T ctr id s(ctr p.1, ctr p.2) := tri_eq_of_isReal G T ctr id hp hreal
      · exact absurd (hreal e hec heq) (not_le.mpr hlt)
    set P := W.bypass
    have hPpath : P.IsPath := W.bypass_isPath
    have hPsub : ∀ f ∈ P.edges, f ∈ W.edges := fun f hf => W.edges_bypass_subset hf
    have hPlen : P.length ≤ W.length := W.length_bypass_le
    have hnot : s(ctr p.1, ctr p.2) ∉ P.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]
      intro h
      exact (hWk _ (hPsub _ h)).2 rfl
    refine ⟨Walk.cons hab P.reverse, ?_, ?_, by simp, ?_⟩
    · rw [Walk.cons_isCycle_iff]
      exact ⟨hPpath.reverse, by
        intro h; exact hnot (by rwa [Sym2.eq_swap] at h ⊢)⟩
    · simp only [Walk.length_cons, Walk.length_reverse]; omega
    · intro f hf
      simp only [Walk.edges_cons, Walk.edges_reverse, List.mem_cons, List.mem_reverse] at hf
      rcases hf with rfl | hf
      · exact le_rfl
      · exact (hWk f (hPsub f hf)).1

/-! ## The output -/

/-- The realizing rule of smallest crossing key. -/
noncomputable def rpK : Sym2 (T : Set V) → V × V :=
  Sym2.lift ⟨fun a b => realK G T ctr id a.1 b.1, fun a b => realK_comm G T ctr id a.1 b.1⟩

theorem rpK_isRealizing : IsRealizing G T ctr (rpK G T ctr id) := by
  intro a b h
  have hne : (realSet G ctr a.1 b.1).Nonempty := realSet_nonempty G T ctr h
  obtain ⟨hr, hmin⟩ := realK_spec G T ctr id hne
  refine ⟨hr, le_antisymm ?_ (minCost_le_cost G T ctr hr)⟩
  obtain ⟨q, hq, hc⟩ := minCost_mem G T ctr hne
  rw [← hc]
  exact cost_le_of_key5_le T ctr id (hmin q hq)

/-- The output in broadcast CONGEST: `T` and the ends of the kept crossing edges. -/
noncomputable def sC (L : ℕ) : Finset V :=
  T ∪ Finset.univ.filter (fun v => ∃ p, Crossing G ctr p ∧ ¬ DelC G T ctr id L p ∧
    (v = p.1 ∨ v = p.2))

theorem key5_eq_ends (hid : Function.Injective id) {p q : V × V}
    (h : key5 T ctr id p = key5 T ctr id q) :
    (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
  simp only [key5, toLex_inj, Prod.mk.injEq] at h
  rcases maxmin_eq h.2.2 h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hid h1, hid h2⟩
  · exact Or.inr ⟨hid h1, hid h2⟩

theorem sC_eq_connSet (hid : Function.Injective id) (hctr : ∀ v, ctr v ∈ T) {L : ℕ}
    (hL : 2 ≤ L) : sC G T ctr id L = connSet G T ctr id L (rpK G T ctr id) := by
  ext v
  simp only [sC, connSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, mem_edgeFinset]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, hnd, hv⟩
    obtain ⟨hreal, hndel⟩ := (delC_iff G T ctr id hid hctr hL hp).mp hnd
    set a : (T : Set V) := ⟨ctr p.1, hctr _⟩
    set b : (T : Set V) := ⟨ctr p.2, hctr _⟩
    refine ⟨s(a, b), ?_, ?_⟩
    · rw [mem_edgeSet, kept, deleteEdges_adj]
      refine ⟨?_, fun hd => hndel ((isDeleted_iff id L hctr a b).mp hd)⟩
      rw [clusterGraph_eq]
      exact crossing_hv G ctr hp
    · have hne : (realSet G ctr (ctr p.1) (ctr p.2)).Nonempty :=
        ⟨p, mem_realSet_of_crossing G ctr hp⟩
      obtain ⟨hr, hmin⟩ := realK_spec G T ctr id hne
      obtain ⟨hrc, hre⟩ := crossing_of_mem_realSet G ctr hp.2 hr
      have heq : key5 T ctr id p = key5 T ctr id (realK G T ctr id (ctr p.1) (ctr p.2)) :=
        le_antisymm (hreal _ hrc hre) (hmin p (mem_realSet_of_crossing G ctr hp))
      simp only [ends, rpK, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton]
      change v = (realK G T ctr id (ctr p.1) (ctr p.2)).1 ∨
        v = (realK G T ctr id (ctr p.1) (ctr p.2)).2
      rcases key5_eq_ends T ctr id hid heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hv | hv
      · exact Or.inl (hv.trans h1)
      · exact Or.inr (hv.trans h2)
      · exact Or.inr (hv.trans h1)
      · exact Or.inl (hv.trans h2)
  · rintro ⟨e, he, hv⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, kept, deleteEdges_adj] at he
      obtain ⟨hadj, hdel⟩ := he
      rw [clusterGraph_eq] at hadj
      replace hadj : (HV G ctr).Adj a.1 b.1 := hadj
      have hndel : ¬ DeletedV G T ctr id L a.1 b.1 :=
        fun hd => hdel ((isDeleted_iff id L hctr a b).mpr hd)
      obtain ⟨hc, h1, h2, -⟩ := orientK_spec G T ctr id hadj
      have hreal : IsReal G T ctr id (orientK G T ctr id a.1 b.1) := by
        intro q hq hqe
        obtain ⟨-, hmin⟩ := realK_spec G T ctr id (realSet_nonempty_hv hadj)
        have hq' : q ∈ realSet G ctr a.1 b.1 := mem_realSet_of_eq G ctr hq (by rw [hqe, h1, h2])
        unfold orientK
        split_ifs
        · exact hmin q hq'
        · rw [key5_swap]; exact hmin q hq'
      have hnd : ¬ DelC G T ctr id L (orientK G T ctr id a.1 b.1) := by
        rw [delC_iff G T ctr id hid hctr hL hc, h1, h2]
        exact ⟨hreal, hndel⟩
      refine ⟨orientK G T ctr id a.1 b.1, hc, hnd, ?_⟩
      simp only [ends, rpK, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hv
      unfold orientK
      split_ifs <;> (try simp only [Prod.fst_swap, Prod.snd_swap]) <;> tauto

end CdsCongest
