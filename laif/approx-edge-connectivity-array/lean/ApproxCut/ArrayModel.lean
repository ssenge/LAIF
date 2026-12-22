import Mathlib
import SmallCut.Certificate

/-!
# Graphs, adjacency arrays, and quantum query algorithms

This module defines simple and weighted graphs, their adjacency array representations,
minimum cut values, the unitary quantum query model `SimpleQAlg`, the junta-sum
degree representation for `T`-query algorithms, and the four-clique graph family used
for the approximate edge connectivity lower bound.
-/

open Finset

namespace RowApproxCut

/-! ## Weighted and simple graphs with adjacency arrays -/

/-- A weighted undirected graph without loops. Weight `0` means there is no edge. -/
@[ext]
structure WGraph (V : Type) where
  w : V → V → ℕ
  symm : ∀ u v, w u v = w v u
  loopless : ∀ v, w v v = 0

section Cut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight of the cut with shore `X`. -/
def WGraph.cut (G : WGraph V) (X : Finset V) : ℕ :=
  ∑ u ∈ X, ∑ v ∈ Xᶜ, G.w u v

/-- `m` is the weight of a minimum cut of `G`. -/
def WGraph.IsMinCut (G : WGraph V) (m : ℕ) : Prop :=
  (∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ G.cut X = m) ∧
    ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → m ≤ G.cut X

/-- The weighted degree of vertex `v`. -/
def WGraph.wdeg (G : WGraph V) (v : V) : ℕ :=
  ∑ u : V, G.w v u

/-- The unweighted degree of vertex `v` in a weighted graph (number of positive-weight edges). -/
def WGraph.udeg (G : WGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun u => 0 < G.w v u)).card

/-- The minimum weighted degree of `G`. -/
noncomputable def WGraph.minWDeg (G : WGraph V) [Nonempty V] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty G.wdeg

theorem WGraph.minWDeg_le (G : WGraph V) [Nonempty V] (v : V) :
    G.minWDeg ≤ G.wdeg v :=
  Finset.inf'_le _ (Finset.mem_univ v)

theorem WGraph.exists_minWDeg (G : WGraph V) [Nonempty V] :
    ∃ v : V, G.wdeg v = G.minWDeg := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.wdeg
  exact ⟨v, hv.symm⟩

/-- All proper nonempty cuts of `V`. -/
noncomputable def properCuts (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter (fun X : Finset V => X.Nonempty ∧ Xᶜ.Nonempty)

theorem properCuts_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) : (properCuts V).Nonempty := by
  have hpos : 0 < Fintype.card V := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp hpos
  let v₀ : V := Classical.arbitrary V
  have hc : ({v₀} : Finset V)ᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcard := Finset.card_add_card_compl ({v₀} : Finset V)
    rw [h, Finset.card_singleton, Finset.card_empty] at hcard
    omega
  exact ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀, hc⟩⟩

/-- The minimum cut weight of `G` when `2 ≤ |V|`. -/
noncomputable def WGraph.minCut (G : WGraph V) (hV : 2 ≤ Fintype.card V) : ℕ :=
  (properCuts V).inf' (properCuts_nonempty hV) G.cut

theorem WGraph.isMinCut_minCut (G : WGraph V) (hV : 2 ≤ Fintype.card V) :
    G.IsMinCut (G.minCut hV) := by
  constructor
  · obtain ⟨X, hX, hXm⟩ := Finset.exists_mem_eq_inf' (properCuts_nonempty hV) G.cut
    rw [properCuts, Finset.mem_filter] at hX
    exact ⟨X, hX.2.1, hX.2.2, hXm.symm⟩
  · intro X hX1 hX2
    exact Finset.inf'_le G.cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX1, hX2⟩)

theorem WGraph.IsMinCut.eq {G : WGraph V} {m₁ m₂ : ℕ}
    (h₁ : G.IsMinCut m₁) (h₂ : G.IsMinCut m₂) : m₁ = m₂ := by
  obtain ⟨⟨X₁, hX₁, hX₁', rfl⟩, hle₁⟩ := h₁
  obtain ⟨⟨X₂, hX₂, hX₂', rfl⟩, hle₂⟩ := h₂
  exact le_antisymm (hle₁ X₂ hX₂ hX₂') (hle₂ X₁ hX₁ hX₁')

theorem WGraph.cut_singleton (G : WGraph V) (v : V) :
    G.cut {v} = G.wdeg v := by
  unfold WGraph.cut WGraph.wdeg
  rw [Finset.sum_singleton]
  have hcompl : ({v} : Finset V)ᶜ = Finset.univ.erase v := by
    ext u; simp [ne_comm]
  rw [hcompl, ← Finset.add_sum_erase Finset.univ (fun u => G.w v u) (Finset.mem_univ v)]
  simp [G.loopless v]

theorem WGraph.minCut_le_minWDeg (G : WGraph V) (hV : 2 ≤ Fintype.card V) :
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    G.minCut hV ≤ G.minWDeg := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minWDeg
  have hc : ({v} : Finset V)ᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hcard := Finset.card_add_card_compl ({v} : Finset V)
    rw [h, Finset.card_singleton, Finset.card_empty] at hcard
    omega
  have hle := (G.isMinCut_minCut hV).2 {v} (Finset.singleton_nonempty v) hc
  rw [G.cut_singleton, hv] at hle
  exact hle

/-- Conversion of a simple graph into a unit-weight `WGraph`. -/
noncomputable def simpleToWGraph (G : SimpleGraph V) : WGraph V where
  w u v := by classical exact if G.Adj u v then 1 else 0
  symm u v := by classical simp [G.adj_comm]
  loopless v := by classical simp

theorem simpleToWGraph_cut (G : SimpleGraph V) (X : Finset V) :
    (simpleToWGraph G).cut X = (SmallCut.cross G.Adj X).card := by
  classical
  unfold WGraph.cut SmallCut.cross simpleToWGraph
  simp only [Finset.card_filter, Finset.sum_product]

/-- Minimum degree of a simple graph when `V` is nonempty. -/
noncomputable def simpleMinDeg (G : SimpleGraph V) [Nonempty V] : ℕ :=
  letI := Classical.decRel G.Adj
  Finset.univ.inf' Finset.univ_nonempty (fun v => G.degree v)

/-- Edge connectivity `λ` of a simple graph when `2 ≤ |V|`. -/
noncomputable def simpleMinCut (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) : ℕ :=
  (simpleToWGraph G).minCut hV

/-- `m` is the edge connectivity of a simple graph `G`. -/
def SimpleIsMinCut (G : SimpleGraph V) (m : ℕ) : Prop :=
  (simpleToWGraph G).IsMinCut m

theorem simpleIsMinCut_minCut (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    SimpleIsMinCut G (simpleMinCut G hV) :=
  (simpleToWGraph G).isMinCut_minCut hV

end Cut

variable {V : Type}

/-- All positive edge weights lie between `1` and `τ`. -/
def WGraph.RatioAtMost (G : WGraph V) (τ : ℕ) : Prop :=
  ∀ u v, G.w u v = 0 ∨ (1 ≤ G.w u v ∧ G.w u v ≤ τ)

/-- Weighted adjacency array: degree of each vertex and `(neighbour, weight)` at index `i`. -/
structure AdjArray (V : Type) where
  deg : V → ℕ
  nbr : V → ℕ → Option (V × ℕ)

/-- Simple adjacency array: degree of each vertex and neighbour at index `i`. -/
structure SimpleAdjArray (V : Type) where
  deg : V → ℕ
  nbr : V → ℕ → Option V

/-- Convert a simple adjacency array to a weighted adjacency array with unit weights. -/
def SimpleAdjArray.toAdjArray (a : SimpleAdjArray V) : AdjArray V where
  deg := a.deg
  nbr v i := (a.nbr v i).map (·, 1)

/-- Convert a weighted adjacency array to a simple adjacency array by forgetting weights. -/
def AdjArray.toSimple (a : AdjArray V) : SimpleAdjArray V where
  deg := a.deg
  nbr v i := (a.nbr v i).map Prod.fst

/-- The weighted array lists the neighbours of each vertex without repetition, in an arbitrary order,
with their weights. -/
def WGraph.Represents (G : WGraph V) (a : AdjArray V) : Prop :=
  ∀ v,
    (∀ i, i < a.deg v → ∃ u, a.nbr v i = some (u, G.w v u) ∧ 0 < G.w v u) ∧
    (∀ i, a.deg v ≤ i → a.nbr v i = none) ∧
    (∀ i j u c d, a.nbr v i = some (u, c) → a.nbr v j = some (u, d) → i = j) ∧
    (∀ u, 0 < G.w v u → ∃ i c, a.nbr v i = some (u, c))

/-- The simple array lists the neighbours of each vertex without repetition, in an arbitrary order. -/
def SimpleRepresents (G : SimpleGraph V) (a : SimpleAdjArray V) : Prop :=
  ∀ v,
    (∀ i, i < a.deg v → ∃ u, a.nbr v i = some u ∧ G.Adj v u) ∧
    (∀ i, a.deg v ≤ i → a.nbr v i = none) ∧
    (∀ i j u, a.nbr v i = some u → a.nbr v j = some u → i = j) ∧
    (∀ u, G.Adj v u → ∃ i, a.nbr v i = some u)

theorem simpleRepresents_iff_wgraph {V : Type} (G : SimpleGraph V) (a : SimpleAdjArray V) :
    SimpleRepresents G a ↔ (simpleToWGraph G).Represents a.toAdjArray := by
  classical
  constructor
  · intro h v
    obtain ⟨h1, h2, h3, h4⟩ := h v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, hu, hadj⟩ := h1 i hi
      refine ⟨u, ?_, ?_⟩
      · simp [SimpleAdjArray.toAdjArray, hu, simpleToWGraph, hadj]
      · simp [simpleToWGraph, hadj]
    · intro i hi
      simp [SimpleAdjArray.toAdjArray, h2 i hi]
    · intro i j u c d hi hj
      simp only [SimpleAdjArray.toAdjArray, Option.map_eq_some_iff] at hi hj
      obtain ⟨u₁, hu₁, hEq₁⟩ := hi
      obtain ⟨u₂, hu₂, hEq₂⟩ := hj
      have hu₁Eq : u₁ = u := congrArg Prod.fst hEq₁
      have hu₂Eq : u₂ = u := congrArg Prod.fst hEq₂
      rw [hu₁Eq] at hu₁
      rw [hu₂Eq] at hu₂
      exact h3 i j u hu₁ hu₂
    · intro u hu
      have hadj : G.Adj v u := by
        simp only [simpleToWGraph] at hu
        split_ifs at hu with h'
        · exact h'
        · omega
      obtain ⟨i, hi⟩ := h4 u hadj
      exact ⟨i, 1, by simp [SimpleAdjArray.toAdjArray, hi]⟩
  · intro h v
    obtain ⟨h1, h2, h3, h4⟩ := h v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, hu, hpos⟩ := h1 i hi
      simp only [SimpleAdjArray.toAdjArray, Option.map_eq_some_iff] at hu
      obtain ⟨u', hu', hpair⟩ := hu
      have huEq : u' = u := congrArg Prod.fst hpair
      subst huEq
      have hadj : G.Adj v u' := by
        simp only [simpleToWGraph] at hpos
        split_ifs at hpos with h'
        · exact h'
        · omega
      exact ⟨u', hu', hadj⟩
    · intro i hi
      have := h2 i hi
      simp [SimpleAdjArray.toAdjArray] at this
      exact this
    · intro i j u hi hj
      exact h3 i j u 1 1 (by simp [SimpleAdjArray.toAdjArray, hi])
        (by simp [SimpleAdjArray.toAdjArray, hj])
    · intro u hadj
      have hpos : 0 < (simpleToWGraph G).w v u := by simp [simpleToWGraph, hadj]
      obtain ⟨i, c, hc⟩ := h4 u hpos
      simp only [SimpleAdjArray.toAdjArray, Option.map_eq_some_iff] at hc
      obtain ⟨u', hu', hpair⟩ := hc
      have huEq : u' = u := congrArg Prod.fst hpair
      subst huEq
      exact ⟨i, hu'⟩

theorem simpleToWGraph_ratio (G : SimpleGraph V) : (simpleToWGraph G).RatioAtMost 1 := by
  classical
  intro u v
  simp only [simpleToWGraph]
  split_ifs <;> simp

theorem WGraph.Represents.deg_eq [Fintype V] [DecidableEq V] {G : WGraph V} {a : AdjArray V}
    (ha : G.Represents a) (v : V) : a.deg v = G.udeg v := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := ha v
  let S := Finset.univ.filter (fun u => 0 < G.w v u)
  change a.deg v = S.card
  let f : Fin (a.deg v) → S := fun i =>
    ⟨match a.nbr v i.1 with | some p => p.1 | none => v, by
      obtain ⟨u, hu, hpos⟩ := h1 i.1 i.2
      simp only [hu]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    obtain ⟨u₁, hu₁, _⟩ := h1 i.1 i.2
    obtain ⟨u₂, hu₂, _⟩ := h1 j.1 j.2
    have hval := congrArg Subtype.val hij
    have huEq : u₁ = u₂ := by simpa [f, hu₁, hu₂] using hval
    subst huEq
    exact Fin.ext (h3 i.1 j.1 u₁ _ _ hu₁ hu₂)
  have hf_surj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    have hpos : 0 < G.w v u := (Finset.mem_filter.mp hu).2
    obtain ⟨i, c, hi⟩ := h4 u hpos
    have hlt : i < a.deg v := by
      by_contra hge
      have := h2 i (Nat.le_of_not_lt hge)
      simp [this] at hi
    refine ⟨⟨i, hlt⟩, Subtype.ext ?_⟩
    simp [f, hi]
  have heq := Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  simpa [Fintype.card_fin, Fintype.card_coe] using heq

theorem WGraph.Represents.deg_lt_card [Fintype V] [DecidableEq V] {G : WGraph V} {a : AdjArray V}
    (ha : G.Represents a) (v : V) : a.deg v < Fintype.card V := by
  rw [ha.deg_eq v]
  unfold WGraph.udeg
  have hsub : Finset.univ.filter (fun u => 0 < G.w v u) ⊆ Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have h0 := G.loopless v
    rw [heq] at hu
    omega
  calc (Finset.univ.filter (fun u => 0 < G.w v u)).card
      ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    _ < Fintype.card V := Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.one_pos

theorem SimpleRepresents.deg_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : SimpleAdjArray V} [DecidableRel G.Adj] (ha : SimpleRepresents G a) (v : V) :
    a.deg v = G.degree v := by
  have hw := (simpleRepresents_iff_wgraph G a).1 ha
  have hd := hw.deg_eq v
  change a.deg v = (simpleToWGraph G).udeg v at hd
  rw [hd, ← G.card_neighborFinset_eq_degree]
  unfold WGraph.udeg
  have hset : Finset.univ.filter (fun u => 0 < (simpleToWGraph G).w v u) = G.neighborFinset v := by
    rw [Finset.ext_iff]
    intro u
    rw [Finset.mem_filter, G.mem_neighborFinset]
    simp only [Finset.mem_univ, true_and, simpleToWGraph]
    by_cases h : G.Adj v u <;> simp [h]
  rw [hset]

/-! ## Quantum query algorithms on simple adjacency arrays -/

/-- A query position: a degree query or an entry of a neighbour list. -/
abbrev QPos (V : Type) := V ⊕ (V × ℕ)

/-- A query answer in the simple adjacency array model. -/
abbrev SimpleAns (V : Type) := ℕ ⊕ Option V

/-- The answer at a position in a simple adjacency array. -/
def SimpleAdjArray.entry (a : SimpleAdjArray V) : QPos V → SimpleAns V
  | .inl v => .inl (a.deg v)
  | .inr p => .inr (a.nbr p.1 p.2)

/-- A `T`-query quantum algorithm on basis `S` accessing a simple adjacency array,
producing real-valued outputs. -/
structure SimpleQAlg (V : Type) (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] where
  pos : S → QPos V
  phase : S → SimpleAns V → ℂ
  normSq_phase : ∀ s r, Complex.normSq (phase s r) = 1
  U : Fin (T + 1) → Matrix.unitaryGroup S ℂ
  init : S
  out : S → ℝ

section QAlgProofs

variable {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The phase of one query. -/
noncomputable def SimpleQAlg.oracle (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (s : S) : ℂ :=
  q.phase s (a.entry (q.pos s))

/-- The quantum state after `t` queries. -/
noncomputable def SimpleQAlg.state (q : SimpleQAlg V T S) (a : SimpleAdjArray V) :
    (t : ℕ) → t ≤ T → S → ℂ
  | 0, _ => (q.U ⟨0, Nat.succ_pos T⟩ : Matrix S S ℂ).mulVec (Pi.single q.init 1)
  | t + 1, h => (q.U ⟨t + 1, Nat.succ_lt_succ h⟩ : Matrix S S ℂ).mulVec
      fun s => q.oracle a s * q.state a t (Nat.le_of_succ_le h) s

/-- The probability that the measurement outcome satisfies `P`. -/
noncomputable def SimpleQAlg.prob (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (P : ℝ → Prop)
    [DecidablePred P] : ℝ :=
  ∑ s, if P (q.out s) then Complex.normSq (q.state a T le_rfl s) else 0

/-- The algorithm outputs a `(1 ± ε)`-approximation of `λ` with probability at least `2/3`
on all simple graphs on `V` with `λ ∈ [L, 4L]`. -/
def SimpleQAlg.ComputesApprox [Fintype V] [DecidableEq V] (q : SimpleQAlg V T S)
    (hV : 2 ≤ Fintype.card V) (ε L : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) (a : SimpleAdjArray V), SimpleRepresents G a →
    L ≤ (simpleMinCut G hV : ℝ) → (simpleMinCut G hV : ℝ) ≤ 4 * L →
    2 / 3 ≤ q.prob a (fun z => (1 - ε) * (simpleMinCut G hV : ℝ) ≤ z ∧
      z ≤ (1 + ε) * (simpleMinCut G hV : ℝ))

theorem sum_normSq_mulVec (U : Matrix.unitaryGroup S ℂ) (v : S → ℂ) :
    ∑ s, Complex.normSq ((U : Matrix S S ℂ).mulVec v s) = ∑ s, Complex.normSq (v s) := by
  have hstar : star (U : Matrix S S ℂ) * (U : Matrix S S ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have h : star ((U : Matrix S S ℂ).mulVec v) ⬝ᵥ (U : Matrix S S ℂ).mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hstar, Matrix.vecMul_one]
  have hconv : ∀ w : S → ℂ, star w ⬝ᵥ w = ((∑ s, Complex.normSq (w s) : ℝ) : ℂ) := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact sum_congr rfl fun s _ => (Complex.normSq_eq_conj_mul_self).symm
  rw [hconv, hconv] at h
  exact_mod_cast h

theorem SimpleQAlg.sum_normSq_state (q : SimpleQAlg V T S) (a : SimpleAdjArray V) :
    ∀ (t : ℕ) (ht : t ≤ T), ∑ s, Complex.normSq (q.state a t ht s) = 1 := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp only [SimpleQAlg.state]
    rw [sum_normSq_mulVec, sum_eq_single q.init]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  | succ t ih =>
    intro ht
    simp only [SimpleQAlg.state]
    rw [sum_normSq_mulVec, ← ih (Nat.le_of_succ_le ht)]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, SimpleQAlg.oracle, q.normSq_phase, one_mul]

theorem SimpleQAlg.prob_nonneg (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (P : ℝ → Prop)
    [DecidablePred P] : 0 ≤ q.prob a P := by
  unfold SimpleQAlg.prob
  refine sum_nonneg fun s _ => ?_
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem SimpleQAlg.prob_mono (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (P Q : ℝ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m → Q m) : q.prob a P ≤ q.prob a Q := by
  unfold SimpleQAlg.prob
  refine sum_le_sum fun s _ => ?_
  by_cases hP : P (q.out s)
  · simp [hP, h _ hP]
  · simp only [hP, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

theorem SimpleQAlg.prob_add_le (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (P Q : ℝ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m → ¬ Q m) : q.prob a P + q.prob a Q ≤ 1 := by
  rw [← q.sum_normSq_state a T le_rfl]
  unfold SimpleQAlg.prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hP : P (q.out s)
  · simp [hP, h _ hP]
  · simp only [hP, ite_false, zero_add]
    split_ifs
    · exact le_rfl
    · exact Complex.normSq_nonneg _

theorem SimpleQAlg.prob_le_one (q : SimpleQAlg V T S) (a : SimpleAdjArray V) (P : ℝ → Prop)
    [DecidablePred P] : q.prob a P ≤ 1 := by
  have h := q.prob_add_le a P (fun _ => False) (fun _ _ => not_false)
  have h0 := q.prob_nonneg a (fun _ => False)
  linarith

/-- `R` is a sum of functions that each depend on at most `D` bits of `x`
(multilinear polynomial of degree at most `D`). -/
def IsJuntaSum {ι : Type} (D : ℕ) (R : (ι → Bool) → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (I : κ → Finset ι) (g : κ → (ι → Bool) → ℝ),
    (∀ k, (I k).card ≤ D ∧ ∀ x y : ι → Bool, (∀ i ∈ I k, x i = y i) → g k x = g k y) ∧
      ∀ x, R x = ∑ k, g k x

/-- Phase accumulated along a path of basis states. -/
noncomputable def SimpleQAlg.pathPhase (q : SimpleQAlg V T S) (a : SimpleAdjArray V) {t : ℕ}
    (p : Fin t → S) : ℂ :=
  ∏ i, q.oracle a (p i)

theorem SimpleQAlg.exists_path_expansion (q : SimpleQAlg V T S) :
    ∀ (t : ℕ) (ht : t ≤ T), ∃ amp : (Fin t → S) → S → ℂ, ∀ (a : SimpleAdjArray V) (s : S),
      q.state a t ht s = ∑ p, amp p s * q.pathPhase a p := by
  intro t
  induction t with
  | zero =>
    intro ht
    refine ⟨fun _ s => (q.U ⟨0, Nat.succ_pos T⟩ : Matrix S S ℂ).mulVec (Pi.single q.init 1) s, ?_⟩
    intro a s
    simp [SimpleQAlg.state, SimpleQAlg.pathPhase]
  | succ t ih =>
    intro ht
    obtain ⟨amp, hamp⟩ := ih (Nat.le_of_succ_le ht)
    refine ⟨fun p s => (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ) s (p (Fin.last t))
      * amp (Fin.init p) (p (Fin.last t)), ?_⟩
    intro a s
    have hL : q.state a (t + 1) ht s = ∑ s', (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ) s s'
        * (q.oracle a s' * q.state a t (Nat.le_of_succ_le ht) s') := rfl
    rw [hL, ← (Fin.snocEquiv fun _ : Fin (t + 1) => S).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s' _ => ?_
    rw [hamp a s', mul_sum, mul_sum]
    refine sum_congr rfl fun p₀ _ => ?_
    have hphase : q.pathPhase a ((Fin.snocEquiv fun _ : Fin (t + 1) => S) (s', p₀))
        = q.pathPhase a p₀ * q.oracle a s' := by
      simp [SimpleQAlg.pathPhase, Fin.prod_univ_castSucc, Fin.snocEquiv]
    have hinit : Fin.init ((Fin.snocEquiv fun _ : Fin (t + 1) => S) (s', p₀)) = p₀ := by
      simp [Fin.snocEquiv]
    have hlast : ((Fin.snocEquiv fun _ : Fin (t + 1) => S) (s', p₀)) (Fin.last t) = s' := by
      simp [Fin.snocEquiv]
    simp only [hphase, hinit, hlast]
    ring

/-- Polynomial degree bound for `T`-query quantum algorithms ([12, Section 4]):
if every query position reads at most one bit of `x`, then `q.prob` is a `2T`-junta sum. -/
theorem SimpleQAlg.isJuntaSum_prob (q : SimpleQAlg V T S) {ι : Type} [DecidableEq ι]
    (a : (ι → Bool) → SimpleAdjArray V) (loc : QPos V → Option ι)
    (hloc : ∀ (p : QPos V) (x y : ι → Bool),
      (∀ i, loc p = some i → x i = y i) → (a x).entry p = (a y).entry p)
    (P : ℝ → Prop) [DecidablePred P] :
    IsJuntaSum (2 * T) fun x => q.prob (a x) P := by
  classical
  obtain ⟨amp, hamp⟩ := q.exists_path_expansion T le_rfl
  let J : (Fin T → S) → Finset ι := fun p => univ.biUnion fun i => (loc (q.pos (p i))).toFinset
  have hJ : ∀ p, (J p).card ≤ T := by
    intro p
    calc (J p).card ≤ ∑ i : Fin T, (loc (q.pos (p i))).toFinset.card := card_biUnion_le
      _ ≤ ∑ _i : Fin T, 1 := by
        refine sum_le_sum fun i _ => ?_
        cases loc (q.pos (p i)) <;> simp
      _ = T := by simp
  have hpath : ∀ (p : Fin T → S) (x y : ι → Bool), (∀ i ∈ J p, x i = y i) →
      q.pathPhase (a x) p = q.pathPhase (a y) p := by
    intro p x y h
    refine prod_congr rfl fun i _ => ?_
    unfold SimpleQAlg.oracle
    rw [hloc (q.pos (p i)) x y]
    intro l hl
    refine h l (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
    simp [hl]
  refine ⟨S × (Fin T → S) × (Fin T → S), inferInstance, fun k => J k.2.1 ∪ J k.2.2,
    fun k x => if P (q.out k.1) then
      (amp k.2.1 k.1 * q.pathPhase (a x) k.2.1
        * (starRingEnd ℂ) (amp k.2.2 k.1 * q.pathPhase (a x) k.2.2)).re else 0, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_⟩
    · calc _ ≤ _ := card_union_le _ _
        _ ≤ T + T := add_le_add (hJ _) (hJ _)
        _ = 2 * T := by ring
    · intro x y h
      dsimp only
      rw [hpath k.2.1 x y fun i hi => h i (mem_union_left _ hi),
        hpath k.2.2 x y fun i hi => h i (mem_union_right _ hi)]
  · intro x
    unfold SimpleQAlg.prob
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : P (q.out s)
    · simp only [hs, ite_true]
      rw [Fintype.sum_prod_type]
      have h1 : ((Complex.normSq (q.state (a x) T le_rfl s) : ℝ) : ℂ)
          = q.state (a x) T le_rfl s * (starRingEnd ℂ) (q.state (a x) T le_rfl s) :=
        (Complex.mul_conj _).symm
      have h2 : Complex.normSq (q.state (a x) T le_rfl s)
          = (q.state (a x) T le_rfl s * (starRingEnd ℂ) (q.state (a x) T le_rfl s)).re := by
        rw [← h1, Complex.ofReal_re]
      rw [h2, hamp (a x) s, map_sum, sum_mul_sum, Complex.re_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Complex.re_sum]
    · simp [hs]

end QAlgProofs

/-! ## The four-clique lower-bound graph family (unit weight) -/

/-- The four vertex classes of the lower-bound graph family. -/
inductive Cls
  | A | B | D | C
  deriving DecidableEq

instance : Fintype Cls := ⟨{.A, .B, .D, .C}, by intro c; cases c <;> simp⟩

theorem Cls.sum_univ {β : Type} [AddCommMonoid β] (f : Cls → β) :
    ∑ c, f c = f .A + (f .B + (f .D + f .C)) := by
  have h : (univ : Finset Cls) = {Cls.A, Cls.B, Cls.D, Cls.C} := rfl
  rw [h]
  simp [sum_insert]

section Family

variable {t : ℕ} [NeZero t]

/-- Vertices of the four-clique family: `4 * t` vertices. -/
abbrev Vx (t : ℕ) := Cls × ZMod t

/-- Input cell indices: `t * t` bits. -/
abbrev Cell (t : ℕ) := ZMod t × ZMod t

theorem card_vx : Fintype.card (Vx t) = 4 * t := by
  have hcls : Fintype.card Cls = 4 := rfl
  simp [Fintype.card_prod, hcls, ZMod.card]

/-- Indicator of a true bit. -/
def ind (b : Bool) : ℕ := cond b 1 0

/-- Indicator of a false bit. -/
def nind (b : Bool) : ℕ := cond b 0 1

/-- Cross-class weights for the four-cycle gadget. -/
def crossW (x : Cell t → Bool) : Cls → Cls → ZMod t → ZMod t → ℕ
  | .A, .B, i, l => ind (x (i, l - i))
  | .B, .A, l, i => ind (x (i, l - i))
  | .A, .C, i, j => nind (x (i, j))
  | .C, .A, j, i => nind (x (i, j))
  | .B, .D, l, i => nind (x (i, l - i))
  | .D, .B, i, l => nind (x (i, l - i))
  | .D, .C, i, j => ind (x (i, j))
  | .C, .D, j, i => ind (x (i, j))
  | _, _, _, _ => 0

/-- Weighted graph of the lower-bound family with clique weight `1` (simple graph). -/
def famWGraph (x : Cell t → Bool) : WGraph (Vx t) where
  w u v := if u.1 = v.1 then (if u.2 = v.2 then 0 else 1) else crossW x u.1 v.1 u.2 v.2
  symm := by
    rintro ⟨c, i⟩ ⟨c', j⟩
    cases c <;> cases c' <;> simp [crossW, eq_comm]
  loopless := by
    rintro ⟨c, i⟩
    simp

/-- Simple graph of the lower-bound family. -/
def famGraph (x : Cell t → Bool) : SimpleGraph (Vx t) where
  Adj u v := (famWGraph x).w u v = 1
  symm := ⟨fun u v h => by rw [(famWGraph x).symm u v] at h; exact h⟩
  loopless := ⟨fun u h => by simp [(famWGraph x).loopless u] at h⟩

theorem famGraph_toWGraph (x : Cell t → Bool) :
    simpleToWGraph (famGraph x) = famWGraph x := by
  classical
  ext u v
  simp only [simpleToWGraph, famGraph]
  have hb : ∀ b : Bool, ind b = 0 ∨ ind b = 1 := fun b => by cases b <;> simp [ind]
  have hb' : ∀ b : Bool, nind b = 0 ∨ nind b = 1 := fun b => by cases b <;> simp [nind]
  rcases u with ⟨c, i⟩
  rcases v with ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    by_cases hij : i = j
    · simp [famWGraph, hij]
    · simp [famWGraph, hij]
  · have hcr : crossW x c c' i j = 0 ∨ crossW x c c' i j = 1 := by
      cases c <;> cases c' <;> simp only [crossW] <;>
        first | exact hb _ | exact hb' _ | simp
    simp only [famWGraph, hc, ↓reduceIte]
    rcases hcr with h | h <;> simp [h]

/-- Hamming weight of `x`. -/
def wtX (x : Cell t → Bool) : ℕ := ∑ e, ind (x e)

/-- Number of false bits in `x`. -/
def wtY (x : Cell t → Bool) : ℕ := ∑ e, nind (x e)

theorem wtX_add_wtY (x : Cell t → Bool) : wtX x + wtY x = t * t := by
  unfold wtX wtY
  rw [← sum_add_distrib]
  have h : ∀ e, ind (x e) + nind (x e) = 1 := fun e => by cases x e <;> rfl
  simp [h, ZMod.card]

theorem ind_pos {b : Bool} (h : 0 < ind b) : b = true := by
  cases b <;> simp [ind] at h ⊢

theorem nind_pos {b : Bool} (h : 0 < nind b) : b = false := by
  cases b <;> simp [nind] at h ⊢

def mass (x : Cell t → Bool) (c c' : Cls) : ℕ := ∑ i, ∑ j, crossW x c c' i j

theorem sum_shift (f : Cell t → ℕ) :
    ∑ i : ZMod t, ∑ l : ZMod t, f (i, l - i) = ∑ e, f e := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  exact (Equiv.subRight i).sum_comp fun j => f (i, j)

theorem mass_ab (x : Cell t → Bool) : mass x .A .B = wtX x := sum_shift fun e => ind (x e)
theorem mass_ba (x : Cell t → Bool) : mass x .B .A = wtX x := by
  unfold mass; rw [sum_comm]; exact sum_shift fun e => ind (x e)
theorem mass_db (x : Cell t → Bool) : mass x .D .B = wtY x := sum_shift fun e => nind (x e)
theorem mass_bd (x : Cell t → Bool) : mass x .B .D = wtY x := by
  unfold mass; rw [sum_comm]; exact sum_shift fun e => nind (x e)
theorem mass_ac (x : Cell t → Bool) : mass x .A .C = wtY x := by
  unfold mass wtY; rw [Fintype.sum_prod_type]; rfl
theorem mass_ca (x : Cell t → Bool) : mass x .C .A = wtY x := by
  unfold mass wtY; rw [sum_comm, Fintype.sum_prod_type]; rfl
theorem mass_dc (x : Cell t → Bool) : mass x .D .C = wtX x := by
  unfold mass wtX; rw [Fintype.sum_prod_type]; rfl
theorem mass_cd (x : Cell t → Bool) : mass x .C .D = wtX x := by
  unfold mass wtX; rw [sum_comm, Fintype.sum_prod_type]; rfl
theorem mass_ad (x : Cell t → Bool) : mass x .A .D = 0 := by simp [mass, crossW]
theorem mass_da (x : Cell t → Bool) : mass x .D .A = 0 := by simp [mass, crossW]
theorem mass_bc (x : Cell t → Bool) : mass x .B .C = 0 := by simp [mass, crossW]
theorem mass_cb (x : Cell t → Bool) : mass x .C .B = 0 := by simp [mass, crossW]

theorem cut_eq_ite (x : Cell t → Bool) (X : Finset (Vx t)) :
    (famWGraph x).cut X = ∑ u, ∑ v, if u ∈ X ∧ v ∉ X then (famWGraph x).w u v else 0 := by
  unfold WGraph.cut
  have h1 : ∀ u, ∑ v ∈ Xᶜ, (famWGraph x).w u v = ∑ v, if v ∉ X then (famWGraph x).w u v else 0 := by
    intro u
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v; simp
  have h2 : ∑ u ∈ X, ∑ v ∈ Xᶜ, (famWGraph x).w u v
      = ∑ u, if u ∈ X then ∑ v ∈ Xᶜ, (famWGraph x).w u v else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u; simp
  rw [h2]
  refine sum_congr rfl fun u _ => ?_
  rw [h1]
  by_cases hu : u ∈ X <;> simp [hu]

theorem cut_ge_split (x : Cell t → Bool) (X : Finset (Vx t)) (c : Cls) (i j : ZMod t)
    (hi : (c, i) ∈ X) (hj : (c, j) ∉ X) : t - 1 ≤ (famWGraph x).cut X := by
  classical
  let e : ZMod t ↪ Vx t := ⟨fun a => (c, a), fun a b h => (Prod.ext_iff.1 h).2⟩
  let A : Finset (ZMod t) := univ.filter fun a => (c, a) ∈ X
  have hsub : A.map e ⊆ X := by
    intro u hu; obtain ⟨a, ha, rfl⟩ := mem_map.1 hu; exact (mem_filter.1 ha).2
  have hsub' : Aᶜ.map e ⊆ Xᶜ := by
    intro u hu; obtain ⟨a, ha, rfl⟩ := mem_map.1 hu
    rw [mem_compl] at ha ⊢; intro hX; exact ha (mem_filter.2 ⟨mem_univ _, hX⟩)
  have hw : ∀ a ∈ A, ∀ b ∈ Aᶜ, (famWGraph x).w (e a) (e b) = 1 := by
    intro a ha b hb
    have hne : a ≠ b := by rintro rfl; exact (mem_compl.1 hb) ha
    show (famWGraph x).w (c, a) (c, b) = 1
    simp [famWGraph, hne]
  have hs : 1 ≤ A.card := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have hs' : 1 ≤ Aᶜ.card := card_pos.2 ⟨j, mem_compl.2 fun h => hj (mem_filter.1 h).2⟩
  have hsum : A.card + Aᶜ.card = t := by rw [card_add_card_compl, ZMod.card]
  have hnum : t - 1 ≤ A.card * Aᶜ.card := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs'
    rw [hp, hr] at hsum ⊢
    have : t - 1 = p + r + 1 := by omega
    rw [this]; nlinarith [Nat.zero_le (p * r)]
  calc t - 1 ≤ A.card * Aᶜ.card := hnum
    _ = ∑ a ∈ A, ∑ b ∈ Aᶜ, (famWGraph x).w (e a) (e b) := by
      rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hw a ha b hb]
      simp [mul_comm]
    _ = ∑ u ∈ A.map e, ∑ v ∈ Aᶜ.map e, (famWGraph x).w u v := by simp only [sum_map]
    _ ≤ ∑ u ∈ A.map e, ∑ v ∈ Xᶜ, (famWGraph x).w u v :=
      sum_le_sum fun u _ => sum_le_sum_of_subset hsub'
    _ ≤ (famWGraph x).cut X := sum_le_sum_of_subset hsub

theorem cut_union (x : Cell t → Bool) (X : Finset (Vx t)) (S : Cls → Bool)
    (hX : ∀ c i, (c, i) ∈ X ↔ S c = true) :
    (famWGraph x).cut X = ∑ c, ∑ c', if S c = true ∧ S c' = false then mass x c c' else 0 := by
  have key : ∀ c i c' j, (if (c, i) ∈ X ∧ (c', j) ∉ X then (famWGraph x).w (c, i) (c', j) else 0)
      = if S c = true ∧ S c' = false then crossW x c c' i j else 0 := by
    intro c i c' j
    by_cases h : S c = true ∧ S c' = false
    · have hc : c ≠ c' := by rintro rfl; simp [h.1] at h
      simp [famWGraph, hX, h, hc]
    · have h' : ¬ ((c, i) ∈ X ∧ (c', j) ∉ X) := by rw [hX, hX]; simpa using h
      simp [h, h']
  rw [cut_eq_ite]
  simp only [Fintype.sum_prod_type, key]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c' _ => ?_
  by_cases h : S c = true ∧ S c' = false
  · simp [h, mass]
  · simp [h]

theorem fam_isMinCut (x : Cell t → Bool) (h1 : 2 * wtX x ≤ t - 1) (h2 : 2 * wtX x ≤ t * t) :
    SimpleIsMinCut (famGraph x) (2 * wtX x) := by
  classical
  change (simpleToWGraph (famGraph x)).IsMinCut (2 * wtX x)
  rw [famGraph_toWGraph]
  have hsum := wtX_add_wtY x
  refine ⟨⟨univ.filter fun v => v.1 = .A ∨ v.1 = .C, ⟨(.A, 0), by simp⟩, ⟨(.B, 0), by simp⟩, ?_⟩, ?_⟩
  · rw [cut_union x _ (fun c => decide (c = .A ∨ c = .C)) (by intro c i; simp)]
    simp [Cls.sum_univ, mass_ab, mass_ad, mass_cb, mass_cd]
    omega
  · intro X hX hX'
    by_cases hsplit : ∃ c i j, (c, i) ∈ X ∧ (c, j) ∉ X
    · obtain ⟨c, i, j, hi, hj⟩ := hsplit
      exact h1.trans (cut_ge_split x X c i j hi hj)
    · push Not at hsplit
      let S : Cls → Bool := fun c => decide ((c, (0 : ZMod t)) ∈ X)
      have hS : ∀ c i, (c, i) ∈ X ↔ S c = true := by
        intro c i; simp only [S, decide_eq_true_eq]
        exact ⟨fun h => hsplit c i 0 h, fun h => hsplit c 0 i h⟩
      obtain ⟨⟨c₁, i₁⟩, hu⟩ := hX
      obtain ⟨⟨c₂, i₂⟩, hv⟩ := hX'
      have hT : S c₁ = true := (hS c₁ i₁).1 hu
      have hF : S c₂ = false := by
        have : ¬ S c₂ = true := fun h => (mem_compl.1 hv) ((hS c₂ i₂).2 h)
        simpa using this
      rw [cut_union x X S hS]
      simp only [Cls.sum_univ, mass_ab, mass_ba, mass_ac, mass_ca, mass_bd, mass_db, mass_dc, mass_cd,
        mass_ad, mass_da, mass_bc, mass_cb]
      generalize t * t = N at *
      generalize wtX x = W at *
      generalize wtY x = Y at *
      have hTF : (S .A = true ∨ S .B = true ∨ S .D = true ∨ S .C = true) ∧
          (S .A = false ∨ S .B = false ∨ S .D = false ∨ S .C = false) := by
        constructor
        · cases c₁ <;> simp [hT]
        · cases c₂ <;> simp [hF]
      generalize S .A = sa at *
      generalize S .B = sb at *
      generalize S .D = sd at *
      generalize S .C = sc at *
      cases sa <;> cases sb <;> cases sd <;> cases sc <;> simp at hTF ⊢ <;> omega

theorem fam_minCut_eq (ht : 2 ≤ 4 * t) (x : Cell t → Bool)
    (h1 : 2 * wtX x ≤ t - 1) (h2 : 2 * wtX x ≤ t * t) :
    simpleMinCut (famGraph x) (by rw [card_vx]; exact ht) = 2 * wtX x := by
  have hmc1 := simpleIsMinCut_minCut (famGraph x) (by rw [card_vx]; exact ht)
  have hmc2 := fam_isMinCut x h1 h2
  exact hmc1.eq hmc2

/-- List positions of a vertex in the four-clique family. -/
abbrev Slot (t : ℕ) := {z : ZMod t // z ≠ 0} ⊕ ZMod t

/-- The neighbour in a list position. -/
def famSlot (x : Cell t → Bool) : Vx t → Slot t → Vx t
  | (c, i), .inl z => (c, i + z.1)
  | (.A, i), .inr j => if x (i, j) then (.B, i + j) else (.C, j)
  | (.B, l), .inr j => if x (l - j, j) then (.A, l - j) else (.D, l - j)
  | (.D, i), .inr j => if x (i, j) then (.C, j) else (.B, i + j)
  | (.C, j), .inr i => if x (i, j) then (.D, i) else (.A, i)

noncomputable def slotEquiv (t : ℕ) [NeZero t] : Fin (Fintype.card (Slot t)) ≃ Slot t :=
  (Fintype.equivFin (Slot t)).symm

/-- Simple adjacency array of `famGraph x`. -/
noncomputable def famArr (x : Cell t → Bool) : SimpleAdjArray (Vx t) where
  deg _ := Fintype.card (Slot t)
  nbr v i := if h : i < Fintype.card (Slot t) then some (famSlot x v (slotEquiv t ⟨i, h⟩)) else none

omit [NeZero t] in
theorem famSlot_adj (x : Cell t → Bool) (v : Vx t) (p : Slot t) :
    (famGraph x).Adj v (famSlot x v p) := by
  show (famWGraph x).w v (famSlot x v p) = 1
  obtain ⟨c, i⟩ := v
  rcases p with z | j
  · have hz : i ≠ i + z.1 := by intro h; exact z.2 (by simpa using h.symm)
    simp [famSlot, famWGraph, hz]
  · cases c <;> simp only [famSlot] <;> split_ifs with hx <;> simp [famWGraph, crossW, ind, nind, hx]

omit [NeZero t] in
theorem famSlot_inj (x : Cell t → Bool) (v : Vx t) (p p' : Slot t)
    (h : famSlot x v p = famSlot x v p') : p = p' := by
  obtain ⟨c, i⟩ := v
  rcases p with z | j <;> rcases p' with z' | j'
  · have hz : z.1 = z'.1 := by simpa [famSlot] using h
    exact congrArg Sum.inl (Subtype.ext hz)
  · exfalso; cases c <;> simp only [famSlot] at h <;> split_ifs at h <;> simp at h
  · exfalso; cases c <;> simp only [famSlot] at h <;> split_ifs at h <;> simp at h
  · congr 1; cases c <;> simp only [famSlot] at h <;> split_ifs at h <;> simp_all

omit [NeZero t] in
theorem famSlot_surj (x : Cell t → Bool) (v u : Vx t) (h : (famGraph x).Adj v u) :
    ∃ p, famSlot x v p = u := by
  have hw : 0 < (famWGraph x).w v u := by rw [show (famWGraph x).w v u = 1 from h]; omega
  obtain ⟨c, i⟩ := v
  obtain ⟨c', j⟩ := u
  by_cases hc : c = c'
  · subst hc
    have hij : i ≠ j := by rintro rfl; simp [famWGraph] at hw
    exact ⟨.inl ⟨j - i, sub_ne_zero.2 hij.symm⟩, by simp [famSlot]⟩
  · have hcr : 0 < crossW x c c' i j := by simpa [famWGraph, hc] using hw
    cases c <;> cases c' <;> simp only [crossW] at hcr
    · exact absurd rfl hc
    · exact ⟨.inr (j - i), by simp [famSlot, ind_pos hcr]⟩
    · exact absurd hcr (lt_irrefl 0)
    · exact ⟨.inr j, by simp [famSlot, nind_pos hcr]⟩
    · exact ⟨.inr (i - j), by simp [famSlot, ind_pos hcr, sub_sub_cancel]⟩
    · exact absurd rfl hc
    · exact ⟨.inr (i - j), by simp [famSlot, nind_pos hcr, sub_sub_cancel]⟩
    · exact absurd hcr (lt_irrefl 0)
    · exact absurd hcr (lt_irrefl 0)
    · exact ⟨.inr (j - i), by simp [famSlot, nind_pos hcr]⟩
    · exact absurd rfl hc
    · exact ⟨.inr j, by simp [famSlot, ind_pos hcr]⟩
    · exact ⟨.inr j, by simp [famSlot, nind_pos hcr]⟩
    · exact absurd hcr (lt_irrefl 0)
    · exact ⟨.inr j, by simp [famSlot, ind_pos hcr]⟩
    · exact absurd rfl hc

theorem famArr_represents (x : Cell t → Bool) : SimpleRepresents (famGraph x) (famArr x) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < Fintype.card (Slot t) := hi
    refine ⟨famSlot x v (slotEquiv t ⟨i, hi'⟩), ?_, famSlot_adj x v _⟩
    simp only [famArr, hi', ↓reduceDIte]
  · intro i hi
    have hi' : ¬ i < Fintype.card (Slot t) := Nat.not_lt.2 hi
    simp only [famArr, hi', ↓reduceDIte]
  · intro i j u hi hj
    simp only [famArr] at hi hj
    split_ifs at hi with h
    split_ifs at hj with h'
    have := famSlot_inj x v _ _ ((Option.some.inj hi).trans (Option.some.inj hj).symm)
    exact congrArg Fin.val ((slotEquiv t).injective this)
  · intro u hu
    obtain ⟨p, hp⟩ := famSlot_surj x v u hu
    have hlt := ((slotEquiv t).symm p).2
    refine ⟨((slotEquiv t).symm p).1, ?_⟩
    simp only [famArr, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    exact congrArg some hp

/-- The bit read by a four-cycle position of a vertex. -/
def cellOf : Vx t → ZMod t → Cell t
  | (.A, i), j => (i, j)
  | (.B, l), j => (l - j, j)
  | (.D, i), j => (i, j)
  | (.C, j), i => (i, j)

/-- The bit read by a query position, if any. -/
noncomputable def famLoc : QPos (Vx t) → Option (Cell t)
  | .inl _ => none
  | .inr (v, i) =>
    if h : i < Fintype.card (Slot t) then
      match slotEquiv t ⟨i, h⟩ with
      | .inl _ => none
      | .inr j => some (cellOf v j)
    else none

omit [NeZero t] in
theorem famSlot_congr (x y : Cell t → Bool) (v : Vx t) (j : ZMod t)
    (h : x (cellOf v j) = y (cellOf v j)) :
    famSlot x v (.inr j) = famSlot y v (.inr j) := by
  obtain ⟨c, i⟩ := v
  cases c <;> simp only [cellOf] at h <;> simp only [famSlot, h]

omit [NeZero t] in
theorem famSlot_inl (x y : Cell t → Bool) (v : Vx t) (z : {z : ZMod t // z ≠ 0}) :
    famSlot x v (.inl z) = famSlot y v (.inl z) := by
  obtain ⟨c, i⟩ := v
  cases c <;> rfl

theorem famLoc_spec (p : QPos (Vx t)) (x y : Cell t → Bool)
    (h : ∀ e, famLoc p = some e → x e = y e) :
    (famArr x).entry p = (famArr y).entry p := by
  rcases p with v | ⟨v, i⟩
  · rfl
  · simp only [SimpleAdjArray.entry, famArr]
    by_cases hi : i < Fintype.card (Slot t)
    · simp only [hi, ↓reduceDIte]
      rcases hp : slotEquiv t ⟨i, hi⟩ with z | j
      · rw [famSlot_inl x y v z]
      · rw [famSlot_congr x y v j]
        apply h
        simp only [famLoc, hi, ↓reduceDIte, hp]
    · simp only [hi, ↓reduceDIte]

end Family

end RowApproxCut
