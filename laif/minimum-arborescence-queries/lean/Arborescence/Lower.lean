import Arborescence.LowerBounds
import QueryModel

/-!
# Theorem 2 (README section 5): lower bounds in an explicit query model

Two explicit models.

* **Unitary query model** `QAlg`: a register with basis `ι × Γ × W` (query index, answer, work), unitaries
  `U 0, U 1, ...`, the standard oracle `|i, b, z⟩ ↦ |i, b + x i, z⟩`, and a computational-basis measurement. This
  is the model in which the polynomial and adversary lower bounds are stated.
* **Randomized decision trees** `QueryModel.Prog` with a distribution over trees.

The cited lower bounds are `def ... : Prop` statements about these models:
`DHHMThm23` (connectivity in the matrix model), `DHHMThm24` (minimum spanning tree in the array model),
`QLearnBits` (reading `n` hidden bits), `RandOR` (the randomized OR bound). Our instances, reductions and
norm computations are proved: the algorithm for arborescences is, after a classical post-processing of its output,
an algorithm for the cited problem with the same number of queries.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset Matrix

namespace Arborescence

/-! ## The unitary query model -/

section Quantum

variable {ι Γ W α β : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
  [Fintype W] [DecidableEq W]

/-- A quantum query algorithm with `T` queries: unitaries `U 0, ..., U T` on the register `ι × Γ × W`, a start
basis state, and a computational-basis measurement with output map `out`. -/
structure QAlg (ι Γ W α : Type) [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    [Fintype W] [DecidableEq W] where
  T : ℕ
  U : ℕ → Matrix.unitaryGroup (ι × Γ × W) ℂ
  start : ι × Γ × W
  out : ι × Γ × W → α

/-- The oracle for the input `x`: `|i, b, z⟩ ↦ |i, b + x i, z⟩`, as a linear map on amplitude vectors. -/
def oracleApply (x : ι → Γ) (ψ : ι × Γ × W → ℂ) : ι × Γ × W → ℂ :=
  fun s => ψ (s.1, s.2.1 - x s.1, s.2.2)

/-- The state after `t` oracle calls: `U t O U (t-1) ... O U 0 |start⟩`. -/
noncomputable def QAlg.state (A : QAlg ι Γ W α) (x : ι → Γ) : ℕ → ι × Γ × W → ℂ
  | 0 => (A.U 0 : Matrix _ _ ℂ) *ᵥ Pi.single A.start 1
  | t + 1 => (A.U (t + 1) : Matrix _ _ ℂ) *ᵥ oracleApply x (A.state x t)

open Classical in
/-- The probability that the measured output satisfies `P`. -/
noncomputable def QAlg.probIn (A : QAlg ι Γ W α) (x : ι → Γ) (P : α → Prop) : ℝ :=
  ∑ s ∈ univ.filter (fun s => P (A.out s)), ‖A.state x A.T s‖ ^ 2

/-- Post-processing of the output, which uses no queries. -/
def QAlg.map (A : QAlg ι Γ W α) (f : α → β) : QAlg ι Γ W β :=
  { T := A.T, U := A.U, start := A.start, out := fun s => f (A.out s) }

theorem QAlg.state_map (A : QAlg ι Γ W α) (f : α → β) (x : ι → Γ) :
    (A.map f).state x = A.state x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [QAlg.state, ih]; rfl

theorem QAlg.probIn_map (A : QAlg ι Γ W α) (f : α → β) (x : ι → Γ) (P : β → Prop) :
    (A.map f).probIn x P = A.probIn x (fun a => P (f a)) := by
  unfold QAlg.probIn
  rw [QAlg.state_map]
  rfl

theorem QAlg.probIn_mono (A : QAlg ι Γ W α) (x : ι → Γ) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    A.probIn x P ≤ A.probIn x Q := by
  classical
  unfold QAlg.probIn
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs => by simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact h _ hs)
    (fun _ _ _ => by positivity)

end Quantum

/-! ## Matrix model: connectivity (Theorem 23 of quant-ph/0401091) -/

section Matrix

variable (n : ℕ)

/-- Symmetric adjacency matrices without loops, as bits in `ZMod 2`. -/
def SymAdj : Set (Fin n × Fin n → ZMod 2) :=
  {x | (∀ u, x (u, u) = 0) ∧ ∀ u v, x (u, v) = x (v, u)}

variable {n}

/-- The undirected graph of an adjacency matrix. -/
def adjGraph (x : Fin n × Fin n → ZMod 2) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ x (u, v) = 1 ∧ x (v, u) = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- **Theorem 23 of quant-ph/0401091**, in the unitary model: a quantum algorithm that decides connectivity of every
`n`-vertex graph with probability at least `2/3` from adjacency-matrix queries makes at least `c n^{3/2}` queries,
for an absolute constant `c > 0`. -/
def DHHMThm23 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n × Fin n) (ZMod 2) W Bool),
    (∀ x ∈ SymAdj n, 2 / 3 ≤ A.probIn x (fun a => a = true ↔ (adjGraph x).Connected)) →
      c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ A.T

/-- The digraph seen through the matrix model: a query `(u, v)` returns the weight of `(u, v)`, here `0` if the
edge is present and `∞` if it is absent. The root is `0`. -/
def matrixGraph [NeZero n] (x : Fin n × Fin n → ZMod 2) : Graph (Fin n) :=
  ⟨fun u v => decide (u ≠ v ∧ x (u, v) = 1), fun _ _ => 0, 0⟩

/-- An output `some p` is a minimum arborescence, an output `none` is a correct report of none. -/
def ArbCorrect {V : Type*} [Fintype V] [DecidableEq V] (g : Graph V) : Option (V → V) → Prop
  | some p => IsMinArb g p
  | none => ¬ ∃ p, IsArb g p

theorem arbCorrect_isSome_iff {V : Type*} [Fintype V] [DecidableEq V] {g : Graph V} {a : Option (V → V)}
    (h : ArbCorrect g a) : a.isSome = true ↔ ∃ p, IsArb g p := by
  cases a with
  | none => simpa [ArbCorrect] using h
  | some p => simp only [Option.isSome_some, true_iff]; exact ⟨p, h.1⟩

open Classical in
theorem matrixGraph_eq [NeZero n] {x : Fin n × Fin n → ZMod 2} (hx : x ∈ SymAdj n) :
    matrixGraph x = bidirect (adjGraph x) (fun _ => 0) 0 := by
  have : (fun u v => decide (u ≠ v ∧ x (u, v) = 1)) = fun u v => decide ((adjGraph x).Adj u v) := by
    funext u v
    simp only [adjGraph]
    have key : (u ≠ v ∧ x (u, v) = 1) ↔ (u ≠ v ∧ x (u, v) = 1 ∧ x (v, u) = 1) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rw [hx.2 v u]; exact h2⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    convert Bool.decide_congr key
    congr
  simp only [matrixGraph, bidirect]
  rw [this]

open Classical in
/-- **Theorem 2, quantum bound in the matrix model.** From `DHHMThm23`: a quantum algorithm in the unitary model
that outputs a minimum arborescence of the matrix-model digraph, or reports that none exists, with probability at
least `2/3` on every symmetric zero-one input, makes at least `c n^{3/2}` queries. -/
theorem quantum_matrix_lb (h : DHHMThm23) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Fin n × Fin n) (ZMod 2) W (Option (Fin n → Fin n))),
      (∀ x ∈ SymAdj n, 2 / 3 ≤ A.probIn x (ArbCorrect (matrixGraph x))) →
        c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ A.T := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n _ hn W _ _ A hA => ?_⟩
  have := h n hn W (A.map Option.isSome) fun x hx => le_trans (hA x hx) ?_
  · exact this
  · rw [QAlg.probIn_map]
    refine A.probIn_mono x fun a ha => ?_
    rw [arbCorrect_isSome_iff ha, matrixGraph_eq hx, exists_arb_iff_connected]

end Matrix

/-! ## Array model: minimum spanning tree (Theorem 24 of quant-ph/0401091) -/

section Array

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → ℤ} {r : V}

/-- An arborescence gives a spanning tree of the same cost. -/
theorem arb_to_parentTree {p : V → V} (hp : IsArb (bidirect G c r) p) :
    parentGraph p r ≤ G ∧ (parentGraph p r).IsTree ∧ treeCost c (parentGraph p r) = cost (bidirect G c r) p := by
  have hroot : (bidirect G c r).root = r := rfl
  have hadj : ∀ v, v ≠ r → G.Adj (p v) v := fun v hv => by
    simpa [bidirect] using hp.edge v hv
  have hne : ∀ v, v ≠ r → p v ≠ v := fun v hv => (hadj v hv).ne
  have hreach : ∀ v, ∃ k : ℕ, p^[k] v = r := hp.reach
  set T := parentGraph p r with hTdef
  have hTadj : ∀ v, v ≠ r → T.Adj (p v) v := fun v hv => by
    rw [hTdef, parentGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne v hv, Or.inl ⟨hv, rfl⟩⟩
  have hTG : T ≤ G := by
    intro a b hab
    rw [hTdef, parentGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      exact hadj b h1
    · rw [h2]
      exact (hadj a h1).symm
  have hconn : T.Connected := connected_of_reach hTadj hreach
  have hinj : Set.InjOn (fun v => s(p v, v)) (↑(univ.erase r) : Set V) := by
    intro v hv w hw hvw
    have hv' : v ≠ r := by simpa using hv
    have hw' : w ≠ r := by simpa using hw
    rcases Sym2.eq_iff.mp hvw with ⟨_, h⟩ | ⟨h3, h4⟩
    · exact h
    · by_contra hvwne
      obtain ⟨k, hk⟩ := hreach v
      have : ∀ j : ℕ, p^[j] v = v ∨ p^[j] v = w := by
        intro j
        induction j with
        | zero => exact Or.inl rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with ih | ih
          · rw [ih]
            exact Or.inr h3
          · rw [ih]
            exact Or.inl h4.symm
      rcases this k with h | h
      · exact hv' (h.symm.trans hk)
      · exact hw' (h.symm.trans hk)
  classical
  have himg : T.edgeFinset = (univ.erase r).image fun v => s(p v, v) := by
    ext e
    induction e with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image, Finset.mem_erase,
        ne_eq, mem_univ, and_true]
      constructor
      · intro hab
        rw [hTdef, parentGraph, SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨b, h1, by rw [h2]⟩
        · exact ⟨a, h1, by rw [h2, Sym2.eq_swap]⟩
      · rintro ⟨v, hv, hve⟩
        have := hTadj v hv
        rw [← SimpleGraph.mem_edgeSet, ← hve] at *
        simpa using this
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := by
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (mem_univ r), Finset.card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hTree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    convert hcard
  refine ⟨hTG, hTree, ?_⟩
  rw [sum_edges_eq_of_tree hTree hTadj hinj c]
  rfl


/-- A minimum arborescence of the bidirected graph is, through its parent graph, a minimum spanning tree. -/
theorem isMinArb_to_isMST_parent {p : V → V} (hp : IsMinArb (bidirect G c r) p) :
    IsMST G c (parentGraph p r) := by
  obtain ⟨hTG, hT, hc⟩ := arb_to_parentTree hp.1
  refine ⟨hTG, hT, fun T' hT'G hT' => ?_⟩
  obtain ⟨q, hq, hqc⟩ := tree_to_arb (c := c) (r := r) hT'G hT'
  rw [hc, ← hqc]
  exact hp.2 q hq

end Array

section Bip

/-- The vertices `n₀ + k + 1`: the side `B` has `k` vertices, the side `A` has `n₀ + 1`. -/
abbrev BV (n₀ k : ℕ) := Option (Fin n₀ ⊕ Fin k)

/-- Membership in the side `B`. -/
def isB {n₀ k : ℕ} : BV n₀ k → Prop
  | some (Sum.inr _) => True
  | _ => False

open Classical in
/-- The complete bipartite graph `K_{n₀+1, k}`: it has `k (n₀ + 1)` edges. -/
noncomputable def bipGraph (n₀ k : ℕ) : SimpleGraph (BV n₀ k) where
  Adj u v := (isB u ↔ ¬ isB v)
  symm := ⟨fun u v h => by tauto⟩
  loopless := ⟨fun u h => by have h' : isB u ↔ ¬ isB u := h; tauto⟩

noncomputable instance (n₀ k : ℕ) : DecidableRel (bipGraph n₀ k).Adj := Classical.decRel _

/-- The query indices of the array model on `K_{n₀+1,k}`: the ordered adjacent pairs, `v` with its neighbour,
the position of the neighbour in the list of `v` being fixed. -/
abbrev BIdx (n₀ k : ℕ) := {p : BV n₀ k × BV n₀ k // (bipGraph n₀ k).Adj p.1 p.2}

noncomputable instance (n₀ k : ℕ) : Fintype (BIdx n₀ k) := by unfold BIdx; infer_instance

instance (n₀ k : ℕ) : DecidableEq (BIdx n₀ k) := by unfold BIdx; infer_instance

/-- The input for an edge weighting `ω` with values in `{0, 1, 2}`: the weight of the entering edge at each position. -/
def bipInput {n₀ k : ℕ} (ω : Sym2 (BV n₀ k) → ZMod 3) : BIdx n₀ k → ZMod 3 :=
  fun p => ω s(p.1.1, p.1.2)

/-- The edge costs. -/
def bipCost {n₀ k : ℕ} (ω : Sym2 (BV n₀ k) → ZMod 3) : Sym2 (BV n₀ k) → ℤ := fun e => ((ω e).val : ℤ)

/-- The root of the instance. -/
def bipRoot {n₀ k : ℕ} : BV n₀ k := none

open Classical in
/-- **Theorem 24 of quant-ph/0401091**, in the unitary model: a quantum algorithm that outputs, with probability at least `2/3`,
a minimum spanning tree (encoded as the parent function of a tree rooted at `none`) of every weighting of
`K_{n₀+1,k}` with `k ≥ 2`, makes at least `c n₀ √k` queries. -/
def DHHMThm24 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n₀ k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (BIdx n₀ k) (ZMod 3) W (BV n₀ k → BV n₀ k)),
    (∀ ω, 2 / 3 ≤ A.probIn (bipInput ω)
      (fun p => IsMST (bipGraph n₀ k) (bipCost ω) (parentGraph p bipRoot))) →
      c * (n₀ : ℝ) * Real.sqrt k ≤ A.T

/-- The digraph of the array model: the entering list of `v` is the adjacency list of `v`. -/
noncomputable def bipDigraph {n₀ k : ℕ} (ω : Sym2 (BV n₀ k) → ZMod 3) : Graph (BV n₀ k) :=
  bidirect (bipGraph n₀ k) (bipCost ω) bipRoot

theorem bipDigraph_adj {n₀ k : ℕ} (ω : Sym2 (BV n₀ k) → ZMod 3) (u v : BV n₀ k) :
    (bipDigraph ω).adj u v = true ↔ (bipGraph n₀ k).Adj u v := by
  simp [bipDigraph, bidirect]

open Classical in
/-- `K_{n₀+1,k}` is connected when `k ≥ 1`. -/
theorem bip_connected {n₀ k : ℕ} (hk : 1 ≤ k) : (bipGraph n₀ k).Connected := by
  haveI : Nonempty (BV n₀ k) := ⟨none⟩
  have hA : ¬ isB (none : BV n₀ k) := by simp [isB]
  have hB : isB (some (Sum.inr ⟨0, hk⟩) : BV n₀ k) := by simp [isB]
  refine ⟨fun u v => ?_⟩
  have step : ∀ u v : BV n₀ k, (isB u ↔ ¬ isB v) → (bipGraph n₀ k).Reachable u v :=
    fun u v h => (show (bipGraph n₀ k).Adj u v from h).reachable
  have toOther : ∀ u : BV n₀ k, ∃ w : BV n₀ k, (isB u ↔ ¬ isB w) := by
    intro u
    by_cases hu : isB u
    · exact ⟨none, by simp [hu, hA]⟩
    · exact ⟨some (Sum.inr ⟨0, hk⟩), by simp [hu, hB]⟩
  by_cases huv : isB u ↔ ¬ isB v
  · exact step u v huv
  · obtain ⟨w, hw⟩ := toOther u
    refine (step u w hw).trans (step w v ?_)
    by_cases hu : isB u <;> by_cases hv : isB v <;> by_cases hw' : isB w <;> simp_all

open Classical in
/-- **Theorem 2, quantum bound in the array model.** From `DHHMThm24`: an algorithm that outputs a minimum
arborescence of the array-model digraph of every weighting of `K_{n₀+1,k}` (it always exists, the graph is connected)
with probability at least `2/3` makes at least `c n₀ √k` queries. -/
theorem quantum_array_lb (h : DHHMThm24) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n₀ k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (BIdx n₀ k) (ZMod 3) W (Option (BV n₀ k → BV n₀ k))),
      (∀ ω, 2 / 3 ≤ A.probIn (bipInput ω) (ArbCorrect (bipDigraph ω))) →
        c * (n₀ : ℝ) * Real.sqrt k ≤ A.T := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n₀ k hk W _ _ A hA => ?_⟩
  have := h n₀ k hk W (A.map fun a => match a with | some p => p | none => id) fun ω => ?_
  · exact this
  · refine le_trans (hA ω) ?_
    rw [QAlg.probIn_map]
    refine A.probIn_mono _ fun a ha => ?_
    cases a with
    | none =>
      exfalso
      refine ha ?_
      exact (exists_arb_iff_connected (G := bipGraph n₀ k) (c := bipCost ω) (r := bipRoot)).mpr
        (bip_connected (by omega))
    | some p => exact isMinArb_to_isMST_parent ha

end Bip

/-! ## Classical randomized algorithms: the OR bound -/

section Classical

open QueryModel ENNReal

variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type}

/-- The output of a decision tree on the input `x`. -/
def progRun (x : (q : Q) → R q) : Prog Q R α → α
  | .pure a => a
  | .query q k => progRun x (k (x q))

/-- Replace each query of a tree by a tree over other queries. -/
def progSim (f : (q : Q) → Prog Q' R' (R q)) : Prog Q R α → Prog Q' R' α
  | .pure a => .pure a
  | .query q k => (f q).bind fun r => progSim f (k r)

theorem progRun_bind (x : (q : Q) → R q) (p : Prog Q R α) (g : α → Prog Q R β) :
    progRun x (p.bind g) = progRun x (g (progRun x p)) := by
  induction p with
  | pure a => rfl
  | query q k ih => simp only [Prog.bind, progRun, ih]

theorem progRun_sim {x : (q : Q) → R q} {x' : (q : Q') → R' q} (f : (q : Q) → Prog Q' R' (R q))
    (hf : ∀ q, progRun x' (f q) = x q) (p : Prog Q R α) : progRun x' (progSim f p) = progRun x p := by
  induction p with
  | pure a => rfl
  | query q k ih => simp only [progSim, progRun_bind, hf, progRun, ih]

theorem costLE_bind {p : Prog Q R α} {a b : ℕ} (hp : Prog.CostLE (fun _ => 1) p a) {g : α → Prog Q R β}
    (hg : ∀ r, Prog.CostLE (fun _ => 1) (g r) b) : Prog.CostLE (fun _ => 1) (p.bind g) (a + b) := by
  induction hp with
  | pure x n => exact Prog.CostLE.mono _ (hg x) (by omega)
  | query q k n hq hk ih =>
    refine Prog.CostLE.query q _ _ (by omega) fun r => ?_
    have := ih r
    rwa [show n - 1 + b = n + b - 1 by omega] at this

theorem costLE_sim {f : (q : Q) → Prog Q' R' (R q)} (hf : ∀ q, Prog.CostLE (fun _ => 1) (f q) 1)
    {p : Prog Q R α} {T : ℕ} (hp : Prog.CostLE (fun _ => 1) p T) : Prog.CostLE (fun _ => 1) (progSim f p) T := by
  induction hp with
  | pure x n => exact Prog.CostLE.pure _ _
  | query q k n hq hk ih =>
    have := costLE_bind (hf q) ih
    rwa [show 1 + (n - 1) = n by omega] at this

/-- A randomized algorithm: a distribution over decision trees, each making at most `T` queries on every path. -/
structure RandAlg (Q : Type) (R : Q → Type) (α : Type) where
  μ : PMF (Prog Q R α)
  T : ℕ
  cost_le : ∀ p ∈ μ.support, Prog.CostLE (fun _ => 1) p T

/-- The probability that the output on the input `x` satisfies `P`. -/
noncomputable def RandAlg.prob (A : RandAlg Q R α) (x : (q : Q) → R q) (P : α → Prop) : ℝ≥0∞ :=
  A.μ.toOuterMeasure {p | P (progRun x p)}

/-- Run `A` on the answers of a simulation: the same number of queries, a different query set. -/
noncomputable def RandAlg.sim (A : RandAlg Q R α) (f : (q : Q) → Prog Q' R' (R q))
    (hf : ∀ q, Prog.CostLE (fun _ => 1) (f q) 1) : RandAlg Q' R' α where
  μ := A.μ.map (progSim f)
  T := A.T
  cost_le := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact costLE_sim hf (A.cost_le p0 hp0)

theorem RandAlg.prob_sim (A : RandAlg Q R α) (f : (q : Q) → Prog Q' R' (R q))
    (hf : ∀ q, Prog.CostLE (fun _ => 1) (f q) 1) {x : (q : Q) → R q} {x' : (q : Q') → R' q}
    (hx : ∀ q, progRun x' (f q) = x q) (P : α → Prop) :
    (A.sim f hf).prob x' P = A.prob x P := by
  unfold RandAlg.prob RandAlg.sim
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, progRun_sim f hx]

/-- **The randomized OR bound** (a cited result): a randomized algorithm that computes the OR of the `|J|` bits
`b : J → Bool` with probability at least `2/3` on every input makes at least `c |J|` queries on some path,
`c > 0` an absolute constant. -/
def RandOR : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (J : Type) [Fintype J] (A : RandAlg J (fun _ => Bool) Bool),
    (∀ b : J → Bool, 2 / 3 ≤ A.prob b (fun a => a = decide (∃ j, b j = true))) →
      c * (Fintype.card J : ℝ) ≤ A.T

end Classical

section ClassicalMap

open QueryModel ENNReal

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- Classical post-processing of the output. -/
noncomputable def RandAlg.map (A : RandAlg Q R α) (post : α → β) : RandAlg Q R β where
  μ := A.μ.map fun p => p.bind fun a => Prog.pure (post a)
  T := A.T
  cost_le := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    have := costLE_bind (A.cost_le p0 hp0) (g := fun a => Prog.pure (post a)) (b := 0)
      fun r => Prog.CostLE.pure _ _
    simpa using this

theorem RandAlg.prob_map (A : RandAlg Q R α) (post : α → β) (x : (q : Q) → R q) (P : β → Prop) :
    (A.map post).prob x P = A.prob x (fun a => P (post a)) := by
  unfold RandAlg.prob RandAlg.map
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, progRun_bind, progRun]

theorem RandAlg.prob_mono (A : RandAlg Q R α) (x : (q : Q) → R q) {P P' : α → Prop} (h : ∀ a, P a → P' a) :
    A.prob x P ≤ A.prob x P' :=
  PMF.toOuterMeasure_mono _ fun p hp => h _ hp.1

end ClassicalMap

/-! ### The classical instance -/

section OrInstance

open QueryModel ENNReal

variable {V : Type} [Fintype V] [DecidableEq V] (r : V) (present : V → V → Bool)

/-- The positions of the hidden bits: ordered pairs of distinct non-root vertices that are present. -/
abbrev OJ := {p : V × V // p.1 ≠ r ∧ p.2 ≠ r ∧ p.1 ≠ p.2 ∧ present p.1 p.2 = true}

variable {r present}

/-- The bit at `(u, v)`, `false` outside the hidden positions. -/
def bitOf (b : OJ r present → Bool) (u v : V) : Bool :=
  if h : u ≠ r ∧ v ≠ r ∧ u ≠ v ∧ present u v = true then b ⟨(u, v), h⟩ else false

variable (r present)

/-- The weight matrix of the classical family; `none` is `∞`. -/
def orMatrix (b : OJ r present → Bool) (u v : V) : Option ℤ :=
  if u = v ∨ v = r then none
  else if u = r then some 1
  else if present u v = true then some (if bitOf b u v = true then 0 else 2)
  else none

/-- The graph of a weight matrix: the edges are the finite entries. -/
def matGraph (W : V → V → Option ℤ) : Graph V := ⟨fun u v => (W u v).isSome, fun u v => (W u v).getD 0, r⟩

variable {r present}

theorem matGraph_orMatrix (b : OJ r present → Bool) :
    ∀ u v, (matGraph r (orMatrix r present b)).adj u v = (orGraph r present (bitOf b)).adj u v := by
  intro u v
  simp only [matGraph, orMatrix, orGraph]
  by_cases h1 : u = v <;> by_cases h2 : v = r <;> by_cases h3 : u = r <;> by_cases h4 : present u v = true <;>
    (try subst h3) <;> simp_all

theorem matGraph_orMatrix_w (b : OJ r present → Bool) (u v : V)
    (h : (matGraph r (orMatrix r present b)).adj u v = true) :
    (matGraph r (orMatrix r present b)).w u v = (orGraph r present (bitOf b)).w u v := by
  have := (matGraph_orMatrix b u v).symm.trans (by simpa using h : _ = true)
  by_cases h1 : u = v <;> by_cases h2 : v = r <;> by_cases h3 : u = r <;> by_cases h4 : present u v = true <;>
    simp_all [matGraph, orMatrix, orGraph]

theorem isArb_congr {g g' : Graph V} (hr : g.root = g'.root) (ha : ∀ u v, g.adj u v = g'.adj u v) (p : V → V) :
    IsArb g p ↔ IsArb g' p := by
  obtain ⟨a1, a2, a3⟩ := g
  obtain ⟨b1, b2, b3⟩ := g'
  simp only at hr ha
  subst hr
  have : a1 = b1 := funext fun u => funext fun v => ha u v
  subst this
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isMinArb_congr {g g' : Graph V} (hr : g.root = g'.root) (ha : ∀ u v, g.adj u v = g'.adj u v)
    (hw : ∀ u v, g.adj u v = true → g.w u v = g'.w u v) (p : V → V) : IsMinArb g p ↔ IsMinArb g' p := by
  have hc : ∀ q, IsArb g q → cost g q = cost g' q := by
    intro q hq
    unfold cost
    rw [← hr]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact hw _ _ (hq.edge v (Finset.mem_erase.mp hv).1)
  have hA := isArb_congr hr ha
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hA p).mp h1, fun q hq => ?_⟩
    rw [← hc p h1, ← hc q ((hA q).mpr hq)]
    exact h2 q ((hA q).mpr hq)
  · rintro ⟨h1, h2⟩
    refine ⟨(hA p).mpr h1, fun q hq => ?_⟩
    rw [hc p ((hA p).mpr h1), hc q hq]
    exact h2 q ((hA q).mp hq)

theorem arbCorrect_orMatrix (b : OJ r present → Bool) (a : Option (V → V)) :
    ArbCorrect (matGraph r (orMatrix r present b)) a ↔ ArbCorrect (orGraph r present (bitOf b)) a := by
  have hr : (matGraph r (orMatrix r present b)).root = (orGraph r present (bitOf b)).root := rfl
  cases a with
  | none =>
    simp only [ArbCorrect]
    exact not_congr ⟨fun ⟨p, hp⟩ => ⟨p, (isArb_congr hr (matGraph_orMatrix b) p).mp hp⟩,
      fun ⟨p, hp⟩ => ⟨p, (isArb_congr hr (matGraph_orMatrix b) p).mpr hp⟩⟩
  | some p => exact isMinArb_congr hr (matGraph_orMatrix b) (matGraph_orMatrix_w b) p

end OrInstance

section OrBound

open QueryModel ENNReal Classical

variable {V : Type} [Fintype V] [DecidableEq V] {r : V} {present : V → V → Bool}

theorem hiddenOr_iff (b : OJ r present → Bool) :
    hiddenOr r present (bitOf b) ↔ ∃ j, b j = true := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, hp, hb⟩
    refine ⟨⟨(u, v), hu, hv, huv, hp⟩, ?_⟩
    simpa [bitOf, hu, hv, huv, hp] using hb
  · rintro ⟨⟨⟨u, v⟩, hu, hv, huv, hp⟩, hb⟩
    exact ⟨u, v, hu, hv, huv, hp, by simpa [bitOf, hu, hv, huv, hp] using hb⟩

/-- The simulation of a weight query by a query to a hidden bit. -/
noncomputable def orSim (r : V) (present : V → V → Bool) (q : V × V) :
    Prog (OJ r present) (fun _ => Bool) (Option ℤ) :=
  if hJ : q.1 ≠ r ∧ q.2 ≠ r ∧ q.1 ≠ q.2 ∧ present q.1 q.2 = true then
    Prog.query ⟨q, hJ⟩ fun bit => Prog.pure (some (if bit then 0 else 2))
  else Prog.pure (orMatrix r present (fun _ => false) q.1 q.2)

theorem orSim_cost (q : V × V) : Prog.CostLE (fun _ => 1) (orSim r present q) 1 := by
  unfold orSim
  split_ifs
  · exact Prog.CostLE.query _ _ _ le_rfl fun _ => Prog.CostLE.pure _ _
  · exact Prog.CostLE.pure _ _

theorem orSim_run (b : OJ r present → Bool) (q : V × V) :
    progRun b (orSim r present q) = orMatrix r present b q.1 q.2 := by
  obtain ⟨u, v⟩ := q
  unfold orSim
  by_cases hJ : u ≠ r ∧ v ≠ r ∧ u ≠ v ∧ present u v = true
  · obtain ⟨h1, h2, h3, h4⟩ := hJ
    simp [progRun, orMatrix, bitOf, h1, h2, h3, h4]
  · simp only [hJ, dite_false, progRun]
    simp [orMatrix, bitOf, hJ]

/-- **Theorem 2, classical bound** (matrix and array models). From `RandOR`: a randomized algorithm that outputs a
minimum arborescence, or reports that none exists, with probability at least `2/3` on every instance of the
family of section 5 of the README (`present` the set of positions, all of them in the matrix model, `m'` of them in the
array model) makes at least `c |present|` queries on some path. The positions that are not present are known,
and a query to one of them answers `∞` without information. -/
theorem classical_lb (h : RandOR) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (r : V) (present : V → V → Bool)
      (A : RandAlg (V × V) (fun _ => Option ℤ) (Option (V → V))),
      (∀ b : OJ r present → Bool,
        2 / 3 ≤ A.prob (fun q => orMatrix r present b q.1 q.2)
          (ArbCorrect (matGraph r (orMatrix r present b)))) →
        c * (Fintype.card (OJ r present) : ℝ) ≤ A.T := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun V _ _ r present A hA => ?_⟩
  let post : Option (V → V) → Bool := fun a =>
    match a with
    | some p => decide (p ≠ fun _ => r)
    | none => false
  have key := h (OJ r present) ((A.sim (orSim r present) orSim_cost).map post) ?_
  · exact key
  · intro b
    rw [RandAlg.prob_map, RandAlg.prob_sim A (orSim r present) orSim_cost
      (x := fun q => orMatrix r present b q.1 q.2) (x' := b) (fun q => orSim_run b q)]
    refine le_trans (hA b) (A.prob_mono _ fun a ha => ?_)
    rw [arbCorrect_orMatrix] at ha
    cases a with
    | none => exact absurd ⟨_, star_isArb⟩ ha
    | some p =>
      simp only [post]
      rw [decide_eq_decide, or_iff_ne_star ha, hiddenOr_iff]

end OrBound

section Count

variable {V : Type} [Fintype V] [DecidableEq V] (r : V)

/-- In the matrix model there are `(n-1)^2 - (n-1) = (n-1)(n-2)` hidden positions. -/
theorem card_OJ_matrix :
    Fintype.card (OJ r (fun _ _ => true)) = (Fintype.card V - 1) * (Fintype.card V - 1) - (Fintype.card V - 1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun p : V × V => p.1 ≠ r ∧ p.2 ≠ r ∧ p.1 ≠ p.2 ∧ (fun _ _ => true) p.1 p.2 = true) =
      (Finset.univ.erase r).offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_erase, and_true]
  rw [this, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

end Count

/-! ## Hidden parents (README section 5, `m < 4n`) -/

section Hidden

open Classical

/-- The input of `n` hidden bits as the answers of the positions of the hidden edges. -/
def bitsInput {n : ℕ} (b : Fin n → Bool) : Fin n → ZMod 2 := fun j => if b j then 1 else 0

/-- **The bound for reading hidden bits** (a cited result): a quantum algorithm that outputs all the bits but the first,
with probability at least `2/3` for every input, makes at least `c (n - 1)` queries. -/
def QLearnBits : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Fin n) (ZMod 2) W (Fin n → Bool)),
    (∀ b : Fin n → Bool, 2 / 3 ≤ A.probIn (bitsInput b) (fun a => ∀ i : Fin n, (i : ℕ) ≠ 0 → a i = b i)) →
      c * ((n - 1 : ℕ) : ℝ) ≤ A.T

/-- **The bound for reading hidden bits, randomized** (a cited result). -/
def RandLearn : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : RandAlg (Fin n) (fun _ => Bool) (Fin n → Bool)),
    (∀ b : Fin n → Bool, 2 / 3 ≤ A.prob b (fun a => ∀ i : Fin n, (i : ℕ) ≠ 0 → a i = b i)) →
      c * ((n - 1 : ℕ) : ℝ) ≤ A.T

/-- The bits that an output reveals: `p (i + 1) = 0` says that the hidden parent of `i + 1` is the root. -/
def hiddenOut {n : ℕ} : Option (Fin (n + 1) → Fin (n + 1)) → (Fin n → Bool)
  | some p => fun i => decide (p i.succ = 0)
  | none => fun _ => false

theorem hidden_post {n : ℕ} (b : Fin n → Bool) (extra : Fin (n + 1) → Fin (n + 1) → Bool) {W : ℤ} (hW : 0 < W)
    {a : Option (Fin (n + 1) → Fin (n + 1))} (h : ArbCorrect (hiddenGraph b extra W) a) :
    ∀ i : Fin n, (i : ℕ) ≠ 0 → hiddenOut a i = b i := by
  cases a with
  | none => exact absurd ⟨_, hiddenParent_isArb b extra W⟩ h
  | some p =>
    intro i hi
    have hp : p = hiddenParent b := (hidden_isMinArb_iff b extra hW).mp h
    subst hp
    simp only [hiddenOut]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hidden_reveals b i hi

/-- **Theorem 2, hidden parents, quantum.** From `QLearnBits`: an algorithm that outputs a minimum arborescence of the
hidden-parent instance with probability at least `2/3` makes at least `c (n - 1)` queries, which is `Ω(√(n m))` for
`m < 4 n`. -/
theorem quantum_hidden_lb (h : QLearnBits) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Fin n) (ZMod 2) W (Option (Fin (n + 1) → Fin (n + 1))))
      (extra : Fin (n + 1) → Fin (n + 1) → Bool) (Wt : ℤ), 0 < Wt →
      (∀ b : Fin n → Bool, 2 / 3 ≤ A.probIn (bitsInput b) (ArbCorrect (hiddenGraph b extra Wt))) →
        c * ((n - 1 : ℕ) : ℝ) ≤ A.T := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n W _ _ A extra Wt hW hA => ?_⟩
  refine h n W (A.map hiddenOut) fun b => le_trans (hA b) ?_
  rw [QAlg.probIn_map]
  exact A.probIn_mono _ fun a ha => hidden_post b extra hW ha

/-- **Theorem 2, hidden parents, classical.** From `RandLearn`. -/
theorem classical_hidden_lb (h : RandLearn) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : RandAlg (Fin n) (fun _ => Bool) (Option (Fin (n + 1) → Fin (n + 1))))
      (extra : Fin (n + 1) → Fin (n + 1) → Bool) (Wt : ℤ), 0 < Wt →
      (∀ b : Fin n → Bool, 2 / 3 ≤ A.prob b (ArbCorrect (hiddenGraph b extra Wt))) →
        c * ((n - 1 : ℕ) : ℝ) ≤ A.T := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n A extra Wt hW hA => ?_⟩
  refine h n (A.map hiddenOut) fun b => ?_
  rw [RandAlg.prob_map]
  exact le_trans (hA b) (A.prob_mono _ fun a ha => hidden_post b extra hW ha)

end Hidden

end Arborescence
