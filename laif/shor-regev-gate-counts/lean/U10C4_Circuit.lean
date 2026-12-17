import Mathlib

/-!
# Boolean circuits with an evaluation semantics

A circuit has an input type `ι` and a finite type `G` of gates.  A node is an input `Sum.inl i`
or a gate `Sum.inr g`.  Every gate has an ordered list of predecessor nodes and a Boolean
function of that many arguments; a rank function strictly increasing along the predecessor
relation makes the wiring acyclic.  The size is the number of gates, the fan-in of a gate is the
length of its predecessor list and the fan-out of a node is the number of occurrences of the node
in the predecessor lists of all gates (parallel wires counted with multiplicity).
-/

set_option linter.unusedSectionVars false

namespace U10C4

/-- The number of occurrences of `u` in the list `l`. -/
def cnt {α : Type} [DecidableEq α] (u : α) (l : List α) : ℕ := l.countP fun w => decide (w = u)

lemma cnt_pos_iff {α : Type} [DecidableEq α] {u : α} {l : List α} : 0 < cnt u l ↔ u ∈ l := by
  simp [cnt, List.countP_pos_iff, eq_comm]

lemma cnt_eq_zero {α : Type} [DecidableEq α] {u : α} {l : List α} : cnt u l = 0 ↔ u ∉ l := by
  rw [← cnt_pos_iff]; omega

lemma cnt_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (l : List α) : cnt (f a) (l.map f) = cnt a l := by
  unfold cnt
  rw [List.countP_map]
  congr 1
  funext w
  simp [hf.eq_iff]

lemma cnt_le_one_of_nodup {α : Type} [DecidableEq α] {u : α} {l : List α} (h : l.Nodup) :
    cnt u l ≤ 1 := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    have e : cnt u (a :: l) = (if a = u then 1 else 0) + cnt u l := by
      simp [cnt, List.countP_cons]; omega
    rw [e]
    by_cases hau : a = u
    · subst hau
      have : cnt a l = 0 := cnt_eq_zero.2 h.1
      simp [this]
    · simp [hau, ih h.2]

/-- A circuit with inputs `ι` and gates `G`. -/
structure Circuit (ι G : Type) where
  /-- ordered predecessors of a gate -/
  pred : G → List (ι ⊕ G)
  /-- the Boolean function computed by a gate from the values of its predecessors -/
  fn : G → List Bool → Bool
  /-- a rank that increases strictly along wires -/
  rank : G → ℕ
  rank_lt : ∀ g, ∀ u ∈ pred g, Sum.elim (fun _ => 0) rank u < rank g

namespace Circuit
variable {ι G : Type} (C : Circuit ι G)

/-- The rank of a node: inputs have rank `0`. -/
def nrank : ι ⊕ G → ℕ := Sum.elim (fun _ => 0) C.rank

/-- `f` is the vector of node values of `C` on the input assignment `x`. -/
def Eval (x : ι → Bool) (f : ι ⊕ G → Bool) : Prop :=
  (∀ i, f (Sum.inl i) = x i) ∧ ∀ g, f (Sum.inr g) = C.fn g ((C.pred g).map f)

@[simp] lemma nrank_inr (g : G) : C.nrank (Sum.inr g) = C.rank g := rfl

lemma nrank_lt {g : G} {w : ι ⊕ G} (hw : w ∈ C.pred g) : C.nrank w < C.rank g := C.rank_lt g w hw

/-- Bounded-depth evaluation, used to show that node values exist. -/
def evalAux (x : ι → Bool) : ℕ → ι ⊕ G → Bool
  | 0, Sum.inl i => x i
  | 0, Sum.inr _ => false
  | _ + 1, Sum.inl i => x i
  | k + 1, Sum.inr g => C.fn g ((C.pred g).map (evalAux x k))

lemma evalAux_succ_of_lt (x : ι → Bool) :
    ∀ k, ∀ u, C.nrank u < k → C.evalAux x (k + 1) u = C.evalAux x k u := by
  intro k
  induction k with
  | zero => intro u h; omega
  | succ k ih =>
    intro u hu
    cases u with
    | inl i => simp [evalAux]
    | inr g =>
      simp only [evalAux]
      congr 1
      apply List.map_congr_left
      intro w hw
      exact ih w (by have := C.nrank_lt hw; simp only [nrank_inr] at hu; omega)

lemma evalAux_stable (x : ι → Bool) (u : ι ⊕ G) :
    ∀ d, C.evalAux x (C.nrank u + 1 + d) u = C.evalAux x (C.nrank u + 1) u := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, C.evalAux_succ_of_lt x _ u (by omega), ih]

lemma evalAux_eq_of_le (x : ι → Bool) (u : ι ⊕ G) (k : ℕ) (hk : C.nrank u + 1 ≤ k) :
    C.evalAux x k u = C.evalAux x (C.nrank u + 1) u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact C.evalAux_stable x u d

theorem eval_exists (x : ι → Bool) : ∃ f, C.Eval x f := by
  refine ⟨fun u => C.evalAux x (C.nrank u + 1) u, ?_, ?_⟩
  · intro i; simp [evalAux]
  · intro g
    show C.evalAux x (C.rank g + 1) (Sum.inr g) = _
    simp only [evalAux]
    congr 1
    apply List.map_congr_left
    intro w hw
    have := C.nrank_lt hw
    have h2 := C.evalAux_eq_of_le x w (C.rank g) (by omega)
    exact h2

theorem eval_unique {x : ι → Bool} {f f' : ι ⊕ G → Bool} (h : C.Eval x f) (h' : C.Eval x f') :
    f = f' := by
  have key : ∀ k, ∀ u, C.nrank u < k → f u = f' u := by
    intro k
    induction k with
    | zero => intro u hu; omega
    | succ k ih =>
      intro u hu
      cases u with
      | inl i => rw [h.1, h'.1]
      | inr g =>
        rw [h.2, h'.2]
        congr 1
        apply List.map_congr_left
        intro w hw
        exact ih w (by have := C.nrank_lt hw; simp only [nrank_inr] at hu; omega)
  funext u
  exact key (C.nrank u + 1) u (by omega)

/-- The node values on input `x`. -/
noncomputable def val (x : ι → Bool) : ι ⊕ G → Bool := Classical.choose (C.eval_exists x)

theorem val_eval (x : ι → Bool) : C.Eval x (C.val x) := Classical.choose_spec (C.eval_exists x)

theorem eval_eq_val {x : ι → Bool} {f : ι ⊕ G → Bool} (h : C.Eval x f) : f = C.val x :=
  C.eval_unique h (C.val_eval x)

@[simp] theorem val_inl (x : ι → Bool) (i : ι) : C.val x (Sum.inl i) = x i := (C.val_eval x).1 i

theorem val_inr (x : ι → Bool) (g : G) :
    C.val x (Sum.inr g) = C.fn g ((C.pred g).map (C.val x)) := (C.val_eval x).2 g

section Counting
variable [Fintype G] [DecidableEq ι] [DecidableEq G]

/-- The size of a circuit: its number of gates. -/
def size (_C : Circuit ι G) : ℕ := Fintype.card G

/-- The fan-in of a gate. -/
def fanin (g : G) : ℕ := (C.pred g).length

/-- The fan-out of a node: the number of wires leaving it, with multiplicity. -/
def fanout (u : ι ⊕ G) : ℕ := ∑ g, cnt u (C.pred g)

/-- Every gate has fan-in at most `a` and every node (inputs included) has fan-out at most `b`. -/
def FanLE (a b : ℕ) : Prop := (∀ g, C.fanin g ≤ a) ∧ ∀ u, C.fanout u ≤ b

/-- The undirected simple graph of the wires. -/
def graph : SimpleGraph (ι ⊕ G) :=
  SimpleGraph.fromRel fun u v => ∃ g, v = Sum.inr g ∧ u ∈ C.pred g

noncomputable instance : DecidableRel (C.graph).Adj := Classical.decRel _

lemma adj_iff (u v : ι ⊕ G) : C.graph.Adj u v ↔
    u ≠ v ∧ ((∃ g, v = Sum.inr g ∧ u ∈ C.pred g) ∨ (∃ g, u = Sum.inr g ∧ v ∈ C.pred g)) := by
  simp [graph, SimpleGraph.fromRel_adj]

variable [Fintype ι]

/-- The number of wires is at most the sum of the fan-ins of the gates, so at most `a` times
the size. -/
theorem edges_le (a : ℕ) (h : ∀ g, C.fanin g ≤ a) :
    C.graph.edgeFinset.card ≤ a * C.size := by
  classical
  have hsub : C.graph.edgeFinset ⊆
      Finset.univ.biUnion fun g : G => (C.pred g).toFinset.image fun u => s(u, Sum.inr g) := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_iff] at he
      obtain ⟨_, ⟨g, hg, hp⟩ | ⟨g, hg, hq⟩⟩ := he
      · exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, Finset.mem_image.2
          ⟨p, List.mem_toFinset.2 hp, by rw [hg]⟩⟩
      · exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, Finset.mem_image.2
          ⟨q, List.mem_toFinset.2 hq, by rw [hg, Sym2.eq_swap]⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ g : G, ((C.pred g).toFinset.image fun u => s(u, (Sum.inr g : ι ⊕ G))).card
      ≤ ∑ _g : G, a := Finset.sum_le_sum fun g _ =>
        Finset.card_image_le.trans ((List.toFinset_card_le _).trans (h g))
    _ = a * C.size := by simp [size, mul_comm]

/-- The degree of every vertex of the wire graph is at most `a + b`. -/
theorem degree_le (a b : ℕ) (h : C.FanLE a b) : C.graph.maxDegree ≤ a + b := by
  classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : C.graph.neighborFinset v ⊆
      (match v with
        | Sum.inl _ => ∅
        | Sum.inr g => (C.pred g).toFinset) ∪
      (Finset.univ.filter fun g : G => v ∈ C.pred g).image Sum.inr := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, adj_iff] at hw
    obtain ⟨_, ⟨g, hg, hp⟩ | ⟨g, hg, hq⟩⟩ := hw
    · subst hg
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, by simpa using hp, rfl⟩)
    · subst hg
      exact Finset.mem_union_left _ (List.mem_toFinset.2 hq)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (match v with
        | Sum.inl _ => (∅ : Finset (ι ⊕ G))
        | Sum.inr g => (C.pred g).toFinset).card ≤ a := by
    cases v with
    | inl _ => simp
    | inr g => exact (List.toFinset_card_le _).trans (h.1 g)
  have h2 : ((Finset.univ.filter fun g : G => v ∈ C.pred g).image
      (Sum.inr : G → ι ⊕ G)).card ≤ b := by
    refine Finset.card_image_le.trans ?_
    calc (Finset.univ.filter fun g : G => v ∈ C.pred g).card
        ≤ ∑ g, cnt v (C.pred g) := by
          rw [Finset.card_filter]
          exact Finset.sum_le_sum fun g _ => by
            by_cases hg : v ∈ C.pred g
            · simp [hg, Nat.one_le_iff_ne_zero, cnt_eq_zero.not_left.2 hg]
            · simp [hg]
      _ ≤ b := h.2 v
  omega

end Counting
end Circuit
end U10C4
