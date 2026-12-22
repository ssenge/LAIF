import Arborescence.Main

/-!
# Non-vacuity

* **Theorem 1.** On a concrete graph with three vertices, the exact answer law and a cost law of the right size satisfy
  the hypotheses `TopKSpec` and `TopKCostSpec` of `theorem1_array`, together. The theorem then applies. The event of its
  conclusion excludes wrong outputs: the star is not a minimum arborescence of the graph, and a report of none is wrong.
  A program that always outputs the star succeeds with probability `0`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset QueryModel ENNReal

namespace Arborescence

namespace Content

/-! ## Theorem 1 on a graph with three vertices -/

/-- Edges `0 → 1` (weight 1), `0 → 2` (weight 5), `1 → 2` (weight 1), root `0`. -/
def g₀ : Graph (Fin 3) where
  adj u v := decide ((u, v) = (0, 1) ∨ (u, v) = (0, 2) ∨ (u, v) = (1, 2))
  w u v := if (u, v) = (0, 2) then 5 else 1
  root := 0

/-- The exact answer to a query, with the weights. -/
noncomputable def answer (q : TopKQ (Fin 3)) : TopKR (Fin 3) q :=
  (exactTopK ([0, 1, 2] : List (Fin 3)) (inEdges g₀ q.verts) (buildF g₀ q.C q.y) q.K).map
    fun e => (e, g₀.w e.1 e.2)

/-- The exact answer law. -/
noncomputable def ans₀ (q : TopKQ (Fin 3)) : PMF (TopKR (Fin 3) q) := PMF.pure (answer q)

theorem answer_good (q : TopKQ (Fin 3)) : TopKGood g₀ q (answer q) := by
  refine ⟨?_, fun e he => ?_⟩
  · have := exactTopK_correct (V := Fin 3) (vs := [0, 1, 2]) (by decide) (inEdges g₀ q.verts) (buildF g₀ q.C q.y) q.K
    simpa [answer, List.map_map, Function.comp_def] using this
  · obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
    rfl

theorem spec₀ (k : ℕ) : TopKSpec g₀ ans₀ k := by
  intro q
  simp [ans₀, PMF.toOuterMeasure_pure_apply, answer_good q]

/-- The cost law: `⌈16 √(K N)⌉` queries, `N` the number of items, which is at most `2 · 16 √(K N)`. -/
noncomputable def cost₀ (q : TopKQ (Fin 3)) : ℕ :=
  ⌈(16 : ℝ) * topKCost q.K (inEdges g₀ q.verts).card⌉₊

theorem cost₀_le (q : TopKQ (Fin 3)) :
    (cost₀ q : ℝ) ≤ 2 * ((8 * logL (Fintype.card (Fin 3)) : ℕ) : ℝ) * topKCost q.K (inEdges g₀ q.verts).card := by
  have hL : logL (Fintype.card (Fin 3)) = 2 := by decide
  rw [hL]
  unfold cost₀
  set s := topKCost q.K (inEdges g₀ q.verts).card with hs
  by_cases h0 : q.K * (inEdges g₀ q.verts).card = 0
  · have h00 : (q.K : ℝ) * ((inEdges g₀ q.verts).card : ℝ) = 0 := by exact_mod_cast h0
    have : s = 0 := by simp [hs, topKCost, h00]
    simp [this]
  · have h1 : 1 ≤ s := by
      rw [hs, topKCost]
      apply Real.le_sqrt_of_sq_le
      have : (1 : ℝ) ≤ (q.K : ℝ) * ((inEdges g₀ q.verts).card : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      nlinarith
    have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * s by positivity)
    push_cast
    nlinarith

/-- **Non-vacuity of Theorem 1.** The hypotheses of `theorem1_array` hold for `g₀`, `ans₀`, `cost₀`, and the theorem gives
success probability at least `2/3` and the cost bound. -/
theorem content_upper :
    (∀ x ∈ ((truncate cost₀ ⌈48 * (2 : ℝ) * Real.sqrt ((Fintype.card (Fin 3) : ℝ) * (numEdges g₀ : ℝ)) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊ (solveM g₀.root [0, 1, 2])).eval ans₀ cost₀).support,
      x.2 ≤ ⌈48 * (2 : ℝ) * Real.sqrt ((Fintype.card (Fin 3) : ℝ) * (numEdges g₀ : ℝ)) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊) ∧
    (2 : ℝ≥0∞) / 3 ≤ ((truncate cost₀ ⌈48 * (2 : ℝ) * Real.sqrt ((Fintype.card (Fin 3) : ℝ) * (numEdges g₀ : ℝ)) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊ (solveM g₀.root [0, 1, 2])).eval ans₀ cost₀).toOuterMeasure
      {x | ∃ a, x.1 = some a ∧ ArbCorrect g₀ a} :=
  theorem1_array g₀ (by decide) (by decide) ans₀ cost₀ (by norm_num) (spec₀ _) cost₀_le

/-- The star `fun _ => 0`, of cost 6, is an arborescence of `g₀`, not a minimum one: the path has cost 2. -/
theorem star_not_min : ¬ IsMinArb g₀ (fun _ => 0) := by
  intro h
  have hpath : IsArb g₀ (fun v : Fin 3 => if v = 2 then 1 else 0) := by
    refine ⟨rfl, fun v hv => ?_, fun v => ?_⟩
    · fin_cases v <;> simp_all [g₀]
    · fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
  have := h.2 _ hpath
  revert this
  decide +kernel

/-- A report of none is wrong for `g₀`: the arborescence exists. -/
theorem none_wrong : ¬ ArbCorrect g₀ none := by
  intro h
  refine h ⟨fun v : Fin 3 => 0, rfl, fun v hv => ?_, fun v => ⟨1, by simp [g₀]⟩⟩
  fin_cases v <;> simp_all [g₀]

/-- A wrong program, which always outputs the star, succeeds with probability `0`. -/
theorem wrong_program_fails :
    ¬ (2 : ℝ≥0∞) / 3 ≤ ((Prog.pure (some (some fun _ => 0)) : Prog (TopKQ (Fin 3)) (TopKR (Fin 3))
        (Option (Option (Fin 3 → Fin 3)))).eval ans₀ cost₀).toOuterMeasure
      {x | ∃ a, x.1 = some a ∧ ArbCorrect g₀ a} := by
  intro h
  simp only [Prog.eval, PMF.toOuterMeasure_pure_apply] at h
  have : ¬ ((some (some fun _ => 0), 0) ∈ {x : Option (Option (Fin 3 → Fin 3)) × ℕ | ∃ a, x.1 = some a ∧ ArbCorrect g₀ a}) := by
    rintro ⟨a, ha, hc⟩
    simp only [Option.some.injEq] at ha
    subst ha
    exact star_not_min hc
  simp [this] at h

/-! ## Theorem 2, classical: a family with one hidden bit

Vertices `0, 1, 2`, root `0`, a single hidden position `(1, 2)`: the weight of `(1, 2)` is `0` or `2`, all other present
edges are `0 → 1` and `0 → 2` of weight `1`. -/

/-- The present positions: only `(1, 2)` among the non-root pairs. -/
def pres : Fin 3 → Fin 3 → Bool := fun u v => decide (u = 1 ∧ v = 2)

/-- The algorithm that reads the hidden position and answers. -/
def prog₁ : Prog (Fin 3 × Fin 3) (fun _ => Option ℤ) (Option (Fin 3 → Fin 3)) :=
  Prog.query (1, 2) fun w => Prog.pure (some fun v => if v = 2 ∧ w = some 0 then 1 else 0)

/-- The randomized algorithm, with the single tree `prog₁`, one query. -/
noncomputable def alg₁ : RandAlg (Fin 3 × Fin 3) (fun _ => Option ℤ) (Option (Fin 3 → Fin 3)) where
  μ := PMF.pure prog₁
  T := 1
  cost_le := by
    intro p hp
    rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact Prog.CostLE.query _ _ _ le_rfl fun _ => Prog.CostLE.pure _ _

theorem pres_hidden : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧ pres 1 2 = true := by decide

theorem orMatrix_12 (b : OJ (0 : Fin 3) pres → Bool) :
    orMatrix (0 : Fin 3) pres b 1 2 = some (if bitOf b 1 2 = true then 0 else 2) := by
  simp [orMatrix, pres]

theorem cost_fin3 (G : Graph (Fin 3)) (hr : G.root = 0) (q : Fin 3 → Fin 3) :
    cost G q = G.w (q 1) 1 + G.w (q 2) 2 := by
  unfold cost
  rw [hr]
  have : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [this, Finset.sum_pair (by decide)]

section Facts

variable (b : OJ (0 : Fin 3) pres → Bool)

local notation "G₁" => matGraph (0 : Fin 3) (orMatrix (0 : Fin 3) pres b)

theorem G₁_root : (G₁).root = 0 := rfl

theorem G₁_w01 : (G₁).w 0 1 = 1 := by simp [matGraph, orMatrix]
theorem G₁_w02 : (G₁).w 0 2 = 1 := by simp [matGraph, orMatrix]
theorem G₁_w12 : (G₁).w 1 2 = if bitOf b 1 2 = true then 0 else 2 := by simp [matGraph, orMatrix, pres]

theorem G₁_adj1 (u : Fin 3) (h : (G₁).adj u 1 = true) : u = 0 := by
  revert h
  fin_cases u <;> simp [matGraph, orMatrix, pres]

theorem G₁_adj2 (u : Fin 3) (h : (G₁).adj u 2 = true) : u = 0 ∨ u = 1 := by
  revert h
  fin_cases u <;> simp [matGraph, orMatrix, pres]

theorem G₁_adj01 : (G₁).adj 0 1 = true := by simp [matGraph, orMatrix]
theorem G₁_adj02 : (G₁).adj 0 2 = true := by simp [matGraph, orMatrix]
theorem G₁_adj12 : (G₁).adj 1 2 = true := by simp [matGraph, orMatrix, pres]

theorem G₁_cost (q : Fin 3 → Fin 3) (hq : IsArb (G₁) q) : cost (G₁) q = 1 + (G₁).w (q 2) 2 := by
  rw [cost_fin3 _ rfl, G₁_adj1 b (q 1) (hq.edge 1 (show (1 : Fin 3) ≠ 0 by decide)), G₁_w01]

theorem G₁_w2_cases (q : Fin 3 → Fin 3) (hq : IsArb (G₁) q) :
    (q 2 = 0 ∧ (G₁).w (q 2) 2 = 1) ∨ (q 2 = 1 ∧ (G₁).w (q 2) 2 = if bitOf b 1 2 = true then 0 else 2) := by
  rcases G₁_adj2 b (q 2) (hq.edge 2 (show (2 : Fin 3) ≠ 0 by decide)) with h | h
  · exact Or.inl ⟨h, by rw [h, G₁_w02]⟩
  · exact Or.inr ⟨h, by rw [h, G₁_w12]⟩

theorem prog₁_run_true (hb : bitOf b 1 2 = true) :
    progRun (fun q : Fin 3 × Fin 3 => orMatrix (0 : Fin 3) pres b q.1 q.2) prog₁ =
      some fun v : Fin 3 => if v = 2 then 1 else 0 := by
  simp [prog₁, progRun, orMatrix_12, hb]

theorem prog₁_run_false (hb : bitOf b 1 2 = false) :
    progRun (fun q : Fin 3 × Fin 3 => orMatrix (0 : Fin 3) pres b q.1 q.2) prog₁ =
      some fun _ : Fin 3 => 0 := by
  simp [prog₁, progRun, orMatrix_12, hb]

theorem alg₁_correct :
    ArbCorrect (G₁) (progRun (fun q : Fin 3 × Fin 3 => orMatrix (0 : Fin 3) pres b q.1 q.2) prog₁) := by
  cases hb : bitOf b 1 2 with
  | true =>
    rw [prog₁_run_true b hb]
    show IsMinArb _ _
    have harb : IsArb (G₁) (fun v : Fin 3 => if v = 2 then 1 else 0) := by
      refine ⟨show (fun v : Fin 3 => if v = 2 then (1 : Fin 3) else 0) 0 = 0 by decide, fun v hv => ?_, fun v => ?_⟩
      · fin_cases v
        · exact absurd rfl hv
        · simpa using G₁_adj01 b
        · simpa using G₁_adj12 b
      · fin_cases v
        · exact ⟨0, rfl⟩
        · exact ⟨1, show ((fun v : Fin 3 => if v = 2 then (1 : Fin 3) else 0))^[1] 1 = 0 by decide⟩
        · exact ⟨2, show ((fun v : Fin 3 => if v = 2 then (1 : Fin 3) else 0))^[2] 2 = 0 by decide⟩
    refine ⟨harb, fun q hq => ?_⟩
    rw [G₁_cost b _ harb, G₁_cost b q hq]
    have h12 := G₁_w12 b
    rw [hb] at h12
    simp only [if_true] at h12
    rcases G₁_w2_cases b q hq with ⟨-, h⟩ | ⟨-, h⟩
    · simp [h, h12]
    · simp [h, hb, h12]
  | false =>
    rw [prog₁_run_false b hb]
    show IsMinArb _ _
    have harb : IsArb (G₁) (fun v : Fin 3 => 0) := by
      refine ⟨rfl, fun v hv => ?_, fun v => ⟨1, rfl⟩⟩
      fin_cases v
      · exact absurd rfl hv
      · exact G₁_adj01 b
      · exact G₁_adj02 b
    refine ⟨harb, fun q hq => ?_⟩
    rw [G₁_cost b _ harb, G₁_cost b q hq, G₁_w02]
    rcases G₁_w2_cases b q hq with ⟨-, h⟩ | ⟨-, h⟩
    · simp [h]
    · simp [h, hb]

end Facts

/-- **Non-vacuity of the classical bound.** The randomized algorithm `alg₁` solves the family with one hidden bit with
probability `1`, so the hypothesis of `classical_lb` holds, and its conclusion is `c · 1 ≤ 1`, the algorithm makes one
query. -/
theorem content_classical_hyp :
    ∀ b : OJ (0 : Fin 3) pres → Bool,
      2 / 3 ≤ alg₁.prob (fun q => orMatrix (0 : Fin 3) pres b q.1 q.2)
        (ArbCorrect (matGraph 0 (orMatrix (0 : Fin 3) pres b))) := by
  intro b
  simp [RandAlg.prob, alg₁, PMF.toOuterMeasure_pure_apply, alg₁_correct b]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num)

theorem content_classical_card : Fintype.card (OJ (0 : Fin 3) pres) = 1 := by decide

/-! ## Theorem 2, quantum, matrix model: two vertices -/

open Matrix

open Classical in
theorem probIn_basis {ι Γ W α : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    [Fintype W] [DecidableEq W] (A : QAlg ι Γ W α) (x : ι → Γ) (s₀ : ι × Γ × W)
    (h : A.state x A.T = Pi.single s₀ 1) (P : α → Prop) :
    A.probIn x P = if P (A.out s₀) then 1 else 0 := by
  classical
  unfold QAlg.probIn
  rw [h]
  rw [Finset.sum_filter]
  have : (∑ s : ι × Γ × W, if P (A.out s) then ‖(Pi.single s₀ (1 : ℂ) : ι × Γ × W → ℂ) s‖ ^ 2 else 0) =
      ∑ s : ι × Γ × W, if s = s₀ then (if P (A.out s₀) then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s = s₀
    · subst hs; simp
    · simp [hs, Pi.single_apply]
  rw [this]
  simp

/-- The one-query algorithm for two vertices: read `(0, 1)`, output the edge or none. -/
def A₂ : QAlg (Fin 2 × Fin 2) (ZMod 2) Unit (Option (Fin 2 → Fin 2)) where
  T := 1
  U := fun _ => 1
  start := ((0, 1), 0, ())
  out := fun s => if s.2.1 = 1 then some fun _ => 0 else none

theorem A₂_state (x : Fin 2 × Fin 2 → ZMod 2) :
    A₂.state x A₂.T = Pi.single ((0, 1), x (0, 1), ()) 1 := by
  funext s
  simp [A₂, QAlg.state, oracleApply, Pi.single_apply, Matrix.one_apply]
  by_cases h : s = ((0, 1), x (0, 1), ())
  · subst h; simp
  · have h' : ¬ (s.1 = (0, 1) ∧ s.2.1 - x s.1 = 0) := fun ⟨h1, h2⟩ => h (by
      obtain ⟨a, b, c⟩ := s
      simp only at h1 h2
      subst h1
      rw [sub_eq_zero] at h2
      simp [h2])
    simp [h, h']


open Classical in
theorem A₂_prob (x : Fin 2 × Fin 2 → ZMod 2) (P : Option (Fin 2 → Fin 2) → Prop) :
    A₂.probIn x P = if P (if x (0, 1) = 1 then some fun _ => 0 else none) then 1 else 0 := by
  rw [probIn_basis A₂ x _ (A₂_state x)]
  rfl


theorem A₂_correct (x : Fin 2 × Fin 2 → ZMod 2) (hx : x ∈ SymAdj 2) :
    ArbCorrect (matrixGraph x) (if x (0, 1) = 1 then some fun _ => 0 else none) := by
  by_cases h : x (0, 1) = 1
  · simp only [h, if_true]
    show IsMinArb _ _
    have harb : IsArb (matrixGraph x) (fun _ => 0) := by
      refine ⟨rfl, fun v hv => ?_, fun v => ⟨1, rfl⟩⟩
      have hv1 : v = 1 := by
        have : v ≠ 0 := hv
        omega
      subst hv1
      simp [matrixGraph, h]
    refine ⟨harb, fun q hq => ?_⟩
    simp [cost, matrixGraph]
  · simp only [h, if_false]
    show ¬ ∃ p, IsArb _ p
    rintro ⟨p, hp⟩
    have h1 := hp.edge 1 (show (1 : Fin 2) ≠ 0 by decide)
    simp only [matrixGraph, decide_eq_true_eq] at h1
    have hp1 : p 1 = 0 ∨ p 1 = 1 := by
      generalize p 1 = a
      fin_cases a <;> simp
    rcases hp1 with h2 | h2
    · rw [h2] at h1
      exact h h1.2
    · rw [h2] at h1
      exact h1.1 rfl

/-- **Non-vacuity of the quantum bound.** For two vertices the one-query algorithm `A₂` meets the hypothesis of
`quantum_matrix_lb`, with probability `1`. -/
theorem content_quantum_hyp : ∀ x ∈ SymAdj 2, 2 / 3 ≤ A₂.probIn x (ArbCorrect (matrixGraph x)) := by
  intro x hx
  rw [A₂_prob, if_pos (A₂_correct x hx)]
  norm_num

/-- The algorithm with no query and no information. -/
def A₀ : QAlg (Fin 2 × Fin 2) (ZMod 2) Unit (Option (Fin 2 → Fin 2)) where
  T := 0
  U := fun _ => 1
  start := ((0, 1), 0, ())
  out := fun _ => none

/-- A wrong algorithm: with no query, the hypothesis of `quantum_matrix_lb` fails, because it reports none on the complete
graph on two vertices, which has an arborescence. -/
theorem content_quantum_wrong : ¬ ∀ x ∈ SymAdj 2, 2 / 3 ≤ A₀.probIn x (ArbCorrect (matrixGraph x)) := by
  intro h
  have hx : (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : ZMod 2) else 1) ∈ SymAdj 2 := by
    refine ⟨fun u => by simp, fun u v => ?_⟩
    by_cases huv : u = v
    · simp [huv]
    · simp [huv, Ne.symm huv]
  have h1 := h _ hx
  have hs : A₀.state (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : ZMod 2) else 1) A₀.T =
      Pi.single ((0, 1), 0, ()) 1 := by
    simp [A₀, QAlg.state]
    funext i
    simp [Matrix.col, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [probIn_basis A₀ _ _ hs] at h1
  have hn : ¬ ArbCorrect (matrixGraph fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : ZMod 2) else 1) none := by
    show ¬ ¬ ∃ p, IsArb _ p
    intro hh
    apply hh
    refine ⟨fun _ => 0, rfl, fun v hv => ?_, fun v => ⟨1, rfl⟩⟩
    have hv1 : v = 1 := by
      have : v ≠ 0 := hv
      omega
    subst hv1
    simp [matrixGraph]
  simp only [A₀, hn, if_false] at h1
  norm_num at h1

/-! ## Theorem 2, classical, hidden parents: three non-root vertices -/

/-- Read the hidden bit of the second hidden edge, output its parent function. -/
def progH : Prog (Fin 2) (fun _ => Bool) (Option (Fin 3 → Fin 3)) :=
  Prog.query 1 fun bit => Prog.pure (some fun v => if v = 2 then (if bit then 0 else 1) else 0)

/-- The randomized algorithm with one tree and one query. -/
noncomputable def algH : RandAlg (Fin 2) (fun _ => Bool) (Option (Fin 3 → Fin 3)) where
  μ := PMF.pure progH
  T := 1
  cost_le := by
    intro p hp
    rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact Prog.CostLE.query _ _ _ le_rfl fun _ => Prog.CostLE.pure _ _

/-- **Non-vacuity of the hidden-parent bound.** The algorithm `algH` solves the instance with probability `1`, and its
output is the hidden parent function. -/
theorem content_hidden_hyp (extra : Fin 3 → Fin 3 → Bool) (Wt : ℤ) (hW : 0 < Wt) :
    ∀ b : Fin 2 → Bool, 2 / 3 ≤ algH.prob b (ArbCorrect (hiddenGraph b extra Wt)) := by
  intro b
  have hc : ArbCorrect (hiddenGraph b extra Wt) (progRun b progH) := by
    simp only [progH, progRun]
    show IsMinArb _ _
    rw [hidden_isMinArb_iff b extra hW]
    funext v
    fin_cases v
    · rfl
    · show (0 : Fin 3) = hiddenParent b (Fin.succ 0)
      simp only [hiddenParent, Fin.cases_succ]
      cases b 0 <;> rfl
    · show (if (2 : Fin 3) = 2 then (if b 1 = true then (0 : Fin 3) else 1) else 0) = hiddenParent b (Fin.succ 1)
      simp only [hiddenParent, Fin.cases_succ]
      cases b 1 <;> rfl
  simp [RandAlg.prob, algH, PMF.toOuterMeasure_pure_apply, hc]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ## Theorem 1, matrix model, on the same graph -/

theorem indeg_g₀ : ∀ v : Fin 3, indeg g₀ v ≤ 2 := by decide

theorem card_inEdges_g₀_le (G : Finset (Fin 3)) : (inEdges g₀ G).card ≤ G.card * (Fintype.card (Fin 3) - 1) := by
  rw [card_inEdges]
  calc wt (indeg g₀) G ≤ ∑ _v ∈ G, 2 := Finset.sum_le_sum fun v _ => indeg_g₀ v
    _ = G.card * (Fintype.card (Fin 3) - 1) := by simp

theorem topKCost_mono (K : ℕ) {N N' : ℕ} (h : N ≤ N') : topKCost K N ≤ topKCost K N' := by
  unfold topKCost
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg K))

/-- **Non-vacuity of Theorem 1, matrix model.** The hypotheses of `theorem1_matrix` hold for the same graph, answer law and
cost, because the number of positions `|G| (n - 1)` is at least the number of items. -/
theorem content_matrix :
    (∀ x ∈ ((truncate cost₀ ⌈48 * (2 : ℝ) * ((Fintype.card (Fin 3) : ℝ) * Real.sqrt (Fintype.card (Fin 3))) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊ (solveM g₀.root [0, 1, 2])).eval ans₀ cost₀).support,
      x.2 ≤ ⌈48 * (2 : ℝ) * ((Fintype.card (Fin 3) : ℝ) * Real.sqrt (Fintype.card (Fin 3))) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊) ∧
    (2 : ℝ≥0∞) / 3 ≤ ((truncate cost₀ ⌈48 * (2 : ℝ) * ((Fintype.card (Fin 3) : ℝ) * Real.sqrt (Fintype.card (Fin 3))) *
        (logL (Fintype.card (Fin 3)) : ℝ) ^ 3⌉₊ (solveM g₀.root [0, 1, 2])).eval ans₀ cost₀).toOuterMeasure
      {x | ∃ a, x.1 = some a ∧ ArbCorrect g₀ a} :=
  theorem1_matrix g₀ (by decide) (by decide) ans₀ cost₀ (by norm_num) (spec₀ _) fun q =>
    (cost₀_le q).trans (mul_le_mul_of_nonneg_left (topKCost_mono q.K (card_inEdges_g₀_le q.verts))
      (by positivity))

end Content

end Arborescence
