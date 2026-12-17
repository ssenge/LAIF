import Mathlib
import U10C4_Main

/-!
# Non-vacuity

* a concrete multiplier for two-bit integers with fan-in and fan-out at most two, on which the
  hypotheses of `Net.network_of_multiplier` hold (so the network, its code and the flow bound
  exist for `n = 2`);
* a one-bit network code on a single edge;
* the flow bound fails without the distance hypothesis;
* output nodes need not be distinct without the multiplier property.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Content

open Circuit

/-- Nodes of the two-bit multiplier. -/
abbrev N2 := (Fin 2 ⊕ Fin 2) ⊕ Fin 8

def and2 (l : List Bool) : Bool := l.getD 0 false && l.getD 1 false

def xor2 (l : List Bool) : Bool := xor (l.getD 0 false) (l.getD 1 false)

/-- Predecessors of the eight gates: the four partial products, then the sum and carry of the
middle column, then the sum and carry of the top column. -/
def predL : Fin 8 → List N2 := ![
  [Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0)],
  [Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 1)],
  [Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0)],
  [Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 1)],
  [Sum.inr 1, Sum.inr 2], [Sum.inr 1, Sum.inr 2],
  [Sum.inr 3, Sum.inr 5], [Sum.inr 3, Sum.inr 5]]

def fnL : Fin 8 → List Bool → Bool := ![and2, and2, and2, and2, xor2, and2, xor2, and2]

def rankL : Fin 8 → ℕ := ![1, 1, 1, 1, 2, 2, 3, 3]

/-- A multiplier for two-bit integers with eight gates. -/
def mul2 : Circuit (Fin 2 ⊕ Fin 2) (Fin 8) where
  pred := predL
  fn := fnL
  rank := rankL
  rank_lt := by decide

/-- The four output nodes. -/
def zout : Fin (2 * 2) → N2 := ![Sum.inr 0, Sum.inr 4, Sum.inr 6, Sum.inr 7]

/-- The node values of the two-bit multiplier. -/
def fv (a b : Fin 2 → Bool) : N2 → Bool
  | Sum.inl (Sum.inl i) => a i
  | Sum.inl (Sum.inr i) => b i
  | Sum.inr g => ![a 0 && b 0, a 0 && b 1, a 1 && b 0, a 1 && b 1,
      xor (a 0 && b 1) (a 1 && b 0), (a 0 && b 1) && (a 1 && b 0),
      xor (a 1 && b 1) ((a 0 && b 1) && (a 1 && b 0)),
      (a 1 && b 1) && ((a 0 && b 1) && (a 1 && b 0))] g

theorem eval_fv (a b : Fin 2 → Bool) : mul2.Eval (Sum.elim a b) (fv a b) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i) <;> rfl
  · intro g
    fin_cases g <;> rfl

theorem val_mul2 (a b : Fin 2 → Bool) : mul2.val (Sum.elim a b) = fv a b :=
  (mul2.eval_eq_val (eval_fv a b)).symm

theorem mul2_computes : ComputesMul mul2 zout := by
  have key : ∀ a b : Fin 2 → Bool,
      bitsVal (fun i => fv a b (zout i)) = bitsVal a * bitsVal b := by decide
  intro a b
  have h : (fun i => mul2.val (Sum.elim a b) (zout i)) = fun i => fv a b (zout i) := by
    rw [val_mul2]
  rw [h]
  exact key a b

theorem mul2_fan : mul2.FanLE 2 2 := ⟨by decide, by decide⟩

theorem mul2_size : mul2.size = 8 := by simp [Circuit.size]

/-- For `n = 2` the hypotheses of the network theorem hold, so the network, its code of rate one
and the flow bound exist. -/
theorem network_content :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (s t : Fin 2 → V) (size : ℕ),
      size ≤ mul2.size + 8 * 2 ∧ G.maxDegree ≤ 4 ∧ Function.Injective (Sum.elim s t) ∧
      G.edgeFinset.card ≤ 2 * size ∧ (∃ c : BitCode G s t, c.Rate1) ∧
      ∀ r, Flow.Feasible G s t r → r ≤ 16 * (size : ℝ) / (2 * Real.logb 2 2) :=
  Net.network_of_multiplier (n := 2) le_rfl mul2 zout mul2_computes mul2_fan

/-! ### A code on a single edge -/

/-- The complete graph on two vertices. -/
abbrev K2 : SimpleGraph (Fin 2) := ⊤

/-- Send the source bit along the edge `0 → 1`. -/
def code2 : BitCode K2 (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) where
  arc u v := u = 0 ∧ v = 1
  arc_adj u v h := by rw [h.1, h.2]; simp
  rank u := u.1
  arc_rank u v h := by rw [h.1, h.2]; simp
  f _ _ _ b := b
  f_local _ _ _ _ _ _ _ := rfl
  msg A _ _ := A ()
  msg_spec A u v h := by
    rw [h.1]
    simp [srcBit_eq (fun _ : Unit => (0 : Fin 2)) (fun a b _ => rfl) A ()]
  dec _ inm := inm 0
  dec_local _ inm inm' h := h 0 ⟨rfl, rfl⟩
  dec_correct A j := by simp

theorem code2_rate : code2.Rate1 := code2.rate1

/-! ### The flow bound needs the distance hypothesis -/

/-- One unit of flow along the edge `0 → 1`. -/
def flow2 : Unit → Fin 2 → Fin 2 → ℝ := fun _ u v => if u = 0 ∧ v = 1 then 1 else 0

theorem flow2_isFlow : Flow.IsFlow K2 (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) 1 flow2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u v; unfold flow2; split_ifs <;> norm_num
  · intro j u v; unfold flow2; split_ifs <;> norm_num
  · intro j u v h
    unfold flow2 at h
    split_ifs at h with h1
    · rw [h1.1, h1.2]; simp
    · exact absurd rfl h
  · intro j u hu hu'
    exfalso
    fin_cases u <;> simp_all
  · intro j; simp [flow2, Fin.sum_univ_two]
  · intro j; simp [flow2, Fin.sum_univ_two]
  · intro u v _
    fin_cases u <;> fin_cases v <;> simp [flow2]

/-- With the pair at distance one, the bound `r (k/2) d ≤ |E|` fails for `d = 10`. -/
theorem flow_bound_fails_without_distance :
    Flow.IsFlow K2 (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) 1 flow2 ∧
      ¬ ((1 : ℝ) * ((Fintype.card Unit : ℝ) / 2) * 10 ≤ K2.edgeFinset.card) := by
  refine ⟨flow2_isFlow, ?_⟩
  have : K2.edgeFinset.card = 1 := by decide
  rw [this]; simp; norm_num

/-- The hypothesis of the flow bound holds when the distance is at most one. -/
theorem flow_bound_holds_at_distance_one :
    (1 : ℝ) * ((Fintype.card Unit : ℝ) / 2) * 1 ≤ K2.edgeFinset.card := by
  have : K2.edgeFinset.card = 1 := by decide
  rw [this]; simp; norm_num

/-! ### Distinct outputs need the multiplier property -/

/-- A circuit with one constant gate and two outputs equal to it. -/
def constCirc : Circuit (Fin 1 ⊕ Fin 1) (Fin 1) where
  pred _ := []
  fn _ _ := false
  rank _ := 0
  rank_lt := by simp

theorem outputs_not_injective_without_mult :
    ¬ Function.Injective (fun _ : Fin (2 * 1) => (Sum.inr (0 : Fin 1) : (Fin 1 ⊕ Fin 1) ⊕ Fin 1)) := by
  intro h
  have := @h 0 1 rfl
  simp at this

theorem const_not_mult : ¬ ComputesMul constCirc (fun _ : Fin (2 * 1) => Sum.inr (0 : Fin 1)) :=
  fun h => outputs_not_injective_without_mult (outputs_injective h)

end Content
end U10C4
