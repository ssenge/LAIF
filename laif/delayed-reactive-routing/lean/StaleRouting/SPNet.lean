import Mathlib

/-!
# The capacity and deficit inductions of Theorem 12 (series-parallel networks)

A series-parallel network is an edge with capacity `c` and free-flow time `τ`, a series composition, or a parallel
composition (several parallel compositions at the same source form one split). `inCap` is the total capacity of
the edges leaving the source, `outCap` that of the edges entering the sink. The network is balanced if at every
inner node of a series composition the capacities leaving it sum to the capacity entering it.

* `cap_eq`: in a balanced network `inCap = outCap`, so the edges into the end of a network of capacity `c` have
  capacities summing to `c`. `cap_eq_needs_balance` shows that the hypothesis is needed.
* `outCap_eq_sum`, `inflow_le`: the inflow of the node between the two parts of a balanced series composition,
  a sum of outflows bounded by the capacities of the edges into it, is at most the capacity leaving it.
* `DefOK`, `deficit_le`: the deficit induction. An edge adds `c τ` to the deficit of its inflow, a series
  composition chains the bounds, and at a split the deficits handed to the parts sum to at most the inflow deficit
  plus the split constant `K` (the per-split step of Lemma 13, with `K = k F Δ`); then the outflow deficit at the
  sink is at most the inflow deficit plus the total `G` of all edge and split terms. `deficit_le_nonvacuous` gives
  an instance with a split in which the bound is attained.
-/

namespace StaleRouting

inductive SP where
  | edge (c τ : ℝ)
  | ser (a b : SP)
  | par (a b : SP)

namespace SP

def inCap : SP → ℝ
  | edge c _ => c
  | ser a _ => a.inCap
  | par a b => a.inCap + b.inCap

def outCap : SP → ℝ
  | edge c _ => c
  | ser _ b => b.outCap
  | par a b => a.outCap + b.outCap

def Balanced : SP → Prop
  | edge _ _ => True
  | ser a b => a.Balanced ∧ b.Balanced ∧ a.outCap = b.inCap
  | par a b => a.Balanced ∧ b.Balanced

/-- Capacities of the edges entering the sink. -/
def sinkCaps : SP → List ℝ
  | edge c _ => [c]
  | ser _ b => b.sinkCaps
  | par a b => a.sinkCaps ++ b.sinkCaps

theorem cap_eq : ∀ x : SP, x.Balanced → x.inCap = x.outCap
  | edge _ _, _ => rfl
  | ser a b, ⟨ha, hb, h⟩ => by
      simp only [inCap, outCap]; rw [cap_eq a ha, h, cap_eq b hb]
  | par a b, ⟨ha, hb⟩ => by
      simp only [inCap, outCap]; rw [cap_eq a ha, cap_eq b hb]

theorem cap_eq_needs_balance : ¬ (ser (edge 1 0) (edge 2 0)).inCap = (ser (edge 1 0) (edge 2 0)).outCap := by
  simp [inCap, outCap]

theorem outCap_eq_sum : ∀ x : SP, x.outCap = x.sinkCaps.sum
  | edge _ _ => by simp [outCap, sinkCaps]
  | ser _ b => by simp only [outCap, sinkCaps]; exact outCap_eq_sum b
  | par a b => by simp only [outCap, sinkCaps, List.sum_append]; rw [outCap_eq_sum a, outCap_eq_sum b]

theorem inflow_le (a b : SP) (hbal : (ser a b).Balanced) (o : List ℝ)
    (ho : List.Forall₂ (· ≤ ·) o a.sinkCaps) : o.sum ≤ b.inCap := by
  obtain ⟨_, _, h⟩ := hbal
  rw [← h, outCap_eq_sum]
  exact ho.sum_le_sum

/-- The deficit induction. `DefOK x Din Dout G`: with inflow deficit `Din` at the source, the outflow deficit at
the sink is `Dout`, where `G` collects the edge terms `c τ` and the split constants. -/
inductive DefOK : SP → ℝ → ℝ → ℝ → Prop
  | edge (c τ Din Dout : ℝ) : Dout ≤ Din + c * τ → DefOK (edge c τ) Din Dout (c * τ)
  | ser (a b : SP) (Din Dmid Dout Ga Gb : ℝ) :
      DefOK a Din Dmid Ga → DefOK b Dmid Dout Gb → DefOK (ser a b) Din Dout (Ga + Gb)
  | par (a b : SP) (Din Da Db Da' Db' K Ga Gb : ℝ) :
      Da + Db ≤ Din + K → DefOK a Da Da' Ga → DefOK b Db Db' Gb →
      DefOK (par a b) Din (Da' + Db') (K + Ga + Gb)

theorem deficit_le {x : SP} {Din Dout G : ℝ} (h : DefOK x Din Dout G) : Dout ≤ Din + G := by
  induction h with
  | edge c τ Din Dout h => exact h
  | ser a b Din Dmid Dout Ga Gb _ _ iha ihb => linarith
  | par a b Din Da Db Da' Db' K Ga Gb hs _ _ iha ihb => linarith

/-- A split into two edges of capacity `1` with free-flow time `1`, split constant `K = 2`: the inflow deficit `0`
is split as `1 + 1`, each edge adds `1`, and the outflow deficit `4` attains `Din + G = 0 + (2 + 1 + 1)`. -/
theorem deficit_le_nonvacuous :
    DefOK (par (edge 1 1) (edge 1 1)) 0 4 4 ∧ (4 : ℝ) = 0 + 4 := by
  refine ⟨?_, by norm_num⟩
  have h := DefOK.par (edge 1 1) (edge 1 1) 0 1 1 2 2 2 (1 * 1) (1 * 1) (by norm_num)
    (DefOK.edge 1 1 1 2 (by norm_num)) (DefOK.edge 1 1 1 2 (by norm_num))
  have e1 : (2 : ℝ) + 2 = 4 := by norm_num
  have e2 : (2 : ℝ) + 1 * 1 + 1 * 1 = 4 := by norm_num
  rw [e1, e2] at h
  exact h

end SP

end StaleRouting
