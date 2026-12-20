import U05W1_Tail

/-!
# Theorem 1 with the real factorization shape
-/

namespace U05W1
open U05C2 U05CM U05Z U05B U05D U05Q1 Filter Topology

/-- Theorem 1 with free success probabilities, for the lcm of the real factorization shape,
from [1, Theorem 4]. -/
theorem theorem1_c0_real {γ c0 p0 : ℝ} (hγ : 0 ≤ γ) (hhalf : γ ≤ 1 / 2)
    (h0 : 0 < c0) (h1 : c0 < 1) (hp0 : 0 < p0)
    (P : Prims) (hc : ReductionCostsC c0 P) (A : Small) (ha : SmallDegreeBoundC p0 γ A)
    (h : DixonPanarioThm1) :
    TimeBoundsC c0 γ P A ∧ TypicalC c0 γ P A shapeOrders ∧
    (∀ n M (R : Trace n (tpar γ n) M), 2 ≤ n →
      ∀ k (a : U05T1.RT), a ∈ U05T1.levelAt k R.slow.roots → a.d < 2 ^ PolyFactor.ell n (tpar γ n)) ∧
    (∀ m t L, checked A m t L = (A.attempt m t L + A.check m t L) / A.p) :=
  theorem1_c0 hγ hhalf h0 h1 hp0 P hc A ha shapeOrders (shapeTail_of_dp h)

theorem averageOnV_real (h : DixonPanarioThm1) {S : U05D.Stage} (hS : S.order = shapeOrders)
    (hcost : U05Q1.SmallOrderCost S) :
    U05Q1.AverageOnV S (U05Q1.goodOfShape shapeOrders) := by
  have := U05Q1.averageOnV_of_shapeTail (S := S) (hS ▸ shapeTail_of_dp h) hcost
  rwa [hS] at this

theorem theorem1c_log_c0_real {γ c0 : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (hc0 : 0 < c0) (hc1 : c0 < 1)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) (hS : S.order = shapeOrders) (h : DixonPanarioThm1)
    (hcost : U05Q1.SmallOrderCost S)
    (hcs : ConstSuccess S (U05Q1.goodOfShape S.order) c0) :
    TypicalOnN (U05Q1.goodOfShape S.order) S (retries c0)
      (residualN S (retries c0)) (balanced γ P E c) :=
  U05Q1.theorem1c_log_c0_of_shapeTail hγ hh hc0 hc1 P E c hx ho hs hf hq S
    (hS ▸ shapeTail_of_dp h) hcost hcs

end U05W1
