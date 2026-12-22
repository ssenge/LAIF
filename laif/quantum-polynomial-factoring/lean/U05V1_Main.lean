import U05V1_NonVac

/-!
# Theorem 1, average case, for the order-finding primitive
-/

namespace U05V1
open U05C2 U05CM U05Z U05B U05D U05Q1 U05W1

/-- Summary: for a primitive satisfying `OrderBound`, the order-finding stage has constant
success probability, the average-case clause of Theorem 1 holds for it, and the literal stage
(without the floor of one bit of precision) is not covered by `OrderBound` alone. -/
theorem summary (P : Prims) (ho : OrderBound P) :
    (∃ c0, 0 < c0 ∧ c0 < 1 ∧ ConstSuccess (stageOfPrims P) (goodOfShape shapeOrders) c0) ∧
    SmallOrderCost (stageOfPrimsFix P) :=
  ⟨constSuccess_of_prims P ho, smallOrderCost_of_prims P ho⟩

end U05V1
