import Mathlib
import U04T1_Circuit

/-!
# Wire count of a Boolean circuit

The wire count is the sum over all nodes of their output widths.
-/

namespace U04T1.Circ

/-- Sum of the output widths of all nodes. -/
def wires : {i o : ℕ} → Circ i o → ℕ
  | _, o, wire _ => o
  | _, _, gate2 _ => 1
  | _, o, gates1 _ => o
  | _, o, consts _ => o
  | _, _, comp C D => wires C + wires D
  | _, _, par C D => wires C + wires D

theorem size_le_wires {i o : ℕ} (C : Circ i o) : C.size ≤ C.wires := by
  induction C with
  | wire f => simp [size, wires]
  | gate2 f => simp [size, wires]
  | gates1 f => simp [size, wires]
  | consts v => simp [size, wires]
  | comp C D ihC ihD => simp only [size, wires]; omega
  | par C D ihC ihD => simp only [size, wires]; omega

theorem out_le_wires {i o : ℕ} (C : Circ i o) : o ≤ C.wires := by
  induction C with
  | wire f => simp [wires]
  | gate2 f => simp [wires]
  | gates1 f => simp [wires]
  | consts v => simp [wires]
  | comp C D ihC ihD => simp only [wires]; omega
  | par C D ihC ihD => simp only [wires]; omega

end U04T1.Circ
