import Mathlib
import U04T1_Product
import U04W1_Final

/-!
# The product circuit as a reversible circuit
-/

namespace U04W1

open U04T1

/-- The product circuit gives a reversible circuit on `2^l + w 2^l + a` wires with `a ≤ W` and at
most `12 W` gates, where `W` is the wire count of the Boolean product circuit, which in turn has
the size bound of the product circuit. The reversible circuit xors the product, reduced modulo
`N`, into the output register and returns the ancillas to zero. -/
theorem product_reversible (hMul : MulCircuitCited) (hMod : ModCircuitCited) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w l N : ℕ) (A : ℕ → ℕ), 2 ≤ w → (∀ j, A j < 2 ^ w) →
      0 < N → N < 2 ^ (w * 2 ^ l) →
      ∃ (P : Circ (2 ^ l) (w * 2 ^ l)) (a : ℕ) (R : RCirc (2 ^ l + w * 2 ^ l + a)),
        (P.size : ℝ) ≤ c * (w * 2 ^ l) * (l + 1) * Real.logb 2 (w * 2 ^ l : ℕ) ∧
        a ≤ P.wires ∧ R.size ≤ 12 * P.wires ∧
        (∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then A j else 1)) % N) ∧
        ∀ (t : Fin (2 ^ l) → Bool) (y : Fin (w * 2 ^ l) → Bool),
          R.run (Fin.append (Fin.append t y) (fun _ => false)) =
            Fin.append (Fin.append t (fun j => xor (y j) (P.eval t j))) (fun _ => false) := by
  obtain ⟨c, hc, h⟩ := product_circuit hMul hMod
  refine ⟨c, hc, fun w l N A hw hA hN hNl => ?_⟩
  obtain ⟨P, hsize, hval⟩ := h w l N A hw hA hN hNl
  obtain ⟨a, R, ha, hR, hs⟩ := bennett P
  exact ⟨P, a, R, hsize, ha, hR, hval, hs⟩

end U04W1
