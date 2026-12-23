import VaryingLatencyNot.LowerBound
import VaryingLatencyNot.UpperBound

/-!
# The number of neurons for NOT is of order `L²`
-/

noncomputable section

namespace VaryingLatencyNot

open Finset Classical

/-- For every `L ≥ 1` some network with `5 L² + L + 5` neurons besides the input computes NOT, for every way in which the input fires when it
is on, and every such network has more than `L (L - 18) / 256` neurons besides the input. -/
theorem not_quadratic {L : ℕ} (hL : 1 ≤ L) :
    (∃ (V : Type) (_ : Fintype V) (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V), z ≠ x ∧ Signed w ∧
      (∀ X₁ : ℕ → Prop, X₁ 0 → ComputesNot w b S x z X₁ L) ∧ Fintype.card V - 1 = 5 * L * L + L + 5) ∧
    ∀ (V : Type) (_ : Fintype V) (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (x z : V) (X₁ : ℕ → Prop), z ≠ x →
      Signed w → ComputesNot w b S x z X₁ L → L * (L - 18) < 256 * (Fintype.card V - 1) :=
  ⟨⟨N L, inferInstance, N.W, N.B, N.start, N.x, N.z, by simp, N.signed, fun X₁ h => network_computes_not hL X₁ h,
    by rw [N.card]; omega⟩, fun _ _ _ _ _ _ _ _ hz hw h => not_needs_quadratic hw hz h⟩

end VaryingLatencyNot
