import Mathlib
import U04W1_Main
import U04CM_Main

/-!
# Reversible conversion tied to the cost counters
-/

namespace U04V1

open U04W1 U04T1

/-- A pair of counters `g`, `q` realizes the clean-ancilla conversion: every Boolean circuit with
`i` inputs and `o` outputs has a reversible circuit on `i + o + a` wires, of at most `q W` wires
and at most `g W` gates, that xors the circuit value into the output register and restores the
ancillas to zero, where `W = wires + i + o`. -/
def RealizesConversion (g q : ℕ → ℕ) : Prop :=
  ∀ (i o : ℕ) (C : U04T1.Circ i o), ∃ (a : ℕ) (R : U04W1.RCirc (i + o + a)),
    i + o + a ≤ q (C.wires + i + o) ∧ R.size ≤ g (C.wires + i + o) ∧
    ∀ x y, R.run (Fin.append (Fin.append x y) (fun _ => false)) =
      Fin.append (Fin.append x (fun j => xor (y j) (C.eval x j))) (fun _ => false)

/-- The counters `12 W` gates and `2 W` wires realize the conversion. -/
theorem realizes_conversion : RealizesConversion (fun W => 12 * W) (fun W => 2 * W) := by
  intro i o C
  obtain ⟨a, R, ha, hR, hs⟩ := bennett C
  refine ⟨a, R, ?_, ?_, hs⟩
  · beta_reduce; omega
  · beta_reduce; omega

/-- Monotonicity of the conversion cost in the constant. -/
theorem ConversionCost.mono {p : U04CM.Costs} {c c' : ℝ}
    (h : U04CM.ConversionCost p c) (hc : c ≤ c') : U04CM.ConversionCost p c' := by
  refine ⟨h.1.trans hc, fun W => ⟨(h.2 W).1.trans ?_, (h.2 W).2⟩⟩
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg W)

theorem conversionCost_of_fixed (p : U04CM.Costs) (hg : ∀ W, p.revG W = 12 * W)
    (hq : ∀ W, p.revQ W = 2 * W) : U04CM.ConversionCost p 12 := by
  refine ⟨by norm_num, fun W => ⟨?_, ?_⟩⟩
  · rw [hg]; push_cast; exact le_rfl
  · rw [hq]

theorem realizes_of_fixed (p : U04CM.Costs) (hg : ∀ W, p.revG W = 12 * W)
    (hq : ∀ W, p.revQ W = 2 * W) : RealizesConversion p.revG p.revQ := by
  have h : p.revG = fun W => 12 * W := funext hg
  have h' : p.revQ = fun W => 2 * W := funext hq
  rw [h, h']; exact realizes_conversion

/-- A concrete cost record with `12 W` reversible gates and `2 W` qubits, all other counters 0. -/
def fixedCosts : U04CM.Costs where
  mul := fun _ => 0
  div := fun _ => 0
  revG := fun W => 12 * W
  revQ := fun W => 2 * W
  modG := fun _ => 0
  modQ := fun _ => 0
  setup := fun _ => 0
  rounds := fun _ => 0
  op51 := fun _ => 0
  op52 := fun _ => 0
  swap := fun _ => 0
  registers := fun _ => 0
  precision := fun _ => 0
  transforms := fun _ => 0

theorem fixedCosts_nonvac :
    (∀ W, fixedCosts.revG W = 12 * W) ∧ (∀ W, fixedCosts.revQ W = 2 * W) ∧
    U04CM.ConversionCost fixedCosts 12 ∧ RealizesConversion fixedCosts.revG fixedCosts.revQ :=
  ⟨fun _ => rfl, fun _ => rfl, conversionCost_of_fixed _ (fun _ => rfl) (fun _ => rfl),
    realizes_of_fixed _ (fun _ => rfl) (fun _ => rfl)⟩

/-- `RealizesConversion` on the AND circuit, `W = 1 + 2 + 1`. -/
theorem realizes_and :
    ∃ (a : ℕ) (R : RCirc (2 + 1 + a)), 2 + 1 + a ≤ 2 * 4 ∧ R.size ≤ 12 * 4 ∧
      ∀ x y, R.run (Fin.append (Fin.append x y) (fun _ => false)) =
        Fin.append (Fin.append x (fun j => xor (y j) ((Circ.gate2 (· && ·)).eval x j)))
          (fun _ => false) := by
  have := realizes_conversion 2 1 (Circ.gate2 (· && ·))
  exact this

/-- Failing case: with too few gates the conversion is not realized. -/
theorem not_realizes_small : ¬ RealizesConversion (fun W => W / 100) (fun W => 2 * W) := by
  intro h
  obtain ⟨a, R, -, hs, hr⟩ := h 2 1 (Circ.gate2 (· && ·))
  have h0 : R.size = 0 := by
    have : R.size ≤ ((Circ.gate2 (· && ·)).wires + 2 + 1) / 100 := hs
    have e : (Circ.gate2 (· && ·)).wires = 1 := rfl
    rw [e] at this; omega
  have hR : R = [] := List.length_eq_zero_iff.mp h0
  have := hr (fun _ => true) (fun _ => false)
  subst hR
  have h2 := congrFun this ⟨2, by omega⟩
  simp [RCirc.run, Fin.append, Fin.addCases] at h2
  revert h2
  decide

/-- Failing case: `ConversionCost p 0` fails for `12 W` gates. -/
theorem not_conversionCost_zero : ¬ U04CM.ConversionCost fixedCosts 0 := by
  intro h
  have := (h.2 1).1
  change ((12 * 1 : ℕ) : ℝ) ≤ 0 * ((1 : ℕ) : ℝ) at this
  norm_num at this

end U04V1
