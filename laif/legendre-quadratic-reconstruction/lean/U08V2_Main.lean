import Mathlib
import LegHPost
import LegHSolve
import U08V2_Compile

/-!
# Bit-cost compilation of the post-processing programs

The compiled form of `thm2Post k` costs at most `(3 + 5 k)` times the bit cost bound of one instruction,
and the compiled form of the elimination program `elimProg N d r` leaves `X` (as residues) in the registers
`enc (i, d + l)` at the cost of `1 + d (N (5 + 4 (d + r)) + 1 + (d + r))` instructions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace U08V2

open U08W2

section general

variable {p : ℕ} [Fact p.Prime]

theorem inv_of_rel {enc : LegH.Reg → ℕ} {r : LegH.Reg → ZMod p} {s : Store}
    (hR : ∀ q, s (enc q) = (r q).val) (hG : ∀ j, j < 32 → s j < p) : Inv p enc s :=
  ⟨hG, fun q => Rel_lt (enc := enc) (r := r) hR q⟩

/-- Bit cost of the compiled post-processing of Theorem 2, and its output registers: the register
`enc (6, i)` holds the residue of the difference between the Legendre symbol of the candidate and the
oracle value. -/
theorem thm2Post_bit (hp2 : p ≠ 2) (enc : LegH.Reg → ℕ) (hinj : Function.Injective enc)
    (h32 : ∀ q, 32 ≤ enc q) (k : ℕ) (r : LegH.Reg → ZMod p) (s : Store)
    (hR : ∀ q, s (enc q) = (r q).val) (hG : ∀ j, j < 32 → s j < p) :
    (compile p enc (LegH.thm2Post (F := ZMod p) k)).cost s ≤
      (3 + 5 * k) * (Cbit * (Nat.size p + 1) ^ 3 + Cbit) ∧
    ∀ i, i < k → ((compile p enc (LegH.thm2Post (F := ZMod p) k)).exec s) (enc (6, i)) =
      (LegH.legVal ((r (2, i) + r (0, 0) * (2 : ZMod p)⁻¹) ^ 2 - r (0, 1)) - r (3, i)).val := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := compile_cost hp2 enc hinj h32 (LegH.thm2Post (F := ZMod p) k) s (inv_of_rel hR hG)
    rwa [← LegH.cost, LegH.cost_thm2Post] at this
  · have := (compile_correct hp2 enc hinj h32 (LegH.thm2Post (F := ZMod p) k) r s hR hG).1 (6, i)
    rw [this, LegH.thm2Post_correct k r i hi]

/-- Bit cost and output of the compiled elimination program: on the array `[A | A X]` stored in the
registers `enc (a, b)`, the registers `enc (i, d + l)` receive the residues of the entries of `X`. -/
theorem elimProg_bit (hp2 : p ≠ 2) (enc : LegH.Reg → ℕ) (hinj : Function.Injective enc)
    (h32 : ∀ q, 32 ≤ enc q) {N d r : ℕ} (A : Matrix (Fin N) (Fin d) (ZMod p))
    (X : Matrix (Fin d) (Fin r) (ZMod p)) (hA : ∀ v : Fin d → ZMod p, A.mulVec v = 0 → v = 0)
    (s : Store) (hR : ∀ q, s (enc q) = (LegH.loadArr A (A * X) q).val)
    (hG : ∀ j, j < 32 → s j < p) :
    (compile p enc (LegH.elimProg (F := ZMod p) N d r)).cost s ≤
      (1 + d * (N * (5 + 4 * (d + r)) + 1 + (d + r))) * (Cbit * (Nat.size p + 1) ^ 3 + Cbit) ∧
    ∀ (i : Fin d) (l : Fin r),
      ((compile p enc (LegH.elimProg (F := ZMod p) N d r)).exec s) (enc (i, d + l)) = (X i l).val := by
  refine ⟨?_, fun i l => ?_⟩
  · have := compile_cost hp2 enc hinj h32 (LegH.elimProg (F := ZMod p) N d r) s (inv_of_rel hR hG)
    have h2 := LegH.cost_elimProg (F := ZMod p) N d r
    unfold LegH.cost at h2
    exact this.trans (Nat.mul_le_mul_right _ h2)
  · have := (compile_correct hp2 enc hinj h32 (LegH.elimProg (F := ZMod p) N d r)
      (LegH.loadArr A (A * X)) s hR hG).1 (i, d + l)
    rw [this, LegH.elimProg_solves A X hA i l]

end general

/-! ### Non-vacuity: a concrete instance modulo `13` -/

instance fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- A register encoding into the naturals at least `32`. -/
def encP (q : LegH.Reg) : ℕ := 32 + Nat.pair q.1 q.2

theorem encP_injective : Function.Injective encP := by
  intro a b h
  have : Nat.pair a.1 a.2 = Nat.pair b.1 b.2 := by unfold encP at h; omega
  rw [Nat.pair_eq_pair] at this
  exact Prod.ext this.1 this.2

theorem encP_ge (q : LegH.Reg) : 32 ≤ encP q := by unfold encP; omega

/-- `5`, then `5 * 5`, then the inverse of `25` modulo `13`. -/
def progInv : LegH.Prog (ZMod 13) :=
  [⟨(0, 0), .const 5⟩, ⟨(0, 1), .mul (0, 0) (0, 0)⟩, ⟨(0, 2), .inv (0, 1)⟩]

/-- `10`, then its Legendre symbol. -/
def progLeg10 : LegH.Prog (ZMod 13) := [⟨(0, 0), .const 10⟩, ⟨(0, 1), .leg (0, 0)⟩]

/-- `2`, then its Legendre symbol. -/
def progLeg2 : LegH.Prog (ZMod 13) := [⟨(0, 0), .const 2⟩, ⟨(0, 1), .leg (0, 0)⟩]

/-- The empty store. -/
def emptyStore : Store := fun _ => 0

/-- Modulo `13`: the register `enc (0,2)` holds `(5 * 5)⁻¹ = 12`, since `25 = -1`. -/
theorem nonvac_inv : (compile 13 encP progInv).exec emptyStore (encP (0, 2)) = 12 := by
  decide +kernel

/-- The residue of the field-level result agrees: `((5 * 5 : ZMod 13)⁻¹).val = 12`. -/
theorem nonvac_inv_field :
    ((LegH.run progInv (fun _ => (0 : ZMod 13))) (0, 2)).val = 12 := by decide +kernel

/-- The compiled program and the field program agree on the output register. -/
theorem nonvac_inv_agree :
    (compile 13 encP progInv).exec emptyStore (encP (0, 2)) =
      ((LegH.run progInv (fun _ => (0 : ZMod 13))) (0, 2)).val := by
  rw [nonvac_inv, nonvac_inv_field]

theorem nonvac_inv_cost_pos : 0 < (compile 13 encP progInv).cost emptyStore := by decide +kernel

theorem nonvac_inv_cost_le :
    (compile 13 encP progInv).cost emptyStore ≤
      progInv.length * (Cbit * (Nat.size 13 + 1) ^ 3 + Cbit) := by decide +kernel

/-- `10 = 6 ^ 2` is a square modulo `13`: the symbol is `1`. -/
theorem nonvac_leg10 : (compile 13 encP progLeg10).exec emptyStore (encP (0, 1)) = 1 := by
  decide +kernel

/-- `2` is not a square modulo `13`: the symbol is `12 = 13 - 1`. -/
theorem nonvac_leg2 : (compile 13 encP progLeg2).exec emptyStore (encP (0, 1)) = 12 := by
  decide +kernel

/-- The hypotheses of `compile_correct` hold in the concrete instance. -/
theorem nonvac_hyps : (∀ q, emptyStore (encP q) = ((fun _ => (0 : ZMod 13)) q).val) ∧
    (∀ j, j < 32 → emptyStore j < 13) :=
  ⟨fun q => by simp [emptyStore], fun j _ => by simp [emptyStore]⟩

/-! ### Failing case: the encoding must be injective -/

/-- All data registers share the machine register `32`. -/
def encBad (_ : LegH.Reg) : ℕ := 32

/-- Two constants written to two different data registers. -/
def progClash : LegH.Prog (ZMod 13) := [⟨(0, 0), .const 1⟩, ⟨(0, 1), .const 2⟩]

theorem encBad_not_injective : ¬ Function.Injective encBad := by
  intro h
  have := @h (0, 0) (0, 1) rfl
  simp at this

/-- Without injectivity of `enc`, the first conclusion of `compile_correct` fails: the registers
`(0,0)` and `(0,1)` are both stored in the machine register `32`, which finally holds `2`, while the
register `(0,0)` should hold `1`. -/
theorem compile_correct_fails_of_not_injective :
    (∀ q, 32 ≤ encBad q) ∧ (∀ q, emptyStore (encBad q) = ((fun _ => (0 : ZMod 13)) q).val) ∧
    (∀ j, j < 32 → emptyStore j < 13) ∧
    ¬ (∀ q, ((compile 13 encBad progClash).exec emptyStore) (encBad q) =
      ((LegH.run progClash (fun _ => (0 : ZMod 13))) q).val) := by
  refine ⟨fun q => le_refl _, fun q => by simp [emptyStore], fun j _ => by simp [emptyStore], ?_⟩
  intro h
  have h0 := h (0, 0)
  revert h0
  decide +kernel

end U08V2
