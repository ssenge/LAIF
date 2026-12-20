import U08X_Main

/-! # Statements of the final theorem from the Weil bound alone -/

open Finset LegG U08T2
open scoped Classical
noncomputable section
namespace U08M1

open U08X

variable {p N : ℕ} [Fact p.Prime]

/-- Probability at least one fourth that the centre of the prefix equals the hidden shift,
from the Weil bound for the quadratic character. -/
theorem centre_success_of_weil (hW : WeilBound) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 4 ≤ (prefixLaw dec s D).prob (fun z => centre z = s) :=
  U08X.centre_success (U08X.quartic_of_weil hW (by omega)) hp hd s hD

/-- A ready trial has probability at least one sixteenth, from the Weil bound. -/
theorem ready_mass_of_weil (hW : WeilBound) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 16 ≤ (trialLaw dec s D).prob (Ready s D) :=
  U08X.ready_mass (U08X.quartic_of_weil hW (by omega)) hp hd s hD

/-- A correct acceptance has probability at least one sixteenth per round, from the Weil bound. -/
theorem round_good_of_weil (hW : WeilBound) (hp : 17 ≤ p) {dec : Decoder p N}
    (hd : Dihedral dec) (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    1 / 16 ≤ (roundLaw dec s D).prob (fun z => Accept s D z ∧ Correct s D z) :=
  U08X.round_good (U08X.quartic_of_weil hW (by omega)) hp hd s hD

/-- A wrong acceptance has probability at most `1/(16 p)` per round, from the Weil bound. -/
theorem round_bad_of_weil (hW : WeilBound) (hp : 17 ≤ p) (dec : Decoder p N)
    (s : ZMod p) {D : ZMod p} (hD : D ≠ 0) :
    (roundLaw dec s D).prob (fun z => Accept s D z ∧ ¬ Correct s D z) ≤ 1 / (16 * p) :=
  U08X.round_bad (U08X.quartic_of_weil hW (by omega)) hp dec s hD

/-- The full statement of the correctness theorem, from the Weil bound for the quadratic
character alone. -/
theorem theorem2_of_weil (hW : WeilBound) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s D : ZMod p)
    (hD : D ≠ 0) {N : ℕ} (dec : Decoder p N) (hd : Dihedral dec) :
    1 - 1 / (p : ℝ) ≤ outputProb dec s D ∧
    (p < 17 → search (table s D) = some (s,D) ∧ outputProb dec s D = 1) ∧
    (17 ≤ p →
      (∀ (A : Draw p (offsets p)) z u, (shiftLaw dec s D A).mass (z,u) = bornMass dec s D A z u) ∧
      (∀ z, 0 ≤ (roundLaw dec s D).mass z) ∧
      (∑ z, (roundLaw dec s D).mass z) = 1 ∧
      1 / 16 ≤ (roundLaw dec s D).prob (fun z => Accept s D z ∧ Correct s D z) ∧
      (roundLaw dec s D).prob (fun z => Accept s D z ∧ ¬ Correct s D z) ≤ 1 / (16 * p) ∧
      (roundLaw dec s D).firstAccept (Accept s D) (fun _ => True) = 1 ∧
      (roundLaw dec s D).firstAccept (Accept s D) (fun z => ¬ Correct s D z) ≤ 1 / p ∧
      1 - 1 / (p : ℝ) ≤ (roundLaw dec s D).firstAccept (Accept s D) (Correct s D)) :=
  U08X.theorem2 p hp s D hD dec (U08X.quartic_of_weil hW hp) hd

/-- Success clause: for every odd prime and every decoder with the dihedral property, the output
equals the hidden pair with probability at least `1 - 1/p`. -/
theorem theorem2_of_weil_dihedral (hW : WeilBound) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (s D : ZMod p), D ≠ 0 → ∀ {N : ℕ} (dec : Decoder p N),
      Dihedral dec → 1 - 1 / (p : ℝ) ≤ outputProb dec s D :=
  fun p _ hp s D hD _ dec hd => (theorem2_of_weil hW p hp s D hD dec hd).1

/-- Over the field of three elements the non-Weil hypotheses hold together and the output is the
hidden pair with probability one; with zero discriminant parameter the bound fails. -/
theorem theorem2_of_weil_content :
    (3 : ℕ).Prime ∧ (3 : ℕ) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧ Dihedral trineDecoder ∧
    outputProb trineDecoder 0 1 = 1 ∧
    ¬ (1 - 1 / (3 : ℝ) ≤ outputProb trineDecoder 0 0) := by
  have h := U08X.theorem2_content
  have h3 := U08X.theorem2 3 (by decide) 0 1 one_ne_zero trineDecoder quartic_three trine_success
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, (h3.2.1 (by norm_num)).2, h.2.2.2.2.2.2⟩

end U08M1
