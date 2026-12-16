import Mathlib
import U11C6_Cor6
/-!
# Non-vacuity for the number field torus and the assembled Corollary 6

* the divisibility hypothesis `c ∣ q - 1` of the Chinese remainder isomorphism cannot be dropped:
  modulo `5` there is no primitive cube root of unity, so `Φ_3` stays irreducible and the residue
  ring is a field, not a product of copies of `ZMod 5`;
* the noise law of the torus is a probability law with positive weights invariant under the slots,
  at every conductor and modulus (the fields of `algNF`);
* the hypotheses `PinskerAll`, `GaussKL`, `Prop22` hold together with the lattice output predicate
  of `ℤ^d` in a one-point world (`MlweJ.lattice_world_content`), and the conclusion of
  Corollary 6 for the lattice predicate can fail for the factor zero (`MlweJ.outL_zero_false`).
-/
open Polynomial

namespace U11C6

/-- No element of `ZMod 5` is a primitive cube root of unity. -/
theorem no_primitive_cube_root_mod_five : ∀ ζ : ZMod 5, ¬ IsPrimitiveRoot ζ 3 := by
  intro ζ h
  have h3 := h.pow_eq_one
  have h1 := h.dvd_of_pow_eq_one 1
  fin_cases ζ <;> first
    | (revert h3; decide)
    | (have := h1 (by decide); omega)

/-- `3 ∤ 5 - 1`: the divisibility hypothesis is what fails there. -/
theorem three_not_dvd_four : ¬ (3 ∣ 5 - 1) := by decide

/-- The Gaussian weights of the torus are positive and sum to one for every conductor, modulus
and rate. -/
theorem nuNF_law (c q : ℕ) (α : ℝ) :
    (∀ x, 0 < nuNF c q α x) ∧ ∑ x, nuNF c q α x = 1 :=
  ⟨fun x => (algNF c q).hνpos α x, (algNF c q).hν1 α⟩

/-- The noise law is invariant under every slot permutation, and the slot permutation `σ_t`
of the torus is the one induced by the Galois action (`residue_ring_slots`). -/
theorem nuNF_invariant (c q : ℕ) (α : ℝ) (t : Uc c) (x : Uc c → ZMod (MlweI.pr q)) :
    nuNF c q α (MlweI.σEquiv (F := ZMod (MlweI.pr q)) (U := Uc c) t x) = nuNF c q α x :=
  nuNF_perm c q α t x

end U11C6
