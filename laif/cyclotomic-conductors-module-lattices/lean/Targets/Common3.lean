import Mathlib
import Targets.Common
import CycD

/-!
# Subfields of `Q(ζ_p)` and Gaussian periods

For a prime `p`, a subgroup `H` of `(Z/pZ)^*` and the standard root `zc p`, the subfield `F` of `Q(ζ_p)` of degree
`[(Z/pZ)^* : H]` is the fixed field of the Galois elements corresponding to `H`; the Gaussian periods `η_i` are `CycD.eta`.
-/

open scoped NumberField

namespace Targets

instance (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Galois group of `Q(ζ_p)/Q` as `(Z/pZ)^*`. -/
noncomputable def galUnits (p : ℕ) [Fact p.Prime] : ((Kc p) ≃ₐ[ℚ] (Kc p)) ≃* (ZMod p)ˣ :=
  IsCyclotomicExtension.autEquivPow (Kc p) (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)

/-- The subfield of `Q(ζ_p)` fixed by the automorphisms with unit in `H`. -/
noncomputable def Fper (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) : IntermediateField ℚ (Kc p) :=
  IntermediateField.fixedField (H.comap (galUnits p).toMonoidHom)

end Targets
