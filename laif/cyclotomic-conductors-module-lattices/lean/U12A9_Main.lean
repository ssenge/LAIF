import Mathlib
import U12A9_Bridge
import U12A9_Copies
import U12A9_Discharge
import U12A9_Final
import U12A9_NonVac

/-!
# Cyclotomic module-lattice decoding: assembled main theorems

Main exports of the assembly:

* Bridges (`U12A9_Bridge`): `massA_eq_rho`, `massIdeal_eq_rho`, `nd_LamA_eq`, `muA_eq`,
  `Nrm_eq_form`.
* Local copies and named-statement projections (`U12A9_Copies`): `rtp127_A5_iff_XT10`,
  `rtp127_A8_iff_XT10`, `oneSidedTail_iff`, `coefficientBound_iff`, `decoderSpec_iff`,
  `canonSpec_frag`, `poissonFacts_frag`, `reverseMinkowski_frag`, `cor112_frag`, `lemma105_frag`.
* Discharges (`U12A9_Discharge`): `idealFacts_concrete`, `latFacts_concrete`,
  `expectFacts_concrete`, `ringTransfer_final`, `ringTransfer_mu`, `normBound1_concrete`,
  `normBound_concrete`, `windowUniform_concrete`, `sumsqTail_concrete`, `oneSidedTail_trunc_mu`.
* Final theorems (`U12A9_Final`): `theorem10a_final`, `theorem10a_4dvd_final`,
  `theorem10c_final`, and `theorem18_final`.
* Non-vacuity and failing cases (`U12A9_NonVac`): `named_statements_instance`,
  `bridges_nonvac_c3`, `theorem10a_final_nonvac`, `theorem10c_final_nonvac`,
  `theorem18_final_nonvac`, `failing_noncanon_chain`, `failing_numeric_hypotheses`.

Each of the five named statements of `U12A1_Hyp` is individually non-vacuous by the concrete
instances in `U12A1_Inst` (witnessed by `U12A1.named_statements_nonvacuous`).
-/

namespace U12A9

/-- Non-vacuity witness for the conjunction of all five named statements at concrete lattices. -/
example :
    U12A1.PoissonAt U12A1.Z1 ∧ U12A1.ReverseMinkowskiAt U12A1.Z1 ∧
    U12A1.CanonSpecAt U12A1.Z2d ∧ U12A1.Cor112At U12A1.Z2d U12A1.C0 (3 / 2) ∧
    (∃ f : U12A1.Z2d.Λ →ₗ[ℤ] U12A1.Z1.Λ, (∀ x, U12A1.Z1.B (f x) (f x) ≤ U12A1.Z2d.B x x) ∧
      U12A1.detSq U12A1.Z1 (LinearMap.range f) ≤
        U12A1.detSq U12A1.Z2d ⊤ / U12A1.detSq U12A1.Z2d (LinearMap.ker f) ∧
      U12A1.IsPrim (LinearMap.ker f)) ∧
    (∃ W : Submodule ℤ U12A1.Z1.Λ, U12A1.rkL U12A1.Z1 W = U12A1.rkL U12A1.Z1 ⊤ ∧
      U12A1.detSq U12A1.Z1 ⊤ < U12A1.detSq U12A1.Z1 W) :=
  U12A1.named_statements_nonvacuous

end U12A9
