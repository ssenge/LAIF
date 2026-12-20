import U05W3_Algebra
import U05CM_Cost

namespace U05W3
open scoped ENNReal

/-- The repeat-until-checked program: one priced attempt (trial plus check), stopping with
probability `A.p`. -/
noncomputable def checkedProg (A : U05CM.Small) (m t : ℕ) (L : ℝ) (hp1 : A.p ≤ 1) : Prog :=
  .until (ENNReal.ofReal A.p) (by simpa using ENNReal.ofReal_le_ofReal hp1)
    (.charge (ENNReal.ofReal (A.attempt m t L + A.check m t L)))

/-- The expected charge of the repeat-until-checked program is the closed-form cost `checked`. -/
theorem ert_checkedProg (A : U05CM.Small) (m t : ℕ) (L : ℝ) (hp0 : 0 < A.p) (hp1 : A.p ≤ 1)
    (_hc : 0 ≤ A.attempt m t L + A.check m t L) :
    ert (checkedProg A m t L hp1) = ENNReal.ofReal (U05CM.checked A m t L) := by
  unfold checkedProg U05CM.checked
  rw [ert_until_gen, U05C2.repeatCost_eq hp0 hp1, ert,
    ENNReal.ofReal_div_of_pos hp0, div_eq_mul_inv]

end U05W3
