import Mathlib
import U07W1_Tail
import U07W1_Content
import U07W1_Failing

set_option exponentiation.threshold 1000

/-!
# Theorem 1 with independent runs as the semantics

`joint_runs_prob`: the joint outcome law of `n` runs of a circuit on fresh registers is the product
of the single-run laws. `theorem1_runs`: the three expected-query bounds hold with the tail
sequence computed from the runs and `n` oracle gates for `n` runs.
-/

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF Targets Targets.Circuit U07Y U07M2

namespace U07W1

/-- The run-level claims hold over `GF(2^128)` and `GF(2^256)` for all three schemes. -/
theorem theorem1_runs_content :
    ∃ (ι : F256 ≃+ F128 × F128) (M : HctrF.Model F128 F256) (hM : M.Good),
      Hctr2RunClaim F128 card_F128 ∧ ChctrRunClaim F128 card_F128 id Function.injective_id ∧
      PPRunClaim F128 F256 ι M hM card_F128 := by
  obtain ⟨ι, M, hM, -⟩ := U07M1.theorem1_content_all
  exact ⟨ι, M, hM, theorem1_runs F128 card_F128 id Function.injective_id F128 F256 card_F128
    ι M hM⟩

end U07W1
