import Mathlib
import U03V1_Main
import U03W2_Nonvac

/-!
# Non-vacuity and failing cases for `N = 6`

The one-qubit rotation circuit with good mass `3/20` satisfies the hypotheses of the window statement for
`N = 6`; its amplified mass with one iterate is exactly `108/125`, which is at least `43/50` and below `9/10`.
-/

namespace U03V1
open Targets U03W1 U03W2
open scoped Classical

/-- Non-vacuity of `amplify_window_six`: good mass `3/20`. -/
theorem nonvac_six :
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 6 + 1) * queries (rotC (angleOf (3 / 20))) ∧
      B.length ≤ (Nat.sqrt 6 + 1) * (14 * (rotC (angleOf (3 / 20))).length + 4 * 1 + 30) +
        (rotC (angleOf (3 / 20))).length ∧
      43 / 50 ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 := by
  refine amplify_window_six noOracle (rotC (angleOf (3 / 20))) (wf_rotC _) 0 noRes (fun j => j.elim0)
    (fun σ hσ => absurd (funext fun j => j.elim0) hσ) ?_
  rw [goodMass_rotC, sin_sq_angleOf (3 / 20) (by norm_num) (by norm_num)]
  norm_num

/-- The amplified mass with one iterate is exactly `108/125`. -/
theorem mass_six (ρ : Bits 0) :
    goodMass noOracle (ampCirc (rotC (angleOf (3 / 20))) 0 1) (flagB 0) (resB noRes) ρ = 108 / 125 := by
  rw [goodMass_ampCirc_rotC (3 / 20) (by norm_num) (by norm_num) 1 ρ]
  have h := (sin_sq_forms (3 / 20) (by norm_num) (by norm_num)).2.1
  have e : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [e, h]; norm_num

/-- Failing case: `9/10` is not reached with one iterate for `N = 6`. -/
theorem not_nine_tenths_six_mass (ρ : Bits 0) :
    ¬ (9 / 10 : ℝ) ≤
      goodMass noOracle (ampCirc (rotC (angleOf (3 / 20))) 0 1) (flagB 0) (resB noRes) ρ := by
  rw [mass_six]; norm_num

/-- Failing case outside the window: good mass `1/12` gives less than `43/50` after one iterate. -/
theorem outside_window_six_mass (ρ : Bits 0) :
    goodMass noOracle (ampCirc (rotC (angleOf (1 / 12))) 0 1) (flagB 0) (resB noRes) ρ < 43 / 50 := by
  rw [goodMass_ampCirc_rotC (1 / 12) (by norm_num) (by norm_num) 1 ρ]
  have h := (sin_sq_forms (1 / 12) (by norm_num) (by norm_num)).2.1
  have e : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [e, h]; norm_num

/-- Non-vacuity of `amplify_window_all` at `N = 6`: the value `γ` is `43/50`. -/
theorem nonvac_all_six :
    ∃ γ : ℝ, 43 / 50 ≤ γ ∧ (γ = 9 / 10 ∨ (6 : ℕ) = 6) ∧
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 6 + 1) * queries (rotC (angleOf (3 / 20))) ∧
      B.length ≤ (Nat.sqrt 6 + 1) * (14 * (rotC (angleOf (3 / 20))).length + 4 * 1 + 30) +
        (rotC (angleOf (3 / 20))).length ∧
      γ ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 := by
  refine amplify_window_all noOracle (rotC (angleOf (3 / 20))) (wf_rotC _) 0 noRes (fun j => j.elim0) 6
    (by norm_num) (by norm_num) (fun σ hσ => absurd (funext fun j => j.elim0) hσ) ?_
  rw [goodMass_rotC, sin_sq_angleOf (3 / 20) (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity of `amplify_window_all` at `N = 16`: the value `γ` is `9/10`. -/
theorem nonvac_all_sixteen :
    ∃ γ : ℝ, 43 / 50 ≤ γ ∧ (γ = 9 / 10 ∨ (16 : ℕ) = 6) ∧
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 16 + 1) * queries (rotC (angleOf (1 / 16))) ∧
      B.length ≤ (Nat.sqrt 16 + 1) * (14 * (rotC (angleOf (1 / 16))).length + 4 * 1 + 30) +
        (rotC (angleOf (1 / 16))).length ∧
      γ ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 := by
  refine amplify_window_all noOracle (rotC (angleOf (1 / 16))) (wf_rotC _) 0 noRes (fun j => j.elim0) 16
    (by norm_num) (by norm_num) (fun σ hσ => absurd (funext fun j => j.elim0) hσ) ?_
  rw [goodMass_rotC, sin_sq_angleOf (1 / 16) (by norm_num) (by norm_num)]
  norm_num

end U03V1
