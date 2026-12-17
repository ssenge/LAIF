import Mathlib
import U12XT11_NTRU

open Finset NumberField

namespace U12XT11

/-- The unique embedding of `ℚ`. -/
noncomputable def eQ : Fin 1 ≃ (ℚ →ₐ[ℚ] ℂ) := Equiv.ofUnique _ _

theorem discr_Q : Algebra.discr ℚ (fun _ : Fin 1 => (1 : ℚ)) = 1 := by
  simp [Algebra.discr_def, Algebra.traceMatrix]

theorem wt_Q (z : Fin 2 → ℚ) : wt z (eQ 0) = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
  simp [wt, Fin.sum_univ_two]

theorem nuOf_Q : nuOf 1 ((Algebra.discr ℚ (fun _ : Fin 1 => (1 : ℚ)) : ℚ) : ℝ) = 1 := by
  simp [nuOf, discr_Q]

/-- Non-vacuity of `thm11c_core`: `K = ℚ`, `z = (3, 4)`, `q = 26`. All hypotheses hold and the
two inequalities of the conclusion are the concrete values `5 < 26^(1/2)` and `Nm = 25 < 26`. -/
theorem thm11c_core_inst :
    (ndOf 1 ((((1 : ℝ) / (1 : ℕ)) • gmat (fun _ : Fin 1 => (1 : ℚ)) eQ ![3, 4]).det) <
      ndOf (2 * 1) ((((26 : ℝ)) ^ 1 *
        (nuOf 1 ((Algebra.discr ℚ (fun _ : Fin 1 => (1 : ℚ)) : ℚ) : ℝ)) ^ (2 * 1)) ^ 2)) := by
  have h := thm11c_core (K := ℚ) (n := 1) one_pos (fun _ : Fin 1 => (1 : ℚ)) eQ ![3, 4]
    (q := 26) (by norm_num) (by rw [nuOf_Q]) (by rw [nuOf_Q]; norm_num)
  refine h.2.2.2.1 ?_
  have : ∏ j : Fin 1, wt ![(3 : ℚ), 4] (eQ j) = 25 := by
    simp [Fin.prod_univ_one, wt_Q]; norm_num
  rw [this]; norm_num

/-- Without `ν ≤ 1` the last implication of `thm11c_core` fails: `n = 1`, `ν = 2`, `q = 1`,
one weight equal to `1`. -/
theorem norm_lt_imp_fails_without_nu_le_one :
    ¬ (Real.sqrt ((∑ j : Fin 1, (1 : ℝ)) / (1 : ℕ)) < 2 * (1 : ℝ) ^ (1 / (2 : ℝ)) →
        (∏ j : Fin 1, (1 : ℝ)) ^ (1 / ((1 : ℕ) : ℝ)) < 1) := by
  intro h
  have := h (by simp)
  simp at this

end U12XT11
