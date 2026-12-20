import U01LA_Interp
import U01LA_Matrix
import U01LA_Det

universe u

namespace U01LA

open Matrix

/-! ### Concrete instances of the counted determinant over `ZMod 2` -/

/-- The `2 x 2` permutation matrix has determinant `1`, found by the pivot search. -/
theorem detM_two_inst :
    (detM 2 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))).val = 1 := by decide

/-- A `3 x 3` instance: the cyclic permutation matrix. -/
theorem detM_three_inst :
    (detM 3 (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2))).val = 1 := by
  decide

theorem detM_three_inst' :
    (detM 3 (!![1, 1, 0; 0, 1, 1; 1, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2))).val = 0 := by
  decide +kernel

/-! ### Failing case: no pivot search -/

/-- Elimination that never searches for a pivot: it returns `0` when the corner entry
vanishes. -/
def detNoPivot {F : Type u} [Field F] [DecidableEq F] :
    (m : ℕ) → Matrix (Fin m) (Fin m) F → F
  | 0, _ => 1
  | m + 1, M => if M 0 0 = 0 then 0 else M 0 0 * detNoPivot m (schur M)

/-- Without the pivot search the value is wrong: on the swap matrix over `ZMod 2` the variant
returns `0`. -/
theorem detNoPivot_swap :
    detNoPivot 2 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  simp [detNoPivot]

/-- The determinant of the swap matrix over `ZMod 2` is `1`, so the variant disagrees. -/
theorem det_swap : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
  rw [Matrix.det_fin_two_of]; decide

theorem detNoPivot_ne_det :
    detNoPivot 2 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det := by
  rw [detNoPivot_swap, det_swap]; decide

/-! ### Non-vacuity of the interpolation statement -/

/-- A generator of the unit group of `ZMod 3`. -/
def g3 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

lemma g3_order : orderOf g3 = Fintype.card (ZMod 3) - 1 := by
  have : orderOf g3 = 2 := by
    haveI := Nat.fact_prime_two
    exact orderOf_eq_prime (by decide) (by decide)
  simpa using this

/-- The interpolation statement is inhabited: `ZMod 3`, `N = 2`, `j = 1`. -/
theorem coeff_interp_inst :
    ∃ c : Fin 2 → ZMod 3, ∀ p : Polynomial (ZMod 3), p.natDegree < 2 →
      p.coeff 1 = ∑ i, c i * p.eval ((g3 : ZMod 3) ^ (i : ℕ)) :=
  coeff_interp g3 g3_order 2 1 (by simp)

/-- Failing case: with `N = 2` points in `ZMod 2` (whose unit group has order `1`) the points
coincide and no coefficients exist. -/
theorem coeff_interp_fails :
    ¬ ∃ c : Fin 2 → ZMod 2, ∀ p : Polynomial (ZMod 2), p.natDegree < 2 →
      p.coeff 0 = ∑ i, c i * p.eval (((1 : (ZMod 2)ˣ) : ZMod 2) ^ (i : ℕ)) := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by simp)
  have h2 := hc Polynomial.X (by simp)
  simp [Fin.sum_univ_two] at h1 h2
  rw [← h2] at h1
  revert h1
  generalize c 0 = a
  generalize c 1 = b
  revert a b
  decide

/-! ### Non-vacuity and failing case for walks as matrix powers -/

/-- Instance: two vertices, all weights `1`, `X1` everything, one interior position. -/
theorem walkSum_inst :
    walkSum (fun _ _ : Fin 2 => (1 : ℕ)) Finset.univ 1 0 0 = 2 := by
  rw [walkSum_eq_matrix _ _ _ le_rfl]
  simp [stepA, stepB, stepC, Matrix.mul_apply]

/-- Failing case: for `k = 0` the matrix expression does not equal the walk sum. -/
theorem walkSum_zero_ne_matrix :
    walkSum (fun _ _ : Fin 2 => (1 : ℕ)) Finset.univ 0 0 0 ≠
      (show Matrix (Fin 2) (Fin 2) ℕ from
        stepB (fun _ _ : Fin 2 => (1 : ℕ)) Finset.univ *
        (stepA (fun _ _ : Fin 2 => (1 : ℕ)) Finset.univ) ^ (0 - 1) *
        stepC (fun _ _ : Fin 2 => (1 : ℕ)) Finset.univ) 0 0 := by
  rw [walkSum_zero]
  simp [stepA, stepB, stepC, Matrix.mul_apply]

/-! ### Instances of the counted product and power over `ZMod 2` -/

theorem mulM_inst :
    (mulM (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) !![1, 0; 1, 1]).val =
      !![0, 1; 1, 1] := by decide

theorem powM_inst :
    (powM (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) 2).val = 1 := by decide

end U01LA
