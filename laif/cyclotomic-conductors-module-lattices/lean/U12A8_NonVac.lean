import Mathlib
import U12A8_NonVacA
import U12A8_Ten_c

/-!
# Non-vacuity of Theorem 10 (c)

A structure instance with `c = 3`, `q = 5`, `d = m = 1` and Rademacher coefficients, in which the explicit
hypotheses on the coefficients hold, and a failing case: a secret coefficient above `(ν/τ) (q/n)^{1/2}` is
incompatible with the bound on the coefficients.
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

theorem rad_ae : ∀ᵐ x ∂rad, x ∈ ({1, -1} : Set ℤ) := by
  rw [ae_iff]; simpa using rad_null

theorem rad_sq : ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂rad = 1 := by
  have : ∀ᵐ x ∂rad, ((x : ℤ) : ℝ) ^ 2 = 1 := rad_ae.mono fun x hx => sq_pm_one x hx
  rw [integral_congr_ae this]
  simp

theorem abs_pm_one {x : ℤ} (hx : x ∈ ({1, -1} : Set ℤ)) : |((x : ℤ) : ℝ)| = 1 := by
  rcases hx with rfl | hx
  · norm_num
  · have : x = -1 := hx
    subst this; norm_num

theorem null_gt_one : rad {x : ℤ | 1 * 1 < |((x : ℤ) : ℝ)|} = 0 := by
  refine measure_mono_null (fun x hx => ?_) rad_null
  intro hmem
  have := abs_pm_one hmem
  simp only [Set.mem_setOf_eq] at hx
  linarith

theorem null_round : rad {x : ℤ | ∃ y : ZMod 5, 1 * 1 < |(((x + (fun _ : ZMod 5 => (0 : ℤ)) y : ℤ)) : ℝ)|} = 0 := by
  refine measure_mono_null (fun x hx => ?_) rad_null
  intro hmem
  obtain ⟨y, hy⟩ := hx
  have := abs_pm_one hmem
  simp only [add_zero] at hy
  linarith

theorem nn3_real : ((nn 3 K3 : ℕ) : ℝ) = 2 := by rw [nn_3]; norm_num

theorem bound_ge_one : (1 : ℝ) * 1 ≤ (1 / Real.sqrt ((nn 3 K3 : ℕ) : ℝ)) *
    Real.sqrt (((5 : ℕ) : ℝ) / ((nn 3 K3 : ℕ) : ℝ)) := by
  rw [nn3_real]
  rw [one_div, inv_mul_eq_div, mul_one]
  refine (one_le_div (Real.sqrt_pos.2 (by norm_num))).2 (Real.sqrt_le_sqrt (by norm_num))

theorem normBound1_3 : NormBound1P 3 K3 (Real.sqrt ((nn 3 K3 : ℕ) : ℝ)) := by
  intro z
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact Nrm_ofCoef_le 3 K3 z

/-- Structure instance of Theorem 10 (c): `c = 3`, `q = 5`, `d = m = 1`, Rademacher coefficients for the secret and
the error, the rounding `χ = 0`, `ν = B0 = σs = σe = ω = 1` and `τ = √n`. The prime condition, the coefficient
bounds with the bound `(ν/τ)(q/n)^{1/2}`, the second moments, the rounding bounds and the norm bound all hold. -/
theorem theorem10c_structure_instance :
    Nat.Prime 5 ∧ 3 ≤ 3 ∧ IsProbabilityMeasure (mu 3 K3 5 1 1 (fun _ _ => rad) (fun _ _ => rad)) ∧
    (rad {x : ℤ | 1 * 1 < |((x : ℤ) : ℝ)|} = 0) ∧
    (1 : ℝ) * 1 ≤ (1 / Real.sqrt ((nn 3 K3 : ℕ) : ℝ)) * Real.sqrt (((5 : ℕ) : ℝ) / ((nn 3 K3 : ℕ) : ℝ)) ∧
    (∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂rad ≤ 1 ^ 2) ∧
    (∫ v : ℤ × ZMod 5, (((v.1 + (fun _ : ZMod 5 => (0 : ℤ)) v.2 : ℤ) : ℝ)) ^ 2 ∂(rad.prod (uq 5)) ≤ 1 ^ 2) ∧
    (rad {x : ℤ | ∃ y : ZMod 5, 1 * 1 < |(((x + (fun _ : ZMod 5 => (0 : ℤ)) y : ℤ)) : ℝ)|} = 0) ∧
    NormBound1P 3 K3 (Real.sqrt ((nn 3 K3 : ℕ) : ℝ)) ∧ (1 : ℝ) * 1 ≤ 1 := by
  refine ⟨by norm_num, le_rfl, mu_prob 3 K3 5 1 1 _ _, null_gt_one, bound_ge_one,
    by rw [rad_sq]; norm_num, ?_, null_round, normBound1_3, by norm_num⟩
  simp only [add_zero]
  rw [integral_fst 5 rad (fun x => ((x : ℤ) : ℝ) ^ 2), rad_sq]; norm_num

/-- The failing case: with `c = 3`, `q = 5` (so `n = 2`) a law charging a secret coefficient at `2` cannot satisfy
the bound on the coefficients with `ν = 1` and `τ = √n`, because `2` exceeds `(ν/τ)(q/n)^{1/2}`. -/
theorem theorem10c_needs_norm : ∀ X : ℝ, (Measure.dirac (2 : ℤ)) {x : ℤ | X < |((x : ℤ) : ℝ)|} = 0 →
    ¬ X ≤ (1 / Real.sqrt ((nn 3 K3 : ℕ) : ℝ)) * Real.sqrt (((5 : ℕ) : ℝ) / ((nn 3 K3 : ℕ) : ℝ)) := by
  intro X hX hb
  have h2 : 2 ≤ X := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem : (2 : ℤ) ∈ {x : ℤ | X < |((x : ℤ) : ℝ)|} := by
      simp only [Set.mem_setOf_eq]
      have : |(((2 : ℤ)) : ℝ)| = 2 := by norm_num
      rw [this]; exact hlt
    rw [Measure.dirac_apply_of_mem hmem] at hX
    exact one_ne_zero hX
  rw [nn3_real] at hb
  rw [one_div, inv_mul_eq_div] at hb
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have : Real.sqrt (((5 : ℕ) : ℝ) / 2) < 2 * Real.sqrt 2 := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : Real.sqrt (((5 : ℕ) : ℝ) / 2) / Real.sqrt 2 < 2 := by
    rw [div_lt_iff₀ hs2]; exact this
  linarith

end U12A8
