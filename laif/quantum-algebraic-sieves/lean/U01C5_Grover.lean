import Mathlib

/-!
Success probability of a randomized-iteration amplitude amplification round.

After `j` amplification iterations with angle `θ` (where `sin θ ^ 2` is the initial success
probability), the success probability is `sin ((2 j + 1) θ) ^ 2`. Averaging over `j < m`
gives a closed form, which is at least `1/4` once `m * sin (2 θ) ≥ 1`.
-/

namespace U01C5

open Real Finset

/-- Average success probability over `j < m` iterations. -/
noncomputable def gAvg (θ : ℝ) (m : ℕ) : ℝ := (∑ j ∈ Finset.range m, Real.sin ((2 * j + 1) * θ) ^ 2) / m

lemma cos_sum_telescope (θ : ℝ) (m : ℕ) :
    2 * Real.sin (2 * θ) * ∑ j ∈ Finset.range m, Real.cos ((4 * j + 2) * θ) =
      Real.sin (4 * m * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (4 * ((m + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((4 * m + 2) * θ + 2 * θ) := by push_cast; congr 1; ring
    have h2 : Real.sin (4 * (m : ℝ) * θ) = Real.sin ((4 * m + 2) * θ - 2 * θ) := by
      congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- Closed form of the summed success probabilities. -/
theorem gsum_eq (θ : ℝ) (m : ℕ) (h : Real.sin (2 * θ) ≠ 0) :
    ∑ j ∈ Finset.range m, Real.sin ((2 * j + 1) * θ) ^ 2 =
      m / 2 - Real.sin (4 * m * θ) / (4 * Real.sin (2 * θ)) := by
  have hs : ∀ j : ℕ, Real.sin ((2 * j + 1) * θ) ^ 2 = 1 / 2 - Real.cos ((4 * j + 2) * θ) / 2 := by
    intro j
    have := Real.cos_sq' ((2 * j + 1) * θ)
    have h2 : Real.cos (2 * ((2 * j + 1) * θ)) = Real.cos ((4 * j + 2) * θ) := by
      congr 1; ring
    have := Real.cos_two_mul ((2 * j + 1) * θ)
    nlinarith [Real.sin_sq_add_cos_sq ((2 * j + 1) * θ)]
  have hS : ∑ j ∈ Finset.range m, (1 / 2 - Real.cos ((4 * j + 2) * θ) / 2) =
      m / 2 - (∑ j ∈ Finset.range m, Real.cos ((4 * j + 2) * θ)) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp [div_eq_mul_inv]; rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun j _ => hs j, hS, ← cos_sum_telescope θ m]
  field_simp
  simp only [mul_comm θ]
  ring

/-- A round succeeds with probability at least `1/4` once `m * sin (2 θ) ≥ 1`. -/
theorem gAvg_ge (θ : ℝ) (m : ℕ) (hm : 0 < m) (hs : 1 ≤ (m : ℝ) * Real.sin (2 * θ)) :
    1 / 4 ≤ gAvg θ m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < Real.sin (2 * θ) := by
    by_contra hneg
    push Not at hneg
    nlinarith
  unfold gAvg
  rw [gsum_eq θ m hpos.ne', le_div_iff₀ hmr]
  have hb : Real.sin (4 * m * θ) ≤ 1 := Real.sin_le_one _
  have : Real.sin (4 * m * θ) / (4 * Real.sin (2 * θ)) ≤ 1 / (4 * Real.sin (2 * θ)) :=
    div_le_div_of_nonneg_right hb (by positivity)
  have h3 : 1 / (4 * Real.sin (2 * θ)) ≤ m / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

/-- The angle condition from a lower bound on the initial success probability. -/
theorem angle_cond (θ ε0 : ℝ) (m : ℕ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hε0 : 0 < ε0) (hle : ε0 ≤ Real.sin θ ^ 2) (hup : Real.sin θ ^ 2 ≤ 3 / 4)
    (hm : 1 ≤ (m : ℝ) * Real.sqrt ε0) : 1 ≤ (m : ℝ) * Real.sin (2 * θ) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have h1 : Real.sqrt ε0 ≤ Real.sin θ := by
    rw [show Real.sin θ = Real.sqrt (Real.sin θ ^ 2) from (Real.sqrt_sq hsin.le).symm]
    exact Real.sqrt_le_sqrt hle
  have hc : 1 / 2 ≤ Real.cos θ := by
    have : Real.cos θ ^ 2 ≥ 1 / 4 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith
  rw [Real.sin_two_mul]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  calc (1 : ℝ) ≤ m * Real.sqrt ε0 := hm
    _ ≤ m * Real.sin θ := mul_le_mul_of_nonneg_left h1 hm0
    _ = m * (Real.sin θ * 1) := by ring
    _ ≤ m * (Real.sin θ * (2 * Real.cos θ)) := by
        apply mul_le_mul_of_nonneg_left _ hm0
        exact mul_le_mul_of_nonneg_left (by linarith) hsin.le
    _ = m * (2 * Real.sin θ * Real.cos θ) := by ring

/-- Failure probability of twelve independent rounds, each failing with probability at most
`3/4`. -/
theorem fail_twelve : (3 / 4 : ℝ) ^ 12 < 0.032 := by norm_num

end U01C5
