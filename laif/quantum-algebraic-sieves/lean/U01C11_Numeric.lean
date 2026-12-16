import Mathlib

/-!
# Numerical facts for the unknown-count search

With `x = t / N` the marked fraction, `θ` defined by `sin² θ = x`, and `m₀ = 1 / sin (2 θ)`
`= 1 / (2 √x √(1 - x))`: `1 ≤ m₀ ≤ √(N / t) ≤ √N` for `1 ≤ t ≤ 3 N / 4`, and
`1 / log (6 / 5) ≤ 11 / 2`.
-/

namespace U01C11

/-- `m₀ = 1 / sin (2 θ)` for `sin² θ = t / N`. -/
noncomputable def m0 (N t : ℕ) : ℝ :=
  1 / (2 * Real.sqrt ((t : ℝ) / N) * Real.sqrt (1 - (t : ℝ) / N))

theorem log_six_fifths_ge : (2 : ℝ) / 11 ≤ Real.log (6 / 5) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hb := Real.exp_bound (x := 2 / 11) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  have h1 := (abs_le.1 hb).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num [abs_of_pos] at h1 ⊢
  linarith

variable {N t : ℕ}

theorem m0_pos_bounds (hN : 0 < N) (ht : 1 ≤ t) (h34 : 4 * t ≤ 3 * N) :
    1 ≤ m0 N t ∧ m0 N t ≤ Real.sqrt ((N : ℝ) / t) ∧ m0 N t ≤ Real.sqrt N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h34r : 4 * (t : ℝ) ≤ 3 * N := by exact_mod_cast h34
  set x : ℝ := (t : ℝ) / N with hx
  have hxpos : 0 < x := by positivity
  have hx34 : x ≤ 3 / 4 := by rw [hx, div_le_iff₀ hNr]; linarith
  have hx1N : 1 / (N : ℝ) ≤ x := by rw [hx]; exact div_le_div_of_nonneg_right htr hNr.le
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have h1x : 1 / 4 ≤ 1 - x := by linarith
  have hs1x : 1 / 2 ≤ Real.sqrt (1 - x) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h1x
  have hs1x0 : 0 < Real.sqrt (1 - x) := by linarith
  have hden : 0 < 2 * Real.sqrt x * Real.sqrt (1 - x) := by positivity
  have hm : m0 N t = 1 / (2 * Real.sqrt x * Real.sqrt (1 - x)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, le_div_iff₀ hden, one_mul]
    -- 2 √x √(1-x) ≤ 1 since 4 x (1 - x) ≤ 1
    have : (2 * Real.sqrt x * Real.sqrt (1 - x)) ^ 2 ≤ 1 := by
      have e : (2 * Real.sqrt x * Real.sqrt (1 - x)) ^ 2 = 4 * (x * (1 - x)) := by
        have := Real.sq_sqrt hxpos.le
        have := Real.sq_sqrt (show 0 ≤ 1 - x by linarith)
        nlinarith [Real.sq_sqrt hxpos.le, Real.sq_sqrt (show (0:ℝ) ≤ 1 - x by linarith)]
      rw [e]; nlinarith [sq_nonneg (x - 1 / 2)]
    nlinarith [hden]
  · have : m0 N t ≤ 1 / Real.sqrt x := by
      rw [hm]
      apply one_div_le_one_div_of_le hsx
      nlinarith
    refine this.trans (le_of_eq ?_)
    rw [one_div, ← Real.sqrt_inv, hx, inv_div]
  · have h1 : m0 N t ≤ 1 / Real.sqrt x := by
      rw [hm]
      apply one_div_le_one_div_of_le hsx
      nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ hsx, ← Real.sqrt_mul hNr.le]
    have : (N : ℝ) * x = t := by rw [hx]; field_simp
    rw [this]
    exact (Real.one_le_sqrt).2 htr

end U01C11
