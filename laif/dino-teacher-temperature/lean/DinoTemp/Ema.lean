import Mathlib

/-!
# EMA teacher: the scalar steps of the inertia count

Near an equilibrium, the head flow with an EMA teacher of rate `η` reduces to the damped system
`y'' + C y' + K y = 0` with `C = η I + A_s` positive definite and `K = -η H`, where `H` is the symmetric Jacobian of
the flow with an instantaneous teacher. For an eigenpair `(λ, y)` the numbers `m = |y|²`, `c = y* C y`, `k = y* K y`
satisfy `m λ² + c λ + k = 0`. This file proves the scalar facts used there.

* `damped_root_re_neg`: if `m, c > 0` and `k ≥ 0`, every nonzero root has negative real part.
* `damped_no_imag_root`: if `c > 0`, no root lies on the imaginary axis away from `0`.
* `decoupled_unstable_iff`: `λ² + μ λ + κ = 0` with `μ > 0` has a root of positive real part iff `κ < 0`.
-/

namespace DinoTemp

open Complex

theorem damped_root_re_neg (m c k : ℝ) (hm : 0 < m) (hc : 0 < c) (hk : 0 ≤ k) (l : ℂ) (hl : l ≠ 0)
    (h : (m : ℂ) * l ^ 2 + c * l + k = 0) : l.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hb : l.im * (2 * m * l.re + c) = 0 := by linarith
  rcases mul_eq_zero.mp hb with h0 | h0
  · have ha : l.re ≠ 0 := by
      intro ha; exact hl (Complex.ext ha h0)
    rw [h0] at hre
    by_contra hpos
    push_neg at hpos
    have : 0 < l.re := lt_of_le_of_ne hpos (Ne.symm ha)
    nlinarith [mul_pos hm (mul_pos this this), mul_pos hc this]
  · have : l.re = -c / (2 * m) := by field_simp; linarith
    rw [this]
    have : 0 < c / (2 * m) := by positivity
    linarith [neg_div (2 * m) c]

theorem damped_no_imag_root (m c k ω : ℝ) (hc : 0 < c) (hω : ω ≠ 0) :
    (m : ℂ) * (ω * I) ^ 2 + c * (ω * I) + k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [pow_two] at him
  rcases him with h1 | h1
  · linarith
  · exact hω h1

theorem decoupled_unstable_iff (μ κ : ℝ) (hμ : 0 < μ) :
    (∃ l : ℂ, l ^ 2 + μ * l + κ = 0 ∧ 0 < l.re) ↔ κ < 0 := by
  constructor
  · rintro ⟨l, hl, hpos⟩
    by_contra hκ
    push_neg at hκ
    have hne : l ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := damped_root_re_neg 1 μ κ one_pos hμ hκ l hne (by simpa using hl)
    linarith
  · intro hκ
    set s := Real.sqrt (μ ^ 2 - 4 * κ)
    have hs2 : s ^ 2 = μ ^ 2 - 4 * κ := Real.sq_sqrt (by nlinarith)
    have hsμ : μ < s := by
      rw [show μ = Real.sqrt (μ ^ 2) from (Real.sqrt_sq hμ.le).symm]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine ⟨((-μ + s) / 2 : ℝ), ?_, ?_⟩
    · have : ((-μ + s) / 2) ^ 2 + μ * ((-μ + s) / 2) + κ = 0 := by nlinarith [hs2]
      exact_mod_cast this
    · simp only [Complex.ofReal_re]; linarith

/-- The hypotheses of `damped_root_re_neg` hold: `l = -1` is a nonzero root for `m = c = 1`, `k = 0`. -/
theorem damped_nonvacuous :
    ∃ l : ℂ, l ≠ 0 ∧ ((1 : ℝ) : ℂ) * l ^ 2 + ((1 : ℝ) : ℂ) * l + ((0 : ℝ) : ℂ) = 0 ∧ l.re < 0 :=
  ⟨-1, by norm_num, by norm_num, by norm_num⟩

/-- Both sides of `decoupled_unstable_iff` occur: `κ = -2` has the root `1`, and `κ = 1` has none in the right half. -/
theorem decoupled_nonvacuous :
    (∃ l : ℂ, l ^ 2 + ((1 : ℝ) : ℂ) * l + ((-2 : ℝ) : ℂ) = 0 ∧ 0 < l.re) ∧
      ¬ (∃ l : ℂ, l ^ 2 + ((1 : ℝ) : ℂ) * l + ((1 : ℝ) : ℂ) = 0 ∧ 0 < l.re) := by
  refine ⟨⟨1, by norm_num, by norm_num⟩, ?_⟩
  rw [decoupled_unstable_iff 1 1 one_pos]
  norm_num

end DinoTemp
