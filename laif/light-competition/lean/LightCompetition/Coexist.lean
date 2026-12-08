import Mathlib

/-!
# Light competition: coexistence of two similar types near a singular strategy

Let `s a b` be the invasion growth rate of a rare type at trait `x* + a` into the community where the resident
sits at `x* + b`. At a singular strategy, `s a b = (1/2) (a - b) (A a - D b) + R a b` with `A = s_yy`, `D = s_xx`
and a cubic remainder. If `A + D > 0`, the types `x* - ε` and `x* + ε` invade each other for small `ε`.
If moreover the split community has a continuous family of equilibria indexed by the fraction `p ∈ [0, 1]` of the
first type, along which the difference `Δ p` of the two log growth rates starts at the invasion rate of the first
type and ends at minus the invasion rate of the second, then some `p ∈ (0, 1)` gives both types growth one.
-/

namespace LightCompetition

open Set

/-- Mutual invasion near a singular strategy: with `A + D > 0` and a cubic remainder bound, the types `-ε` and
`ε` invade each other once `8 C ε < A + D`. -/
theorem mutual_invasion_of_quadratic {s : ℝ → ℝ → ℝ} {A D C δ ε : ℝ}
    (hR : ∀ a b, |a| ≤ δ → |b| ≤ δ → |s a b - (1/2) * (a - b) * (A * a - D * b)| ≤ C * (|a| + |b|) ^ 3)
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hsmall : 8 * C * ε < A + D) :
    0 < s (-ε) ε ∧ 0 < s ε (-ε) := by
  have ha : |(-ε)| ≤ δ := by rw [abs_neg, abs_of_pos hε]; exact hεδ
  have hb : |ε| ≤ δ := by rw [abs_of_pos hε]; exact hεδ
  have h1 := hR (-ε) ε ha hb
  have h2 := hR ε (-ε) hb ha
  have hsum : (|(-ε)| + |ε|) ^ 3 = 8 * ε ^ 3 := by rw [abs_neg, abs_of_pos hε]; ring
  have hsum' : (|ε| + |(-ε)|) ^ 3 = 8 * ε ^ 3 := by rw [abs_neg, abs_of_pos hε]; ring
  rw [hsum] at h1; rw [hsum'] at h2
  have q1 : (1/2) * (-ε - ε) * (A * -ε - D * ε) = ε ^ 2 * (A + D) := by ring
  have q2 : (1/2) * (ε - -ε) * (A * ε - D * -ε) = ε ^ 2 * (A + D) := by ring
  rw [q1] at h1; rw [q2] at h2
  have key : 8 * C * ε ^ 3 < ε ^ 2 * (A + D) := by
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hsmall hε2]
  constructor
  · have := (abs_le.mp h1).1; linarith
  · have := (abs_le.mp h2).1; linarith

/-- Coexistence from mutual invasion: a continuous difference of log growth rates that is positive at `p = 0`
and negative at `p = 1` vanishes at an interior fraction. -/
theorem coexistence_of_sign_change {Δ : ℝ → ℝ} (hc : ContinuousOn Δ (Icc 0 1)) (h0 : 0 < Δ 0)
    (h1 : Δ 1 < 0) : ∃ p ∈ Ioo (0 : ℝ) 1, Δ p = 0 := by
  have := intermediate_value_Ioo' (zero_le_one' ℝ) hc
  exact this ⟨h1, h0⟩

/-- The coexistence step of Theorems 4 and 5: under the hypotheses of `mutual_invasion_of_quadratic`, any
continuous family `Δ` with `Δ 0 = s (-ε) ε` and `Δ 1 = - s ε (-ε)` has an interior zero, where both types have
growth one. -/
theorem split_coexists {s : ℝ → ℝ → ℝ} {Δ : ℝ → ℝ} {A D C δ ε : ℝ}
    (hR : ∀ a b, |a| ≤ δ → |b| ≤ δ → |s a b - (1/2) * (a - b) * (A * a - D * b)| ≤ C * (|a| + |b|) ^ 3)
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hsmall : 8 * C * ε < A + D) (hc : ContinuousOn Δ (Icc 0 1))
    (h0 : Δ 0 = s (-ε) ε) (h1 : Δ 1 = - s ε (-ε)) : ∃ p ∈ Ioo (0 : ℝ) 1, Δ p = 0 := by
  obtain ⟨i1, i2⟩ := mutual_invasion_of_quadratic hR hε hεδ hsmall
  exact coexistence_of_sign_change hc (by rw [h0]; exact i1) (by rw [h1]; linarith)

/-- Non-vacuity: `s a b = (1/2) (a - b) ^ 2` (so `A = D = 1`, `C = 0`) and `Δ p = 2 ε ^ 2 (1 - 2 p)` satisfy
the hypotheses of `split_coexists` for `ε = 1/2`, and the conclusion picks `p = 1/2`. -/
theorem split_coexists_nonvacuous :
    (∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |(1/2) * (a - b) ^ 2 - (1/2) * (a - b) * (1 * a - 1 * b)| ≤ 0 * (|a| + |b|) ^ 3) ∧
    ContinuousOn (fun p : ℝ => 2 * (1/2 : ℝ) ^ 2 * (1 - 2 * p)) (Icc 0 1) ∧
    (fun p : ℝ => 2 * (1/2 : ℝ) ^ 2 * (1 - 2 * p)) 0 = (1/2) * (-(1/2) - 1/2 : ℝ) ^ 2 ∧
    (fun p : ℝ => 2 * (1/2 : ℝ) ^ 2 * (1 - 2 * p)) 1 = -((1/2) * ((1/2) - -(1/2) : ℝ) ^ 2) ∧
    (fun p : ℝ => 2 * (1/2 : ℝ) ^ 2 * (1 - 2 * p)) (1/2) = 0 := by
  refine ⟨fun a b _ _ => by ring_nf; simp, by fun_prop, by norm_num, by norm_num, by norm_num⟩

end LightCompetition
