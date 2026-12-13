import Mathlib

/-!
# Subcritical onset for five or more prototypes: the algebra

For `C = v vᵀ` with `v ⊥ 1`, the fourth-order coefficient of `E LSE(N(0, C))` is `q(v)/8` with
`q(v) = (1/K) ∑ v_i⁴ - 3 |v|⁴ / K²`. For the spike `v = e₁ - 1/K` (one prototype leaves the other `K - 1`):

* `spike_q`: `q = (K - 1)(K² - 6K + 6)/K⁴`.
* `spike_q_pos_iff`: for a natural number `K ≥ 2`, `q > 0` iff `K ≥ 5`.
* `no_collapse_of_lyapunov`: along a trajectory on which a function `Φ` does not decrease, a start above the value
  of `Φ` on a set `U` never enters `U`.
-/

namespace DinoTemp

/-- The fourth-order coefficient along the spike direction. -/
theorem spike_q (K : ℝ) (hK : K ≠ 0) :
    (1 / K) * ((1 - 1 / K) ^ 4 + (K - 1) * (1 / K) ^ 4)
      - 3 * ((1 - 1 / K) ^ 2 + (K - 1) * (1 / K) ^ 2) ^ 2 / K ^ 2
      = (K - 1) * (K ^ 2 - 6 * K + 6) / K ^ 4 := by
  field_simp
  ring

theorem spike_q_pos_iff (K : ℕ) (hK : 2 ≤ K) :
    0 < ((K : ℝ) - 1) * ((K : ℝ) ^ 2 - 6 * K + 6) / (K : ℝ) ^ 4 ↔ 5 ≤ K := by
  have hK4 : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [div_pos_iff_of_pos_right hK4, mul_pos_iff_of_pos_left hK1]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    interval_cases K <;> norm_num at h
  · intro h
    have : (5 : ℝ) ≤ K := by exact_mod_cast h
    nlinarith

/-- A start strictly above `sup_U Φ` never enters `U` along a trajectory on which `Φ` does not decrease. For the
head flow with isotropic cross-view moment, `Φ` is the potential of the gradient flow and `U` the uniform set. -/
theorem no_collapse_of_lyapunov {X : Type*} (Φ : X → ℝ) (W : ℝ → X) (U : Set X) (c : ℝ)
    (hU : ∀ x ∈ U, Φ x ≤ c) (hmono : ∀ t, 0 ≤ t → Φ (W 0) ≤ Φ (W t)) (hstart : c < Φ (W 0)) :
    ∀ t, 0 ≤ t → W t ∉ U := by
  intro t ht hmem
  have := hU _ hmem
  linarith [hmono t ht]

/-- Non-vacuity of `spike_q_pos_iff` on both sides: `K = 4` gives `q < 0` and `K = 8` gives `q > 0`. -/
theorem spike_nonvacuous :
    ((4 : ℝ) - 1) * ((4 : ℝ) ^ 2 - 6 * 4 + 6) / (4 : ℝ) ^ 4 < 0 ∧
    0 < ((8 : ℝ) - 1) * ((8 : ℝ) ^ 2 - 6 * 8 + 6) / (8 : ℝ) ^ 4 := by
  constructor <;> norm_num

/-- Non-vacuity of `no_collapse_of_lyapunov`: the constant trajectory at `1` with `Φ = id`, `U = {0}`, `c = 0`. -/
theorem lyapunov_nonvacuous :
    ∃ (W : ℝ → ℝ), (∀ x ∈ ({0} : Set ℝ), id x ≤ 0) ∧ (∀ t, 0 ≤ t → id (W 0) ≤ id (W t)) ∧ (0 : ℝ) < id (W 0) :=
  ⟨fun _ => 1, by simp, fun _ _ => le_refl _, by norm_num⟩

end DinoTemp
