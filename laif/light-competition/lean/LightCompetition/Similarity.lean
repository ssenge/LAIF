import Mathlib

/-!
# Light competition: arbitrarily similar species coexist at the singular strategy

For the annual light-competition model with a lognormal growth factor, the sum `s_xx + s_yy` of the second
derivatives of invasion fitness at a monomorphic singular strategy has the sign of
`G = 2 L B - A ^ 2 + ρ A - L ^ 2`, evaluated at the standardized canopy-closure rank `v₀`. Here `ρ` is the hazard
rate of the standard normal law, `L = -log (1 - Φ)` with `L' = ρ`, and `A' = L`, `B' = A`. This module proves
`G > 0` from the derivative relations, the tail limits at `-∞` and the convexity of the hazard, written through
`ρ' = r ρ` with `r'' ≥ 0` and `1 + r' > 0` (for the normal law `r = ρ - v`, so `r'' = ρ''` and `1 + r' = ρ'`).
-/

namespace LightCompetition

open Filter Topology

/-- A function with positive derivative that tends to `0` at `-∞` is positive. -/
theorem pos_of_hasDerivAt_pos_tendsto {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < f' x) (hlim : Tendsto f atBot (𝓝 0)) (x : ℝ) : 0 < f x := by
  have hmono : StrictMono f :=
    strictMono_of_deriv_pos fun y => by rw [(hf y).deriv]; exact hpos y
  have hnonneg : ∀ y, 0 ≤ f y := fun y =>
    le_of_tendsto hlim ((eventually_le_atBot y).mono fun z hz => hmono.monotone hz)
  exact lt_of_le_of_lt (hnonneg (x - 1)) (hmono (by linarith))

/-- The sign of the mutual-invasibility term: `2 L B - A ^ 2 + ρ A - L ^ 2 > 0`. -/
theorem similarity_term_pos {B A L ρ r r1 r2 : ℝ → ℝ}
    (hB : ∀ v, HasDerivAt B (A v) v) (hA : ∀ v, HasDerivAt A (L v) v) (hL : ∀ v, HasDerivAt L (ρ v) v)
    (hρ : ∀ v, HasDerivAt ρ (r v * ρ v) v) (hr : ∀ v, HasDerivAt r (r1 v) v)
    (hr1 : ∀ v, HasDerivAt r1 (r2 v) v)
    (hρpos : ∀ v, 0 < ρ v) (hr2 : ∀ v, 0 ≤ r2 v) (hr1pos : ∀ v, 0 < 1 + r1 v)
    (tB : Tendsto B atBot (𝓝 0)) (tA : Tendsto A atBot (𝓝 0)) (tL : Tendsto L atBot (𝓝 0))
    (tρ : Tendsto ρ atBot (𝓝 0)) (trA : Tendsto (fun v => r v * A v) atBot (𝓝 0))
    (trL : Tendsto (fun v => r v * L v) atBot (𝓝 0)) (tr1A : Tendsto (fun v => r1 v * A v) atBot (𝓝 0))
    (v : ℝ) : 0 < 2 * L v * B v - A v ^ 2 + ρ v * A v - L v ^ 2 := by
  have Lpos : ∀ v, 0 < L v := pos_of_hasDerivAt_pos_tendsto hL hρpos tL
  have Apos : ∀ v, 0 < A v := pos_of_hasDerivAt_pos_tendsto hA Lpos tA
  -- K = (2 + r1) A + r L - ρ, with K' = r2 A + 2 (1 + r1) L > 0
  have hK : ∀ v, HasDerivAt (fun v => (2 + r1 v) * A v + r v * L v - ρ v)
      (r2 v * A v + 2 * (1 + r1 v) * L v) v := fun v => by
    have := ((((hr1 v).const_add 2).mul (hA v)).add ((hr v).mul (hL v))).sub (hρ v)
    convert this using 1; ring
  have Kpos := pos_of_hasDerivAt_pos_tendsto hK
    (fun v => by nlinarith [mul_nonneg (hr2 v) (Apos v).le, mul_pos (hr1pos v) (Lpos v)])
    (by
      have := ((tA.const_mul 2).add tr1A).add trL |>.sub tρ
      simp only [mul_zero, add_zero, sub_zero] at this
      exact this.congr fun v => by ring)
  -- Q = 2 B + r A - L, with Q' = K
  have hQ : ∀ v, HasDerivAt (fun v => 2 * B v + r v * A v - L v)
      ((2 + r1 v) * A v + r v * L v - ρ v) v := fun v => by
    have := (((hB v).const_mul 2).add ((hr v).mul (hA v))).sub (hL v)
    convert this using 1; ring
  have Qpos := pos_of_hasDerivAt_pos_tendsto hQ Kpos
    (by
      have := ((tB.const_mul 2).add trA).sub tL
      simp only [mul_zero, add_zero, sub_zero] at this
      exact this)
  -- G = 2 L B - A ^ 2 + ρ A - L ^ 2, with G' = ρ Q
  have hG : ∀ v, HasDerivAt (fun v => 2 * L v * B v - A v ^ 2 + ρ v * A v - L v ^ 2)
      (ρ v * (2 * B v + r v * A v - L v)) v := fun v => by
    have := (((((hL v).const_mul 2).mul (hB v)).sub ((hA v).pow 2)).add ((hρ v).mul (hA v))).sub
      ((hL v).pow 2)
    convert this using 1; simp; ring
  refine pos_of_hasDerivAt_pos_tendsto hG (fun v => mul_pos (hρpos v) (Qpos v)) ?_ v
  have := ((((tL.const_mul 2).mul tB).sub (tA.pow 2)).add (tρ.mul tA)).sub (tL.pow 2)
  simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at this
  exact this

/-- Non-vacuity: `B = A = L = ρ = exp`, `r = 1`, `r1 = r2 = 0` satisfy all hypotheses, and the term equals
`exp (2 v)`. -/
theorem similarity_term_nonvacuous (v : ℝ) :
    (∀ v, HasDerivAt Real.exp (Real.exp v) v) ∧ (∀ v, HasDerivAt Real.exp ((fun _ => (1 : ℝ)) v * Real.exp v) v) ∧
    (∀ v, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 v) ∧ Tendsto Real.exp atBot (𝓝 0) ∧
    Tendsto (fun v => (0 : ℝ) * Real.exp v) atBot (𝓝 0) ∧
    2 * Real.exp v * Real.exp v - Real.exp v ^ 2 + Real.exp v * Real.exp v - Real.exp v ^ 2 =
      Real.exp v ^ 2 := by
  refine ⟨Real.hasDerivAt_exp, fun v => by simpa using Real.hasDerivAt_exp v,
    fun v => hasDerivAt_const v 1, Real.tendsto_exp_atBot, by simp, by ring⟩

/-- The instance of `similarity_term_nonvacuous` passes through `similarity_term_pos`. -/
theorem similarity_term_pos_exp (v : ℝ) :
    0 < 2 * Real.exp v * Real.exp v - Real.exp v ^ 2 + Real.exp v * Real.exp v - Real.exp v ^ 2 :=
  similarity_term_pos (B := Real.exp) (A := Real.exp) (L := Real.exp) (ρ := Real.exp)
    (r := fun _ => 1) (r1 := fun _ => 0) (r2 := fun _ => 0)
    Real.hasDerivAt_exp Real.hasDerivAt_exp Real.hasDerivAt_exp
    (fun v => by simpa using Real.hasDerivAt_exp v) (fun v => hasDerivAt_const v 1)
    (fun v => hasDerivAt_const v 0) Real.exp_pos (fun _ => le_rfl) (fun _ => by norm_num)
    Real.tendsto_exp_atBot Real.tendsto_exp_atBot Real.tendsto_exp_atBot Real.tendsto_exp_atBot
    (by simpa using Real.tendsto_exp_atBot) (by simpa using Real.tendsto_exp_atBot) (by simp) v

end LightCompetition
