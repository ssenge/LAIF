import U11M6a_Main
import U11M6b_Main

/-!
# Analytic properties of the slot experiment

For any experiment `E : Exp n N`, the Gaussian weight `wt E.Ei a` admits a local uniform
product-Gaussian dominator on every unit ball, both `E.Φ0 * wt E.Ei a` and `wt E.Ei a` are
integrable with respect to `νm E.b N E.m`, the normalization integral `E.Fden a` is strictly
positive, and the acceptance probability `E.Fμ a` lies in `[1 / 2, 1]`. These results are
instantiated on the concrete experiment `exExp : Exp 16 2`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

namespace Exp

/-- Local uniform Gaussian domination of `wt E.Ei a` on `Metric.ball μ 1` for an experiment `E`. -/
theorem dom_wt (E : Exp n N) (μ : ℝ) :
    ∃ c > 0, ∀ a ∈ Metric.ball μ 1, ∀ y : Fin E.m → VS n × RN N,
      wt E.Ei a y ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
  U11M6.dom_wt E.Ei_sa E.Ei_idem μ

/-- Integrability of `E.Φ0 * wt E.Ei a` with respect to `νm E.b N E.m` for an experiment `E`. -/
theorem integrable_wt (E : Exp n N) (a : ℝ) :
    Integrable (fun y => E.Φ0 y * wt E.Ei a y) (νm E.b N E.m) := by
  have hΦabs : ∀ y, |E.Φ0 y| ≤ 1 := fun y => by
    rw [abs_le]
    have hy := E.Φ0_bd y
    constructor <;> linarith
  exact U11M6.integrable_wt E.hb E.Ei_sa E.Ei_idem E.Φ0_meas hΦabs a

/-- Integrability of `wt E.Ei a` with respect to `νm E.b N E.m` for an experiment `E`. -/
theorem integrable_wt_only (E : Exp n N) (a : ℝ) :
    Integrable (wt E.Ei a : (Fin E.m → VS n × RN N) → ℝ) (νm E.b N E.m) :=
  U11M6.integrable_wt_only E.hb E.Ei_sa E.Ei_idem a

/-- Strict positivity of the denominator `E.Fden a` for an experiment `E`. -/
theorem Fden_pos (E : Exp n N) (a : ℝ) : 0 < E.Fden a :=
  U11M6.Fden_pos E.hb E.Ei_sa E.Ei_idem E.m a

/-- Lower bound `1 / 2 ≤ E.Fμ a` on the acceptance probability of an experiment `E`. -/
theorem Fμ_ge_half (E : Exp n N) (a : ℝ) : 1 / 2 ≤ E.Fμ a :=
  U11M6.Fμ_ge_half E.hb E.Ei_sa E.Ei_idem E.Φ0_meas E.Φ0_bd a

/-- Upper bound `E.Fμ a ≤ 1` on the acceptance probability of an experiment `E`. -/
theorem Fμ_le_one (E : Exp n N) (a : ℝ) : E.Fμ a ≤ 1 := by
  have hden_pos : 0 < E.Fden a := E.Fden_pos a
  rw [Exp.Fμ, div_le_one hden_pos, Exp.Fnum, Exp.Fden]
  refine integral_mono (E.integrable_wt a) (E.integrable_wt_only a) fun y => ?_
  have hwt_nn : 0 ≤ wt E.Ei a y := (Real.exp_pos _).le
  calc E.Φ0 y * wt E.Ei a y
      ≤ 1 * wt E.Ei a y := mul_le_mul_of_nonneg_right (E.Φ0_bd y).2 hwt_nn
    _ = wt E.Ei a y := one_mul _

end Exp

/-! ### Instantiation on `exExp` -/

/-- Local uniform Gaussian domination for `exExp`. -/
theorem exExp_dom_wt (μ : ℝ) :
    ∃ c > 0, ∀ a ∈ Metric.ball μ 1, ∀ y : Fin exExp.m → VS 16 × RN 2,
      wt exExp.Ei a y ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
  exExp.dom_wt μ

/-- Integrability of `exExp.Φ0 * wt exExp.Ei a` with respect to `νm exExp.b 2 exExp.m`. -/
theorem exExp_integrable_wt (a : ℝ) :
    Integrable (fun y => exExp.Φ0 y * wt exExp.Ei a y) (νm exExp.b 2 exExp.m) :=
  exExp.integrable_wt a

/-- Integrability of `wt exExp.Ei a` with respect to `νm exExp.b 2 exExp.m`. -/
theorem exExp_integrable_wt_only (a : ℝ) :
    Integrable (wt exExp.Ei a : (Fin exExp.m → VS 16 × RN 2) → ℝ) (νm exExp.b 2 exExp.m) :=
  exExp.integrable_wt_only a

/-- Strict positivity of `exExp.Fden a`. -/
theorem exExp_Fden_pos (a : ℝ) : 0 < exExp.Fden a :=
  exExp.Fden_pos a

/-- Lower bound `1 / 2 ≤ exExp.Fμ a`. -/
theorem exExp_Fμ_ge_half (a : ℝ) : 1 / 2 ≤ exExp.Fμ a :=
  exExp.Fμ_ge_half a

/-- Upper bound `exExp.Fμ a ≤ 1`. -/
theorem exExp_Fμ_le_one (a : ℝ) : exExp.Fμ a ≤ 1 :=
  exExp.Fμ_le_one a

/-- Combined analytic well-posedness for the concrete experiment `exExp`: weighted integrability,
strict positivity of the denominator, and bounds `1 / 2 ≤ exExp.Fμ a ≤ 1`. -/
theorem exExp_well_posed (a : ℝ) :
    Integrable (fun y => exExp.Φ0 y * wt exExp.Ei a y) (νm exExp.b 2 exExp.m) ∧
      0 < exExp.Fden a ∧ 1 / 2 ≤ exExp.Fμ a ∧ exExp.Fμ a ≤ 1 :=
  ⟨exExp_integrable_wt a, exExp_Fden_pos a, exExp_Fμ_ge_half a, exExp_Fμ_le_one a⟩

end U11M6
