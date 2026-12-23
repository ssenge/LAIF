import Mathlib
import LVUnique.Port.Gordon

namespace LVUnique

open MeasureTheory ProbabilityTheory

/-- Gordon comparison for finite Gaussian arrays with a common deterministic shift. -/
theorem gordon_shift_finite {U V E₁ E₂ : Type*} [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {ε : ℝ} (hε : |ε| = 1) (c : U → V → ℝ) (x : U → V → E₁) (y : U → V → E₂)
    (hrow : ∀ u v v', ε * ‖x u v - x u v'‖ ≤ ε * ‖y u v - y u v'‖)
    (hdist : ∀ u v u' v', u ≠ u' → ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, ⨆ u, ε * ⨆ v, (c u v + inner ℝ (x u v) g) ∂(ProbabilityTheory.stdGaussian E₁) ≤
      ∫ g, ⨆ u, ε * ⨆ v, (c u v + inner ℝ (y u v) g) ∂(ProbabilityTheory.stdGaussian E₂) :=
  gordon_comparison_finite_shift hε c x y hrow hdist

/-- The lower tail of a 1-Lipschitz function under standard Gaussian measure. -/
theorem lipschitz_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.stdGaussian E).real {g | f g ≤ (∫ z, f z ∂(ProbabilityTheory.stdGaussian E)) - t} ≤ Real.exp (-t ^ 2 / 2) := by
  have hevent : {g | f g ≤ (∫ z, f z ∂stdGaussian E) - t} =
      {g | t ≤ -(f g - ∫ z, f z ∂stdGaussian E)} := by
    ext g
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hevent]
  simpa only [Pi.neg_apply, one_pow, NNReal.coe_one, mul_one] using
    (hasSubgaussianMGF_stdGaussian hf).neg.measure_ge_le ht

/-- With two rows and columns the first array can vary by column and the second by row. -/
lemma gordon_shift_finite_nonvacuous (c : Bool → Bool → ℝ) :
    let x : Bool → Bool → ℝ := fun _ v => if v then 1 else 0
    let y : Bool → Bool → ℝ := fun u _ => if u then 2 else 0
    (∫ g, ⨆ u, (-1 : ℝ) * ⨆ v, (c u v + inner ℝ (x u v) g) ∂stdGaussian ℝ) ≤
      ∫ g, ⨆ u, (-1 : ℝ) * ⨆ v, (c u v + inner ℝ (y u v) g) ∂stdGaussian ℝ := by
  intro x y
  refine gordon_shift_finite (ε := -1) (by simp) c x y ?_ ?_
  · intro u v w
    simpa [y] using neg_nonpos.mpr (norm_nonneg (x u v - x u w))
  · intro u v i j h
    cases u <;> cases i <;> cases v <;> cases j <;> norm_num [x, y, Real.norm_eq_abs] at *

/-- The identity on the real line has the Gaussian lower tail bound at distance one. -/
lemma lipschitz_tail_nonvacuous :
    (stdGaussian ℝ).real {g | g ≤ (∫ z, z ∂stdGaussian ℝ) - 1} ≤ Real.exp (-1 / 2) := by
  simpa using lipschitz_tail (E := ℝ) (f := id) LipschitzWith.id (t := 1) zero_le_one

end LVUnique
