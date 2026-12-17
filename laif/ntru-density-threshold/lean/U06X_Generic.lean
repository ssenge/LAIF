import Mathlib

namespace U06X
open Filter Topology
open scoped ENNReal

/-- A bound of order `1 / nᵢ` tends to zero as `nᵢ` tends to infinity. -/
lemma tail_tendsto_zero {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) {p : ℕ → ℝ≥0∞}
    (hp : ∀ i, p i ≤ ENNReal.ofReal (a / ((n i : ℝ) * ε ^ 2))) :
    Tendsto (fun i => (p i).toReal) atTop (𝓝 0) := by
  have hcast : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hden : Tendsto (fun i => (n i : ℝ) * ε ^ 2) atTop atTop :=
    hcast.atTop_mul_const (by positivity)
  have hu : Tendsto (fun i => a / ((n i : ℝ) * ε ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun i => ENNReal.toReal_le_of_le_ofReal (by positivity) (hp i)) hu

end U06X
