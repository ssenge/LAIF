import Mathlib
import U11M6a_NonVac
import U11M6f_Gamma

/-!
# Rotation commutation of the second-moment operator and the scalar compression of the slot

For the experiment `E` with rotation `R` of order `2N` that permutes the lattice and preserves the
acceptance function almost everywhere:

* the product sample measure is invariant under `R` (`gmeas_rot`);
* the Gaussian weight is invariant under `R` (`wt_rot`);
* the second-moment operator `Γ_μ` commutes with `R` (`gamma_comm_R`);
* the slot projection compresses `Γ_μ` to a scalar multiple of itself (`EGE_field`).
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

variable {n N : ℕ}

/-- The sample measure `νm` on `m` samples is invariant under the rotation acting on each sample:
`R` permutes the lattice factor by a bijection of `ℤ^n` and preserves Lebesgue measure on `R^N`. -/
theorem gmeas_rot (E : Exp n N) :
    (νm E.b N E.m).map (fun y i => ofES n N (E.R (toES n N (y i)))) = νm E.b N E.m :=
  E.gmeas_rot

/-- The Gaussian weight is invariant under the rotation, since `R` is an isometry that commutes
with the projection `E_i`. -/
theorem wt_rot (E : Exp n N) (μ : ℝ) (y : Fin E.m → VS n × RN N) :
    wt E.Ei μ (fun i => ofES n N (E.R (toES n N (y i)))) = wt E.Ei μ y :=
  E.wt_rot μ y

/-- The second-moment operator `Γ_μ` commutes with the rotation `R`. -/
theorem gamma_comm_R (E : Exp n N) (μ : ℝ) : Commute (E.gammaOp μ).toLinearMap E.R :=
  E.gamma_comm_R μ

/-- The compression of `Γ_μ` by the slot projection is the scalar `(1/2) tr (E_i Γ_μ)` times
`E_i`, for every `μ`. -/
theorem EGE_field (E : Exp n N) :
    ∀ μ ∈ Icc 0 (hh N), E.Ei ∘L E.gammaOp μ ∘L E.Ei =
      ((1 / 2 : ℝ) * trE (E.Ei ∘L E.gammaOp μ)) • E.Ei := by
  intro μ _
  have hN : 2 ≤ N := by have := E.hj; omega
  have h := (U11V2.lemma3b hN (toES n N (0, E.e)) E.hRN E.hR
    (E.gamma_sa_symm μ) (E.gamma_comm_R μ) E.hj E.hP E.hEi).2.2.2
  ext x
  have hx := LinearMap.congr_fun h x
  simp only [trE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at hx ⊢
  exact hx

end U11M6
