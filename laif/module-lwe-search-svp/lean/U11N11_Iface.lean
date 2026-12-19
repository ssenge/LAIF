import U11M6d_Main

/-!
# Interfaces for the slot experiment assembly

Propositional interfaces for the derivative of the acceptance probability `F` along the slot path,
the slot block compression identity `E_i Γ_μ E_i = (1 / 2) tr(E_i Γ_μ) E_i`, and the adjoint
relation `K^T Γ_μ (0, e_i) = (1 / 2) tr(E_i Γ_μ) e^{-μ} P_i u_0 + J_μ^T Γ_μ (0, e_i)`.
-/

noncomputable section

open Real Set U11G U11M6

namespace U11N11

/-- Differentiability of the acceptance probability `E.Fμ` along the slot path with derivative
`E.Fμ μ * Eτ E μ - EΦτ E μ`. The dimension parameters `n N : ℕ` are implicit and `Eτ`, `EΦτ`
denote the expectations of `tau` with respect to the Gaussian weight `wt E.Ei μ`. -/
def I_DerivF {n N : ℕ} (E : Exp n N) : Prop :=
  ∀ μ : ℝ, HasDerivAt E.Fμ (E.Fμ μ * Eτ E μ - EΦτ E μ) μ

/-- Scalar compression of the second-moment difference operator `gammaOp E μ` by the slot
projection `E.Ei` on `[0, h]`: `E_i Γ_μ E_i = (1 / 2) tr(E_i Γ_μ) E_i`. The dimension parameters
`n N : ℕ` are implicit and `gammaOp E` is the second-moment difference operator. -/
def I_EGE {n N : ℕ} (E : Exp n N) : Prop :=
  ∀ μ ∈ Icc 0 (hh N),
    E.Ei ∘L gammaOp E μ ∘L E.Ei = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) • E.Ei

/-- Adjoint relation between the fixed embedding `E.Kmap` and the path embedding `E.Jμ` applied to
`gammaOp E μ (0, E.e)` on `[0, h]`:
`K^T Γ_μ (0, e_i) = (1 / 2) tr(E_i Γ_μ) e^{-μ} P_i u_0 + J_μ^T Γ_μ (0, e_i)`. The dimension
parameters `n N : ℕ` are implicit and `gammaOp E` is the second-moment difference operator. -/
def I_KG {n N : ℕ} (E : Exp n N) : Prop :=
  ∀ μ ∈ Icc 0 (hh N),
    ContinuousLinearMap.adjoint E.Kmap (gammaOp E μ (WithLp.toLp 2 ((0 : VS n), E.e))) =
      ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ) * Real.exp (-μ)) • E.Pi E.u0 +
        ContinuousLinearMap.adjoint (E.Jμ μ) (gammaOp E μ (WithLp.toLp 2 ((0 : VS n), E.e)))

end U11N11

end
