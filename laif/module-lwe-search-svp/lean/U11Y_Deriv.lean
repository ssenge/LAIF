import U11Y_Geom
import U11Y_Mat
import U11J_Main

/-!
# The derivative of `ln F` along a slot segment, from the derivative formula

The matrices `Γ(c_μ) = 2π (E[Φ Σ g g^T]/F - E[Σ g g^T])` of the cited derivative formula, read in an
orthonormal basis of `E`, give self-adjoint maps `Γ_μ` of `E`; if the formula holds for the path
with `Ṁ M^{-1} = -E_i`, then `d/dμ ln F = tr(E_i Γ_μ)`.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11Y
open U11G

variable {n N : ℕ}

/-- The dimension of `E`. -/
abbrev dimE (n N : ℕ) : ℕ := Module.finrank ℝ (ES n N)

/-- A fixed orthonormal basis of `E`. -/
def bE (n N : ℕ) : OrthonormalBasis (Fin (dimE n N)) ℝ (ES n N) := stdOrthonormalBasis ℝ (ES n N)

/-- The map `Γ_μ` of `E` with the matrix `Gam (Ex μ) (Φ μ)` in the basis `bE`. -/
def GamCLM {m : ℕ} (Ex : ℝ → (U11J.Samp m (dimE n N) → ℝ) →ₗ[ℝ] ℝ)
    (Φ : ℝ → U11J.Samp m (dimE n N) → ℝ) (μ : ℝ) : ES n N →L[ℝ] ES n N :=
  ofMat (bE n N) (U11J.Gam (Ex μ) (Φ μ))

theorem Gam_symm {m d : ℕ} (E : (U11J.Samp m d → ℝ) →ₗ[ℝ] ℝ) (Φ : U11J.Samp m d → ℝ) :
    (U11J.Gam E Φ).IsSymm := by
  ext a c
  simp only [Matrix.transpose_apply, U11J.Gam, Matrix.of_apply, U11J.Smat]
  have : ∀ g : U11J.Samp m d, (∑ k, g k c * g k a) = ∑ k, g k a * g k c :=
    fun g => Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  simp only [this]

theorem GamCLM_sa {m : ℕ} (Ex : ℝ → (U11J.Samp m (dimE n N) → ℝ) →ₗ[ℝ] ℝ)
    (Φ : ℝ → U11J.Samp m (dimE n N) → ℝ) (μ : ℝ) : IsSelfAdjoint (GamCLM Ex Φ μ) :=
  ofMat_symm _ (Gam_symm _ _)

/-- **Derivative of `ln F` along the slot segment** from the derivative formula with
`Ṁ M^{-1} = -E_i`: `d/dμ ln F(c_μ) = tr(E_i Γ_μ)`. -/
theorem lnF_deriv_of_lemma57 (G : Geom n N) {m : ℕ}
    (Ex : ℝ → (U11J.Samp m (dimE n N) → ℝ) →ₗ[ℝ] ℝ) (Φ : ℝ → U11J.Samp m (dimE n N) → ℝ)
    (h57 : U11J.Lemma57 Ex (fun _ => -(mat (bE n N) G.Ei)) Φ) {H : ℝ} (hH : 0 ≤ H)
    (hpos : ∀ μ ∈ Icc 0 H, 0 < Ex μ (Φ μ)) :
    ∀ μ ∈ Icc 0 H, HasDerivWithinAt (fun s => Real.log (Ex s (Φ s)))
      (trE (G.Ei ∘L GamCLM Ex Φ μ)) (Icc 0 H) μ := by
  intro μ hμ
  have := ((U11J.deriv_slot _ h57 hH hpos).1 μ hμ).hasDerivWithinAt (s := Icc 0 H)
  have e : trE (G.Ei ∘L GamCLM Ex Φ μ) =
      Matrix.trace (mat (bE n N) G.Ei * U11J.Gam (Ex μ) (Φ μ)) := by
    have h : mat (bE n N) G.Ei * U11J.Gam (Ex μ) (Φ μ) = mat (bE n N) (G.Ei ∘L GamCLM Ex Φ μ) := by
      rw [mat_comp, GamCLM, mat_ofMat]
    rw [h, trace_mat]
    rfl
  rw [e]
  exact this

end U11Y
