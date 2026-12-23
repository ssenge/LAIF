/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! One theorem of `CslibFrontier/Foundations/LinearAlgebra/Matrix/Spectral.lean`, copied unchanged (see `PORTING.md`). -/

public section

open scoped InnerProductSpace

section LinearMapSpectral

/-- Spectral expansion of the real quadratic form `RCLike.re ⟪u, T u⟫_𝕜` in the orthonormal
eigenvector basis of a symmetric endomorphism `T`. -/
theorem LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T : Module.End 𝕜 E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (u : E) :
    RCLike.re ⟪u, T u⟫_𝕜 =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr u i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map u (T u), PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn u i, RCLike.inner_apply, mul_assoc,
    RCLike.re_ofReal_mul, RCLike.mul_conj, ← map_pow, RCLike.ofReal_re]

end LinearMapSpectral
