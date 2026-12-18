import Mathlib
import MlweC
import MlweM
import MlweJ
import U11M3_Dg
import U11M3_SD

/-!
# Module lattice datum, samplers and accuracy

The lattice datum `ModLat P`: a rational lattice of rank at most `n = N d` in `ℝ^n` that is
invariant under multiplication by `x` acting blockwise on `d` copies of `ℝ[x]/(x^N + 1)`.
A sampler returns for every number of calls and every vector of widths a joint law, and
`Accurate` asks that this law is within statistical distance `1/16` of independent discrete
Gaussians on the scaled lattice.
-/

open MeasureTheory Real MlweC

namespace U11M3

variable (P : Par) [NeZero P.N]

/-- Multiplication by `x` on `ℝ[x]/(x^N + 1)`, acting blockwise on `d` copies. Coordinates are
indexed by pairs (coefficient index, block index) through `finProdFinEquiv`. -/
noncomputable def xmulBlock (v : En P.n) : En P.n :=
  WithLp.toLp 2 fun i =>
    let p := (finProdFinEquiv : Fin P.N × Fin P.d ≃ Fin (P.N * P.d)).symm i
    MlweM.sg p.1 * v (finProdFinEquiv (p.1 - 1, p.2))

/-- An `O`-module lattice of rank `r ≤ n` in `ℚ^n`, `O = ℤ[x]/(x^N + 1)`. -/
structure ModLat where
  r : ℕ
  b : Fin r → En P.n
  indep : LinearIndependent ℝ b
  ratl : ∀ i j, ∃ z : ℚ, b i j = z
  inv : ∀ v ∈ MlweJ.lat b, xmulBlock P v ∈ MlweJ.lat b

variable {P}

/-- The lattice `X`. -/
def ModLat.L (X : ModLat P) : Submodule ℤ (En P.n) := MlweJ.lat X.b

/-- The scaled lattice `Y = q⁻¹ X`. -/
noncomputable def ModLat.Y (X : ModLat P) : Submodule ℤ (En P.n) :=
  Submodule.map (((P.q : ℝ)⁻¹ • (LinearMap.id : En P.n →ₗ[ℝ] En P.n)).restrictScalars ℤ) X.L

lemma ModLat.isLat_L (X : ModLat P) : IsLat X.L := ⟨X.r, X.b, X.indep, rfl⟩

lemma ModLat.isLat_Y (X : ModLat P) (hq : 0 < P.q) : IsLat X.Y := by
  refine ⟨X.r, fun i => (P.q : ℝ)⁻¹ • X.b i, ?_, ?_⟩
  · exact X.indep.map' (((P.q : ℝ)⁻¹ • (LinearMap.id : En P.n →ₗ[ℝ] En P.n))) (by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      simpa [hq.ne'] using hv)
  · unfold ModLat.Y ModLat.L MlweJ.lat
    rw [Submodule.map_span]
    congr 1
    ext x
    simp [Set.range]

/-- A sampler returns, for `N` calls with widths `σ i`, a joint law on `Y^N`. -/
structure Sampler (X : ModLat P) where
  joint : ∀ N : ℕ, (Fin N → ℝ) → Measure (Fin N → En P.n)

/-- `S` is accurate for `N` vectors at widths in `[lo, hi]`: its joint law is within
statistical distance `1/16` of independent discrete Gaussians on `Y`. -/
def Accurate (X : ModLat P) (S : Sampler X) (lo hi : ℝ) (N : ℕ) : Prop :=
  ∀ σ : Fin N → ℝ, (∀ i, lo ≤ σ i ∧ σ i ≤ hi) →
    sdM (S.joint N σ) (Measure.pi fun i => dgM X.Y (σ i) 0) ≤ 1 / 16

/-- The exact sampler: independent discrete Gaussians on `Y`. -/
noncomputable def exactS (X : ModLat P) : Sampler X :=
  ⟨fun _ σ => Measure.pi fun i => dgM X.Y (σ i) 0⟩

/-- The sampler that always returns zero. -/
noncomputable def zeroS (X : ModLat P) : Sampler X :=
  ⟨fun _ _ => Measure.dirac 0⟩

end U11M3
