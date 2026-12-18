import Mathlib

/-!
# Lattices with a basis, Gaussian coset masses, smoothness

A lattice is given by linearly independent vectors `b : Fin r → EuclideanSpace ℝ ι`. The
Gaussian mass of a coset, the dual mass `ρ_{1/s}(Λ^* \ {0})` and smoothness are stated with
sums in `[0, ∞]`. Two classical facts enter as named hypotheses: the Poisson summation
bound for coset masses (`Fact23a`) and the behaviour of smoothness under linear maps
(`LinearImages`).
-/

open scoped RealInnerProductSpace ENNReal
open Real

namespace U11H3

/-- The Euclidean space with coordinates indexed by `ι`. -/
abbrev EuI (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

variable {ι : Type} [Fintype ι] {r : ℕ}

/-- The point `∑ z_i b_i` of the lattice with basis `b`. -/
def latPt (b : Fin r → EuI ι) (z : Fin r → ℤ) : EuI ι := ∑ i, (z i : ℝ) • b i

/-- The Gaussian `ρ_s(x) = exp(-π ‖x‖² / s²)`, as an extended real. -/
noncomputable def rhoE (s : ℝ) (x : EuI ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2 / s ^ 2))

/-- The Gaussian mass `ρ_s(Λ + c)` of the coset `Λ + c` of the lattice `Λ` with basis `b`. -/
noncomputable def cosetMass (b : Fin r → EuI ι) (s : ℝ) (c : EuI ι) : ℝ≥0∞ :=
  ∑' z : Fin r → ℤ, rhoE s (latPt b z + c)

/-- The dual lattice of the lattice with basis `b`, inside the real span of `b`. -/
def dualSet (b : Fin r → EuI ι) : Set (EuI ι) :=
  {w | w ∈ Submodule.span ℝ (Set.range b) ∧ ∀ i, ∃ z : ℤ, inner ℝ w (b i) = z}

/-- `ρ_{1/s}(Λ^* \ {0}) = ∑_{w ∈ Λ^*, w ≠ 0} exp(-π s² ‖w‖²)`. -/
noncomputable def dualMass (b : Fin r → EuI ι) (s : ℝ) : ℝ≥0∞ :=
  ∑' w : {w : EuI ι // w ∈ dualSet b ∧ w ≠ 0}, ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2))

/-- The lattice with basis `b` is `s`-smooth (at level `ε'`) if `ρ_{1/s}(Λ^* \ {0}) ≤ ε'`. -/
def Smooth (ε' : ℝ) (b : Fin r → EuI ι) (s : ℝ) : Prop :=
  dualMass b s ≤ ENNReal.ofReal ε'

/-- The determinant of the lattice with basis `b`: the square root of the Gram determinant. -/
noncomputable def latDet (b : Fin r → EuI ι) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.gram ℝ b))

theorem latDet_pos {b : Fin r → EuI ι} (hb : LinearIndependent ℝ b) : 0 < latDet b := by
  unfold latDet
  apply Real.sqrt_pos.2
  exact (Matrix.posDef_gram_of_linearIndependent hb).det_pos

/-- Smoothness at a width implies smoothness at every larger width. -/
theorem Smooth.mono {ε' : ℝ} {b : Fin r → EuI ι} {s s' : ℝ} (h : Smooth ε' b s)
    (hs : 0 ≤ s) (hss : s ≤ s') : Smooth ε' b s' := by
  refine le_trans (ENNReal.tsum_le_tsum fun w => ?_) h
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have : s ^ 2 ≤ s' ^ 2 := by nlinarith
  have h0 : 0 ≤ ‖w.1‖ ^ 2 := sq_nonneg _
  have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 this)) h0
  nlinarith

/-- **Poisson summation bound** for Gaussian coset masses ([1, Fact 2.3(a)(i)]): for a lattice
`Λ` of rank `r` with real span `W`, `s > 0` and `c ∈ W`, `ρ_s(Λ + c)` lies in `(s^r / det Λ) · [1 - ε, 1 + ε]` for `ε = ρ_{1/s}(Λ^* \ {0})`. -/
def Fact23a : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ℕ) (b : Fin r → EuI ι), LinearIndependent ℝ b →
    ∀ s : ℝ, 0 < s → ∀ c ∈ Submodule.span ℝ (Set.range b),
      ENNReal.ofReal (s ^ r / latDet b) * (1 - dualMass b s) ≤ cosetMass b s c ∧
      cosetMass b s c ≤ ENNReal.ofReal (s ^ r / latDet b) * (1 + dualMass b s)

/-- **Linear images of smooth lattices** ([1, Lemma 3.2, (Linear images)]): if `Λ` is `s`-smooth, `A` is linear with `‖A‖ ≤ μ` on `span Λ`, and `Λ'` is a lattice with
`A Λ ⊆ Λ' ⊆ span (A Λ)`, then `Λ'` is `μ s`-smooth. -/
def LinearImages : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (r r' : ℕ) (b : Fin r → EuI ι) (b' : Fin r' → EuI ι'),
    LinearIndependent ℝ b → LinearIndependent ℝ b' →
    ∀ (A : EuI ι →ₗ[ℝ] EuI ι') (μ : ℝ), 0 < μ →
      (∀ x ∈ Submodule.span ℝ (Set.range b), ‖A x‖ ≤ μ * ‖x‖) →
      (∀ i, ∃ z : Fin r' → ℤ, A (b i) = latPt b' z) →
      (∀ j, b' j ∈ Submodule.span ℝ (Set.range fun i => A (b i))) →
      ∀ (ε' s : ℝ), 0 < s → Smooth ε' b s → Smooth ε' b' (μ * s)

end U11H3
