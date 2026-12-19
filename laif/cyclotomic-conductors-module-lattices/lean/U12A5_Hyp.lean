import Mathlib
import U12A1_Defs
import U12L13_NonVac

/-!
# Hypotheses for the Gaussian mass of ideal lattices and the random q-ary lattice

All statements are `Prop`-valued definitions, used only as explicit arguments of theorems.
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

/-- Poisson summation for the Gaussian mass: for every Euclidean lattice `L` of rank `r` and `s > 0`,
`rho_s(L) = (s / nd L)^r * rho_{1/s}(L*)`, where `nd L = det(L)^(1/r)`. -/
def PoissonEq : Prop :=
  ∀ (L : EucLat) (s : ℝ), 0 < s →
    rho L s ⊤ = ENNReal.ofReal ((s / nd L ⊤) ^ rkL L ⊤) * rho (dualLat L) (1 / s) ⊤

/-- Monotonicity of the Gaussian mass: `s ↦ rho_s(L)` is nondecreasing and `s ↦ s^{-r} rho_s(L)` is
nonincreasing, for `r` the rank of `L`. -/
def PoissonMono : Prop :=
  ∀ (L : EucLat) (s s' : ℝ), 0 < s → s ≤ s' →
    rho L s ⊤ ≤ rho L s' ⊤ ∧
      rho L s' ⊤ * ENNReal.ofReal (s ^ rkL L ⊤) ≤ rho L s ⊤ * ENNReal.ofReal (s' ^ rkL L ⊤)

/-- Reverse Minkowski: for `0 < lam ≤ ndmin L`, `rho_{lam / (10 (ln r + 2))}(L) ≤ 3/2`, where `r` is
the rank of `L`. -/
def RevMinkowski : Prop :=
  ∀ (L : EucLat) (lam : ℝ), 0 < lam → lam ≤ ndmin L →
    rho L (lam / (10 * (Real.log (rkL L ⊤ : ℕ) + 2))) ⊤ ≤ 3 / 2

/-- Norm of an ideal as a real number. -/
noncomputable def Nm {K : Type*} [Field K] [NumberField K] (a : Ideal (𝓞 K)) : ℝ :=
  ((Ideal.absNorm a : ℕ) : ℝ)

/-- Properties of the ideal lattices `IL a`, `a` dividing `q`, of rank `n`: the normalized
determinant is `ν * Nm(a)^{1/n}`, both `IL a` and its dual are semistable, the dual has the inverse
normalized determinant, and the rank is `n`. -/
def IdealFacts (K : Type*) [Field K] [NumberField K] (n q : ℕ)
    (IL : Ideal (𝓞 K) → EucLat) (ν : ℝ) : Prop :=
  ∀ a ∈ divs (qI K q),
    nd (IL a) ⊤ = ν * Nm a ^ ((1 : ℝ) / n) ∧
    ndmin (IL a) = nd (IL a) ⊤ ∧
    nd (dualLat (IL a)) ⊤ = (nd (IL a) ⊤)⁻¹ ∧
    ndmin (dualLat (IL a)) = nd (dualLat (IL a)) ⊤ ∧
    rkL (IL a) ⊤ = n

/-- Properties of the random lattices `LatA x` of rank `n`: the normalized determinant is `lam0`,
the minimum is positive, and the Gaussian mass at width `nd` is at least `(nd / ndmin)^n`. -/
def LatFacts {Ω : Type*} (n : ℕ) (LatA : Ω → EucLat) (lam0 : ℝ) : Prop :=
  (∀ x, nd (LatA x) ⊤ = lam0) ∧ (∀ x, 0 < ndmin (LatA x)) ∧
  (∀ x, ENNReal.ofReal ((nd (LatA x) ⊤ / ndmin (LatA x)) ^ n) ≤ rho (LatA x) (nd (LatA x) ⊤) ⊤)

/-- The expected Gaussian mass of the random lattice is at most the weighted sum over ideals `a`
dividing `q` of the masses of the ideal lattices at widths `lam0 / ω` and `lam0`; the weight is
`(Nm a / q^n)^m`; the mass is measurable in the sample point. -/
def ExpectFacts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Type*) [Field K] [NumberField K]
    (n q d m : ℕ) (IL : Ideal (𝓞 K) → EucLat) (LatA : Ω → EucLat)
    (wA : Ideal (𝓞 K) → ENNReal) (ω lam0 : ℝ) : Prop :=
  AEMeasurable (fun x => rho (LatA x) lam0 ⊤) μ ∧
  (∫⁻ x, rho (LatA x) lam0 ⊤ ∂μ ≤
    ∑ a ∈ divs (qI K q), wA a * (rho (IL a) (lam0 / ω) ⊤) ^ d * (rho (IL a) lam0 ⊤) ^ m) ∧
  (∀ a ∈ divs (qI K q), wA a = ENNReal.ofReal ((Nm a / (q : ℝ) ^ n) ^ m))

/-- The ideal masses: `rho_{nd(a)/t0}(a) ≤ 3/2` and `rho_{1/(nd(a) t0)}(a*) ≤ 3/2` for all `a | q`. -/
def IdealMass (K : Type*) [Field K] [NumberField K] (q : ℕ) (IL : Ideal (𝓞 K) → EucLat)
    (t0 : ℝ) : Prop :=
  ∀ a ∈ divs (qI K q),
    rho (IL a) (nd (IL a) ⊤ / t0) ⊤ ≤ 3 / 2 ∧
    rho (dualLat (IL a)) (1 / (nd (IL a) ⊤ * t0)) ⊤ ≤ 3 / 2

end U12A5
