import Mathlib
import U11M7_Lat

/-!
# The quantum-step interface and two classical facts

`QInterface X R` records exactly what is stated about the quantum step for a lattice `X`:
the decoders (output law), the algorithm `QSample` as a law of outputs, independence of the
runs, and the closeness of the joint law of `N` runs to independent discrete Gaussians.
`Lemma53c` and `Fact23bTail` are classical statements about discrete Gaussians, taken as
hypotheses.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

namespace U11M7

open U11M3

variable {P : MlweC.Par} [NeZero P.N]

/-- The real span `V` of the lattice `X`. -/
noncomputable def spanX (X : ModLat P) : Submodule ℝ (En P.n) :=
  Submodule.span ℝ (X.L : Set (En P.n))

/-- The dual lattice `X*` of `X`. -/
noncomputable def dualX (X : ModLat P) : AddSubgroup (En P.n) := dualSub X.L

/-- The group `G = R⁻¹ X*`. -/
noncomputable def groupG (X : ModLat P) (R : ℕ) : AddSubgroup (En P.n) := scaledDual X.L R

/-- The condition (Discretization) for a width `r`: `R ≥ 4 √n r ‖b*_j‖` for every vector `b*_j`
of the orthogonalization of the basis of `X`. -/
def Discr (X : ModLat P) (R : ℕ) (r : ℝ) : Prop :=
  ∀ j, 4 * √(P.n : ℝ) * r * ‖InnerProductSpace.gramSchmidt ℝ X.b j‖ ≤ (R : ℝ)

/-- The quantum-step interface for the lattice `X` and the integer `R`, with `G = R⁻¹ X*`.

* `UDec`: the decoders `U` for `X*` on `G` (a decoder is a unitary circuit together with its
  advice vector).
* `law`: the output law of a decoder: "the output register, when measured, has the distribution
  of the output of the circuit on the input coset".
* `IsAlg`, `realize`: Lemma 19.4 (From algorithms to decoders), output-law part: "Consider an
  algorithm that, on input a coset in G/X*, alternates classical computations with at most j
  runs of a given circuit with quantum advice, takes a bounded number of steps, and outputs a
  point of G. There is a decoder for X* on G whose output on every coset has the distribution of
  the output of the algorithm."
* `qs`: Algorithm 19.5 (QSample). Input: a decoder `U` for `X*` with one copy of `a`, and
  numbers `s > 0` and `r ≥ 1/(2s)`. Output: a vector of `X`. The field `qs U s N r` is the joint
  law of the outputs of `N` runs with widths `r j`, and `qs_prob`, `qs_mem` say that it is a
  probability law on vectors of `X`.
* `indep`, `thm196b`: Theorem 19.6(b) (Output distribution). "Let r_1, ..., r_N ≥ 1/s, and
  suppose that every r ∈ {r_1, ..., r_N} satisfies R ≥ 4 √n r max_j ‖b*_j‖ (Discretization).
  The outputs of runs of QSample(U, s, r_j), j ≤ N, are independent, and their joint
  distribution is within statistical distance 3 f √N + N 2^{-n} of that of independent samples
  from the distributions D_{X,r_j}." Here `S > 0` is the success probability of `U` at width
  `s` and `f = 1 - S`. -/
structure QInterface (X : ModLat P) (R : ℕ) where
  /-- The decoders. -/
  UDec : Type
  /-- The output law of a decoder. -/
  law : UDec → U11M2.Decoder (dualX X)
  /-- Output laws of algorithms in the sense of Lemma 19.4. -/
  IsAlg : U11M2.Decoder (dualX X) → Prop
  /-- Lemma 19.4, output-law part. -/
  realize : ∀ D, IsAlg D → ∃ U, law U = D
  /-- Algorithm 19.5: the joint law of the outputs of `N` runs of QSample. -/
  qs : UDec → ℝ → (N : ℕ) → (Fin N → ℝ) → Measure (Fin N → En P.n)
  /-- The joint output law is a probability law. -/
  qs_prob : ∀ U s N r, IsProbabilityMeasure (qs U s N r)
  /-- "Output: a vector of X." -/
  qs_mem : ∀ U s N r, ∀ᵐ z ∂(qs U s N r), ∀ j, z j ∈ X.L
  /-- Theorem 19.6(b), first sentence: the outputs of the runs are independent. -/
  indep : ∀ U s (N : ℕ) (r : Fin N → ℝ), 0 < s → 0 < (law U).S (groupG X R) s →
    (∀ j, 1 / s ≤ r j) → (∀ j, Discr X R (r j)) →
    qs U s N r = Measure.pi fun j => (qs U s 1 (fun _ => r j)).map (fun y => y 0)
  /-- Theorem 19.6(b), second sentence: statistical distance to independent samples of
  `D_{X,r_j}`. -/
  thm196b : ∀ U s (N : ℕ) (r : Fin N → ℝ), 0 < s → 0 < (law U).S (groupG X R) s →
    (∀ j, 1 / s ≤ r j) → (∀ j, Discr X R (r j)) →
    sdM (qs U s N r) (Measure.pi fun j => dgM X.L (r j) 0) ≤
      3 * (law U).f (groupG X R) s * √(N : ℝ) + N * ((1 : ℝ) / 2) ^ P.n

/-- The Gaussian mass `ρ_w(Λ* \ {0}) = ∑_{y ∈ Λ*, y ≠ 0} exp(-π ‖y‖² / w²)` of the nonzero
vectors of the dual lattice at width `w`. -/
noncomputable def rhoDualNz {n : ℕ} (Λ : Submodule ℤ (En n)) (w : ℝ) : ℝ≥0∞ :=
  ∑' y : {y : dualSub Λ // y ≠ 0}, ENNReal.ofReal (U11M2.rho w (y.1 : En n))

/-- Lemma 5.3(c): "Let Λ be a lattice with span W, let ε̄ be a number with
ρ_{√2}(Λ* \ {0}) ≤ ε̄ ≤ 1/2, let c ∈ W, and let x ∼ D_{Λ+c}. If ε̄ ≤ 0.009, then
Pr[x ∈ 𝒳] ≤ 0.72 for every affine subspace 𝒳 ⊊ W." -/
def Lemma53c : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℤ (En n)), IsLat Λ → ∀ εb : ℝ,
    rhoDualNz Λ (√2) ≤ ENNReal.ofReal εb → εb ≤ 1 / 2 →
    ∀ c ∈ Submodule.span ℝ (Λ : Set (En n)), εb ≤ 0.009 →
    ∀ 𝒳 : AffineSubspace ℝ (En n), (𝒳 : Set (En n)) ⊂ (Submodule.span ℝ (Λ : Set (En n)) : Set (En n)) →
      dgM Λ 1 c (𝒳 : Set (En n)) ≤ ENNReal.ofReal 0.72

/-- The function `B(t) = t √(2πe) e^{-π t²}`. -/
noncomputable def Bfun (t : ℝ) : ℝ := t * √(2 * π * Real.exp 1) * Real.exp (-π * t ^ 2)

/-- Fact 2.3(b), tail bound: "Let n ≥ 1 be an integer, Λ a lattice of rank r ≤ n with span V,
and s > 0. For t ≥ 1/√(2π) and every vector c, the points x ∈ Λ + c with ‖x‖ ≥ t √n s have
Gaussian mass at most B(t)^n ρ_s(Λ) under ρ_s." -/
def Fact23bTail : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Λ : Submodule ℤ (En n)), IsLat Λ → ∀ s : ℝ, 0 < s →
    ∀ t : ℝ, 1 / √(2 * π) ≤ t → ∀ c : En n,
      dgRaw Λ s c {x | t * √(n : ℝ) * s ≤ ‖x‖} ≤
        ENNReal.ofReal (Bfun t ^ n) * dgRaw Λ s 0 Set.univ

end U11M7
