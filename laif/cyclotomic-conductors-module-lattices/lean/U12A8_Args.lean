import Mathlib
import U12A8_Bij
import U12L13_NonVac

/-!
# The upstream results as named hypotheses

Each definition is a `Prop` stated on the concrete space `Omega` with the concrete measure `mu` and the concrete
events. The ring transfer bound, the one-sided tail bound, the coefficient bound, the norm bound, the clauses of
the decoder, the uniformity of the windows and the half window tail bound are proved elsewhere and enter the
theorems of this module only as arguments.
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The ring transfer bound: the probability over the uniform matrix that the first minimum of `Λ_A^ω` is at most
`e^{-η/5} ν_c λ_q` is at most `(3/2)^k (2 S + 1) e^{-η n / 5}`, `S = ∑_{a | q} Nm(a)^{-1}`. It is stated for the ring
transfer and used as an argument of the later theorems. -/
def RTP127 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) : Prop :=
  μ E1 ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-η / 5 * n))

/-- The one-sided tail inequality `P(S - E S ≥ t) ≤ exp(-2 t² / ∑ b_j²)` for the sum of `kn` independent bounded
summands of range `b`. It is stated for the coefficient laws
and used as an argument of the later theorems. -/
def OneSidedTailP (μ : Measure Ω) (SX : Ω → ℝ) (ES t b : ℝ) (kn : ℕ) : Prop :=
  μ {ω' | t ≤ SX ω' - ES} ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / ((kn : ℝ) * b ^ 2))))

/-- The event that some coefficient has absolute value above the bound is rare. It is stated for the
coefficient laws and used as an argument of the later theorems. -/
def CoefficientBoundP (μ : Measure Ω) (E3 : Set Ω) (p0 : ℝ) : Prop := μ E3 ≤ ENNReal.ofReal p0

/-- The decoder specification in the form needed for the union bound: below the first minimum the solution of norm at
most `ρ` is in the list. -/
def DecoderSpecL {Ω : Type*} (γ0 : ℝ) (nrm ndmin : Ω → ℝ) (inList : Ω → Prop) : Prop :=
  ∀ ρ : ℝ, ∀ r : ℚ, ρ ^ 2 = r → ∀ ω', γ0 * ρ < ndmin ω' → nrm ω' ≤ ρ → inList ω'

end Generic

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

/-- The squared Euclidean sum of the coefficients of `ω s` and of `e`. -/
noncomputable def SXof (ω : ℝ) (x : Omega c K q d m) : ℝ :=
  ω ^ 2 * ∑ i, ∑ j, ((x.2.1 i j : ℤ) : ℝ) ^ 2 + ∑ i, ∑ j, ((x.2.2 i j : ℤ) : ℝ) ^ 2

/-- The event that some coefficient of `ω s` or of `e` exceeds `B0 σe` in absolute value. -/
def E3of (ω B0 σe : ℝ) : Set (Omega c K q d m) :=
  {x | (∃ i j, B0 * σe < |ω * ((x.2.1 i j : ℤ) : ℝ)|) ∨ ∃ i j, B0 * σe < |((x.2.2 i j : ℤ) : ℝ)|}

/-- The norm of the solution `(s, e)` of a sample. -/
noncomputable def nrmOf (ω : ℝ) (x : Omega c K q d m) : ℝ :=
  Real.sqrt (NrmW K ω (sOf c K q x) (eOf c K q x))

/-- The norm bound `‖(s, e)‖_ω ≤ τ (∑ coefficients²)^{1/2}` outside the event of a large coefficient. It is stated for the
norm of ring elements and used as an argument of the later theorems. -/
def NormBoundP (ω τ B0 σe : ℝ) : Prop :=
  ∀ x : Omega c K q d m, x ∉ E3of c K q ω B0 σe → nrmOf c K q ω x ≤ τ * Real.sqrt (SXof c K q ω x)

/-- The clauses of the decoder of a lattice of rank one over `R`: (i) every returned list contains the
lattice points within `ρ` of the target (the converse inclusion is not needed), (ii) a returned sublattice `D` is nonzero with `nd D ≤ 2 ρ / ν`, (iii) if
`2 ρ / ν < ndmin Λ_A` a list with at most one element is returned. It is stated for the decoder
and used as an argument of the later theorems. -/
def DecoderClauses (I : LatIface K q d m) (ν ω : ℝ) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ρ : ℝ) (r : ℚ), ρ ^ 2 = r →
    (∀ L, dec A u ρ = DecOut.list L → ∀ p : LamSet K q A,
      Real.sqrt (NrmW K ω p.1.1 (u - p.1.2)) ≤ ρ → I.pt A p ∈ L) ∧
    (∀ D, dec A u ρ = DecOut.sub D → D ≠ ⊥ ∧ I.nd A D ≤ 2 * ρ / ν) ∧
    (2 * ρ / ν < I.ndmin A → ∃ L, dec A u ρ = DecOut.list L ∧ L.length ≤ 1)

/-- The statement of the reduction of list decoding to the canonical filtration, part (a): the decoder returns a
list that contains all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`, or a sublattice `W ≠ 0` with `nd W ≤ v_J ϱ`; if `v_J ϱ < ndmin Λ` it returns
the list, which has at most `(1 + 2 / v_J)^{J-1}` elements. -/
def Thm1114aSpec (I : LatIface K q d m) (ω vJ : ℝ) (J : ℕ)
    (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ρ : ℝ) (r : ℚ), ρ ^ 2 = r →
    (∀ L, dec A u ρ = DecOut.list L → ∀ p : LamSet K q A,
      Real.sqrt (NrmW K ω p.1.1 (u - p.1.2)) ≤ ρ → I.pt A p ∈ L) ∧
    (∀ D, dec A u ρ = DecOut.sub D → D ≠ ⊥ ∧ I.nd A D ≤ vJ * ρ) ∧
    (vJ * ρ < I.ndmin A → ∃ L, dec A u ρ = DecOut.list L ∧ (L.length : ℝ) ≤ (1 + 2 / vJ) ^ (J - 1))

/-- (Large modulus): `(q/ω)^{dm/k} ≥ θ_q t0^k` with `t0 = 10 (ln n + 2)`, `k = d + m`, `n = φ(c)` and `θ_q` the `n`-th
root of the number of ideals of `R` dividing `q`. -/
def LargeModulus (ω : ℝ) : Prop :=
  thetaQ c K q * (10 * (Real.log c.totient + 2)) ^ (d + m) ≤ ((q : ℝ) / ω) ^ (((d * m : ℕ) : ℝ) / ((d + m : ℕ) : ℝ))

end U12A8
