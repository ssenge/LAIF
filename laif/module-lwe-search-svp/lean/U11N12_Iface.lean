import Mathlib
import MlweC
import MlweJ
import U11M2_Main
import U11M3_World
import U11M7_Interface
import U11N1_Iface
import U11N3_Iface
import U11N5_Iface
import U11N9_Iface
import U11Q_Main
import U11E_Main
import U11H2_Lattice
import U11H2_Model
import U11H3_Lat
import U11H3_Moments
import U11M6d_Gamma

/-!
# Interface catalogue and named classical hypotheses for the one-round reduction assembly

Collects every interface predicate `I_Name` of the one-round reduction, adapted to the concrete
project types, together with the named classical hypotheses and identifications of duplicate
hypothesis definitions across namespaces.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace U11N12

/-- Ambient Euclidean space of dimension `n`. -/
abbrev En (n : ℕ) := U11M3.En n

/-! ## Named classical hypotheses and identifications -/

/-- Fact 2.3(b), tail bound: "Let n >= 1 be an integer, Lambda a lattice of rank r <= n with span
V, and s > 0. For t >= 1/sqrt(2*pi) and every vector c, the points x in Lambda + c with
||x|| >= t sqrt(n) s have Gaussian mass at most B(t)^n rho_s(Lambda) under rho_s." -/
def Fact23bTail : Prop := U11M7.Fact23bTail

/-- Identification of `Fact23bTail` with `U11M7.Fact23bTail`. -/
theorem Fact23bTail_iff_M7 : Fact23bTail ↔ U11M7.Fact23bTail := Iff.rfl

/-- Lemma 5.3(c): "Let Lambda be a lattice with span W, let eps_bar be a number with
rho_{sqrt(2)}(Lambda* \ {0}) <= eps_bar <= 1/2, let c in W, and let x ~ D_{Lambda+c}. If
eps_bar <= 0.009, then Pr[x in X] <= 0.72 for every affine subspace X properly contained in W." -/
def Lemma53c : Prop := U11M7.Lemma53c

/-- Identification of `Lemma53c` with `U11M7.Lemma53c`. -/
theorem Lemma53c_iff_M7 : Lemma53c ↔ U11M7.Lemma53c := Iff.rfl

/-- Fact 2.3(e), discrete Gaussian sampling: "There is a probabilistic algorithm that uses real
numbers and exact samples from Bernoulli and continuous Gaussian distributions and that, for
rational Lambda, given a basis B of Lambda, s >= ||B~|| sqrt(ln(2r + 4)/pi) and c in V, returns
a sample from D_{Lambda+c,s} in an expected number of steps that is polynomial in the bit length
of B." Here stated for a module lattice `X` and its scaled lattice `Y = q^{-1} X` as the
existence of a sampler accurate at widths above the orthogonalized basis threshold. -/
def Fact23e : Prop :=
  ∀ (P : MlweC.Par) [NeZero P.N] (X : U11M3.ModLat P) (B1 : ℝ),
    (∀ i : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b i‖ ≤ B1) →
    ∃ S : U11M3.Sampler X, ∀ (hi : ℝ) (N : ℕ),
      U11M3.Accurate X S (B1 * Real.sqrt (Real.log (2 * (X.r : ℝ) + 4) / Real.pi) / (P.q : ℝ))
        hi N

/-- Finite-space exponential moment bound of Fact 2.3(c): for `x` distributed as `D_{Lambda,s}`
and every vector `y`, `E exp(2 pi <x, y> / s) <= exp(pi ||y||^2)`. -/
def Fact23cFinite {Ω E : Type} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (e : Ω → E) (s : ℝ) : Prop :=
  U11E.Fact23c p e s

/-- Identification of `Fact23cFinite` with `U11E.Fact23c`. -/
theorem Fact23cFinite_iff_E {Ω E : Type} [Fintype Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : Ω → ℝ) (e : Ω → E) (s : ℝ) :
    Fact23cFinite p e s ↔ U11E.Fact23c p e s := Iff.rfl

/-- Fourth-moment bound of Fact 2.3(c) on `V (+) R^N`: `E ||g||^4 <= 0.235 (n + N)^2`. -/
def Fact23cFourth : Prop := U11H3.Fact23c

/-- Identification of `Fact23cFourth` with `U11H3.Fact23c`. -/
theorem Fact23cFourth_iff_H3 : Fact23cFourth ↔ U11H3.Fact23c := Iff.rfl

/-- Poisson summation bound of Fact 2.3(a)(i) for Gaussian coset masses. -/
def Fact23a : Prop := U11H3.Fact23a

/-- Identification of `Fact23a` with `U11H3.Fact23a`. -/
theorem Fact23a_iff_H3 : Fact23a ↔ U11H3.Fact23a := Iff.rfl

/-- Lemma 3.2 (Linear images), submodule form. -/
def LinearImagesSub (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  U11H2.LinearImages V E

/-- Identification of `LinearImagesSub` with `U11H2.LinearImages`. -/
theorem LinearImagesSub_iff_H2 (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearImagesSub V E ↔ U11H2.LinearImages V E := Iff.rfl

/-- Lemma 3.2 (Linear images), basis form. -/
def LinearImagesBasis : Prop := U11H3.LinearImages

/-- Identification of `LinearImagesBasis` with `U11H3.LinearImages`. -/
theorem LinearImagesBasis_iff_H3 : LinearImagesBasis ↔ U11H3.LinearImages := Iff.rfl

/-- Corollary 5.4(a), Gaussian mass bound on the dual of a smooth lattice. -/
def Cor54a (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  U11H2.Cor54a E

/-- Identification of `Cor54a` with `U11H2.Cor54a`. -/
theorem Cor54a_iff_H2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Cor54a E ↔ U11H2.Cor54a E := Iff.rfl

/-- Lemma 20.5, operator norm bound on the second-moment difference `Gamma`. -/
def Lemma205 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  U11H2.Lemma205 E

/-- Identification of `Lemma205` with `U11H2.Lemma205`. -/
theorem Lemma205_iff_H2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Lemma205 E ↔ U11H2.Lemma205 E := Iff.rfl

/-! ## Interface catalogue -/

/-- Nearest-plane interface: range in `MlweJ.lat b`, lattice translation equivariance, and exact
recovery within half of every orthogonalized basis norm. Identical to `U11N1.I_NP`. -/
def I_NP {n d : ℕ} (b : Fin d → En n) (np : En n → En n) : Prop :=
  U11N1.I_NP b np

/-- Data-processing inequality for measurable pushforwards of probability measures.
Identical to `U11N5.I_sd_map`. -/
def I_sd_map : Prop := U11N5.I_sd_map

/-- Subadditivity of statistical distance on finite product probability measures.
Identical to `U11N5.I_sd_pi`. -/
def I_sd_pi : Prop := U11N5.I_sd_pi

/-- Statistical distance between a probability measure and its conditioning on a positive-measure
measurable set is at most the measure of the complement. Identical to `U11N5.I_sd_cond`. -/
def I_sd_cond : Prop := U11N5.I_sd_cond

/-- Data-processing inequality for composition with a measurable Markov kernel.
Identical to `U11N5.I_sd_bind`. -/
def I_sd_bind : Prop := U11N5.I_sd_bind

/-- Discrete Gaussian law `D_{L, sigma}` conditioned on the closed ball of radius `R` around `0`. -/
def condLaw {n : ℕ} (L : Submodule ℤ (En n)) (σ R : ℝ) : Measure (En n) :=
  (U11M3.dgM L σ 0 (Metric.closedBall 0 R))⁻¹ •
    (U11M3.dgM L σ 0).restrict (Metric.closedBall 0 R)

/-- Truncation of a discrete Gaussian `D_{L, sigma}` to a ball of radius `t sqrt(n) sigma`.
Type adaptation: requires `1 <= n` to match `U11M7.Fact23bTail`, uses `U11M7.Bfun` for the
tail factor `B(t)`, and expresses support on the finite set `Lb` as zero complement measure of
`condLaw L sigma (t sqrt(n) sigma)`. -/
def I_Trunc : Prop :=
  ∀ (_hT : Fact23bTail) {n : ℕ}, 1 ≤ n → ∀ (L : Submodule ℤ (En n)), U11M3.IsLat L →
    ∀ {σ t : ℝ}, 0 < σ → 1 / Real.sqrt (2 * Real.pi) ≤ t →
      ∃ Lb : Finset (En n),
        (∀ x, x ∈ Lb ↔ x ∈ L ∧ ‖x‖ ≤ t * Real.sqrt (n : ℝ) * σ) ∧
        condLaw L σ (t * Real.sqrt (n : ℝ) * σ) (Lb : Set (En n))ᶜ = 0 ∧
        (∀ N : ℕ,
          U11M3.sdM (Measure.pi fun _ : Fin N => U11M3.dgM L σ 0)
            (Measure.pi fun _ : Fin N => condLaw L σ (t * Real.sqrt (n : ℝ) * σ)) ≤
            (N : ℝ) * U11M7.Bfun t ^ n) ∧
        U11M3.dgM L σ 0 (Metric.closedBall 0 (t * Real.sqrt (n : ℝ) * σ))ᶜ ≤
          ENNReal.ofReal (U11M7.Bfun t ^ n)

/-- Failure probability comparison between a family of coset-invariant decoders and a finite
decoder model `M`. Type adaptation: parameterized over the ambient dimension `m`, slot count `S`,
slot space `F`, dual subgroup `Lambda`, and supergroup `G`. -/
def I_FailLe {m S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    {Λ : AddSubgroup (U11M2.Eu m)} (M : U11Q.DecoderModel S F)
    (D : M.W → U11M2.Decoder Λ) (G : AddSubgroup (U11M2.Eu m)) (s d0 : ℝ) (I : ℕ) : Prop :=
  ∀ a, (D a).f G s ≤ M.fail d0 I a

/-- Error concentration interface for a finite decoder model `M`.
Type adaptation: wraps `U11Q.DecoderModel.Fact23b`. -/
def I_Fact23b {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (d0 q0 : ℝ) : Prop :=
  M.Fact23b d0 q0

/-- Nearest-plane rounding interface for a finite decoder model `M`.
Type adaptation: wraps `U11Q.DecoderModel.Babai`. -/
def I_Babai {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (B : ℝ) : Prop :=
  M.Babai B

/-- Stagewise median-of-means failure-bound interface for a finite decoder model `M`.
Identical to `U11N3.I_MoMFail` and `U11Q.DecoderModel.MoMFailAll`. -/
def I_MoMFail {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (θ0 d0 p : ℝ)
    (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) (I : ℕ) : Prop :=
  U11N3.I_MoMFail M θ0 d0 p Θs As I

/-- Smoothness-implies-decodability interface for all slot segments with normalized offset at most
`1`. Type adaptation: wraps `U11Q.Lemma213e`. -/
def I_Lemma213e {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (θ0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) : Prop :=
  U11Q.Lemma213e θ0 Θs As

/-- Output distribution interface for the quantum sampling step (Theorem 19.6(b)), parameterized by
a quantum interface `Q : U11M7.QInterface X R`. Type adaptation: matches `Q.thm196b` using
`U11M7.groupG X R`, `U11M7.Discr X R`, and `((1 : R) / 2) ^ P.n`. -/
def I_Thm196b {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ)
    (Q : U11M7.QInterface X R) : Prop :=
  ∀ (U : Q.UDec) (s : ℝ) (N : ℕ) (r : Fin N → ℝ),
    0 < s → 0 < (Q.law U).S (U11M7.groupG X R) s →
    (∀ j, 1 / s ≤ r j) → (∀ j, U11M7.Discr X R (r j)) →
    U11M3.sdM (Q.qs U s N r) (Measure.pi fun j => U11M3.dgM X.L (r j) 0) ≤
      3 * (Q.law U).f (U11M7.groupG X R) s * Real.sqrt (N : ℝ) +
        (N : ℝ) * ((1 : ℝ) / 2) ^ P.n

/-- First one-round guarantee on an abstract round system. Identical to `U11N9.I_R1`. -/
def I_R1 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : U11N9.RoundSys X)
    (step : ℝ → ℝ) (rMin hi : ℝ) (N : ℕ) (ε0 : ℝ) : Prop :=
  U11N9.I_R1 sys step rMin hi N ε0

/-- Second one-round guarantee (near-orthogonal vector on non-decodable segments).
Identical to `U11N9.I_R2`. -/
def I_R2 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : U11N9.RoundSys X)
    (ε0 : ℝ) : Prop :=
  U11N9.I_R2 sys ε0

/-- Third one-round guarantee (smooth lattice yields decoder branch).
Identical to `U11N9.I_R3`. -/
def I_R3 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : U11N9.RoundSys X)
    (HSmooth : ℝ → Prop) (rMin hi : ℝ) (N : ℕ) (ε0 : ℝ) : Prop :=
  U11N9.I_R3 sys HSmooth rMin hi N ε0

/-- Final-round short-vector guarantee (Corollary 19.7). Identical to `U11N9.I_C197`. -/
def I_C197 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : U11N9.RoundSys X)
    (ε0 : ℝ) : Prop :=
  U11N9.I_C197 sys ε0

/-- Pointwise one-round step interface. Identical to `U11N9.I_Prop22Fl`. -/
def I_Prop22Fl.{u} {ι : ℕ → MlweC.Par → Type u}
    (Good : ∀ c P, ι c P → ℝ → Prop) (C1 Ce : ℝ) : Prop :=
  U11N9.I_Prop22Fl Good C1 Ce

/-- Budgeted one-round step interface. Identical to `U11N9.I_Prop22FlBudget`. -/
def I_Prop22FlBudget.{u} {ι : ℕ → MlweC.Par → Type u}
    (Good : ∀ c P, ι c P → ℝ → ℝ → Prop) (ε0 : ∀ c P, ι c P → ℝ) (C1 Ce : ℝ) : Prop :=
  U11N9.I_Prop22FlBudget Good ε0 C1 Ce

/-- Derivative of the acceptance probability along the slot path `M_mu`:
`F'(mu) = F(mu) E[tau] - E_Phi[tau]`. Type adaptation: uses `U11M6.Exp`, `U11M6.Eτ`,
and `U11M6.EΦτ`. -/
def I_DerivF {n N : ℕ} (E : U11M6.Exp n N) : Prop :=
  ∀ μ : ℝ, HasDerivAt E.Fμ (E.Fμ μ * U11M6.Eτ E μ - U11M6.EΦτ E μ) μ

/-- Scalar compression of the second-moment operator `gammaOp E mu` by the slot projection `E.Ei`.
Type adaptation: uses `U11M6.gammaOp` and `U11G.trE` on `[0, hh N]`. -/
def I_EGE {n N : ℕ} (E : U11M6.Exp n N) : Prop :=
  ∀ μ ∈ Set.Icc 0 (U11G.hh N),
    E.Ei ∘L U11M6.gammaOp E μ ∘L E.Ei =
      ((1 / 2 : ℝ) * U11G.trE (E.Ei ∘L U11M6.gammaOp E μ)) • E.Ei

/-- Slot offset identity `K^T Gamma_mu (0, e) = (1/2) t(mu) e^{-mu} P_i u0 + J_mu^T Gamma_mu (0, e)`
for an experiment `E`. Type adaptation: uses `E.Kmap`, `E.Jμ`, and `U11M6.gammaOp E`. -/
def I_KG {n N : ℕ} (E : U11M6.Exp n N) : Prop :=
  ∀ μ ∈ Set.Icc 0 (U11G.hh N),
    ContinuousLinearMap.adjoint E.Kmap
      (U11M6.gammaOp E μ (WithLp.toLp 2 ((0 : U11G.VS n), E.e))) =
      ((1 / 2 : ℝ) * U11G.trE (E.Ei ∘L U11M6.gammaOp E μ) * Real.exp (-μ)) • E.Pi E.u0 +
        ContinuousLinearMap.adjoint (E.Jμ μ)
          (U11M6.gammaOp E μ (WithLp.toLp 2 ((0 : U11G.VS n), E.e)))

/-- Dimension and batch-size condition for one round: `n >= 16`, `0.18^n <= f0 / 2`, and
`N * 2^{-n} <= 1 / 32`. -/
def H221 (n N : ℕ) (f0 : ℝ) : Prop :=
  16 ≤ n ∧ (0.18 : ℝ) ^ n ≤ f0 / 2 ∧ (N : ℝ) * ((1 : ℝ) / 2) ^ n ≤ 1 / 32

end U11N12

end
