import Mathlib
import U11N4_Iface
import U11G_Main
import U11F_Main
import U11AD_Slot

/-!
# A finite model of the nearly orthogonal vector algorithm

The three medians of means of the algorithm take values in a finite weighted space `Ω` of draws.
The first one is the pair `(tr Q', J^T Q')` (a number and a linear map `E → V`); the other two are
the matrices `G'_{μ₀}` and `G'_h` of the second step. The output is the vector of the first step if
its test passes and the vector of the second step otherwise.
-/

open Finset

namespace U11N4

open U11G

/-- A vector of largest score among the vectors `val j`, and `0` if no index has largest score. -/
noncomputable def pickMax {n : ℕ} {ι : Type*} (score : ι → ℝ) (val : ι → Vsp n) : Vsp n :=
  open Classical in
  if h : ∃ k, ∀ j, score j ≤ score k then val (Classical.choose h) else 0

theorem pickMax_spec {n : ℕ} {ι : Type*} (score : ι → ℝ) (val : ι → Vsp n)
    (h : ∃ k, ∀ j, score j ≤ score k) :
    ∃ k, pickMax score val = val k ∧ ∀ j, score j ≤ score k := by
  classical
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  simp only [pickMax, dif_pos h]

/-- The data of one run of the algorithm: a segment, the constant `ϖ`, the widths, a finite
weighted space `Ω` of draws, the outputs of the three medians of means as functions of the draw,
and the means of the two matrices of the second step with the values of `ln F` at the end triples. -/
structure NearOrthModel (n N : ℕ) where
  /-- The segment. -/
  seg : SlotModel n N
  /-- The constant `ϖ`. -/
  ϖ : ℝ
  /-- The width `σ₀` of the segment. -/
  σ0 : ℝ
  /-- The width `σ⁺` of the second step. -/
  σplus : ℝ
  /-- The finite space of draws. -/
  Ω : Type
  [fin : Fintype Ω]
  /-- The weights of the draws. -/
  wt : Ω → ℝ
  wt_nonneg : ∀ ω, 0 ≤ wt ω
  wt_sum : ∑ ω, wt ω = 1
  /-- The first median of means, first component: `tr Q'`. -/
  Θ' : Ω → ℝ
  /-- The first median of means, second component: `J^T Q'`. -/
  W' : Ω → ES n N →L[ℝ] VS n
  /-- The medians of means `G'_b` of the second step (`false`: `μ₀`, `true`: `h`). -/
  G' : Ω → Bool → Mat n
  /-- The means `G_b = ∫₀^{h_b} J^T Γ K dλ`. -/
  Gm : Bool → Mat n
  /-- The values of `ln F` at the triples with `λ = h_b`. -/
  lnFend : Bool → ℝ

attribute [instance] NearOrthModel.fin

namespace NearOrthModel

variable {n N : ℕ} (g : NearOrthModel n N)

/-- The two parameters `μ₀ = 0` and `h`. -/
noncomputable def mu (b : Bool) : ℝ := if b then hh N else 0

/-- The threshold `θ₀`. -/
noncomputable def θ0 : ℝ := U11G.theta0 N g.ϖ

/-- The test of the first step: `tr Q' ≥ θ₀/2` and `‖J^T Q'‖_F ≥ tr Q' / (50 n^{1/2})`. -/
def Pass (ω : g.Ω) : Prop :=
  g.θ0 / 2 ≤ g.Θ' ω ∧ g.Θ' ω / (50 * Real.sqrt n) ≤ U11G.frob (g.W' ω)

/-- The vector of the first step: a column of largest norm of `J^T Q'`. -/
noncomputable def step1 (ω : g.Ω) : Vsp n :=
  pickMax (fun k : Fin (n + N) => ‖g.W' ω (U11AD.esBasis n N k)‖)
    (fun k => g.W' ω (U11AD.esBasis n N k))

/-- The vector of the second step: choose `b` with `|tr G'_b|` maximal, and return a column of
`G'_b` whose diagonal entry has the largest absolute value. -/
noncomputable def step2 (ω : g.Ω) : Vsp n :=
  pickMax (fun b : Bool => |Matrix.trace (g.G' ω b)|)
    (fun b => pickMax (fun k : Fin n => |g.G' ω b k k|) (fun k => colM (g.G' ω b) k))

/-- The output of the algorithm as a function of the draw. -/
noncomputable def output (ω : g.Ω) : Vsp n :=
  open Classical in if g.Pass ω then g.step1 ω else g.step2 ω

/-- The probability that the output is a nonzero vector nearly orthogonal to the span of
`X(σ₀/2)`. -/
noncomputable def nearOrthProb : ℝ :=
  open Classical in ∑ ω, if NearOrth n g.seg.spanX (g.output ω) then g.wt ω else 0

/-- The draws for which the three medians of means are within `3 ε` of their means: the first
within `ε₂ = θ₀ / (8000 n²)` of `(Θ, W)`, the other two within `ϖ / (100 n²)` of `G_b` in the
Frobenius norm. -/
def Good (ω : g.Ω) : Prop :=
  |g.Θ' ω - g.seg.Θ| ≤ U11F.eps2 g.θ0 n ∧ U11G.frob (g.W' ω - g.seg.W) ≤ U11F.eps2 g.θ0 n ∧
    ∀ b, frobM (g.G' ω b - g.Gm b) ≤ g.ϖ / (100 * (n : ℝ) ^ 2)

end NearOrthModel

end U11N4
