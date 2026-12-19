import Mathlib

/-!
# Nearly orthogonal vector from a segment: vocabulary and named hypotheses

Matrices of size `n × n`, their columns and Frobenius norm, the notion of a nearly orthogonal
vector, and the statements about the three medians of means and about the parameter triples of
the second step that enter as named hypotheses.
-/

open Finset

namespace U11N4

/-! ### Vocabulary -/

/-- The ambient space `R^n` with the Euclidean norm. -/
abbrev Vsp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The `k`-th column of a matrix, as a vector of `R^n`. -/
noncomputable def colM {n : ℕ} (G : Mat n) (k : Fin n) : Vsp n :=
  WithLp.toLp 2 (fun i => G i k)

/-- The row vector `w^T G` of a vector `w`, as a vector of `R^n`. -/
noncomputable def vecM {n : ℕ} (G : Mat n) (w : Vsp n) : Vsp n :=
  WithLp.toLp 2 (fun k => ∑ i, w i * G i k)

/-- The Frobenius norm of an `n × n` matrix. -/
noncomputable def frobM {n : ℕ} (G : Mat n) : ℝ :=
  Real.sqrt (∑ i, ∑ k, G i k ^ 2)

/-- A vector `a` of `R^n` is nearly orthogonal to the subspace `S`: it is nonzero and
`|⟨a, y⟩| ≤ ‖a‖ ‖y‖ / (8 n)` for all `y` in `S`. -/
def NearOrth (n : ℕ) (S : Submodule ℝ (Vsp n)) (a : Vsp n) : Prop :=
  a ≠ 0 ∧ ∀ y ∈ S, |inner ℝ a y| ≤ ‖a‖ / (8 * n) * ‖y‖

/-- The width conditions of the second step: the segment width `σ₀` is at least `ρ` and the width
`σ⁺` is at least the threshold `σmin`. -/
def WidthOK (ρ σmin σ0 σplus : ℝ) : Prop := ρ ≤ σ0 ∧ σmin ≤ σplus

/-! ### The event on the three medians of means -/

/-- The three medians of means are within `3 ε` of their means, with total weight of the bad draws
at most `ε₀`: the weight, over the finite space of draws with weights `wt`, of the draws outside
the event `Good` is at most `ε₀`. -/
noncomputable def I_NearMoM {Ω : Type} [Fintype Ω] (wt : Ω → ℝ) (Good : Ω → Prop) (ε0 : ℝ) : Prop :=
  open Classical in ∑ ω, (if Good ω then 0 else wt ω) ≤ ε0

/-! ### Properties of the parameter triples of the second step -/

/-- The trace of the mean matrix of the second step. The derivative of `ln F(e^λ σ, ū, χ)` at
`λ = 0` is `tr(J^T Γ(c) K)` (Proposition 20.9(a): "The derivative of ln F (eµ σ, ū, eµ χ) at µ = 0
is tr Γ (c), and that of ln F (eλ σ, ū, χ) at λ = 0 is tr(J^T Γ (c)K)"). Integrating along
`λ ∈ [0, h_μ]`, for `μ` in `{μ₀, h}`, the trace of the mean `G_μ = ∫₀^{h_μ} J^T Γ K dλ` is the
increase of `ln F` from the triple `c_μ` to the triple with `λ = h_μ`: `tr G_μ = lnFend μ - lnF(c_μ)`.
The widths enter as the condition `WidthOK`. -/
def I_Prop209a {n : ℕ} (wok : Prop) (G : Bool → Mat n) (lnFend lnFstart : Bool → ℝ) : Prop :=
  wok → ∀ b, Matrix.trace (G b) = lnFend b - lnFstart b

/-- Proposition 20.9(c): "Large widths. If ε′ ≤ 1/3, and X is s-smooth for some s ≤ σ/cū, then
|ln F (c) − ln F0 (ς)| ≤ 3mε′." Applied to the triple with `λ = h_μ`, whose width is at least `σ⁺`,
for a smooth lattice: `|lnFend μ - ln F₀(ς_μ)| ≤ 3 m' ε'`. -/
def I_Prop209c (wok : Prop) (m' ε' : ℝ) (lnFend lnF0 : Bool → ℝ) : Prop :=
  wok → ∀ b : Bool, |lnFend b - lnF0 b| ≤ 3 * m' * ε'

/-- Proposition 20.9(b) integrated along `λ`: "Hence ∥w^T G_µ∥ ≤ ∫ ∥Γ Jw∥ dλ ≤ 30 mε′ for both
values of µ", for `w` in the span `S` of the nearly orthogonal span `X(σ₀/2)`. -/
def I_Prop209b {n : ℕ} (wok : Prop) (S : Submodule ℝ (Vsp n)) (m' ε' : ℝ) (G : Bool → Mat n) :
    Prop :=
  wok → ∀ b : Bool, ∀ w ∈ S, ‖vecM (G b) w‖ ≤ 30 * m' * ε' * ‖w‖

end U11N4
