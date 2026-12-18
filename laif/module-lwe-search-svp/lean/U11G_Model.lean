import Mathlib
import MlweConstants

/-!
# Slot segments: the model

A finite-dimensional real inner product space `E = V ⊕ R^N` of dimension `n + N`, the slot
projection `E_i` of trace 2, a family of self-adjoint maps `Γ_μ` and maps `J_μ`, `K`, together with
the functions `t_i(μ) = tr(E_i Γ_μ)`, `Θ_i = (1/h) ∫ t_i²`, `A_i` and `W_i`.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11G

/-- The coefficient space `V = R^n`. -/
abbrev VS (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The error space `R^N`. -/
abbrev RN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The space `E = V ⊕ R^N` with the orthogonal sum norm. -/
abbrev ES (n N : ℕ) := WithLp 2 (VS n × RN N)

/-- The length `h = ln(2 (2N)^{1/2})` of a slot segment. -/
def hh (N : ℕ) : ℝ := Real.log (2 * Real.sqrt (2 * N))

/-- The threshold `θ₀ = (ϖ/(2h))²`. -/
def theta0 (N : ℕ) (ϖ : ℝ) : ℝ := (ϖ / (2 * hh N)) ^ 2

/-- The trace of a linear map of `E`, as a function of a continuous linear map. -/
def trE {n N : ℕ} (T : ES n N →L[ℝ] ES n N) : ℝ := LinearMap.trace ℝ (ES n N) T.toLinearMap

/-- The Frobenius norm of a linear map `E → V`: the square root of `tr(W W^T)`. -/
def frob {n N : ℕ} (W : ES n N →L[ℝ] VS n) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ (VS n) (W ∘L ContinuousLinearMap.adjoint W).toLinearMap)

/-- A slot segment with its data: the slot projection `E_i` of `E`, the orthogonal projection `P_i`
of `V` onto the `i`-th slot, a vector `e_i` of `R^N` in the `i`-th slot plane, the offset `ū₀`,
the maps `K`, `J_μ` from `V` to `E`, the self-adjoint maps `Γ_μ` of `E`, the function
`t_i(μ) = tr(E_i Γ_μ)`, the functions `ln F(c_μ)` and `ln F₀(ς(c_μ))`, the span of `X(σ₀/2)`,
and the statement that `X` is `σ₀/2`-smooth. The fields state the facts used in step 5: the
orthogonal projections, the identity `E_i Γ E_i = (1/2) t_i E_i`, the identity for `K^T Γ (0,e_i)`,
the derivative of `ln F(c_μ)`, and continuity in `μ`. -/
structure SlotModel (n N : ℕ) where
  Ei : ES n N →L[ℝ] ES n N
  Pi : VS n →L[ℝ] VS n
  e : RN N
  u0 : VS n
  K : VS n →L[ℝ] ES n N
  J : ℝ → VS n →L[ℝ] ES n N
  Γ : ℝ → ES n N →L[ℝ] ES n N
  t : ℝ → ℝ
  lnF : ℝ → ℝ
  lnF0 : ℝ → ℝ
  spanX : Submodule ℝ (VS n)
  Smooth : Prop
  Ei_sa : IsSelfAdjoint Ei
  Ei_idem : Ei ∘L Ei = Ei
  Ei_tr : trE Ei = 2
  Pi_sa : IsSelfAdjoint Pi
  Pi_idem : Pi ∘L Pi = Pi
  Ei_e : Ei (WithLp.toLp 2 ((0 : VS n), e)) = WithLp.toLp 2 ((0 : VS n), e)
  e_norm : Real.sqrt ((N : ℝ) / 2) * ‖e‖ = 1
  Γ_sa : ∀ μ, IsSelfAdjoint (Γ μ)
  Γ_cont : ContinuousOn Γ (Icc 0 (hh N))
  J_cont : ContinuousOn J (Icc 0 (hh N))
  t_def : ∀ μ, t μ = trE (Ei ∘L Γ μ)
  EGE : ∀ μ ∈ Icc 0 (hh N), Ei ∘L Γ μ ∘L Ei = ((1 / 2 : ℝ) * t μ) • Ei
  KG : ∀ μ ∈ Icc 0 (hh N),
    ContinuousLinearMap.adjoint K (Γ μ (WithLp.toLp 2 ((0 : VS n), e))) =
      ((1 / 2 : ℝ) * t μ * Real.exp (-μ)) • Pi u0 +
        ContinuousLinearMap.adjoint (J μ) (Γ μ (WithLp.toLp 2 ((0 : VS n), e)))
  lnF_deriv : ∀ μ ∈ Icc 0 (hh N), HasDerivWithinAt lnF (t μ) (Icc 0 (hh N)) μ

namespace SlotModel

variable {n N : ℕ} (M : SlotModel n N)

/-- The vector `(0, e_i)` of `E`. -/
def e0 : ES n N := WithLp.toLp 2 ((0 : VS n), M.e)

/-- `Θ_i = (1/h) ∫_0^h t_i(μ)² dμ`. -/
def Θ : ℝ := (1 / hh N) * ∫ μ in (0 : ℝ)..hh N, M.t μ ^ 2

/-- `A_i = (1/h) ∫_0^h t_i(μ) e^μ K^T Γ_μ (0, e_i) dμ`. -/
def A : VS n :=
  (1 / hh N) • ∫ μ in (0 : ℝ)..hh N,
    (M.t μ * Real.exp μ) • ContinuousLinearMap.adjoint M.K (M.Γ μ M.e0)

/-- `W_i = (1/h) ∫_0^h t_i(μ) e^μ J_μ^T Γ_μ dμ`. -/
def W : ES n N →L[ℝ] VS n :=
  (1 / hh N) • ∫ μ in (0 : ℝ)..hh N,
    (M.t μ * Real.exp μ) • (ContinuousLinearMap.adjoint (M.J μ) ∘L M.Γ μ)

/-- The slot norm `|x|_i = (N/2)^{1/2} ‖P_i x‖`. -/
def slotNorm (x : VS n) : ℝ := Real.sqrt ((N : ℝ) / 2) * ‖M.Pi x‖

/-- The slot segment is decodable: `Θ_i ≥ 0.4 θ₀` and `|(2/Θ_i) A_i - P_i ū₀|_i ≤ 1/8`. -/
def Decodable (ϖ : ℝ) : Prop :=
  0.4 * theta0 N ϖ ≤ M.Θ ∧ M.slotNorm ((2 / M.Θ) • M.A - M.Pi M.u0) ≤ 1 / 8

/-- Slot version of [1, Proposition 20.9(b)] with `c̄ ≤ √2`, `κ = 1`: for `w` in `span X(σ₀/2)`,
`‖Γ(c_μ) J_μ w‖ ≤ 21 m' ε' √2 ‖w‖` for all `μ` in `[0, h]`. -/
def Prop209b (m' ε' : ℝ) : Prop :=
  ∀ μ ∈ Icc 0 (hh N), ∀ w ∈ M.spanX, ‖M.Γ μ (M.J μ w)‖ ≤ 21 * m' * ε' * Real.sqrt 2 * ‖w‖

/-- Slot version of [1, Proposition 20.9(c)]: if `X` is `σ₀/2`-smooth, then
`|ln F(c_μ) - ln F₀(ς(c_μ))| ≤ 3 m' ε'` for all `μ` in `[0, h]`. -/
def Prop209c (m' ε' : ℝ) : Prop :=
  M.Smooth → ∀ μ ∈ Icc 0 (hh N), |M.lnF μ - M.lnF0 μ| ≤ 3 * m' * ε'

end SlotModel
end U11G
