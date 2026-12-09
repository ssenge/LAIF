import PlanRegret.Bound

/-!
# Linear latent model with quadratic plan cost

The true trajectory under a plan `u` is `c + G u` and the model's is `ĉ + Ĝ u` (with `G`, `Ĝ` continuous linear
maps between Hilbert spaces and the goal folded into `c`, `ĉ`). The plan costs are `J u = ‖c + G u‖² + λ‖u‖²` and
`Ĵ u = ‖ĉ + Ĝ u‖² + λ‖u‖²`, with gradients `2 (G† (c + G u) + λ u)`. The cost-gap gradient at `u⋆` equals
`2 (Ĝ† e + (Ĝ - G)† r⋆)` with `e` the model's trajectory error under `u⋆` and `r⋆ = c + G u⋆`, and the two-sided
regret bound holds with constants `2λ` and `2 (λ + ‖G‖²)`.
-/

namespace PlanRegret

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Quadratic plan cost `‖c + G u‖² + λ‖u‖²`. -/
def qcost (c : F) (G : E →L[ℝ] F) (lam : ℝ) (u : E) : ℝ := ‖c + G u‖ ^ 2 + lam * ‖u‖ ^ 2

/-- Its gradient `2 (G† (c + G u) + λ u)`. -/
noncomputable def qgrad (c : F) (G : E →L[ℝ] F) (lam : ℝ) (u : E) : E := (2 : ℝ) • (adjoint G (c + G u) + lam • u)

/-- Exact second-order expansion of the quadratic cost. -/
theorem qcost_expand (c : F) (G : E →L[ℝ] F) (lam : ℝ) (u v : E) :
    qcost c G lam v = qcost c G lam u + inner ℝ (qgrad c G lam u) (v - u) + ‖G (v - u)‖ ^ 2
      + lam * ‖v - u‖ ^ 2 := by
  have hv : c + G v = (c + G u) + G (v - u) := by rw [map_sub]; abel
  have hv' : v = u + (v - u) := by abel
  unfold qcost qgrad
  rw [hv, norm_add_sq_real, hv', norm_add_sq_real (u) (v - u)]
  simp only [add_sub_cancel_left, real_inner_smul_left, inner_add_left, adjoint_inner_left]
  ring

theorem qcost_lower (c : F) (G : E →L[ℝ] F) {lam : ℝ} (u v : E) :
    qcost c G lam u + inner ℝ (qgrad c G lam u) (v - u) + (2 * lam) / 2 * ‖v - u‖ ^ 2 ≤ qcost c G lam v := by
  rw [qcost_expand c G lam u v]
  nlinarith [sq_nonneg ‖G (v - u)‖]

theorem qcost_upper (c : F) (G : E →L[ℝ] F) {lam : ℝ} (u v : E) :
    qcost c G lam v ≤ qcost c G lam u + inner ℝ (qgrad c G lam u) (v - u)
      + (2 * (lam + ‖G‖ ^ 2)) / 2 * ‖v - u‖ ^ 2 := by
  rw [qcost_expand c G lam u v]
  have h1 : ‖G (v - u)‖ ≤ ‖G‖ * ‖v - u‖ := G.le_opNorm _
  have h2 : ‖G (v - u)‖ ^ 2 ≤ (‖G‖ * ‖v - u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

theorem qgrad_sub (c : F) (G : E →L[ℝ] F) (lam : ℝ) (x y : E) :
    qgrad c G lam x - qgrad c G lam y = (2 : ℝ) • (adjoint G (G (x - y)) + lam • (x - y)) := by
  unfold qgrad
  rw [← smul_sub]
  congr 1
  simp only [map_add, map_sub, smul_sub]
  abel

theorem qgrad_mono (c : F) (G : E →L[ℝ] F) {lam : ℝ} (x y : E) :
    (2 * lam) * ‖x - y‖ ^ 2 ≤ inner ℝ (qgrad c G lam x - qgrad c G lam y) (x - y) := by
  rw [qgrad_sub, real_inner_smul_left, inner_add_left, adjoint_inner_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖G (x - y)‖]

theorem qgrad_lip (c : F) (G : E →L[ℝ] F) {lam : ℝ} (hlam : 0 ≤ lam) (x y : E) :
    ‖qgrad c G lam x - qgrad c G lam y‖ ≤ (2 * (lam + ‖G‖ ^ 2)) * ‖x - y‖ := by
  rw [qgrad_sub, norm_smul]
  have hA : ‖adjoint G (G (x - y))‖ ≤ ‖G‖ ^ 2 * ‖x - y‖ := by
    calc ‖adjoint G (G (x - y))‖ ≤ ‖adjoint G‖ * ‖G (x - y)‖ := (adjoint G).le_opNorm _
      _ = ‖G‖ * ‖G (x - y)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖G‖ * (‖G‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _)
      _ = ‖G‖ ^ 2 * ‖x - y‖ := by ring
  have hB : ‖lam • (x - y)‖ = lam * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
  have := norm_add_le (adjoint G (G (x - y))) (lam • (x - y))
  rw [Real.norm_two]
  nlinarith

/-- The cost-gap gradient at `u⋆` in terms of the on-plan trajectory error `e` and the residual `r⋆`. -/
theorem gap_grad (c ĉ : F) (G Ĝ : E →L[ℝ] F) (lam : ℝ) (us : E) :
    qgrad ĉ Ĝ lam us - qgrad c G lam us =
      (2 : ℝ) • (adjoint Ĝ ((ĉ - c) + (Ĝ - G) us) + adjoint (Ĝ - G) (c + G us)) := by
  unfold qgrad
  rw [← smul_sub]
  congr 1
  rw [map_sub adjoint Ĝ G, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  simp only [map_add, map_sub]
  abel

/-- Regret bound for the linear latent model: with `u⋆` and `û` the stationary plans of the true and model costs,
`λ/(4 (λ + ‖Ĝ‖²)²) ‖d‖² ≤ J û - J u⋆ ≤ (λ + ‖G‖²)/(4 λ²) ‖d‖²`, `d = 2 (Ĝ† e + (Ĝ - G)† r⋆)`. -/
theorem linear_regret_bounds (c ĉ : F) (G Ĝ : E →L[ℝ] F) {lam : ℝ} (hlam : 0 < lam) (us uh : E)
    (hopt : qgrad c G lam us = 0) (hopth : qgrad ĉ Ĝ lam uh = 0) :
    let d := (2 : ℝ) • (adjoint Ĝ ((ĉ - c) + (Ĝ - G) us) + adjoint (Ĝ - G) (c + G us))
    lam / (4 * (lam + ‖Ĝ‖ ^ 2) ^ 2) * ‖d‖ ^ 2 ≤ qcost c G lam uh - qcost c G lam us ∧
      qcost c G lam uh - qcost c G lam us ≤ (lam + ‖G‖ ^ 2) / (4 * lam ^ 2) * ‖d‖ ^ 2 := by
  intro d
  have hb := regret_bounds (qcost c G lam) (qgrad c G lam) (qgrad ĉ Ĝ lam) us uh
    (μ := 2 * lam) (L := 2 * (lam + ‖G‖ ^ 2)) (μh := 2 * lam) (Lh := 2 * (lam + ‖Ĝ‖ ^ 2))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun v => qcost_lower c G us v) (fun v => qcost_upper c G us v) hopt
    (fun x y => qgrad_mono ĉ Ĝ x y) (fun x y => qgrad_lip ĉ Ĝ hlam.le x y) hopth
  rw [gap_grad] at hb
  obtain ⟨h1, h2⟩ := hb
  constructor
  · convert h1 using 2; field_simp; ring
  · convert h2 using 2; field_simp; ring

/-- Non-vacuity: on `ℝ` with `G = id`, `Ĝ = 2 id`, `c = -1`, `ĉ = -1`, `λ = 1`, the stationary plans are
`u⋆ = 1/2` and `û = 2/5`, the regret `1/50` is positive and the gap gradient `d` is nonzero. -/
theorem linear_regret_content :
    let G : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let Ĝ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    qgrad (-1) G 1 (1 / 2) = 0 ∧ qgrad (-1) Ĝ 1 (2 / 5) = 0 ∧
      qcost (-1) G 1 (2 / 5) - qcost (-1) G 1 (1 / 2) = 1 / 50 ∧
      (2 : ℝ) • (adjoint Ĝ ((-1 - -1) + (Ĝ - G) (1 / 2)) + adjoint (Ĝ - G) (-1 + G (1 / 2))) ≠ 0 := by
  intro G Ĝ
  have hG : adjoint G = G := by
    ext; simp [G, ContinuousLinearMap.adjoint_id]
  have hĜ : adjoint Ĝ = Ĝ := by
    simp [Ĝ, map_smul, ContinuousLinearMap.adjoint_id]
  have hD : adjoint (Ĝ - G) = Ĝ - G := by rw [map_sub, hG, hĜ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qgrad, hG]; simp [G]; norm_num
  · simp only [qgrad, hĜ]; simp [Ĝ]; norm_num
  · simp only [qcost]; simp [G, Real.norm_eq_abs, sq_abs]; norm_num
  · rw [hĜ, hD]; simp [G, Ĝ]; norm_num

end PlanRegret
