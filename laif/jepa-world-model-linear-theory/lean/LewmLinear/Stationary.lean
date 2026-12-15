import LewmLinear.Control

/-!
# Theorem 5: action-blind latents are stationary

* `zero_grad_blind`: a function of the covariances `C_h` with zero derivative at `0` has zero derivative along any
  differentiable family of encoders at a parameter where all `C_h` vanish.
* `rotation_objective`: the scalar objective along the rotation of a static column towards one mode, and the
  local-minimum statement.
* `unsquared_not_min`: for the unsquared norm the scalar objective is negative for small `s > 0`.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology

namespace LewmLinear

/-- If `φ` has zero derivative at `0`, `C` is differentiable at `θ₀` and
`C θ₀ = 0`, then `φ ∘ C` has zero derivative at `θ₀`. -/
theorem zero_grad_blind {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → ℝ} {C : E → F} {θ₀ : E}
    (hφ : HasFDerivAt φ (0 : F →L[ℝ] ℝ) 0) (hC : DifferentiableAt ℝ C θ₀) (h0 : C θ₀ = 0) :
    HasFDerivAt (φ ∘ C) (0 : E →L[ℝ] ℝ) θ₀ := by
  have hφ' : HasFDerivAt φ (0 : F →L[ℝ] ℝ) (C θ₀) := by rw [h0]; exact hφ
  have := hφ'.comp θ₀ hC.hasFDerivAt
  simpa using this

section MatrixForm

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-- For `φ` on the space of covariance sequences `(C_h)_{h<H}` of matrices with zero derivative at
`0`, and a parametrization `C : ℝⁿ → (Fin H → Matrix k m ℝ)` differentiable at `θ₀` with `C θ₀ = 0`, the composite
has zero derivative at `θ₀`. -/
theorem zero_grad_blind_matrix {k m : Type*} [Fintype k] [Fintype m] {H n : ℕ}
    {φ : (Fin H → Matrix k m ℝ) → ℝ} {C : EuclideanSpace ℝ (Fin n) → (Fin H → Matrix k m ℝ)}
    {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hφ : HasFDerivAt φ (0 : (Fin H → Matrix k m ℝ) →L[ℝ] ℝ) 0) (hC : DifferentiableAt ℝ C θ₀)
    (h0 : C θ₀ = 0) : HasFDerivAt (φ ∘ C) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) θ₀ :=
  zero_grad_blind hφ hC h0

/-- **Non-vacuity of `zero_grad_blind_matrix`.** For `H = 1` and `1 × 1` matrices: `φ(C) = (C₀₀)²` has zero
derivative at `0`, `C θ = θ₀` is linear with `C 0 = 0`, and `φ ∘ C` has zero derivative at `0`. -/
theorem zero_grad_blind_nonvacuous :
    ∃ (φ : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) → ℝ) (C : EuclideanSpace ℝ (Fin 1) → (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)),
      HasFDerivAt φ (0 : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ) 0 ∧ DifferentiableAt ℝ C 0 ∧ C 0 = 0 ∧
      (∀ θ, φ (C θ) = (θ 0) ^ 2) ∧ HasFDerivAt (φ ∘ C) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
  let ℓ0 : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0 0 0
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  let ℓ : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ0
  let C0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) :=
    { toFun := fun θ _ => !![θ 0]
      map_add' := fun x y => by ext i j k; simp
      map_smul' := fun c x => by ext i j k; simp }
  let C : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) := LinearMap.toContinuousLinearMap C0
  have hφ : HasFDerivAt (fun x => (ℓ x) ^ 2) (0 : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) →L[ℝ] ℝ) 0 := by
    have := (ℓ.hasFDerivAt (x := 0)).pow 2
    have h0 : ((2 • (ℓ 0) ^ (2 - 1) : ℝ)) = 0 := by simp
    rw [h0] at this
    exact this.congr_fderiv (by exact zero_smul ℝ ℓ)
  have hC0 : C 0 = 0 := map_zero C
  refine ⟨fun x => (ℓ x) ^ 2, C, hφ, C.differentiableAt, hC0, ?_, zero_grad_blind hφ C.differentiableAt hC0⟩
  intro θ
  have : ℓ (C θ) = θ 0 := rfl
  show (ℓ (C θ)) ^ 2 = _
  rw [this]

end MatrixForm

/-! ### The rotation of a static column towards a mode -/

/-- The diagonal entry `M = cos² ε + α sin² ε` of the latent transition for the column `cos ε v + sin ε eᵢ`. -/
noncomputable def Mrot (α ε : ℝ) : ℝ := Real.cos ε ^ 2 + α * Real.sin ε ^ 2

/-- The prediction loss `1 - M² - (sin ε · b)²` of that column. -/
noncomputable def Lrot (α b ε : ℝ) : ℝ := 1 - Mrot α ε ^ 2 - (Real.sin ε * b) ^ 2

/-- The action-covariance term `w sin² ε` of that column. -/
noncomputable def Trot (w ε : ℝ) : ℝ := w * Real.sin ε ^ 2

/-- The scalar objective `c s - r s²`. -/
def objS (c r s : ℝ) : ℝ := c * s - r * s ^ 2

lemma quad_pos {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → 0 < objS c r s := by
  refine ⟨c / (r + 1), by positivity, fun s hs hsδ => ?_⟩
  have h1 : s * (r + 1) < c := by rwa [lt_div_iff₀ (by positivity)] at hsδ
  unfold objS
  nlinarith [mul_pos hs hs, mul_nonneg hr hs.le]

/-- With `s = sin² ε` and `α² + b² + q = 1`: `L - μ T_H = 2(1-α)s - (1-α)²s² - b²s - μ w s`,
`2(1-α) - b² = q + (1-α)²`, so `L - μ T_H = (q + (1-α)² - μ w) s - (1-α)² s²`. If `w > 0` and
`μ < (q + (1-α)²)/w`, then `s ↦ (q + (1-α)² - μ w) s - (1-α)² s²` has a strict local minimum at `s = 0` on `s ≥ 0`. -/
theorem rotation_objective {α b q w μ : ℝ} (h : α ^ 2 + b ^ 2 + q = 1) (ε : ℝ) :
    Lrot α b ε - μ * Trot w ε =
      2 * (1 - α) * Real.sin ε ^ 2 - (1 - α) ^ 2 * (Real.sin ε ^ 2) ^ 2 - b ^ 2 * Real.sin ε ^ 2 -
        μ * w * Real.sin ε ^ 2 ∧
    2 * (1 - α) - b ^ 2 = q + (1 - α) ^ 2 ∧
    Lrot α b ε - μ * Trot w ε = objS (q + (1 - α) ^ 2 - μ * w) ((1 - α) ^ 2) (Real.sin ε ^ 2) ∧
    (0 < w → μ < (q + (1 - α) ^ 2) / w →
      (∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
        objS (q + (1 - α) ^ 2 - μ * w) ((1 - α) ^ 2) 0 < objS (q + (1 - α) ^ 2 - μ * w) ((1 - α) ^ 2) s) ∧
      IsLocalMinOn (objS (q + (1 - α) ^ 2 - μ * w) ((1 - α) ^ 2)) (Set.Ici 0) 0) := by
  have hc : Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 := by linarith [Real.sin_sq_add_cos_sq ε]
  have hM : Mrot α ε = 1 - (1 - α) * Real.sin ε ^ 2 := by unfold Mrot; rw [hc]; ring
  have hL : Lrot α b ε - μ * Trot w ε =
      2 * (1 - α) * Real.sin ε ^ 2 - (1 - α) ^ 2 * (Real.sin ε ^ 2) ^ 2 - b ^ 2 * Real.sin ε ^ 2 -
        μ * w * Real.sin ε ^ 2 := by
    unfold Lrot Trot; rw [hM]; ring
  have hq : 2 * (1 - α) - b ^ 2 = q + (1 - α) ^ 2 := by nlinarith
  refine ⟨hL, hq, ?_, fun hw hμ => ?_⟩
  · rw [hL]; unfold objS
    have : b ^ 2 = 2 * (1 - α) - (q + (1 - α) ^ 2) := by linarith
    rw [this]; ring
  · have hc0 : 0 < q + (1 - α) ^ 2 - μ * w := by
      rw [lt_div_iff₀ hw] at hμ; linarith
    obtain ⟨δ, hδ, hpos⟩ := quad_pos hc0 (sq_nonneg (1 - α))
    refine ⟨⟨δ, hδ, fun s hs hsδ => ?_⟩, ?_⟩
    · have := hpos s hs hsδ
      simpa [objS] using this
    · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun s hsδ hs => ?_⟩
      have hs0 : 0 ≤ s := hs
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0]
      · have := hpos s h0 (by simpa [abs_of_pos h0] using hsδ)
        simp only [objS] at this ⊢
        linarith

/-- **Non-vacuity of `rotation_objective`.** For `α = b = q = 1/2` (`α² + b² + q = 1`), `w = 5/16` and `μ = 1`
(below the threshold `12/5`) the origin is a strict local minimum, while for `μ = 3` (above it) the objective is
negative for every `s > 0`. -/
theorem rotation_objective_nonvacuous :
    (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + 1 / 2 = 1 ∧ (1 : ℝ) < (1 / 2 + (1 - 1 / 2) ^ 2) / (5 / 16) ∧
    (∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
        objS (1 / 2 + (1 - 1 / 2) ^ 2 - 1 * (5 / 16)) ((1 - 1 / 2) ^ 2) 0 <
          objS (1 / 2 + (1 - 1 / 2) ^ 2 - 1 * (5 / 16)) ((1 - 1 / 2) ^ 2) s) ∧
    (∀ s : ℝ, 0 < s → objS (1 / 2 + (1 - 1 / 2) ^ 2 - 3 * (5 / 16)) ((1 - 1 / 2) ^ 2) s < 0) := by
  have h := rotation_objective (α := 1 / 2) (b := 1 / 2) (q := 1 / 2) (w := 5 / 16) (μ := 1) (by norm_num) 0
  refine ⟨by norm_num, by norm_num, (h.2.2.2 (by norm_num) (by norm_num)).1, fun s hs => ?_⟩
  unfold objS; nlinarith [mul_pos hs hs]

/-! ### The unsquared norm -/

/-- The scalar objective of the unsquared form: `f(s) = c s - r s² - μ S √s`. -/
noncomputable def objU (c r μ S s : ℝ) : ℝ := c * s - r * s ^ 2 - μ * S * Real.sqrt s

/-- For `c = q + (1-α)² ≥ 0`, `r = (1-α)² ≥ 0` and `μ, S > 0`, `f(s) = c s - r s² - μ S √s` is negative
for all small `s > 0`, although `f(0) = 0`; hence every minimizer of `f` on `[0, 1]` (which exists) is positive. -/
theorem unsquared_not_min {c r μ S : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hμ : 0 < μ) (hS : 0 < S) :
    objU c r μ S 0 = 0 ∧
    (∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → objU c r μ S s < objU c r μ S 0) ∧
    (∃ s ∈ Set.Icc (0 : ℝ) 1, IsMinOn (objU c r μ S) (Set.Icc 0 1) s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, IsMinOn (objU c r μ S) (Set.Icc 0 1) s → 0 < s) := by
  have h0 : objU c r μ S 0 = 0 := by simp [objU]
  have hneg : ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → objU c r μ S s < 0 := by
    refine ⟨(μ * S / (c + 1)) ^ 2, by positivity, fun s hs hsδ => ?_⟩
    have hsq : Real.sqrt s < μ * S / (c + 1) := by
      rw [Real.sqrt_lt' (by positivity)]; exact hsδ
    have hp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    rw [lt_div_iff₀ (by positivity)] at hsq
    unfold objU
    have : c * s ≤ c * Real.sqrt s * Real.sqrt s := by rw [mul_assoc, hss]
    nlinarith [mul_nonneg hr (sq_nonneg s), mul_pos hp hp, mul_nonneg hc hp.le, mul_pos hμ hS]
  have hcont : ContinuousOn (objU c r μ S) (Set.Icc 0 1) := by
    unfold objU; fun_prop
  obtain ⟨sm, hsm, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMinOn
    ⟨0, by simp⟩ hcont
  refine ⟨h0, by simpa [h0] using hneg, ⟨sm, hsm, hmin⟩, fun s hs hms => ?_⟩
  by_contra hle
  have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
  obtain ⟨δ, hδ, hd⟩ := hneg
  have hx : min (δ / 2) 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
  have h1 := hms hx
  have h2 := hd (min (δ / 2) 1) (by positivity) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simp only [Set.mem_setOf_eq, hs0, h0] at h1
  linarith

/-- **Non-vacuity of `unsquared_not_min`.** For `α = 1/2`, `q = 1/2`, `μ = S = 1` (so `c = 3/4`, `r = 1/4`) the
value at `s = 1/100` is negative while `f(0) = 0`. -/
theorem unsquared_not_min_nonvacuous :
    objU (3 / 4) (1 / 4) 1 1 0 = 0 ∧ objU (3 / 4) (1 / 4) 1 1 (1 / 100) < 0 ∧
    ∃ s ∈ Set.Icc (0 : ℝ) 1, IsMinOn (objU (3 / 4) (1 / 4) 1 1) (Set.Icc 0 1) s := by
  obtain ⟨h0, -, hex, -⟩ := unsquared_not_min (c := 3 / 4) (r := 1 / 4) (μ := 1) (S := 1) (by norm_num)
    (by norm_num) one_pos one_pos
  refine ⟨h0, ?_, hex⟩
  have : Real.sqrt (1 / 100) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  simp only [objU, this]; norm_num

end LewmLinear
