import U11H3_Slot
import U11H3_Norm

/-!
# Gaussian mass of the fibres of the sample space

For a lattice `X` with basis `b` in `V`, a width `σ > 0`, slot data and noise widths `χ`, the
points of the experiment over a given pair are `(0, y) + J p` for `p` in a coset of `σ^{-1} X`.
By the splitting of the squared norm, their Gaussian mass is the slot Gaussian
`exp(-π ∑ y_j²/(1+m_j))` times the Gaussian mass of a coset of the lattice with basis
`σ^{-1} J b_i`. The coset mass lies in `det^{-1} · [1 - ε', 1 + ε']` when that lattice is
`1`-smooth.
-/

open scoped RealInnerProductSpace ENNReal
open Real

namespace U11H3

variable {n N : ℕ}

/-- The basis `σ^{-1} J b_i` of the lattice `σ^{-1} J X` in `E`. -/
noncomputable def scaledBasis (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) : Fin n → Esp n N :=
  fun i => σ⁻¹ • D.J (b i)

/-- The map `p ↦ σ^{-1} J p`. -/
noncomputable def scaledJ (D : SlotData n N) (σ : ℝ) : Vn n →ₗ[ℝ] Esp n N :=
  σ⁻¹ • D.J

theorem J_injective (D : SlotData n N) : Function.Injective D.J := by
  intro p q h
  ext i
  have := congrArg (fun v : Esp n N => v (Sum.inl i)) h
  simpa [SlotData.J] using this

theorem scaledJ_injective (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ) :
    Function.Injective (scaledJ D σ) := by
  intro p q h
  apply J_injective D
  have : σ⁻¹ • D.J p = σ⁻¹ • D.J q := h
  exact smul_right_injective _ (inv_ne_zero hσ.ne') this

theorem scaledBasis_li (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ) {b : Fin n → Vn n}
    (hb : LinearIndependent ℝ b) : LinearIndependent ℝ (scaledBasis D σ b) := by
  have := hb.map' (scaledJ D σ) (LinearMap.ker_eq_bot.2 (scaledJ_injective D hσ))
  exact this

theorem latPt_scaled (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) (z : Fin n → ℤ) :
    D.J (σ⁻¹ • latPt b z) = latPt (scaledBasis D σ b) z := by
  simp only [latPt, scaledBasis, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

/-- The basis vectors lie in the lattice with basis `scaledBasis`. -/
theorem scaledBasis_mem (D : SlotData n N) (σ : ℝ) (b : Fin n → Vn n) (i : Fin n) :
    ∃ z : Fin n → ℤ, scaledJ D σ (b i) = latPt (scaledBasis D σ b) z := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [latPt, scaledBasis, scaledJ]

/-- A full-rank family spans the whole space. -/
theorem span_top {b : Fin n → Vn n} (hb : LinearIndependent ℝ b) :
    Submodule.span ℝ (Set.range b) = ⊤ := by
  apply hb.span_eq_top_of_card_eq_finrank'
  simp

/-- The real span of `σ^{-1} J b_i` is the range of `J`. -/
theorem mem_span_scaledBasis (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ) {b : Fin n → Vn n}
    (hb : LinearIndependent ℝ b) (w : Vn n) :
    D.J w ∈ Submodule.span ℝ (Set.range (scaledBasis D σ b)) := by
  have h1 : Submodule.span ℝ (Set.range (scaledBasis D σ b)) =
      (Submodule.span ℝ (Set.range b)).map (scaledJ D σ) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [h1, span_top hb]
  refine ⟨σ • w, trivial, ?_⟩
  simp [scaledJ, smul_smul, mul_inv_cancel₀ hσ.ne']

end U11H3
