import Mathlib
import U12L7_Places
open Finset Module TensorProduct

/-!
# Lemma 7 (descent of forms), the form at a real place and the bounds

`E = ℝ ⊗_{F'} M` is the real extension of `M` at the place `σ'` of `F'`, `Θ` the action of `θ`, `T'_ℝ`
the real extension of `T'`.  The form of `T` at the place `v` above `σ'` is
`T_v(x,y) = d² Σ_{j,l} σ_v(b_j) σ_v(b_l) T'_ℝ(Θ^j x, Θ^l y)`; on the part `M_v` it equals `d² T'_ℝ`.
-/

namespace U12L7

section RealForms
variable {F' F : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]
variable {σ' : F' →+* ℝ} (P : Places (F' := F') (F := F) σ') (pb : PowerBasis F' F) {b : Fin pb.dim → F}
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The form of `T` at the place `v`: the image of `T` under `σ_v`, on `E`. -/
noncomputable def placeForm (b : Fin pb.dim → F) (d : ℝ) (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Θ : E →ₗ[ℝ] E)
    (v : P.ι) (x y : E) : ℝ :=
  d ^ 2 * ∑ j : Fin pb.dim, ∑ l : Fin pb.dim,
    P.ev v (b j) * P.ev v (b l) * Bℝ ((Θ ^ (j : ℕ)) x) ((Θ ^ (l : ℕ)) y)

/-- The metric `h'_{σ'}(x,y) = (1/r') Σ_w h_w(x_w, y_w)` on `E`, from metrics `h_w`. -/
noncomputable def avgMetric (b : Fin pb.dim → F) (Θ : E →ₗ[ℝ] E) (h : P.ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (x y : E) : ℝ :=
  (1 / (pb.dim : ℝ)) * ∑ w, h w (proj P pb b Θ w x) (proj P pb b Θ w y)

variable [DecidableEq P.ι]

/-- **Lemma 7: `T_v = d² T'_{σ'}` on `M_v`.** -/
theorem placeForm_part (hb : IsDualBasis pb b) (d : ℝ) (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Θ : E →ₗ[ℝ] E)
    (v : P.ι) {x y : E} (hx : x ∈ part P pb Θ v) (hy : y ∈ part P pb Θ v) :
    placeForm P pb b d Bℝ Θ v x y = d ^ 2 * Bℝ x y := by
  unfold placeForm
  rw [place_formula P pb Bℝ Θ v x y, proj_part P pb hb hx, proj_part P pb hb hy]
  simp

/-- On `M_v`, `h'_{σ'} = (1/r') h_v`. -/
theorem avgMetric_part (hb : IsDualBasis pb b) (Θ : E →ₗ[ℝ] E) (h : P.ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (v : P.ι) {x : E} (hx : x ∈ part P pb Θ v) :
    avgMetric P pb b Θ h x x = (1 / (pb.dim : ℝ)) * h v x x := by
  unfold avgMetric
  congr 1
  rw [Finset.sum_eq_single v]
  · rw [proj_part P pb hb hx]; simp
  · intro w _ hw
    rw [proj_part P pb hb hx]
    simp [hw]
  · simp

/-- **Lemma 7, bounds.** If `c₁ h' ≤ T' ≤ c₂ h'` at `x ∈ M_v` then
`(d² c₁ / r') h_v ≤ T_v ≤ (d² c₂ / r') h_v` there. -/
theorem lemma7_bounds_place (hb : IsDualBasis pb b) (d c₁ c₂ : ℝ) (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (Θ : E →ₗ[ℝ] E) (h : P.ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : P.ι) {x : E} (hx : x ∈ part P pb Θ v)
    (h1 : c₁ * avgMetric P pb b Θ h x x ≤ Bℝ x x) (h2 : Bℝ x x ≤ c₂ * avgMetric P pb b Θ h x x) :
    d ^ 2 * c₁ / pb.dim * h v x x ≤ placeForm P pb b d Bℝ Θ v x x ∧
      placeForm P pb b d Bℝ Θ v x x ≤ d ^ 2 * c₂ / pb.dim * h v x x := by
  rw [placeForm_part P pb hb d Bℝ Θ v hx hx]
  rw [avgMetric_part P pb hb Θ h v hx] at h1 h2
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  have e1 : d ^ 2 * c₁ / pb.dim * h v x x = d ^ 2 * (c₁ * ((1 / (pb.dim : ℝ)) * h v x x)) := by ring
  have e2 : d ^ 2 * c₂ / pb.dim * h v x x = d ^ 2 * (c₂ * ((1 / (pb.dim : ℝ)) * h v x x)) := by ring
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hd⟩

end RealForms
end U12L7
