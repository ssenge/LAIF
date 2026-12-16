import Mathlib
import CycB
import U12L7_Ground
open Finset Module TensorProduct

/-!
# Lemma 7 (descent of forms)

Let `F' ⊆ F` be fields of characteristic zero, `F` finite over `F'`, `r' = [F : F']`, `θ` a generator of `F`
over `F'` with power basis `1, θ, ..., θ^{r'-1}`, `O' ⊆ F'` and `O ⊆ F` the rings of integers with
`O = ⊕_i O' θ^i`, `d` such that `F` embeds in `Q(ζ_d)`, and `b_0, ..., b_{r'-1}` the basis of `F` dual to
`1, θ, ..., θ^{r'-1}` for `Tr_{F/F'}`.  Let `T'` be a symmetric `F'`-bilinear form on `M` (an `F`-vector
space), integral on an `O`-stable set `Λ ⊆ M`.  Then
`T(x,y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l`

* is a symmetric `F`-bilinear form on `M`, with values in `O` on `Λ`;
* at every real place `v` of `F` above a real place `σ'` of `F'`: `σ_v(T(x,y)) = d² T'_ℝ(x_v, y_v)` and
  `T_v = d² T'_ℝ` on the part `M_v`;
* if `c₁ h' ≤ T' ≤ c₂ h'` with `h'_{σ'} = (1/r') Σ_w h_w ∘ proj_w`, then
  `(d² c₁ / r') h_v ≤ T_v ≤ (d² c₂ / r') h_v` on `M_v`.

The cited result `CycB.DualTimesConductorIntegral O d` (the different of `Q(ζ_d)` divides `d`, giving
`d D_{F/Q}^{-1} ⊆ O`) is a named hypothesis.
-/

namespace U12L7

section Main
variable {F' F M : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]
  [Algebra ℚ F'] [Algebra ℚ F] [IsScalarTower ℚ F' F] [FiniteDimensional ℚ F']
  [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F' F M]

/-- Traces to `ℚ` of integers of `F'` are integers. -/
lemma trace_mem_int (O' : Subring F') (hO' : ∀ x : F', x ∈ O' ↔ IsIntegral ℤ x) (a : F') (ha : a ∈ O') :
    Algebra.trace ℚ F' a ∈ Set.range (Int.cast : ℤ → ℚ) := by
  have h : IsIntegral ℤ (Algebra.trace ℚ F' a) := Algebra.isIntegral_trace ((hO' a).mp ha)
  have := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨z, hz⟩ := this
  exact ⟨z, by simpa using hz⟩

/-- **Lemma 7, global part.** -/
theorem lemma7_global (O' : Subring F') (O : Subring F) (pb : PowerBasis F' F) (b : Fin pb.dim → F)
    (hb : IsDualBasis pb b) (d : ℕ)
    (hO' : ∀ x : F', x ∈ O' ↔ IsIntegral ℤ x) (hO : ∀ x : F, x ∈ O ↔ IsIntegral ℤ x)
    (hbasis : ∀ y ∈ O, ∃ a : Fin pb.dim → F', (∀ i, a i ∈ O') ∧
      y = ∑ i : Fin pb.dim, algebraMap F' F (a i) * pb.gen ^ (i : ℕ))
    (hθ : pb.gen ∈ O)
    (hemb : Nonempty (F →ₐ[ℚ] CyclotomicField d ℚ))
    (hdiff : CycB.DualTimesConductorIntegral O d)
    (B : M →ₗ[F'] M →ₗ[F'] F') (hB : ∀ x y, B x y = B y x)
    (Λ : Set M) (hΛ : ∀ a ∈ O, ∀ x ∈ Λ, a • x ∈ Λ) (hBΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, B x y ∈ O') :
    ∃ T : M →ₗ[F] M →ₗ[F] F,
      (∀ x y, T x y = (d : F) ^ 2 * ∑ j : Fin pb.dim, ∑ l : Fin pb.dim,
        algebraMap F' F (B (pb.gen ^ (j : ℕ) • x) (pb.gen ^ (l : ℕ) • y)) * (b j * b l)) ∧
      (∀ x y, T x y = T y x) ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, T x y ∈ O) := by
  refine ⟨descentForm pb hb (d : F) B hB, fun x y => rfl,
    descentForm_symm pb hb (d : F) B hB, ?_⟩
  intro x hx y hy
  have hdb : ∀ j, (d : F) * b j ∈ O := fun j =>
    CycB.lemma7_db_mem O' O pb.dim d pb.gen b hbasis hb (trace_mem_int O' hO') hdiff hO hemb j
  have hO'O : ∀ a ∈ O', algebraMap F' F a ∈ O := fun a ha =>
    (hO _).mpr ((hO' a).mp ha |>.map (algebraMap F' F : F' →+* F).toIntAlgHom)
  have hpow : ∀ j : ℕ, ∀ x ∈ Λ, pb.gen ^ j • x ∈ Λ := fun j x hx => hΛ _ (O.pow_mem hθ j) x hx
  rw [descentForm_apply]
  exact CycB.lemma7_integral O (d : F) b hdb _
    (fun j l => hO'O _ (hBΛ _ (hpow j x hx) _ (hpow l y hy)))

/-- The claim of Lemma 7 at a real place `σ'` of `F'`, with the real places `P` of `F` above it. -/
def PlaceClaim (pb : PowerBasis F' F) (b : Fin pb.dim → F) (d : ℕ)
    (B : M →ₗ[F'] M →ₗ[F'] F') {σ' : F' →+* ℝ} (P : Places (F' := F') (F := F) σ') : Prop :=
    letI := realAlg σ'
    ∃ (Θ : ℝ ⊗[F'] M →ₗ[ℝ] ℝ ⊗[F'] M) (Bℝ : ℝ ⊗[F'] M →ₗ[ℝ] ℝ ⊗[F'] M →ₗ[ℝ] ℝ),
      (∀ x : M, Θ ((1 : ℝ) ⊗ₜ[F'] x) = (1 : ℝ) ⊗ₜ[F'] (pb.gen • x)) ∧
      (∀ x y : M, Bℝ ((1 : ℝ) ⊗ₜ[F'] x) ((1 : ℝ) ⊗ₜ[F'] y) = σ' (B x y)) ∧
      (∀ (v : P.ι) (x y : M), P.ev v (descent pb b (d : F) B x y)
        = (d : ℝ) ^ 2 * Bℝ (proj P pb b Θ v ((1 : ℝ) ⊗ₜ[F'] x)) (proj P pb b Θ v ((1 : ℝ) ⊗ₜ[F'] y))) ∧
      (∀ (v : P.ι) (x y : ℝ ⊗[F'] M), x ∈ part P pb Θ v → y ∈ part P pb Θ v →
        placeForm P pb b (d : ℝ) Bℝ Θ v x y = (d : ℝ) ^ 2 * Bℝ x y) ∧
      (∀ (h : P.ι → ℝ ⊗[F'] M →ₗ[ℝ] ℝ ⊗[F'] M →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ) (v : P.ι) (x : ℝ ⊗[F'] M),
        x ∈ part P pb Θ v →
        c₁ * avgMetric P pb b Θ h x x ≤ Bℝ x x → Bℝ x x ≤ c₂ * avgMetric P pb b Θ h x x →
        (d : ℝ) ^ 2 * c₁ / pb.dim * h v x x ≤ placeForm P pb b (d : ℝ) Bℝ Θ v x x ∧
        placeForm P pb b (d : ℝ) Bℝ Θ v x x ≤ (d : ℝ) ^ 2 * c₂ / pb.dim * h v x x)

/-- **Lemma 7, places.** -/
theorem lemma7_places (pb : PowerBasis F' F) (b : Fin pb.dim → F) (hb : IsDualBasis pb b) (d : ℕ)
    (B : M →ₗ[F'] M →ₗ[F'] F') {σ' : F' →+* ℝ} (P : Places (F' := F') (F := F) σ') :
    PlaceClaim pb b d B P := by
  unfold PlaceClaim
  classical
  letI := realAlg σ'
  obtain ⟨Θ, Bℝ, hΘ, hBℝ⟩ := tensor_data (M := M) σ' pb.gen B
  refine ⟨Θ, Bℝ, hΘ, hBℝ, ?_, ?_, ?_⟩
  · intro v x y
    have := ev_descent_proj P pb (b := b) (d : F) B Bℝ Θ (fun x => (1 : ℝ) ⊗ₜ[F'] x) hΘ hBℝ v x y
    simpa using this
  · intro v x y hx hy
    exact placeForm_part P pb hb (d : ℝ) Bℝ Θ v hx hy
  · intro h c₁ c₂ v x hx h1 h2
    exact lemma7_bounds_place P pb hb (d : ℝ) c₁ c₂ Bℝ Θ h v hx h1 h2

/-- **Lemma 7 (descent of forms).** The form `T` is a symmetric `F`-bilinear form on `M`, with values in `O`
on `Λ`, and at every real place of `F'` and the real places of `F` above it the stated place formulas and
bounds hold. -/
theorem lemma7 (O' : Subring F') (O : Subring F) (pb : PowerBasis F' F) (b : Fin pb.dim → F)
    (hb : IsDualBasis pb b) (d : ℕ)
    (hO' : ∀ x : F', x ∈ O' ↔ IsIntegral ℤ x) (hO : ∀ x : F, x ∈ O ↔ IsIntegral ℤ x)
    (hbasis : ∀ y ∈ O, ∃ a : Fin pb.dim → F', (∀ i, a i ∈ O') ∧
      y = ∑ i : Fin pb.dim, algebraMap F' F (a i) * pb.gen ^ (i : ℕ))
    (hθ : pb.gen ∈ O)
    (hemb : Nonempty (F →ₐ[ℚ] CyclotomicField d ℚ))
    (hdiff : CycB.DualTimesConductorIntegral O d)
    (B : M →ₗ[F'] M →ₗ[F'] F') (hB : ∀ x y, B x y = B y x)
    (Λ : Set M) (hΛ : ∀ a ∈ O, ∀ x ∈ Λ, a • x ∈ Λ) (hBΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, B x y ∈ O') :
    (∃ T : M →ₗ[F] M →ₗ[F] F,
      (∀ x y, T x y = (d : F) ^ 2 * ∑ j : Fin pb.dim, ∑ l : Fin pb.dim,
        algebraMap F' F (B (pb.gen ^ (j : ℕ) • x) (pb.gen ^ (l : ℕ) • y)) * (b j * b l)) ∧
      (∀ x y, T x y = T y x) ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, T x y ∈ O)) ∧
    ∀ (σ' : F' →+* ℝ) (P : Places (F' := F') (F := F) σ'), PlaceClaim pb b d B P :=
  ⟨lemma7_global O' O pb b hb d hO' hO hbasis hθ hemb hdiff B hB Λ hΛ hBΛ,
    fun _ P => lemma7_places pb b hb d B P⟩

end Main
end U12L7
