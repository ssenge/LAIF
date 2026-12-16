import Mathlib
import U12L7_Real
open Finset Module TensorProduct

/-!
# Lemma 7 (descent of forms), the real extension and the value of `T` at a place

For `x, y ∈ M`, `σ_v(T(x,y)) = d² T'_ℝ(x_v, y_v)` where `x_v = Σ_j σ_v(b_j) Θ^j (1 ⊗ x)` is the component
of `1 ⊗ x ∈ ℝ ⊗_{F'} M` at the place `v`.
-/

namespace U12L7

section Ground
variable {F' F M : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]
  [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F' F M]
variable {σ' : F' →+* ℝ} (P : Places (F' := F') (F := F) σ') (pb : PowerBasis F' F) {b : Fin pb.dim → F}
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma ev_algebraMap (v : P.ι) (a : F') : P.ev v (algebraMap F' F a) = σ' a := by
  exact congrArg (fun f => f a) (P.above v)

lemma pow_apply_embed (Θ : E →ₗ[ℝ] E) (ι : M → E) (hΘ : ∀ x, Θ (ι x) = ι (pb.gen • x)) (j : ℕ) (x : M) :
    (Θ ^ j) (ι x) = ι (pb.gen ^ j • x) := by
  induction j with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hΘ, pow_succ', smul_smul]

/-- **Lemma 7, value at a place.** `σ_v(T(x,y)) = T_v(x_v, y_v)` where the components are those of `1 ⊗ x`. -/
theorem ev_descent [DecidableEq P.ι] (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (Θ : E →ₗ[ℝ] E) (ι : M → E) (hΘ : ∀ x, Θ (ι x) = ι (pb.gen • x))
    (hB : ∀ x y, Bℝ (ι x) (ι y) = σ' (B x y)) (v : P.ι) (x y : M) :
    P.ev v (descent pb b d B x y) = placeForm P pb b (P.ev v d) Bℝ Θ v (ι x) (ι y) := by
  unfold descent placeForm
  rw [map_mul, map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_mul, ev_algebraMap, pow_apply_embed pb Θ ι hΘ, pow_apply_embed pb Θ ι hΘ, hB]
  ring

/-- **Lemma 7, `T_v = d² T'_{v'}` on the components.** -/
theorem ev_descent_proj [DecidableEq P.ι] (d : F) (B : M →ₗ[F'] M →ₗ[F'] F')
    (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Θ : E →ₗ[ℝ] E) (ι : M → E) (hΘ : ∀ x, Θ (ι x) = ι (pb.gen • x))
    (hB : ∀ x y, Bℝ (ι x) (ι y) = σ' (B x y)) (v : P.ι) (x y : M) :
    P.ev v (descent pb b d B x y)
      = P.ev v d ^ 2 * Bℝ (proj P pb b Θ v (ι x)) (proj P pb b Θ v (ι y)) := by
  rw [ev_descent P pb d B Bℝ Θ ι hΘ hB v x y]
  unfold placeForm
  rw [place_formula P pb Bℝ Θ v]

end Ground

section Tensor
variable {F' F M : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]
  [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F' F M]

/-- The real place `σ'` makes `ℝ` an `F'`-algebra. -/
def realAlg (σ' : F' →+* ℝ) : Algebra F' ℝ := σ'.toAlgebra

/-- `θ` acting on `M` as an `F'`-linear map. -/
def thetaMap (θ : F) : M →ₗ[F'] M := (LinearMap.lsmul F M θ).restrictScalars F'

/-- The real extension `ℝ ⊗_{F'} M` at the place `σ'`, the action `Θ` of `θ` and the extension `T'_ℝ`
of `T'`, with the embedding `x ↦ 1 ⊗ x`: the properties used above hold. -/
theorem tensor_data (σ' : F' →+* ℝ) (θ : F) (B : M →ₗ[F'] M →ₗ[F'] F') :
    letI := realAlg σ'
    ∃ (Θ : ℝ ⊗[F'] M →ₗ[ℝ] ℝ ⊗[F'] M) (Bℝ : ℝ ⊗[F'] M →ₗ[ℝ] ℝ ⊗[F'] M →ₗ[ℝ] ℝ),
      (∀ x : M, Θ ((1 : ℝ) ⊗ₜ[F'] x) = (1 : ℝ) ⊗ₜ[F'] (θ • x)) ∧
      (∀ x y : M, Bℝ ((1 : ℝ) ⊗ₜ[F'] x) ((1 : ℝ) ⊗ₜ[F'] y) = σ' (B x y)) := by
  letI := realAlg σ'
  refine ⟨LinearMap.baseChange ℝ (thetaMap (F' := F') (M := M) θ), LinearMap.BilinForm.baseChange ℝ B, ?_, ?_⟩
  · intro x; simp [thetaMap]
  · intro x y
    rw [LinearMap.BilinForm.baseChange_tmul]
    simp only [Algebra.smul_def, mul_one]
    rfl

end Tensor
end U12L7
