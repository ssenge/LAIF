import Mathlib

/-!
# The matrix model

For `X ∈ R^{n×m}` and vectors `w, v ∈ R^n`: `w^T X X^T v = Σ_i ⟨w ⊗ e_i, X⟩⟨v ⊗ e_i, X⟩`, the vectors
`w ⊗ e_i` have norm `‖w‖`, and `Σ_i ⟨w ⊗ e_i, v ⊗ e_i⟩ = m ⟨w, v⟩`.  A linear-algebra step shows that a vector
whose pairings with the unit vectors of a subspace are bounded, and which pairs to zero with the orthogonal
complement, has norm at most that bound.
-/

open scoped RealInnerProductSpace
open Matrix

namespace U12Q5

variable {n m : ℕ}

/-- The vector `w ⊗ e_i` in `R^{n×m}` (the matrix with the single nonzero column `i` equal to `w`). -/
def tens (w : Fin n → ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n × Fin m) :=
  WithLp.toLp 2 (fun a => if a.2 = i then w a.1 else 0)

/-- A matrix as a vector of the Euclidean space `R^{n×m}`. -/
def ofMat (X : Matrix (Fin n) (Fin m) ℝ) : EuclideanSpace ℝ (Fin n × Fin m) :=
  WithLp.toLp 2 (fun a => X a.1 a.2)

lemma inner_tens_ofMat (w : Fin n → ℝ) (i : Fin m) (X : Matrix (Fin n) (Fin m) ℝ) :
    ⟪tens w i, ofMat X⟫ = ∑ a, w a * X a i := by
  simp only [tens, ofMat, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [mul_comm]

lemma inner_tens_tens (w v : Fin n → ℝ) (i j : Fin m) :
    ⟪tens w i, tens v j⟫ = if i = j then w ⬝ᵥ v else 0 := by
  simp only [tens, PiLp.inner_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h; simp [dotProduct, mul_comm]
  · simp [h]

/-- `w^T X X^T v = Σ_i ⟨w ⊗ e_i, X⟩⟨v ⊗ e_i, X⟩`. -/
theorem quad_eq (w v : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    w ⬝ᵥ ((X * X.transpose) *ᵥ v) = ∑ i, ⟪tens w i, ofMat X⟫ * ⟪tens v i, ofMat X⟫ := by
  simp only [inner_tens_ofMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  have key : ∀ F : Fin n → Fin n → Fin m → ℝ,
      ∑ a, ∑ b, ∑ i, F a b i = ∑ i, ∑ b, ∑ a, F a b i := by
    intro F
    calc ∑ a, ∑ b, ∑ i, F a b i = ∑ a, ∑ i, ∑ b, F a b i :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, F a b i := Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ a, F a b i := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [key (fun a b i => w a * (X a i * X b i * v b))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `Σ_i ⟨w ⊗ e_i, v ⊗ e_i⟩ = m ⟨w, v⟩`. -/
theorem sum_inner_tens (w v : Fin n → ℝ) :
    ∑ i : Fin m, ⟪tens w i, tens v i⟫ = (m : ℝ) * (w ⬝ᵥ v) := by
  simp [inner_tens_tens]

/-- `‖w ⊗ e_i‖ = 1` when `w ⬝ᵥ w = 1`. -/
theorem norm_tens (w : Fin n → ℝ) (i : Fin m) (hw : w ⬝ᵥ w = 1) : ‖tens w i‖ = 1 := by
  have h := inner_tens_tens w w i i
  simp only [ite_true, hw] at h
  have : ‖tens w i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h]
  nlinarith [norm_nonneg (tens w i)]

section Lin

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- A vector that pairs to zero with the orthogonal complement of a subspace `Vs` and whose pairings with
the unit vectors of `Vs` are at most `B` in absolute value has norm at most `B`. -/
theorem norm_le_of_forms (Vs : Submodule ℝ U) (u : U) (B : ℝ)
    (h0 : ∀ v ∈ Vsᗮ, ⟪u, v⟫ = 0) (h1 : ∀ v ∈ Vs, ‖v‖ = 1 → |⟪u, v⟫| ≤ B) (hB : 0 ≤ B) :
    ‖u‖ ≤ B := by
  have hdiff : u - Vs.starProjection u ∈ Vsᗮ := by
    have : u - Vs.starProjection u = Vsᗮ.starProjection u := by
      rw [Submodule.starProjection_orthogonal_val]
    rw [this]; exact Submodule.starProjection_apply_mem _ _
  have hproj : Vs.starProjection u ∈ Vs := Submodule.starProjection_apply_mem _ _
  have h2 : ⟪Vs.starProjection u, u - Vs.starProjection u⟫ = 0 := by
    exact (Submodule.mem_orthogonal _ _).1 hdiff _ hproj
  have h3 := h0 _ hdiff
  have hu : u = Vs.starProjection u := by
    have : ⟪u - Vs.starProjection u, u - Vs.starProjection u⟫ = 0 := by
      rw [inner_sub_left, h3, h2]; ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
  have huV : u ∈ Vs := hu ▸ hproj
  by_cases hz : u = 0
  · simp [hz, hB]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hz
    have hv : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, hn.ne']
    have := h1 _ (Vs.smul_mem _ huV) hv
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at this
    have e : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp
    linarith

end Lin

end U12Q5
