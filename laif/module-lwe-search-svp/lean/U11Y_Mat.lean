import Mathlib

/-!
# Matrices of linear maps in an orthonormal basis

For an orthonormal basis `b` of a finite-dimensional real inner product space `E`, the matrix
`mat b T a c = ⟨b a, T (b c)⟩` of a continuous linear map, the map `ofMat b A` of a matrix, and the
rules for products, traces, symmetry and continuity.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace U11Y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  (b : OrthonormalBasis (Fin d) ℝ E)

/-- The matrix of a linear map in the orthonormal basis `b`. -/
def mat (T : E →L[ℝ] E) : Matrix (Fin d) (Fin d) ℝ := fun a c => inner ℝ (b a) (T (b c))

/-- The linear map with the matrix `A` in the orthonormal basis `b`. -/
def ofMat (A : Matrix (Fin d) (Fin d) ℝ) : E →L[ℝ] E :=
  ∑ a, ∑ c, A a c • ((innerSL ℝ (b c)).smulRight (b a))

theorem ofMat_apply (A : Matrix (Fin d) (Fin d) ℝ) (x : E) :
    ofMat b A x = ∑ a, ∑ c, (A a c * inner ℝ (b c) x) • b a := by
  simp [ofMat, ContinuousLinearMap.sum_apply, smul_smul]

theorem mat_ofMat (A : Matrix (Fin d) (Fin d) ℝ) : mat b (ofMat b A) = A := by
  ext a c
  simp only [mat, ofMat_apply, inner_sum, inner_smul_right, b.inner_eq_ite]
  simp [Finset.sum_ite_eq]

theorem sum_repr (T : E →L[ℝ] E) (c : Fin d) :
    T (b c) = ∑ k, inner ℝ (b k) (T (b c)) • b k := by
  exact (b.sum_repr' (T (b c))).symm

theorem mat_comp (S T : E →L[ℝ] E) : mat b (S ∘L T) = mat b S * mat b T := by
  ext a c
  simp only [mat, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [sum_repr b T c]
  simp [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

theorem trace_mat (T : E →L[ℝ] E) :
    Matrix.trace (mat b T) = LinearMap.trace ℝ E T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b]
  rfl

theorem ofMat_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    IsSelfAdjoint (ofMat b A) := by
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, ofMat_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => ?_))
  have := congrFun (congrFun hA a) c
  simp only [Matrix.transpose_apply] at this
  rw [this, real_inner_comm x (b c)]; ring

theorem ofMat_cont {s : Set ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ a c, ContinuousOn (fun μ => A μ a c) s) : ContinuousOn (fun μ => ofMat b (A μ)) s := by
  unfold ofMat
  refine continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun c _ => ?_))
  exact (hA a c).smul continuousOn_const

end U11Y
