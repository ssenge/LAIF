import Mathlib

/-!
# Gram determinants of finite families in a real inner product space

The Gram matrix of a family, its behaviour under a change of family by a real matrix, and the
determinant of the Gram matrix of a family obtained by replacing the last vectors by their
components orthogonal to the span of the first ones.
-/

open Matrix Finset

namespace U12XT11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gram matrix of a finite family. -/
noncomputable def gram {ι : Type*} [Fintype ι] (b : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => inner ℝ (b i) (b j)

theorem gram_comb {ι κ : Type*} [Fintype ι] [Fintype κ] (T : Matrix κ ι ℝ) (b : ι → E) :
    gram (fun i => ∑ j, T i j • b j) = T * gram b * Tᵀ := by
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem det_gram_comb {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) (b : ι → E) :
    (gram (fun i => ∑ j, T i j • b j)).det = T.det ^ 2 * (gram b).det := by
  rw [gram_comb, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Splitting of the Gram determinant: if the vectors `b' j - w j` are orthogonal to all `b i`
and `w j` lies in the span of the `b i`, then the Gram determinant of the family `b, b'` is the
product of the Gram determinant of `b` and that of the family `b' - w`. -/
theorem det_gram_split {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : ι → E) (b' w : κ → E) (W : Matrix κ ι ℝ) (hw : ∀ j, w j = ∑ i, W j i • b i)
    (horth : ∀ j i, inner ℝ (b' j - w j) (b i) = 0) :
    (gram (Sum.elim b b')).det = (gram b).det * (gram (fun j => b' j - w j)).det := by
  set c : ι ⊕ κ → E := Sum.elim b (fun j => b' j - w j) with hc
  set T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 W 1 with hT
  have hcomb : Sum.elim b b' = fun x => ∑ y, T x y • c y := by
    funext x
    rcases x with i | j
    · simp [hT, hc, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    · simp [hT, hc, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, ← hw]
  have hdet : T.det = 1 := by
    rw [hT, Matrix.det_fromBlocks_zero₁₂]; simp
  have hblk : gram c = Matrix.fromBlocks (gram b) 0 0 (gram (fun j => b' j - w j)) := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp [gram, hc, Matrix.fromBlocks]
    · rw [real_inner_comm]; exact horth _ _
    · exact horth _ _
  rw [hcomb, det_gram_comb, hdet, hblk, Matrix.det_fromBlocks_zero₂₁]; simp

end U12XT11
