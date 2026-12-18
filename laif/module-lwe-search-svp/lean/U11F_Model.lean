import Mathlib
import U11F_Arith

/-!
Abstract finite dimensional model for the nearly orthogonal vector step.
`E = R^(n+N)`, `V = R^n`, maps `E → V`; the columns of `W` are the images of the standard basis.
-/

namespace U11F

/-- The space `E` of dimension `n + N`. -/
abbrev Esp (n N : ℕ) := EuclideanSpace ℝ (Fin (n + N))
/-- The space `V` of dimension `n`. -/
abbrev Vsp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `k`-th column of `W`: the image of the `k`-th standard basis vector. -/
noncomputable def col {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) (k : Fin (n + N)) : Vsp n :=
  W (EuclideanSpace.single k 1)

/-- The family of columns as a vector of `PiLp 2`. -/
noncomputable def colVec {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) :
    PiLp 2 (fun _ : Fin (n + N) => Vsp n) :=
  WithLp.toLp 2 (fun k => col W k)

/-- The Frobenius norm: the square root of the sum of the squared norms of the columns. -/
noncomputable def frob {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) : ℝ := ‖colVec W‖

theorem col_sub {n N : ℕ} (W W' : Esp n N →L[ℝ] Vsp n) (k : Fin (n + N)) :
    col (W' - W) k = col W' k - col W k := by
  simp [col]

theorem colVec_sub {n N : ℕ} (W W' : Esp n N →L[ℝ] Vsp n) :
    colVec (W' - W) = colVec W' - colVec W := by
  ext k : 1
  simp [colVec, col_sub]

theorem frob_sq {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) :
    frob W ^ 2 = ∑ k, ‖col W k‖ ^ 2 := by
  unfold frob
  rw [PiLp.norm_sq_eq_of_L2]
  simp [colVec]

theorem frob_nonneg {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) : 0 ≤ frob W := norm_nonneg _

/-- Each column has norm at most the Frobenius norm. -/
theorem col_le_frob {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) (k : Fin (n + N)) :
    ‖col W k‖ ≤ frob W := by
  apply le_of_sq_le_sq _ (frob_nonneg W)
  rw [frob_sq]
  exact Finset.single_le_sum (f := fun k => ‖col W k‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ k)

/-- Triangle inequality for the Frobenius norm of a difference. -/
theorem frob_sub_le {n N : ℕ} (W W' : Esp n N →L[ℝ] Vsp n) :
    frob W - frob (W' - W) ≤ frob W' := by
  have : frob W ≤ frob W' + frob (W' - W) := by
    have h := norm_sub_le (colVec W') (colVec W' - colVec W)
    have e : colVec W' - (colVec W' - colVec W) = colVec W := by abel
    rw [e] at h
    unfold frob
    rw [colVec_sub]
    linarith [norm_sub_rev (colVec W') (colVec W' - colVec W)]
  linarith

theorem frob_le_col {n N : ℕ} (W : Esp n N →L[ℝ] Vsp n) (k : Fin (n + N))
    (hk : ∀ j, ‖col W j‖ ≤ ‖col W k‖) : frob W ≤ Real.sqrt ((n + N : ℕ)) * ‖col W k‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frob_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc ∑ j, ‖col W j‖ ^ 2 ≤ ∑ _j : Fin (n + N), ‖col W k‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hk j) 2
    _ = _ := by simp

/-- `θ₀ = (ϖ / (2h))²`. -/
noncomputable def theta0 (ϖ h : ℝ) : ℝ := (ϖ / (2 * h)) ^ 2

/-- Accuracy of the median of means: `|Θ' - Θ| ≤ ε₂` and `‖W' - W‖_F ≤ ε₂`, with
`ε₂ = θ₀ / (8000 n²)`.  This is the conclusion of the median-of-means lemma (Lemma 21.5 of the
source of the reduction), applied to the quantities `Θ` and `W`. -/
def MoMAcc {n N : ℕ} (θ0 : ℝ) (Θ Θ' : ℝ) (W W' : Esp n N →L[ℝ] Vsp n) : Prop :=
  |Θ' - Θ| ≤ eps2 θ0 n ∧ frob (W' - W) ≤ eps2 θ0 n

/-- The bound of step 5(d) (Lemma 21.3(d) of the source, for slot segments): for `w` in the
subspace `S` and every `y`, `|⟨W y, w⟩| ≤ 30 m' ε' e^h Θ^{1/2} ‖y‖ ‖w‖`. -/
def Bound5d {n N : ℕ} (S : Submodule ℝ (Vsp n)) (W : Esp n N →L[ℝ] Vsp n)
    (m' ε' h Θ : ℝ) : Prop :=
  ∀ (y : Esp n N), ∀ w ∈ S,
    |inner ℝ (W y) w| ≤ 30 * m' * ε' * Real.exp h * Real.sqrt Θ * ‖y‖ * ‖w‖

/-- The dichotomy of step 5(b): the segment is decodable (`dec`), or `Θ < θ₀`, or
`‖W‖_F > Θ / (40 n^{1/2})`. -/
def Dich {n N : ℕ} (dec : Prop) (θ0 Θ : ℝ) (W : Esp n N →L[ℝ] Vsp n) : Prop :=
  dec ∨ Θ < θ0 ∨ Θ / (40 * Real.sqrt n) < frob W

/-- The test of the first step: `Θ' ≥ θ₀/2` and `‖W'‖_F ≥ Θ' / (50 n^{1/2})`. -/
def TestPasses {n N : ℕ} (θ0 Θ' : ℝ) (W' : Esp n N →L[ℝ] Vsp n) : Prop :=
  θ0 / 2 ≤ Θ' ∧ Θ' / (50 * Real.sqrt n) ≤ frob W'

theorem eps2_le {θ0 : ℝ} {n : ℕ} (hn : 16 ≤ n) (hθ : 0 ≤ θ0) : eps2 θ0 n ≤ θ0 / (8000 * 256) := by
  unfold eps2
  have : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact div_le_div_of_nonneg_left hθ (by norm_num) (by nlinarith)

end U11F
