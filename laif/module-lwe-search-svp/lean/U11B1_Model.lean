import Mathlib
import U11B1_Arith

/-!
Finite-dimensional Euclidean model for step 2 of the nearly orthogonal vector procedure.
`V = R^n` with square linear operators `G, G' : V → V`; columns, diagonal entries, trace,
and Frobenius norm are expressed in the standard orthonormal basis.
-/

namespace U11B1

/-- The Euclidean space `V = R^n`. -/
abbrev Vsp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `k`-th column of `G`: the image of the `k`-th standard basis vector. -/
noncomputable def col {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) (k : Fin n) : Vsp n :=
  G (EuclideanSpace.single k 1)

/-- The `k`-th diagonal entry of `G` in the standard orthonormal basis. -/
noncomputable def diag {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) (k : Fin n) : ℝ :=
  inner ℝ (EuclideanSpace.single k (1 : ℝ)) (col G k)

/-- The trace of a linear operator on `V`. -/
noncomputable def trV {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) : ℝ :=
  LinearMap.trace ℝ (Vsp n) G.toLinearMap

/-- The family of columns of `G` as a vector in `PiLp 2`. -/
noncomputable def colVec {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) :
    PiLp 2 (fun _ : Fin n => Vsp n) :=
  WithLp.toLp 2 (fun k => col G k)

/-- The Frobenius norm: the square root of the sum of the squared norms of the columns. -/
noncomputable def frob {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) : ℝ := ‖colVec G‖

theorem col_sub {n : ℕ} (G' G : Vsp n →L[ℝ] Vsp n) (k : Fin n) :
    col (G' - G) k = col G' k - col G k := by
  simp [col]

theorem colVec_sub {n : ℕ} (G' G : Vsp n →L[ℝ] Vsp n) :
    colVec (G' - G) = colVec G' - colVec G := by
  ext k : 1
  simp [colVec, col_sub]

theorem frob_sq {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) :
    frob G ^ 2 = ∑ k : Fin n, ‖col G k‖ ^ 2 := by
  unfold frob
  rw [PiLp.norm_sq_eq_of_L2]
  simp [colVec]

theorem frob_nonneg {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) : 0 ≤ frob G := norm_nonneg _

/-- Each column has norm at most the Frobenius norm. -/
theorem col_le_frob {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) (k : Fin n) :
    ‖col G k‖ ≤ frob G := by
  apply le_of_sq_le_sq _ (frob_nonneg G)
  rw [frob_sq]
  exact Finset.single_le_sum (f := fun j => ‖col G j‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ k)

/-- Every diagonal entry has absolute value at most the norm of its column. -/
theorem abs_diag_le_norm_col {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) (k : Fin n) :
    |diag G k| ≤ ‖col G k‖ := by
  unfold diag
  have h := abs_real_inner_le_norm (EuclideanSpace.single k (1 : ℝ) : Vsp n) (col G k)
  simpa using h

/-- The trace equals the sum of the diagonal entries in the standard basis. -/
theorem trV_eq_sum_diag {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) :
    trV G = ∑ k : Fin n, diag G k := by
  unfold trV diag col
  rw [LinearMap.trace_eq_sum_inner G.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [EuclideanSpace.basisFun_apply]

theorem trV_sub {n : ℕ} (G' G : Vsp n →L[ℝ] Vsp n) :
    trV (G' - G) = trV G' - trV G := by
  unfold trV
  exact map_sub (LinearMap.trace ℝ (Vsp n)) G'.toLinearMap G.toLinearMap

theorem trV_cont {n : ℕ} : Continuous (trV (n := n)) := by
  have h : (trV (n := n)) = fun G => ∑ k : Fin n,
      inner ℝ (EuclideanSpace.single k (1 : ℝ)) (G (EuclideanSpace.single k (1 : ℝ))) := by
    funext G
    exact trV_eq_sum_diag G
  rw [h]
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.inner
    ((ContinuousLinearMap.apply ℝ (Vsp n) (EuclideanSpace.single k (1 : ℝ))).continuous)

/-- Cauchy-Schwarz inequality between trace and Frobenius norm: `|tr G| ≤ n^{1/2} ‖G‖_F`. -/
theorem abs_trV_le_sqrt_mul_frob {n : ℕ} (G : Vsp n →L[ℝ] Vsp n) :
    |trV G| ≤ Real.sqrt n * frob G := by
  apply le_of_sq_le_sq _ (by have := frob_nonneg G; positivity)
  rw [sq_abs, trV_eq_sum_diag, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), frob_sq]
  have hcs : (∑ k : Fin n, diag G k) ^ 2 ≤
      ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ k : Fin n, (diag G k) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  refine hcs.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← sq_abs (diag G k)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_diag_le_norm_col G k) 2

/-- Perturbation bound on the absolute trace: `|tr G| - n^{1/2} ‖G' - G‖_F ≤ |tr G'|`. -/
theorem abs_trV_sub_le {n : ℕ} (G G' : Vsp n →L[ℝ] Vsp n) :
    |trV G| - Real.sqrt n * frob (G' - G) ≤ |trV G'| := by
  have htri : |trV G| - |trV G'| ≤ |trV (G' - G)| := by
    rw [trV_sub]
    have h1 := abs_sub_abs_le_abs_sub (trV G) (trV G')
    rw [abs_sub_comm (trV G) (trV G')] at h1
    exact h1
  have hcs := abs_trV_le_sqrt_mul_frob (G' - G)
  linarith

/-- Existence of a column index whose diagonal entry has maximal absolute value. -/
theorem exists_max_abs_diag {n : ℕ} (hn : 0 < n) (G : Vsp n →L[ℝ] Vsp n) :
    ∃ k : Fin n, ∀ j : Fin n, |diag G j| ≤ |diag G k| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |diag G j|) hne
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

/-- A diagonal entry of maximal absolute value is at least `|tr G| / n`. -/
theorem abs_trV_div_le_max_abs_diag {n : ℕ} (hn : 0 < n) (G : Vsp n →L[ℝ] Vsp n) (k : Fin n)
    (hk : ∀ j : Fin n, |diag G j| ≤ |diag G k|) :
    |trV G| / n ≤ |diag G k| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn0]
  calc |trV G| = |∑ j : Fin n, diag G j| := by rw [trV_eq_sum_diag]
    _ ≤ ∑ j : Fin n, |diag G j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, |diag G k| := Finset.sum_le_sum fun j _ => hk j
    _ = |diag G k| * n := by simp [mul_comm]

/-- A column whose diagonal entry has maximal absolute value has norm at least `|tr G| / n`. -/
theorem abs_trV_div_le_col_norm {n : ℕ} (hn : 0 < n) (G : Vsp n →L[ℝ] Vsp n) (k : Fin n)
    (hk : ∀ j : Fin n, |diag G j| ≤ |diag G k|) :
    |trV G| / n ≤ ‖col G k‖ :=
  (abs_trV_div_le_max_abs_diag hn G k hk).trans (abs_diag_le_norm_col G k)

/-- Accuracy of the median of means in step 2 (Algorithm 21.11, step 2):
`‖G' - G‖_F ≤ ϖ / (100 n^2)`. -/
def MoMAccStep2 {n : ℕ} (ϖ : ℝ) (G G' : Vsp n →L[ℝ] Vsp n) : Prop :=
  frob (G' - G) ≤ epsStep2 ϖ n

/-- Orthogonality bound for the mean matrix `G` in step 2 (Proposition 21.12, Case 2):
for every `w` in the smooth span `S` and every `y` in `V`, `|⟨G y, w⟩| ≤ 30 m' ε' ‖y‖ ‖w‖`
(equivalently `‖G^T w‖ ≤ 30 m' ε' ‖w‖`). -/
def BoundStep2 {n : ℕ} (S : Submodule ℝ (Vsp n)) (G : Vsp n →L[ℝ] Vsp n) (m' ε' : ℝ) : Prop :=
  ∀ w ∈ S, ∀ y : Vsp n, |inner ℝ (G y) w| ≤ 30 * m' * ε' * ‖y‖ * ‖w‖

end U11B1
