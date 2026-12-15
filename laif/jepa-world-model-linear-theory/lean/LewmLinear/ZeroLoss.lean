import LewmLinear.Basic

/-!
# Consequences of Theorem 1: the smallest-noise bound, decoupled modes, zero loss

* `TraceExtremal`: the extremal property of the trace for the sums of the `K` smallest and largest eigenvalues.
* `loss_ge_smallest`: the loss is at least the sum of the `K` smallest eigenvalues of `Qt`, with equality when the
  span is `Atᵀ`-invariant and spanned by those eigenvectors.
* `decoupled_min`: for diagonal `At`, `Qt` the loss of a coordinate latent is the sum of the noise shares of its modes.
* `loss_zero_iff`: the loss vanishes exactly when `Uᵀ Qt U = 0` and `(1 - U Uᵀ) Atᵀ U = 0`.
* `minimizer_orthogonal`: a zero-loss latent without action response has `M Mᵀ = 1`.
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped MatrixOrder

namespace LewmLinear

variable {d m k : Type*} [Fintype d] [Fintype m] [Fintype k] [DecidableEq d] [DecidableEq m] [DecidableEq k]

/-- The eigenvalues of a symmetric matrix in increasing order. -/
noncomputable def eigSorted (S : Matrix d d ℝ) (hS : S.IsHermitian) : List ℝ :=
  ((Finset.univ : Finset d).val.map hS.eigenvalues).sort (· ≤ ·)

/-- The sum of the `K` smallest eigenvalues of a symmetric matrix. -/
noncomputable def sumSmallest (S : Matrix d d ℝ) (hS : S.IsHermitian) (K : ℕ) : ℝ :=
  ((eigSorted S hS).take K).sum

/-- The sum of the `K` largest eigenvalues of a symmetric matrix. -/
noncomputable def sumLargest (S : Matrix d d ℝ) (hS : S.IsHermitian) (K : ℕ) : ℝ :=
  ((eigSorted S hS).reverse.take K).sum

/-- The extremal property of the trace (Matrix Analysis, Corollary 4.3.39): for a symmetric `S` and `Uᵀ U = 1`,
`tr(Uᵀ S U)` lies between the sum of the `K` smallest and the sum of the `K` largest eigenvalues of `S`, and both
values are attained when `K ≤ d`. -/
def TraceExtremal (d k : Type*) [Fintype d] [Fintype k] [DecidableEq d] [DecidableEq k] : Prop :=
  ∀ (S : Matrix d d ℝ) (hS : S.IsHermitian),
    (∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
      sumSmallest S hS (Fintype.card k) ≤ trace (Uᵀ * S * U) ∧
        trace (Uᵀ * S * U) ≤ sumLargest S hS (Fintype.card k)) ∧
    (Fintype.card k ≤ Fintype.card d →
      (∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧ trace (Uᵀ * S * U) = sumSmallest S hS (Fintype.card k)) ∧
      (∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧ trace (Uᵀ * S * U) = sumLargest S hS (Fintype.card k)))

/-- If the columns of `U` are eigenvectors of `S` with eigenvalues `μ`, then `tr(Uᵀ S U) = ∑ μ`. -/
lemma trace_eigvec {S : Matrix d d ℝ} {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) {μ : k → ℝ}
    (h : S * U = U * diagonal μ) : trace (Uᵀ * S * U) = ∑ i, μ i := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

/-- A symmetric matrix and an orthonormal frame: the trace form is nonnegative on positive semidefinite matrices. -/
lemma trace_conj_nonneg {Q : Matrix d d ℝ} (hQ : Q.PosSemidef) (U : Matrix d k ℝ) :
    0 ≤ trace (Uᵀ * Q * U) := by
  have := hQ.conjTranspose_mul_mul_same U
  simpa [conjTranspose_eq_transpose_of_trivial] using this.trace_nonneg

/-- Positive semidefinite `Q` and `Uᵀ Q U = 0` give `Q U = 0`. -/
lemma psd_conj_eq_zero {Q : Matrix d d ℝ} (hQ : Q.PosSemidef) {U : Matrix d k ℝ} :
    Uᵀ * Q * U = 0 ↔ Q * U = 0 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
    have h1 : (a * U)ᴴ * (a * U) = 0 := by
      rw [← h, ha]
      simp [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
    have h2 : a * U = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h1
    rw [ha, star_eq_conjTranspose, Matrix.mul_assoc, h2, Matrix.mul_zero]
  · intro h; rw [Matrix.mul_assoc, h, Matrix.mul_zero]

lemma trace_mul_transpose_eq_zero {a b : Type*} [Fintype a] [Fintype b] {X : Matrix a b ℝ}
    (h : trace (X * Xᵀ) = 0) : X = 0 := by
  have : trace (X * Xᴴ) = 0 := by simpa [conjTranspose_eq_transpose_of_trivial] using h
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp this

/-- The loss is at least the sum of the `K` smallest eigenvalues of `Qt`; it equals it when the span
of `U` is `Atᵀ`-invariant and the columns of `U` are eigenvectors of `Qt` for the `K` smallest eigenvalues. -/
theorem loss_ge_smallest (hT : TraceExtremal d k) {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    sumSmallest Qt hQ.isHermitian (Fintype.card k) ≤ loss At Bt U ∧
    ((∃ X : Matrix k k ℝ, Atᵀ * U = U * X) →
      (∃ μ : k → ℝ, Qt * U = U * diagonal μ ∧
        (Finset.univ : Finset k).val.map μ =
          ((eigSorted Qt hQ.isHermitian).take (Fintype.card k) : List ℝ)) →
      loss At Bt U = sumSmallest Qt hQ.isHermitian (Fintype.card k)) := by
  refine ⟨?_, ?_⟩
  · rw [loss_eq hW hU]
    linarith [(hT Qt hQ.isHermitian).1 U hU |>.1, leak_nonneg At hU]
  · rintro ⟨X, hX⟩ ⟨μ, hμ, hms⟩
    have hUU : (1 - U * Uᵀ) * (Atᵀ * U) = 0 := by
      rw [hX, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, sub_self]
    have hleak : trace (Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U) = 0 := by
      have : Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U = Uᵀ * At * ((1 - U * Uᵀ) * (Atᵀ * U)) := by
        simp only [Matrix.mul_assoc]
      rw [this, hUU]; simp
    have hsum : ∑ i, μ i = sumSmallest Qt hQ.isHermitian (Fintype.card k) := by
      have : (∑ i, μ i) = ((Finset.univ : Finset k).val.map μ).sum := rfl
      rw [this, hms, sumSmallest, Multiset.sum_coe]
    rw [loss_eq hW hU, hleak, add_zero, trace_eigvec hU hμ, hsum]

/-! ### Decoupled modes -/

/-- The coordinate inclusion of the modes `e j`. -/
def incl (e : k → d) : Matrix d k ℝ := Matrix.of fun i j => if i = e j then 1 else 0

lemma incl_conj (f : d → ℝ) {e : k → d} (he : Function.Injective e) :
    (incl e)ᵀ * diagonal f * incl e = diagonal (fun j => f (e j)) := by
  ext j j'
  simp only [incl, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
  simp
  by_cases h : j = j'
  · subst h; simp
  · have : e j' ≠ e j := fun h' => h (he h'.symm)
    simp [h, this]

lemma incl_orth {e : k → d} (he : Function.Injective e) : (incl e)ᵀ * incl e = 1 := by
  have := incl_conj (fun _ => (1 : ℝ)) he
  simpa using this

lemma incl_sq (a : d → ℝ) {e : k → d} (he : Function.Injective e) :
    (incl e)ᵀ * (diagonal a * (diagonal a)ᵀ) * incl e = ((incl e)ᵀ * diagonal a * incl e) * ((incl e)ᵀ * diagonal a * incl e)ᵀ := by
  rw [incl_conj a he, diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    incl_conj _ he]

/-- For diagonal `At`, `Qt` (decoupled modes) and `U` the coordinate inclusion of the modes `e j`
(a set of `K` distinct modes), the loss is the sum of the noise shares `qᵢ = (Qt)ᵢᵢ` of the chosen modes, whatever the
action matrix is. -/
theorem decoupled_min {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) {e : k → d} (he : Function.Injective e) :
    loss (diagonal a) Bt (incl e) = ∑ j, q (e j) := by
  have hU := incl_orth he
  rw [loss_eq hW hU, incl_conj q he, trace_diagonal]
  have : trace ((incl e)ᵀ * diagonal a * (1 - incl e * (incl e)ᵀ) * (diagonal a)ᵀ * incl e) = 0 := by
    have h1 : (incl e)ᵀ * diagonal a * (1 - incl e * (incl e)ᵀ) * (diagonal a)ᵀ * incl e =
        (incl e)ᵀ * (diagonal a * (diagonal a)ᵀ) * incl e -
          ((incl e)ᵀ * diagonal a * incl e) * ((incl e)ᵀ * (diagonal a)ᵀ * incl e) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1]
    have h2 : (incl e)ᵀ * (diagonal a)ᵀ * incl e = ((incl e)ᵀ * diagonal a * incl e)ᵀ := by
      simp [transpose_mul, Matrix.mul_assoc]
    rw [h2, ← incl_sq a he]; simp
  rw [this, add_zero]

/-- The loss of coordinate latents does not depend on the action matrix. -/
theorem decoupled_min_indep {a q : d → ℝ} {B B' : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + B * Bᵀ + diagonal q = 1)
    (hW' : diagonal a * (diagonal a)ᵀ + B' * B'ᵀ + diagonal q = 1) {e : k → d} (he : Function.Injective e) :
    loss (diagonal a) B (incl e) = loss (diagonal a) B' (incl e) := by
  rw [decoupled_min hW he, decoupled_min hW' he]

/-! ### Zero loss -/

/-- For positive semidefinite `Qt`, the loss of `U` vanishes iff `Uᵀ Qt U = 0` and
`(1 - U Uᵀ) Atᵀ U = 0`; moreover `Uᵀ Qt U = 0` iff `Qt U = 0`. -/
theorem loss_zero_iff {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    (loss At Bt U = 0 ↔ (Uᵀ * Qt * U = 0 ∧ (1 - U * Uᵀ) * Atᵀ * U = 0)) ∧
    (Uᵀ * Qt * U = 0 ↔ Qt * U = 0) := by
  refine ⟨?_, psd_conj_eq_zero hQ⟩
  have hP : (1 - U * Uᵀ) = (1 - U * Uᵀ) * (1 - U * Uᵀ)ᵀ := by
    have : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, this]
    abel
  set Y : Matrix k d ℝ := Uᵀ * At * (1 - U * Uᵀ) with hY
  have hleak : Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U = Y * Yᵀ := by
    conv_lhs => rw [hP]
    simp only [hY, transpose_mul, transpose_sub, transpose_one, transpose_transpose, Matrix.mul_assoc]
  have hYt : Yᵀ = (1 - U * Uᵀ) * Atᵀ * U := by
    simp only [hY, transpose_mul, transpose_sub, transpose_one, transpose_transpose, Matrix.mul_assoc]
  have hY0 : Y = 0 ↔ (1 - U * Uᵀ) * Atᵀ * U = 0 := by
    rw [← hYt]; exact ⟨fun h => by rw [h]; simp, fun h => by simpa using congrArg transpose h⟩
  have hq0 := trace_conj_nonneg hQ U
  have hpq : (Uᵀ * Qt * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same U
  have hy0 := trace_mul_transpose_nonneg Y
  rw [loss_eq hW hU, hleak, ← hY0, ← hpq.trace_eq_zero_iff]
  constructor
  · intro h
    exact ⟨by linarith, trace_mul_transpose_eq_zero (by linarith)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-- A zero-loss latent without action response has an orthogonal transition matrix: `M Mᵀ = 1`. -/
theorem minimizer_orthogonal {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1)
    (h0 : loss At Bt U = 0) (hG : Gm Bt U = 0) :
    Mm At U * (Mm At U)ᵀ = 1 := by
  obtain ⟨hq, hl⟩ := ((loss_zero_iff hW hQ hU).1).1 h0
  have h1 : Uᵀ * (At * Atᵀ + Bt * Btᵀ + Qt) * U = 1 := by rw [hW, Matrix.mul_one, hU]
  have hB : Uᵀ * (Bt * Btᵀ) * U = 0 := by
    have : Uᵀ * (Bt * Btᵀ) * U = Gm Bt U * (Gm Bt U)ᵀ := by
      simp only [Gm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, hG]; simp
  have h2 : Uᵀ * (At * Atᵀ) * U = 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul] at h1
    rw [hB, hq] at h1
    simpa using h1
  have e : U * Uᵀ * (Atᵀ * U) = Atᵀ * U := by
    have h := hl
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]; exact (sub_eq_zero.mp h).symm
  have h3 : Mm At U * (Mm At U)ᵀ = Uᵀ * (At * Atᵀ) * U := by
    calc Mm At U * (Mm At U)ᵀ = Uᵀ * At * (U * Uᵀ * (Atᵀ * U)) := by
          simp only [Mm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * At * (Atᵀ * U) := by rw [e]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h3, h2]

/-! ### Non-vacuity -/

/-- For `d = 1` the sorted eigenvalues are the single entry. -/
lemma eigSorted_fin_one (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.IsHermitian) : eigSorted S hS = [S 0 0] := by
  have hev : hS.eigenvalues 0 = S 0 0 := by
    have := hS.trace_eq_sum_eigenvalues
    simpa [trace_fin_one] using this.symm
  have : (Finset.univ : Finset (Fin 1)).val.map hS.eigenvalues = {S 0 0} := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl]
    simp [hev]
  rw [eigSorted, this]; simp

lemma sumSmallest_fin_one (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.IsHermitian) : sumSmallest S hS 1 = S 0 0 := by
  simp [sumSmallest, eigSorted_fin_one S hS]

lemma sumLargest_fin_one (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.IsHermitian) : sumLargest S hS 1 = S 0 0 := by
  simp [sumLargest, eigSorted_fin_one S hS]

/-- The extremal property holds for `d = k = 1`. -/
theorem traceExtremal_fin_one : TraceExtremal (Fin 1) (Fin 1) := by
  intro S hS
  have hs : sumSmallest S hS 1 = S 0 0 := sumSmallest_fin_one S hS
  have hl : sumLargest S hS 1 = S 0 0 := sumLargest_fin_one S hS
  have htr : ∀ U : Matrix (Fin 1) (Fin 1) ℝ, Uᵀ * U = 1 → trace (Uᵀ * S * U) = S 0 0 := by
    intro U hU
    have h1 : U 0 0 * U 0 0 = 1 := by
      have := congrFun (congrFun hU 0) 0
      simpa [Matrix.mul_apply] using this
    simp [trace_fin_one, Matrix.mul_apply]
    linear_combination (S 0 0) * h1
  refine ⟨fun U hU => ?_, fun _ => ⟨⟨1, by simp, ?_⟩, ⟨1, by simp, ?_⟩⟩⟩
  · simp only [Fintype.card_fin, hs, hl, htr U hU]; exact ⟨le_rfl, le_rfl⟩
  · simp only [Fintype.card_fin, hs, htr 1 (by simp)]
  · simp only [Fintype.card_fin, hl, htr 1 (by simp)]

/-- **Non-vacuity of `loss_ge_smallest`.** In the scalar world `At = Bt = Qt = 1/2` with `U = 1` all hypotheses
hold, `At` leaves the span invariant, and the loss `1/2` equals the smallest eigenvalue of `Qt`. -/
theorem loss_ge_smallest_nonvacuous :
    TraceExtremal (Fin 1) (Fin 1) ∧
    (!![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] = 1) ∧
    (!![(1 / 2 : ℝ)]).PosSemidef ∧ ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1) ∧
    (∃ X : Matrix (Fin 1) (Fin 1) ℝ, (!![(1 / 2 : ℝ)])ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 * X) ∧
    loss !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 / 2 := by
  refine ⟨traceExtremal_fin_one, ?_, ?_, by simp, ⟨!![(1 / 2 : ℝ)], by ext i j; fin_cases i; fin_cases j; simp⟩, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMul, dotProduct]; norm_num
  · have : (!![(1 / 2 : ℝ)]) = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [this]; exact PosSemidef.one.smul (by norm_num)
  · simp [loss, Mm, Gm, trace_fin_one, Matrix.vecMul, dotProduct]; norm_num

/-- **Non-vacuity of `decoupled_min`.** In the diagonal world `a = (1, 0)`, `q = (0, 3/4)`, `B = (0, 1/2)ᵀ` the
latent on the second mode has loss `q₂ = 3/4`, and on the first mode loss `q₁ = 0`. -/
theorem decoupled_min_nonvacuous :
    (diagonal ![(1 : ℝ), 0] * (diagonal ![(1 : ℝ), 0])ᵀ + exB * exBᵀ + diagonal ![(0 : ℝ), 3 / 4] = 1) ∧
    loss (diagonal ![(1 : ℝ), 0]) exB (incl (fun _ : Fin 1 => (1 : Fin 2))) = 3 / 4 ∧
    loss (diagonal ![(1 : ℝ), 0]) exB (incl (fun _ : Fin 1 => (0 : Fin 2))) = 0 := by
  have hW : (diagonal ![(1 : ℝ), 0] * (diagonal ![(1 : ℝ), 0])ᵀ + exB * exBᵀ + diagonal ![(0 : ℝ), 3 / 4] = 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exB, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Matrix.vecMul, dotProduct] <;> norm_num
  refine ⟨hW, ?_, ?_⟩
  · rw [decoupled_min (k := Fin 1) hW (fun _ _ _ => Subsingleton.elim _ _)]; simp
  · rw [decoupled_min (k := Fin 1) hW (fun _ _ _ => Subsingleton.elim _ _)]; simp

/-- **Non-vacuity of `loss_zero_iff`.** In the world `exA, exB, exQ` the latent `exU` has zero loss and satisfies both
conditions, while the latent along the second coordinate has positive loss and violates them. -/
theorem loss_zero_iff_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧ exUᵀ * exU = 1 ∧ loss exA exB exU = 0 ∧
    exUᵀ * exQ * exU = 0 ∧ (1 - exU * exUᵀ) * exAᵀ * exU = 0 ∧
    (!![(0 : ℝ); 1])ᵀ * (!![(0 : ℝ); 1]) = 1 ∧ loss exA exB !![(0 : ℝ); 1] = 3 / 4 ∧
    (!![(0 : ℝ); 1])ᵀ * exQ * !![(0 : ℝ); 1] ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := response_zero_nonvacuous
  refine ⟨h1, ?_, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · have : exQ = diagonal ![(0 : ℝ), 3 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exQ, diagonal_apply]
    rw [this, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp <;> norm_num
  · ext i j; fin_cases i; fin_cases j; simp [exU, exQ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exU, exA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.vecMul, dotProduct]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [loss, Mm, Gm, exA, exB, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [exQ, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **Non-vacuity of `minimizer_orthogonal`.** The latent `exU` has zero loss, no action response and `M Mᵀ = 1`;
without `G = 0` the matrix `M Mᵀ` of a zero-loss latent need not be `1` (not needed here). -/
theorem minimizer_orthogonal_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧ exUᵀ * exU = 1 ∧ loss exA exB exU = 0 ∧
    Gm exB exU = 0 ∧ Mm exA exU * (Mm exA exU)ᵀ = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := loss_zero_iff_nonvacuous
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Gm, exU, exB, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [Mm, exU, exA, Matrix.mul_apply, Fin.sum_univ_two]

end LewmLinear
