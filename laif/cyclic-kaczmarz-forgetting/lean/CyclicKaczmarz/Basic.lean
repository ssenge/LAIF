import Mathlib

/-!
# Sums of squared entries, contractions and projections

Real matrices with the plain dot product. `fs X` is the sum of the squared entries of `X`, and `Contr X`
says that `X` does not increase the length of a vector. The file also contains the definitions of one
cycle of projections and of the triangular data attached to it.
-/

namespace CyclicKaczmarz

open Matrix
open scoped InnerProductSpace

variable {m n p ι κ : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype ι]

/-- Sum of the squared entries. -/
def fs (X : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

/-- `X` does not increase the length of a vector. -/
def Contr (X : Matrix m n ℝ) : Prop := ∀ v : n → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ v

/-- The properties of the triangular part `L` of `1 + A * Aᵀ` and of its inverse `K` that are used.
They are symmetric under transposition of `L` and `K`. -/
structure Tri [DecidableEq ι] (A : Matrix ι n ℝ) (L K : Matrix ι ι ℝ) : Prop where
  inv : L * K = 1
  sym : L + Lᵀ = 1 + A * Aᵀ
  tr : ∀ z : ℝ, z > 0 → ∃ Q : Matrix ι ι ℝ,
    (1 + z • L) * Q = 1 ∧ Q.trace = (Fintype.card ι : ℝ) / (1 + z)
  ent : ∀ i j, |L i j| ≤ 1

/-- The matrix of one cycle. -/
def cyc [DecidableEq n] (A : Matrix ι n ℝ) (K : Matrix ι ι ℝ) : Matrix n n ℝ := 1 - Aᵀ * K * A

/-- One cycle: remove the component along `x 0`, then along `x 1`, and so on up to `x (T-1)`. -/
noncomputable def cycle {T d : ℕ} (x : Fin T → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Fin.foldl T (fun w j => w - ⟪x j, w⟫_ℝ • x j) w

/-! ### Dot products -/

theorem dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Cauchy-Schwarz for the dot product. -/
theorem dot_le (u v : n → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, pow_two] using h

theorem mulVec_dot (X : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    (X *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Xᵀ *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec u Xᵀ v, Matrix.vecMul_transpose]

theorem dot_gram (X : Matrix m n ℝ) (v : n → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
  rw [mulVec_dot X v (X *ᵥ v), Matrix.mulVec_mulVec]

/-! ### Sum of squared entries -/

theorem trace_eq_sum (X Y : Matrix m n ℝ) : (Xᵀ * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem fs_eq_trace (X : Matrix m n ℝ) : fs X = (Xᵀ * X).trace := by
  rw [trace_eq_sum]
  simp only [fs, pow_two]

theorem fs_transpose (X : Matrix m n ℝ) : fs Xᵀ = fs X := by
  simp only [fs, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem fs_nonneg (X : Matrix m n ℝ) : 0 ≤ fs X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fs_eq_col (X : Matrix m n ℝ) : fs X = ∑ j, X.col j ⬝ᵥ X.col j := by
  rw [← fs_transpose X]
  simp only [fs, dotProduct, pow_two, Matrix.transpose_apply, Matrix.col_apply]

theorem fs_mul_sum (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    fs (X * Y) = ∑ j, (X *ᵥ Y.col j) ⬝ᵥ (X *ᵥ Y.col j) := by
  rw [fs_eq_col]
  rfl

theorem fs_smul (c : ℝ) (X : Matrix m n ℝ) : fs (c • X) = c ^ 2 * fs X := by
  simp only [fs, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem fs_add (X Y : Matrix m n ℝ) : fs (X + Y) = fs X + fs Y + 2 * (Xᵀ * Y).trace := by
  rw [trace_eq_sum]
  simp only [fs, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mulVec_le_fs (X : Matrix m n ℝ) (v : n → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ fs X * (v ⬝ᵥ v) := by
  have h : ∀ i, (X *ᵥ v) i * (X *ᵥ v) i ≤ (∑ j, X i j ^ 2) * (v ⬝ᵥ v) := by
    intro i
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X i j) v
    have h2 : (X *ᵥ v) i = ∑ j, X i j * v j := rfl
    have h3 : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp only [dotProduct, pow_two]
    rw [h2, h3, ← pow_two]
    exact h1
  calc (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = ∑ i, (X *ᵥ v) i * (X *ᵥ v) i := rfl
    _ ≤ ∑ i, (∑ j, X i j ^ 2) * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ => h i
    _ = fs X * (v ⬝ᵥ v) := by rw [← Finset.sum_mul]; rfl

/-- Cauchy-Schwarz for the trace pairing. -/
theorem trace_mul_le (X Y : Matrix m n ℝ) : (Xᵀ * Y).trace ≤ √(fs X) * √(fs Y) := by
  have hXY : (Xᵀ * Y).trace = ∑ q : m × n, X q.1 q.2 * Y q.1 q.2 := by
    rw [trace_eq_sum]
    exact (Fintype.sum_prod_type fun q : m × n => X q.1 q.2 * Y q.1 q.2).symm
  have hf : ∀ Z : Matrix m n ℝ, fs Z = ∑ q : m × n, Z q.1 q.2 ^ 2 := by
    intro Z
    exact (Fintype.sum_prod_type fun q : m × n => Z q.1 q.2 ^ 2).symm
  rw [hXY, hf X, hf Y]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun q : m × n => X q.1 q.2)
    (fun q : m × n => Y q.1 q.2)

theorem sqrt_fs_add (X Y : Matrix m n ℝ) : √(fs (X + Y)) ≤ √(fs X) + √(fs Y) := by
  have hX := Real.sq_sqrt (fs_nonneg X)
  have hY := Real.sq_sqrt (fs_nonneg Y)
  have ht := trace_mul_le X Y
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hsq : (√(fs X) + √(fs Y)) ^ 2 = √(fs X) ^ 2 + √(fs Y) ^ 2 + 2 * (√(fs X) * √(fs Y)) := by
    ring
  rw [fs_add, hsq, hX, hY]
  linarith

/-! ### Contractions -/

theorem le_of_sq_le_mul {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (h : s ^ 2 ≤ a * s) : s ≤ a := by
  by_contra hlt
  have hlt' : a < s := not_le.mp hlt
  have hpos : 0 < s := lt_of_le_of_lt ha hlt'
  have h1 : a * s < s * s := mul_lt_mul_of_pos_right hlt' hpos
  rw [pow_two] at h
  linarith

theorem Contr.one [DecidableEq n] : Contr (1 : Matrix n n ℝ) := by
  intro v
  rw [Matrix.one_mulVec]

theorem Contr.mul {X : Matrix m n ℝ} {Y : Matrix n p ℝ} (hX : Contr X) (hY : Contr Y) :
    Contr (X * Y) := by
  intro v
  rw [← Matrix.mulVec_mulVec]
  exact (hX (Y *ᵥ v)).trans (hY v)

theorem Contr.pow [DecidableEq n] {X : Matrix n n ℝ} (hX : Contr X) (k : ℕ) : Contr (X ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Contr.one
  | succ k ih => rw [pow_succ]; exact Contr.mul ih hX

theorem Contr.transpose {X : Matrix m n ℝ} (hX : Contr X) : Contr Xᵀ := by
  intro v
  have h1 : (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) = v ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ v)) := by
    have h := mulVec_dot Xᵀ v (Xᵀ *ᵥ v)
    rwa [Matrix.transpose_transpose] at h
  have h2 := dot_le v (X *ᵥ (Xᵀ *ᵥ v))
  rw [← h1] at h2
  have h3 : (v ⬝ᵥ v) * ((X *ᵥ (Xᵀ *ᵥ v)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ v)))
      ≤ (v ⬝ᵥ v) * ((Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v)) :=
    mul_le_mul_of_nonneg_left (hX (Xᵀ *ᵥ v)) (dot_self_nonneg v)
  exact le_of_sq_le_mul (dot_self_nonneg _) (dot_self_nonneg v) (h2.trans h3)

/-- A symmetric idempotent matrix is a contraction. -/
theorem contr_proj {P : Matrix n n ℝ} (hT : Pᵀ = P) (hI : P * P = P) : Contr P := by
  intro v
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dot_gram, hT, hI]
  have h2 := dot_le v (P *ᵥ v)
  rw [← h1] at h2
  exact le_of_sq_le_mul (dot_self_nonneg _) (dot_self_nonneg v) h2

theorem fs_mul_le_right {X : Matrix m n ℝ} (hX : Contr X) (Y : Matrix n p ℝ) :
    fs (X * Y) ≤ fs Y := by
  rw [fs_mul_sum, fs_eq_col Y]
  exact Finset.sum_le_sum fun j _ => hX (Y.col j)

theorem fs_mul_le_left {X : Matrix n p ℝ} (hX : Contr X) (Y : Matrix m n ℝ) :
    fs (Y * X) ≤ fs Y := by
  have h := fs_mul_le_right hX.transpose Yᵀ
  rwa [← Matrix.transpose_mul, fs_transpose, fs_transpose] at h

/-! ### A projection that kills given vectors -/

theorem vecMulVec_mulVec' (u v x : n → ℝ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The normalized rank-one matrix `u uᵀ / |u|²` for a vector fixed by the projection `P`. -/
theorem rankOne_facts {P : Matrix n n ℝ} (hT : Pᵀ = P) {u : n → ℝ} (hPu : P *ᵥ u = u)
    {r : ℝ} (hr : r = u ⬝ᵥ u) (hr0 : r ≠ 0) {q : Matrix n n ℝ} (hq : q = r⁻¹ • vecMulVec u u) :
    qᵀ = q ∧ P * q = q ∧ q * P = q ∧ q * q = q ∧ q.trace = 1 ∧
      ∀ x, q *ᵥ x = (r⁻¹ * (u ⬝ᵥ x)) • u := by
  have huP : u ᵥ* P = u := by
    rw [← Matrix.mulVec_transpose, hT, hPu]
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  · rw [hq, Matrix.mul_smul, Matrix.mul_vecMulVec, hPu]
  · rw [hq, Matrix.smul_mul, Matrix.vecMulVec_mul, huP]
  · rw [hq, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, ← hr]
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (r⁻¹ * u i * u j) * hrr
  · rw [hq, Matrix.trace_smul, Matrix.trace_vecMulVec, ← hr, smul_eq_mul, hrr]
  · intro x
    rw [hq, Matrix.smul_mulVec, vecMulVec_mulVec', smul_smul]

/-- One step: a projection can be shrunk by one dimension so that it kills one more vector. -/
theorem exists_proj_step [DecidableEq n] (P : Matrix n n ℝ) (hT : Pᵀ = P) (hI : P * P = P)
    (c : n → ℝ) : ∃ P' : Matrix n n ℝ, P'ᵀ = P' ∧ P' * P' = P' ∧ P' *ᵥ c = 0 ∧
      (∀ x, P *ᵥ x = 0 → P' *ᵥ x = 0) ∧ (1 - P').trace ≤ (1 - P).trace + 1 := by
  by_cases hu : P *ᵥ c = 0
  · exact ⟨P, hT, hI, hu, fun _ h => h, by linarith⟩
  obtain ⟨u, hud⟩ : ∃ u, u = P *ᵥ c := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = u ⬝ᵥ u := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Matrix n n ℝ, q = r⁻¹ • vecMulVec u u := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by
    intro h
    apply hu
    rw [← hud]
    apply dotProduct_self_eq_zero.mp
    rw [← hr, h]
  have hPu : P *ᵥ u = u := by
    rw [hud, Matrix.mulVec_mulVec, hI]
  have huc : u ⬝ᵥ c = r := by
    have h := mulVec_dot P c u
    rw [hT, hPu, ← hud] at h
    rw [hr, h, dotProduct_comm]
  obtain ⟨hqt, hPq, hqP, hqq, hqtr, hqx⟩ := rankOne_facts hT hPu hr hr0 hq
  refine ⟨P - q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, hT, hqt]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hI, hPq, hqP, hqq, sub_self, sub_zero]
  · rw [Matrix.sub_mulVec, ← hud, hqx, huc, inv_mul_cancel₀ hr0, one_smul, sub_self]
  · intro x hx
    have hux : u ⬝ᵥ x = 0 := by
      rw [hud, mulVec_dot, hT, hx, dotProduct_zero]
    rw [Matrix.sub_mulVec, hx, hqx, hux, mul_zero, zero_smul, sub_zero]
  · have h : 1 - (P - q) = (1 - P) + q := by abel
    rw [h, Matrix.trace_add, hqtr]

/-- For finitely many vectors there is a projection that kills them all and whose complement has
trace at most their number. -/
theorem exists_proj [DecidableEq n] (c : κ → n → ℝ) (s : Finset κ) :
    ∃ P : Matrix n n ℝ, Pᵀ = P ∧ P * P = P ∧ (∀ i ∈ s, P *ᵥ c i = 0) ∧
      (1 - P).trace ≤ (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, Matrix.transpose_one, Matrix.one_mul 1, ?_, ?_⟩
    · intro i hi
      exact absurd hi (Finset.notMem_empty i)
    · rw [sub_self, Matrix.trace_zero, Finset.card_empty, Nat.cast_zero]
  | insert a s ha ih =>
    obtain ⟨P, hT, hI, hk, htr⟩ := ih
    obtain ⟨P', hT', hI', hc', hk', htr'⟩ := exists_proj_step P hT hI (c a)
    refine ⟨P', hT', hI', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h]; exact hc'
      · exact hk' _ (hk i h)
    · rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith

/-! ### Few directions with a large image -/

/-- Diagonalization of a real symmetric matrix by an orthogonal matrix. -/
theorem exists_diag [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : Sᵀ = S) :
    ∃ (U : Matrix ι ι ℝ) (l : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ S = U * diagonal l * Uᵀ := by
  have h : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS
  have hstar : star (h.eigenvectorUnitary : Matrix ι ι ℝ)
      = (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hd : ((RCLike.ofReal : ℝ → ℝ) ∘ h.eigenvalues) = h.eigenvalues := by
    funext i
    simp
  refine ⟨(h.eigenvectorUnitary : Matrix ι ι ℝ), h.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hstar]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · rw [← hstar]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · have h3 := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hd, hstar] at h3
    exact h3

/-- The quadratic form of a diagonalized matrix. -/
theorem quad_diag [DecidableEq ι] (U : Matrix ι ι ℝ) (l w : ι → ℝ) :
    w ⬝ᵥ ((U * diagonal l * Uᵀ) *ᵥ w) = ∑ i, l i * (Uᵀ *ᵥ w) i ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

theorem exists_large [DecidableEq ι] (P : Matrix ι ι ℝ) :
    ∃ (e : ι → ι → ℝ) (B : Finset ι), (B.card : ℝ) ≤ 4 * fs P ∧
      ∀ w : ι → ℝ, (∀ i ∈ B, e i ⬝ᵥ w = 0) → 4 * ((P *ᵥ w) ⬝ᵥ (P *ᵥ w)) ≤ w ⬝ᵥ w := by
  obtain ⟨U, l, h1, h2, hS⟩ := exists_diag (Pᵀ * P)
    (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
  have hd : (P * U)ᵀ * (P * U) = diagonal l := by
    calc (P * U)ᵀ * (P * U) = Uᵀ * (Pᵀ * P) * U := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * diagonal l * (Uᵀ * U) := by
          rw [hS]; simp only [Matrix.mul_assoc]
      _ = diagonal l := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hl : ∀ i, 0 ≤ l i := by
    intro i
    have h := congrFun (congrFun hd i) i
    rw [Matrix.diagonal_apply_eq, Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg ((P * U) k i)
  have htr : ∑ i, l i = fs P := by
    rw [fs_eq_trace, hS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.trace_diagonal]
  refine ⟨fun i k => U k i, Finset.univ.filter fun i => 1 / 4 < l i, ?_, ?_⟩
  · have hc : ((Finset.univ.filter fun i => 1 / 4 < l i).card : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i => 1 / 4 < l i), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hc, ← htr, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hl i
    split_ifs with h
    · linarith
    · linarith
  · intro w hw
    have hP : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = ∑ i, l i * (Uᵀ *ᵥ w) i ^ 2 := by
      rw [dot_gram, hS, quad_diag]
    have hww : w ⬝ᵥ w = ∑ i, (Uᵀ *ᵥ w) i ^ 2 := by
      have h := dot_gram Uᵀ w
      rw [Matrix.transpose_transpose, h2, Matrix.one_mulVec] at h
      rw [← h]
      simp only [dotProduct, pow_two]
    rw [hP, hww, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : 1 / 4 < l i
    · have h0 : (Uᵀ *ᵥ w) i = 0 :=
        hw i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      rw [h0]
      simp
    · have h3 : 0 ≤ (1 / 4 - l i) * (Uᵀ *ᵥ w) i ^ 2 :=
        mul_nonneg (by linarith [not_lt.mp hi]) (sq_nonneg _)
      nlinarith

end CyclicKaczmarz
