import Mathlib
import U12Q1_Real
import CycF
/-! The rounded vector of a dilation and the lower bound `‖π_V a'‖ ≥ (79/80) ‖a'‖`. -/

namespace U12Q1
open Matrix Finset

/-- The rounded vector: divide `a` by the scale `m` (the largest absolute value of an entry) and
replace each entry by a nearest integer multiple of `2^{-p}`. -/
noncomputable def roundVec {n : ℕ} (a : Fin n → ℝ) (m : ℝ) (p : ℕ) : Fin n → ℝ :=
  fun i => (round (a i / m * 2 ^ p) : ℝ) / 2 ^ p

lemma roundVec_err {n : ℕ} (a : Fin n → ℝ) (m : ℝ) (p : ℕ) (i : Fin n) :
    |a i / m - roundVec a m p i| ≤ 1 / 2 ^ (p + 1) := by
  unfold roundVec
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have h := abs_sub_round (a i / m * 2 ^ p)
  have : a i / m - (round (a i / m * 2 ^ p) : ℝ) / 2 ^ p
      = (a i / m * 2 ^ p - round (a i / m * 2 ^ p)) / 2 ^ p := by field_simp
  rw [this, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity), pow_succ]
  nlinarith

lemma dot_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, vecMul_transpose]

lemma dot_self_nonneg' {n : ℕ} (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

/-- Contraction by a symmetric idempotent matrix. -/
lemma nsq_proj_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hPs : Pᵀ = P) (hPi : P * P = P)
    (z : Fin n → ℝ) : CycF.nsq (P *ᵥ z) ≤ CycF.nsq z := by
  unfold CycF.nsq
  have h1 : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
    rw [← dot_transpose, hPs, Matrix.mulVec_mulVec, hPi]
  have h2 := dot_self_nonneg' (z - P *ᵥ z)
  have h3 : (z - P *ᵥ z) ⬝ᵥ (z - P *ᵥ z)
      = z ⬝ᵥ z - 2 * (z ⬝ᵥ (P *ᵥ z)) + (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (P *ᵥ z) z]; ring
  linarith


lemma norm_sq_toLp {n : ℕ} (f : Fin n → ℝ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin n))‖ ^ 2 = CycF.nsq f := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [CycF.nsq, dotProduct, sq, Real.norm_eq_abs, abs_mul_abs_self]

/-- **Rounded projection bound.** Let `P` be a symmetric idempotent matrix (the orthogonal
projection onto `V`), `a ≠ 0` a vector of `V` whose entries have largest absolute value `m`, and `a'`
the rounded vector with precision `p = roundP n`, `n ≥ 2`. Then
`‖P a'‖² ≥ (79/80)² ‖a'‖²`. -/
theorem rounded_projection_bound {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P) (a : Fin n → ℝ) (m : ℝ) (hm : 0 < m)
    (hle : ∀ i, |a i| ≤ m) (hex : ∃ i, |a i| = m) (hPa : P *ᵥ a = a) :
    (79 / 80) ^ 2 * CycF.nsq (roundVec a m (roundP n)) ≤ CycF.nsq (P *ᵥ roundVec a m (roundP n)) ∧
      0 < CycF.nsq (roundVec a m (roundP n)) := by
  set p := roundP n with hp
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (m⁻¹ • a) with hx
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (roundVec a m p) with hy
  let Pl : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toLpLin 2 2 P
  have hPl : ∀ f : Fin n → ℝ, Pl (WithLp.toLp 2 f) = WithLp.toLp 2 (P *ᵥ f) := fun f => by
    simp [Pl, Matrix.toLpLin_toLp]
  have hcontr : ∀ z, ‖Pl z‖ ≤ ‖z‖ := by
    intro z
    obtain ⟨f, rfl⟩ : ∃ f, z = WithLp.toLp 2 f := ⟨z.ofLp, rfl⟩
    rw [hPl]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_toLp, norm_sq_toLp]; exact nsq_proj_le P hPs hPi f
  have hx1 : 1 ≤ ‖x‖ := by
    obtain ⟨i, hi⟩ := hex
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
      rw [hx, norm_sq_toLp]
      unfold CycF.nsq
      have : (m⁻¹ • a) i * (m⁻¹ • a) i = 1 := by
        have : |a i| * |a i| = m * m := by rw [hi]
        simp only [Pi.smul_apply, smul_eq_mul]
        have h' : a i * a i = m * m := by rw [← abs_mul_abs_self (a i)]; exact this
        field_simp; linarith
      calc (1 : ℝ) = (m⁻¹ • a) i * (m⁻¹ • a) i := this.symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => (m⁻¹ • a) j * (m⁻¹ • a) j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg x]
  have hPx : Pl x = x := by
    rw [hx, hPl]; congr 1
    rw [Matrix.mulVec_smul, hPa]
  have hxy : ‖x - y‖ ≤ 1 / (80 * n) := by
    have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt n * (1 / 2 ^ (p + 1))) ^ 2 := by
      have : x - y = WithLp.toLp 2 (m⁻¹ • a - roundVec a m p) := rfl
      rw [this, norm_sq_toLp, mul_pow, Real.sq_sqrt (by positivity)]
      unfold CycF.nsq dotProduct
      calc ∑ i, (m⁻¹ • a - roundVec a m p) i * (m⁻¹ • a - roundVec a m p) i
          ≤ ∑ _i : Fin n, (1 / 2 ^ (p + 1)) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have h := roundVec_err a m p i
            have : (m⁻¹ • a - roundVec a m p) i = a i / m - roundVec a m p i := by
              simp [div_eq_inv_mul]
            rw [this, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = n * (1 / 2 ^ (p + 1)) ^ 2 := by simp
    have h2 := round_error_le n (by omega)
    exact (abs_le_of_sq_le_sq' (by simpa using hsq) (by positivity)).2.trans h2
  have := proj_lower_bound Pl hcontr x y n hn hx1 hPx hxy
  have hy0 : 0 < ‖y‖ := by
    have h160 : 1 / (80 * (n : ℝ)) ≤ 1 / 160 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  refine ⟨?_, ?_⟩
  · have h3 := sq_le_sq' (by nlinarith [norm_nonneg y, norm_nonneg (Pl y)]) this
    rw [mul_pow, hy, hPl, norm_sq_toLp, norm_sq_toLp] at h3
    exact h3
  · rw [← norm_sq_toLp]; exact pow_pos hy0 2

end U12Q1
