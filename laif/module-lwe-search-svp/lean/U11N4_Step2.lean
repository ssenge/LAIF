import Mathlib
import U11N4_Iface

/-!
# Real arithmetic of the second step of the nearly orthogonal vector

If the two matrices `G'_b` (for `b` in `Bool`) are within Frobenius distance `ϖ/(100 n²)` of the
means `G_b`, one mean has trace at least `ϖ/4 - 3 m' ε'` in absolute value, and `w^T G_b` is small
for `w` in `S`, then a column of the chosen `G'_b` whose diagonal entry has the largest absolute
value has norm at least `0.24 ϖ / n` and is nearly orthogonal to `S`.
-/

open Finset

namespace U11N4

variable {n : ℕ}

theorem frobM_nonneg (G : Mat n) : 0 ≤ frobM G := Real.sqrt_nonneg _

theorem frobM_sq (G : Mat n) : frobM G ^ 2 = ∑ i, ∑ k, G i k ^ 2 := by
  unfold frobM
  exact Real.sq_sqrt (by positivity)

/-- A column has norm at most the Frobenius norm. -/
theorem norm_colM_le (G : Mat n) (k : Fin n) : ‖colM G k‖ ≤ frobM G := by
  apply le_of_sq_le_sq _ (frobM_nonneg G)
  rw [frobM_sq, EuclideanSpace.norm_sq_eq]
  simp only [colM, Real.norm_eq_abs, sq_abs]
  calc ∑ i, G i k ^ 2 ≤ ∑ k', ∑ i, G i k' ^ 2 :=
        Finset.single_le_sum (f := fun k' => ∑ i, G i k' ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ k)
    _ = ∑ i, ∑ k, G i k ^ 2 := Finset.sum_comm

/-- An entry has absolute value at most the Frobenius norm. -/
theorem abs_entry_le (G : Mat n) (i k : Fin n) : |G i k| ≤ frobM G := by
  have h1 : |G i k| = ‖colM G k i‖ := by simp [colM]
  rw [h1]
  exact (PiLp.norm_apply_le (colM G k) i).trans (norm_colM_le G k)

/-- The trace of a matrix is at most `√n` times its Frobenius norm. -/
theorem abs_trace_le (G : Mat n) : |Matrix.trace G| ≤ Real.sqrt n * frobM G := by
  have h1 : (∑ i, G i i) ^ 2 ≤ n * ∑ i, G i i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => G i i)
    simpa using this
  have h2 : ∑ i, G i i ^ 2 ≤ frobM G ^ 2 := by
    rw [frobM_sq]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun k => G i k ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h3 : (Matrix.trace G) ^ 2 ≤ (Real.sqrt n * frobM G) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : Matrix.trace G = ∑ i, G i i := rfl
    rw [this]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 : 0 ≤ Real.sqrt n * frobM G := mul_nonneg (Real.sqrt_nonneg _) (frobM_nonneg G)
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 h0)

theorem inner_colM (G : Mat n) (k : Fin n) (w : Vsp n) :
    inner ℝ (colM G k) w = ∑ i, w i * G i k := by
  simp [colM, PiLp.inner_apply, mul_comm]

theorem abs_sum_vecM (G : Mat n) (k : Fin n) (w : Vsp n) :
    |∑ i, w i * G i k| ≤ ‖vecM G w‖ := by
  have := PiLp.norm_apply_le (vecM G w) k
  simpa [vecM] using this

theorem col_sub_inner (G G' : Mat n) (k : Fin n) (w : Vsp n) :
    inner ℝ (colM G' k) w = inner ℝ (colM G k) w + inner ℝ (colM (G' - G) k) w := by
  simp only [inner_colM, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The real arithmetic of the case `Θ < θ₀` of the second step. -/
theorem nearly_orthogonal_step2 {N : ℕ} (hn : 16 ≤ n) (hN : 2 * N ≤ n)
    {ϖ h m' ε' C : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (heh : Real.exp h ≤ 3 * Real.sqrt n)
    (S : Submodule ℝ (Vsp n)) (G G' : Bool → Mat n)
    (hclose : ∀ b, frobM (G' b - G b) ≤ ϖ / (100 * (n : ℝ) ^ 2))
    (htr : ∃ b₀, ϖ / 4 - 3 * m' * ε' ≤ |Matrix.trace (G b₀)|)
    (hGw : ∀ b, ∀ w ∈ S, ‖vecM (G b) w‖ ≤ 30 * m' * ε' * ‖w‖)
    (b : Bool) (hb : ∀ b', |Matrix.trace (G' b')| ≤ |Matrix.trace (G' b)|)
    (k : Fin n) (hk : ∀ l, |G' b l l| ≤ |G' b k k|) :
    0.24 * ϖ / n ≤ ‖colM (G' b) k‖ ∧
      ∀ w ∈ S, |inner ℝ (colM (G' b) k) w| ≤ ‖colM (G' b) k‖ / (8 * n) * ‖w‖ := by
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 4 ≤ Real.sqrt n := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnr
  have hs0 : 0 < Real.sqrt n := by linarith
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hh0 : 0 < h := by linarith
  -- the size of `m' ε'`
  have hmε0 : 0 ≤ m' * ε' := by positivity
  have hmε2 : m' * ε' * (n : ℝ) ^ 2 ≤ ϖ / 1600000 := by
    have hden : 0 < C * (n : ℝ) ^ 3 * m' * h := by positivity
    have h1 := (le_div_iff₀ hden).1 hε
    have hbig : (1600000 : ℝ) * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 3 * h := by
      have h2 : (100000 : ℝ) * 16 ≤ C * n := mul_le_mul hC hnr (by norm_num) (by linarith)
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have h4 : (1600000 : ℝ) * (n : ℝ) ^ 2 ≤ C * n * (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ C * (n : ℝ) ^ 3)]
    rw [le_div_iff₀ (by norm_num)]
    have h5 : m' * ε' * (1600000 * (n : ℝ) ^ 2) ≤ m' * ε' * (C * (n : ℝ) ^ 3 * h) :=
      mul_le_mul_of_nonneg_left hbig hmε0
    nlinarith
  have hmε : m' * ε' ≤ ϖ / 100000000 := by
    have h256 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : m' * ε' * 256 ≤ m' * ε' * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h256 hmε0
    nlinarith
  -- the trace of the chosen matrix
  obtain ⟨b₀, hb₀⟩ := htr
  have hd : ϖ / (100 * (n : ℝ) ^ 2) * Real.sqrt n ≤ ϖ / 6400 := by
    have : ϖ / (100 * (n : ℝ) ^ 2) * Real.sqrt n = ϖ / (100 * Real.sqrt n ^ 3) := by
      have h4 : (n : ℝ) ^ 2 = Real.sqrt n ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hss]
      rw [h4]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (64 : ℝ) ≤ Real.sqrt n ^ 3 := by nlinarith
    nlinarith
  have htr0 : |Matrix.trace (G' b₀ - G b₀)| ≤ ϖ / 6400 := by
    have h1 := abs_trace_le (G' b₀ - G b₀)
    refine h1.trans ?_
    calc Real.sqrt n * frobM (G' b₀ - G b₀) ≤ Real.sqrt n * (ϖ / (100 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hclose b₀) hs0.le
      _ ≤ ϖ / 6400 := by rw [mul_comm]; exact hd
  have htr1 : 0.24 * ϖ ≤ |Matrix.trace (G' b)| := by
    refine le_trans ?_ (hb b₀)
    have : Matrix.trace (G' b₀) = Matrix.trace (G b₀) + Matrix.trace (G' b₀ - G b₀) := by
      simp [Matrix.trace_sub]
    rw [this]
    have h3 : |Matrix.trace (G b₀)| - |Matrix.trace (G' b₀ - G b₀)| ≤
        |Matrix.trace (G b₀) + Matrix.trace (G' b₀ - G b₀)| := by
      have h5 : |Matrix.trace (G b₀)| ≤ |Matrix.trace (G b₀) + Matrix.trace (G' b₀ - G b₀)| +
          |Matrix.trace (G' b₀ - G b₀)| := by
        have := abs_sub (Matrix.trace (G b₀) + Matrix.trace (G' b₀ - G b₀))
          (Matrix.trace (G' b₀ - G b₀))
        simpa using this
      linarith
    have hm3 : 3 * m' * ε' ≤ 3 * (ϖ / 100000000) := by nlinarith
    nlinarith
  -- the diagonal entry
  have hdiag : 0.24 * ϖ / n ≤ |G' b k k| := by
    have h1 : |Matrix.trace (G' b)| ≤ ∑ i, |G' b i i| := by
      exact Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i, |G' b i i| ≤ ∑ _i : Fin n, |G' b k k| := Finset.sum_le_sum fun i _ => hk i
    have h3 : ∑ _i : Fin n, |G' b k k| = n * |G' b k k| := by simp
    rw [div_le_iff₀ hn0]
    nlinarith
  have hnorm : 0.24 * ϖ / n ≤ ‖colM (G' b) k‖ := by
    refine hdiag.trans ?_
    have := PiLp.norm_apply_le (colM (G' b) k) k
    simpa [colM] using this
  refine ⟨hnorm, fun w hw => ?_⟩
  rw [col_sub_inner (G b) (G' b) k w]
  refine (abs_add_le _ _).trans ?_
  have h1 : |inner ℝ (colM (G b) k) w| ≤ 30 * m' * ε' * ‖w‖ := by
    rw [inner_colM]
    exact (abs_sum_vecM (G b) k w).trans (hGw b w hw)
  have h2 : |inner ℝ (colM (G' b - G b) k) w| ≤ ϖ / (100 * (n : ℝ) ^ 2) * ‖w‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_colM_le _ k).trans (hclose b)) (norm_nonneg _)
  have hw0 := norm_nonneg w
  have hfin : 30 * m' * ε' + ϖ / (100 * (n : ℝ) ^ 2) ≤ ‖colM (G' b) k‖ / (8 * n) := by
    have hL : 0.24 * ϖ / n / (8 * n) ≤ ‖colM (G' b) k‖ / (8 * n) :=
      div_le_div_of_nonneg_right hnorm (by positivity)
    refine le_trans ?_ hL
    have e1 : 0.24 * ϖ / n / (8 * n) = 0.03 * ϖ / (n : ℝ) ^ 2 := by field_simp; ring
    have e2 : ϖ / (100 * (n : ℝ) ^ 2) = 0.01 * ϖ / (n : ℝ) ^ 2 := by field_simp; ring
    have e3 : 30 * m' * ε' ≤ 0.01 * ϖ / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [e1, e2]
    have : 0.03 * ϖ / (n : ℝ) ^ 2 = 0.01 * ϖ / (n : ℝ) ^ 2 + 0.02 * ϖ / (n : ℝ) ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ 0.02 * ϖ / (n : ℝ) ^ 2 := by positivity
    have : 0.01 * ϖ / (n : ℝ) ^ 2 + 0.01 * ϖ / (n : ℝ) ^ 2 ≤ 0.03 * ϖ / (n : ℝ) ^ 2 := by
      have h5 : 0.01 * ϖ / (n : ℝ) ^ 2 ≤ 0.02 * ϖ / (n : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      linarith
    linarith
  nlinarith

end U11N4
