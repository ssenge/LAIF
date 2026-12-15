import HalfGraph.QBound

/-!
# Theorem 1: the quantum query lower bound for learning column-permuted half graphs

Every quantum query algorithm that outputs the permutation `π` of the hidden matrix
`M[i, j] = 1 ↔ i ≥ π j` with error at most `ε < 1/2` on every `π` makes at least
`(1 - 2 √(ε(1-ε)))/2 · (n H_{n-1} - n + 1)/π` queries, where `H_{n-1} = 1 + 1/2 + ⋯ + 1/(n-1)`.
-/

namespace HalfGraph

open Finset Matrix

variable {n : ℕ}

/-- `‖Γ_q‖ ≤ π`. -/
theorem specNorm_restrict_le (hH : HilbertIneq) (q : Fin n × Fin n) :
    specNorm (advRestrict halfInput (gamma n) q) ≤ Real.pi := by
  obtain ⟨i, j⟩ := q
  refine specNorm_le_of_bilinear _ _ Real.pi_pos.le fun x y => ?_
  have hA : ∀ π π', 0 ≤ advRestrict halfInput (gamma n) (i, j) π π' := by
    intro π π'
    simp only [advRestrict, Matrix.of_apply]
    split_ifs
    · exact gamma_nonneg _ _
    · exact le_rfl
  have h := quad_nonneg hH i j (fun π => |x π|) (fun π => |y π|) (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)
  simp only [sq_abs] at h
  refine le_trans ?_ h
  simp only [dotProduct, Matrix.mulVec]
  refine sum_le_sum fun π _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun π' _ => ?_
  have := hA π π'
  calc x π * (advRestrict halfInput (gamma n) (i, j) π π' * y π')
      = (advRestrict halfInput (gamma n) (i, j) π π') * (x π * y π') := by ring
    _ ≤ (advRestrict halfInput (gamma n) (i, j) π π') * (|x π| * |y π'|) := by
        refine mul_le_mul_of_nonneg_left ?_ this
        rw [← abs_mul]; exact le_abs_self _
    _ = |x π| * ((advRestrict halfInput (gamma n) (i, j) π π') * |y π'|) := by ring

theorem iSup_specNorm_restrict_le (hH : HilbertIneq) :
    (⨆ q, specNorm (advRestrict halfInput (gamma n) q)) ≤ Real.pi :=
  Real.iSup_le (fun q => specNorm_restrict_le hH q) Real.pi_pos.le

/-- The closed form of the row sum. -/
theorem pairSum_closed (hn : 1 ≤ n) :
    pairSum n = n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1 := by
  rw [rowSum]
  have : ∀ d ∈ Ico 1 n, ((n : ℝ) - d) / d = n * (1 / (d : ℝ)) - 1 := by
    intro d hd
    have : (d : ℝ) ≠ 0 := by
      have := (Finset.mem_Ico.mp hd).1
      positivity
    field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hn]
  push_cast
  ring

/-- **Theorem 1.** For `n ≥ 2` and `0 ≤ ε < 1/2`, every quantum query algorithm that learns
the permutation behind the half graph with error at most `ε` makes at least
`(1 - 2 √(ε(1-ε)))/2 · (n H_{n-1} - n + 1)/π` queries. -/
theorem theorem1 (hadv : SpectralAdversary) (hH : HilbertIneq) (hn : 2 ≤ n) (ε : ℝ)
    (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QAlg (Fin n × Fin n) (Equiv.Perm (Fin n)) W T)
    (hA : ∀ π, 1 - ε ≤ A.prob (halfInput π) π) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 *
        ((n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1) / Real.pi) ≤ T := by
  have hne : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  have hmain := hadv (Equiv.Perm (Fin n)) (Fin n × Fin n) (Equiv.Perm (Fin n)) W halfInput id ε T A
    h0 h1 hA (gamma n) gamma_nonneg gamma_isSymm (by
      intro x y hxy
      have : x = y := hxy
      subst this
      exact gamma_diag_zero x)
  have hR : pairSum n ≤ specNorm (gamma n) :=
    specNorm_ge_of_rowsum (gamma n) (pairSum n) (by
      unfold pairSum
      refine sum_nonneg fun b _ => sum_nonneg fun a ha => ?_
      have : (a : ℝ) < b := by exact_mod_cast Finset.mem_range.mp ha
      have : (0 : ℝ) < (b : ℝ) - a := by linarith
      positivity) (fun x => gamma_rowsum x)
  have hc : 0 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
    have : Real.sqrt (ε * (1 - ε)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg (ε - 1 / 2)]
    linarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hsup := iSup_specNorm_restrict_le (n := n) hH
  have hpi := Real.pi_pos
  have key : (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * pairSum n ≤ T * Real.pi := by
    calc (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * pairSum n
        ≤ (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * specNorm (gamma n) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ T * ⨆ q, specNorm (advRestrict halfInput (gamma n) q) := hmain
      _ ≤ T * Real.pi := mul_le_mul_of_nonneg_left hsup hT
  rw [← pairSum_closed (by omega), ← mul_div_assoc, div_le_iff₀ hpi]
  exact key

/-- `log n ≤ H_{n-1}`. -/
theorem log_le_harmonic_sum (hn : 1 ≤ n) :
    Real.log n ≤ ∑ d ∈ Ico 1 n, (1 : ℝ) / d := by
  have h := log_add_one_le_harmonic (n - 1)
  have e : ((n - 1 + 1 : ℕ) : ℝ) = n := by rw [Nat.sub_add_cancel hn]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [harmonic]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [add_comm (1 : ℝ) k, one_div]

/-- **Theorem 1, order of growth.** For `n ≥ 8` and error `ε = 1/3`, every algorithm of the model
makes at least `(1 - 2 √(2/9))/4 · n ln n / π` queries. -/
theorem theorem1_omega (hadv : SpectralAdversary) (hH : HilbertIneq) (hn : 8 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QAlg (Fin n × Fin n) (Equiv.Perm (Fin n)) W T)
    (hA : ∀ π, 1 - 1 / 3 ≤ A.prob (halfInput π) π) :
    (1 - 2 * Real.sqrt (2 / 9)) / 4 * (n * Real.log n) / Real.pi ≤ T := by
  have h := theorem1 hadv hH (by omega) (1 / 3) (by norm_num) (by norm_num) A hA
  have e : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
  rw [e] at h
  have hc : 0 ≤ 1 - 2 * Real.sqrt (2 / 9) := by
    have : Real.sqrt (2 / 9) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hlog2 : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.exp_pos 1]
  have hH' := log_le_harmonic_sum (n := n) (by omega)
  have hnpos : (0 : ℝ) < n := by positivity
  have hR : (n : ℝ) * Real.log n / 2 ≤ n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hH' hnpos.le, mul_le_mul_of_nonneg_left hlog2 hnpos.le]
  have hpi := Real.pi_pos
  refine le_trans ?_ h
  rw [div_le_iff₀ hpi]
  have : (1 - 2 * Real.sqrt (2 / 9)) / 2 * ((n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1) / Real.pi) *
      Real.pi = (1 - 2 * Real.sqrt (2 / 9)) / 2 * (n * (∑ d ∈ Ico 1 n, (1 : ℝ) / d) - n + 1) := by
    field_simp
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hR hc]

end HalfGraph
