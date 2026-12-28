import SigregWeight.Sharp

/-!
# The numbers of the page, for the nodes and weights of the code

* `code_curv_value`: `C = 2.4318`, rounded.
* `code_numbers`: with `2 + 6` views the condition of Theorem 4 holds for `λ ≥ 0.081` (`N = 256`, `n = 29000`), for
  `λ ≥ 0.068` (`N = 256`, `n = 1280000`) and for `λ ≥ 0.062` (`N = 4096`, `n = 10^8`).

Every exponential is a power of `exp (-9/512)`, `exp (-9 y / 256)`, and these are bounded by rational numbers.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

theorem exp_neg_le {y Q r : ℝ} (hQ0 : 0 < Q) (hQ : Q ≤ Real.exp y) (h : 1 ≤ r * Q) : Real.exp (-y) ≤ r := by
  have h1 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_left hQ (Real.exp_pos (-y)).le
  by_contra hc
  have h3 := mul_lt_mul_of_pos_right (not_le.1 hc) hQ0
  linarith

theorem le_exp_neg {y Q r : ℝ} (hr : 0 ≤ r) (hQ : Real.exp y ≤ Q) (h : r * Q ≤ 1) : r ≤ Real.exp (-y) := by
  have h1 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_left hQ hr
  by_contra hc
  have h3 := mul_lt_mul_of_pos_right (not_le.1 hc) (Real.exp_pos y)
  linarith

/-- Lower bound for `exp (-9/512)`. -/
theorem q_lower : (982575181 / 1000000000 : ℝ) ≤ Real.exp (-9 / 512) := by
  have h := Real.exp_bound' (x := 9 / 512) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have e : (-9 / 512 : ℝ) = -(9 / 512) := by ring
  rw [e]
  refine le_exp_neg (by norm_num) h ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- Upper bound for `exp (-9/512)`. -/
theorem q_upper : Real.exp (-9 / 512) ≤ (982575473 / 1000000000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := 9 / 512) (by norm_num) 4
  have e : (-9 / 512 : ℝ) = -(9 / 512) := by ring
  rw [e]
  refine exp_neg_le ?_ h ?_ <;> norm_num [sum_range_succ, Nat.factorial]

theorem q3_upper : Real.exp (-9 / 512) ^ 3 ≤ (237157993 / 250000000 : ℝ) :=
  (pow_le_pow_left₀ (Real.exp_pos _).le q_upper 3).trans (by norm_num)

/-- `C = 2.4318` for the nodes and weights of the code, up to rounding. -/
theorem code_curv_value : |curv codeT codeW - 2.4318| < 0.00005 := by
  have h1 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (982575181 / 1000000000 : ℝ) ^ (j ^ 2)
      ≤ ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) q_lower _)
      (mul_nonneg (trap_pos j).le (sq_nonneg _))
  have h2 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2)
      ≤ ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (982575473 / 1000000000 : ℝ) ^ (j ^ 2) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le q_upper _)
      (mul_nonneg (trap_pos j).le (sq_nonneg _))
  have h3 : (2.43176 * (4096 / 27) : ℝ) < ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (982575181 / 1000000000 : ℝ) ^ (j ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, trap]
    norm_num
  have h4 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (982575473 / 1000000000 : ℝ) ^ (j ^ 2) < (2.431845 * (4096 / 27) : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, trap]
    norm_num
  rw [code_curv, abs_lt]
  constructor <;> linarith

theorem node_exp (j : ℕ) (y : ℝ) : Real.exp (-((3 * j / 16 : ℝ) ^ 2 * y)) = Real.exp (-(9 * y / 256)) ^ (j ^ 2) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem codeT_ne (j : Fin 17) : codeT j ≠ 0 ↔ (j : ℕ) ≠ 0 := by
  simp [codeT]

/-- The condition of Theorem 4 for `2 + 6` views follows from an inequality between rational numbers. -/
theorem code_cond {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) {lam lam0 a α β : ℝ} (hl0 : 0 < lam0) (hl : lam0 ≤ lam)
    (ha : 0 ≤ a) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hα : Real.exp (-(9 * a / 256)) ≤ α)
    (hβ : Real.exp (-(9 * (2 * a - a ^ 2) / 256)) ≤ β)
    (hnum : 3 / 2 * a < lam0 * (3 / 4 * (3 / 16 * ∑ j ∈ range 17, trap j * (982575181 / 1000000000 : ℝ) ^ (j ^ 2)
          * (5 * (1 - β ^ (j ^ 2)) + 4 * (1 - α ^ (j ^ 2))))
        - ((N * 8 - 8) * (3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else trap j * (982575473 / 1000000000 : ℝ) ^ (j ^ 2)) / (n - 1)
          + 64 * (3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else trap j * (237157993 / 250000000 : ℝ) ^ (j ^ 2)) / (N * 8 - 8)))) :
    lam * ((N * ((8 : ℕ) : ℝ) - ((8 : ℕ) : ℝ)) * (∑ j with codeT j ≠ 0, codeW j) / (n - 1)
        + ((8 : ℕ) : ℝ) ^ 2 * (∑ j with codeT j ≠ 0, codeW j * gauss (codeT j) ^ 2) / (N * ((8 : ℕ) : ℝ) - ((8 : ℕ) : ℝ)))
      < (((8 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / ((8 : ℕ) : ℝ) * (lam * ∑ j, codeW j * ((((8 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - 1)
          * (1 - Real.exp (-(codeT j ^ 2 * (2 * a - a ^ 2))))
        + 2 * ((2 : ℕ) : ℝ) * (1 - Real.exp (-(codeT j ^ 2 * a)))) - 2 * a) := by
  have e8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [e8, e2]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := Real.exp_pos (-9 / 512)
  have b1 : ∑ j with codeT j ≠ 0, codeW j
      ≤ 3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else trap j * (982575473 / 1000000000 : ℝ) ^ (j ^ 2) := by
    rw [sum_filter, mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 3 / 16 * if j = 0 then 0 else trap j * (982575473 / 1000000000 : ℝ) ^ (j ^ 2))]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · rw [if_neg (fun h => (codeT_ne j).1 h hj), if_pos hj, mul_zero]
    · rw [if_pos ((codeT_ne j).2 hj), if_neg hj, codeW, codeT, gauss_node, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le q_upper _) (trap_pos _).le)
        (by norm_num)
  have b2 : ∑ j with codeT j ≠ 0, codeW j * gauss (codeT j) ^ 2
      ≤ 3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else trap j * (237157993 / 250000000 : ℝ) ^ (j ^ 2) := by
    rw [sum_filter, mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 3 / 16 * if j = 0 then 0 else trap j * (237157993 / 250000000 : ℝ) ^ (j ^ 2))]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · rw [if_neg (fun h => (codeT_ne j).1 h hj), if_pos hj, mul_zero]
    · rw [if_pos ((codeT_ne j).2 hj), if_neg hj, codeW, codeT, gauss_node]
      have h1 : 3 / 16 * trap j * Real.exp (-9 / 512) ^ ((j : ℕ) ^ 2) * (Real.exp (-9 / 512) ^ ((j : ℕ) ^ 2)) ^ 2
          = 3 / 16 * (trap j * (Real.exp (-9 / 512) ^ 3) ^ ((j : ℕ) ^ 2)) := by
        rw [← pow_mul, ← pow_mul]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q3_upper _)
        (trap_pos _).le) (by norm_num)
  have b3 : 3 / 16 * ∑ j ∈ range 17, trap j * (982575181 / 1000000000 : ℝ) ^ (j ^ 2)
        * (5 * (1 - β ^ (j ^ 2)) + 4 * (1 - α ^ (j ^ 2)))
      ≤ ∑ j, codeW j * ((8 - 2 - 1) * (1 - Real.exp (-(codeT j ^ 2 * (2 * a - a ^ 2))))
        + 2 * 2 * (1 - Real.exp (-(codeT j ^ 2 * a)))) := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => 3 / 16 * (trap j * (982575181 / 1000000000 : ℝ) ^ (j ^ 2)
      * (5 * (1 - β ^ (j ^ 2)) + 4 * (1 - α ^ (j ^ 2)))))]
    refine sum_le_sum fun j _ => ?_
    have hα0 : 0 ≤ α := (Real.exp_pos _).le.trans hα
    have hβ0 : 0 ≤ β := (Real.exp_pos _).le.trans hβ
    have p1 := pow_le_pow_left₀ (Real.exp_pos _).le hα ((j : ℕ) ^ 2)
    have p2 := pow_le_pow_left₀ (Real.exp_pos _).le hβ ((j : ℕ) ^ 2)
    have p3 : α ^ ((j : ℕ) ^ 2) ≤ 1 := pow_le_one₀ hα0 hα1
    have p4 : β ^ ((j : ℕ) ^ 2) ≤ 1 := pow_le_one₀ hβ0 hβ1
    have p5 := pow_le_pow_left₀ (by norm_num) q_lower ((j : ℕ) ^ 2)
    rw [codeW, codeT, gauss_node, node_exp, node_exp]
    have h1 : 3 / 16 * trap j * (982575181 / 1000000000 : ℝ) ^ ((j : ℕ) ^ 2)
        ≤ 3 / 16 * trap j * Real.exp (-9 / 512) ^ ((j : ℕ) ^ 2) :=
      mul_le_mul_of_nonneg_left p5 (mul_nonneg (by norm_num) (trap_pos _).le)
    have h0 : 0 ≤ 3 / 16 * trap j * Real.exp (-9 / 512) ^ ((j : ℕ) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (trap_pos _).le) (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul h1 (?_ : 5 * (1 - β ^ ((j : ℕ) ^ 2)) + 4 * (1 - α ^ ((j : ℕ) ^ 2)) ≤ _)
      (by linarith) h0)
    · ring
    · linarith
  have d1 : (0 : ℝ) < N * 8 - 8 := by linarith
  have d2 : (0 : ℝ) < n - 1 := by linarith
  have c1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b1 d1.le) d2.le
  have c2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 64)) d1.le
  have e64 : (8 : ℝ) ^ 2 = 64 := by norm_num
  rw [e64]
  generalize (3 / 16 * ∑ j ∈ range 17, trap j * (982575181 / 1000000000 : ℝ) ^ (j ^ 2)
    * (5 * (1 - β ^ (j ^ 2)) + 4 * (1 - α ^ (j ^ 2)))) = Gv at hnum b3
  generalize (N * 8 - 8 : ℝ) * (3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else
    trap j * (982575473 / 1000000000 : ℝ) ^ (j ^ 2)) / (n - 1) = X at hnum c1
  generalize 64 * (3 / 16 * ∑ j ∈ range 17, if j = 0 then 0 else
    trap j * (237157993 / 250000000 : ℝ) ^ (j ^ 2)) / (N * 8 - 8 : ℝ) = Y at hnum c2
  generalize (∑ j, codeW j * ((8 - 2 - 1) * (1 - Real.exp (-(codeT j ^ 2 * (2 * a - a ^ 2))))
    + 2 * 2 * (1 - Real.exp (-(codeT j ^ 2 * a))))) = S at b3 ⊢
  generalize (N * 8 - 8 : ℝ) * (∑ j with codeT j ≠ 0, codeW j) / (n - 1) = X' at c1 ⊢
  generalize 64 * (∑ j with codeT j ≠ 0, codeW j * gauss (codeT j) ^ 2) / (N * 8 - 8 : ℝ) = Y' at c2 ⊢
  have hP : 0 < 3 / 4 * Gv - (X + Y) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hl0.le (not_lt.1 hc)
    linarith
  have q1 := mul_le_mul_of_nonneg_right hl hP.le
  have q2 : lam * (3 / 4 * Gv - (X + Y)) ≤ lam * (3 / 4 * S - (X' + Y')) :=
    mul_le_mul_of_nonneg_left (by linarith) (hl0.le.trans hl)
  linarith

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {ν : Measure 𝓤} [IsProbabilityMeasure ν] {N n d : ℕ}

/-- **The numbers of Theorem 4**: `2 + 6` views, nodes and weights of the code, any dimension. -/
theorem code_numbers (hd : 0 < d) (hrich : ∃ ψ : 𝓤 → E d, Measurable ψ ∧ ν.map ψ = stdGaussian (E d)) {lam : ℝ}
    (hcase : (N = 256 ∧ n = 29000 ∧ 0.081 ≤ lam) ∨ (N = 256 ∧ n = 1280000 ∧ 0.068 ≤ lam) ∨
      (N = 4096 ∧ n = 100000000 ∧ 0.062 ≤ lam)) :
    ∃ h : Bool → Fin n → 𝓤 → E d, Admissible ν h ∧ ¬ Invariant ν 2 8 h ∧
      ∀ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' → Invariant ν 2 8 h' →
        loss ν 2 lam (test (M := Fin N × Fin 8) (sphereLaw d) codeT codeW) h
          < loss ν 2 lam (test (M := Fin N × Fin 8) (sphereLaw d) codeT codeW) h' := by
  have hquad : ∀ y : ℝ, 0 ≤ y → 0 < 1 + y + y ^ 2 / 2 ∧ 1 + y + y ^ 2 / 2 ≤ Real.exp y := fun y hy =>
    ⟨by positivity, Real.quadratic_le_exp_of_nonneg hy⟩
  rcases hcase with ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩
  · refine noisy_beats_invariant_sphere (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd _ code_nodes.nonneg
      (le_trans (by norm_num) hl) hrich ⟨33 / 500, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine code_cond (α := 49884119 / 50000000) (β := 199104517 / 200000000) (by norm_num) (by norm_num)
      (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · simp only [sum_range_succ, sum_range_zero, trap]
      norm_num
  · refine noisy_beats_invariant_sphere (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd _ code_nodes.nonneg
      (le_trans (by norm_num) hl) hrich ⟨7 / 250, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine code_cond (α := 99901611 / 100000000) (β := 998060697 / 1000000000) (by norm_num) (by norm_num)
      (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · simp only [sum_range_succ, sum_range_zero, trap]
      norm_num
  · refine noisy_beats_invariant_sphere (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd _ code_nodes.nonneg
      (le_trans (by norm_num) hl) hrich ⟨1 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine code_cond (α := 1999297 / 2000000) (β := 249825159 / 250000000) (by norm_num) (by norm_num)
      (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · exact exp_neg_le (hquad _ (by norm_num)).1 (hquad _ (by norm_num)).2 (by norm_num)
    · simp only [sum_range_succ, sum_range_zero, trap]
      norm_num

end SigregWeight
