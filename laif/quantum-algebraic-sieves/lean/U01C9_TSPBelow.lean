import Mathlib

namespace U01C9

/-- The base of the quantum TSP cost per vertex: `(8/3)^(1/2)`, about `1.6330`. -/
noncomputable def tspBase : ℝ := Real.sqrt (8 / 3)

/-- Cost of the TSP algorithm up to polynomial factors: `w * (8/3)^(n/2)`, for total weight `w`. -/
noncomputable def tspCost (w : ℝ) (n : ℕ) : ℝ := w * tspBase ^ n

lemma tspBase_pos : 0 < tspBase := Real.sqrt_pos.mpr (by norm_num)

lemma tspBase_lt : tspBase < 1.6331 := by
  unfold tspBase
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma tspBase_sq : tspBase ^ 2 = 8 / 3 := by
  unfold tspBase
  rw [Real.sq_sqrt (by norm_num)]

/-- `w * (8/3)^(n/2) = tspCost w n`, with the half power written as a square root power. -/
lemma tspCost_eq_rpow (w : ℝ) (n : ℕ) : tspCost w n = w * (8 / 3 : ℝ) ^ ((n : ℝ) / 2) := by
  unfold tspCost tspBase
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 2
  ring

/-- Claim C9: if the total weight satisfies `w < 1.0578^n`, the TSP cost `w (8/3)^(n/2)`
is below `1.728^n`, for every `n`. -/
theorem tsp_below_1728 (w : ℝ) (n : ℕ) (hw : w < (1.0578 : ℝ) ^ n) :
    tspCost w n < (1.728 : ℝ) ^ n := by
  unfold tspCost
  have hs : 0 < tspBase ^ n := pow_pos tspBase_pos n
  have h1 : tspBase ^ n ≤ (1.6331 : ℝ) ^ n := pow_le_pow_left₀ tspBase_pos.le tspBase_lt.le n
  calc w * tspBase ^ n < (1.0578 : ℝ) ^ n * tspBase ^ n := mul_lt_mul_of_pos_right hw hs
    _ ≤ (1.0578 : ℝ) ^ n * (1.6331 : ℝ) ^ n := by
        gcongr
    _ = (1.0578 * 1.6331 : ℝ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (1.728 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n

/-- The same with a polynomial factor `p n ≥ 0` carried on both sides. -/
theorem tsp_below_1728_poly (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (w : ℝ) (n : ℕ)
    (hw : w < (1.0578 : ℝ) ^ n) :
    p n * tspCost w n < p n * (1.728 : ℝ) ^ n :=
  mul_lt_mul_of_pos_left (tsp_below_1728 w n hw) (hp n)

/-- Sharpness of the arithmetic: `1.728 / 1.6330 > 1.0578`, so the threshold `1.0578` is admissible. -/
theorem threshold_value : (1.0578 : ℝ) * 1.6331 < 1.728 := by norm_num

/-! ### Non-vacuity -/

/-- The hypothesis can hold with positive weight, and then the cost is below `1.728^n`. -/
theorem tsp_below_1728_instance :
    ∃ (w : ℝ) (n : ℕ), 0 < w ∧ 1 ≤ n ∧ w < (1.0578 : ℝ) ^ n ∧ tspCost w n < (1.728 : ℝ) ^ n := by
  refine ⟨1, 1, by norm_num, le_refl _, by norm_num, tsp_below_1728 1 1 (by norm_num)⟩

/-- Without the hypothesis on `w` the conclusion fails: weight `2^n` gives cost above `1.728^n`. -/
theorem tsp_below_1728_needs_hyp :
    ∃ (w : ℝ) (n : ℕ), (1.0578 : ℝ) ^ n ≤ w ∧ (1.728 : ℝ) ^ n ≤ tspCost w n := by
  refine ⟨2, 1, by norm_num, ?_⟩
  unfold tspCost
  have : (1.6 : ℝ) < tspBase := by
    unfold tspBase
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  norm_num; linarith

end U01C9
