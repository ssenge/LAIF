import CollListMain

/-!
# Cost of finding all preimages of the classes

For a class with `c` preimages of which two or more are known, the search for the `t = c - x₀` unknown
preimages has expected cost `Σ_{t' ≤ t} 34 a max{2, √(N/t')}` plus one failing schedule `2 (8 + J) a √N`.
This module bounds the sum by `(136 + 2 (8 + J)) a √(N c)`.
-/

namespace U02T1

open Finset Real

theorem findall_sum (N : ℝ) (hN : 0 ≤ N) (t : ℕ) (ht : (t : ℝ) ≤ N) :
    ∑ i ∈ range t, max 2 (√(N / ((i : ℝ) + 1))) ≤ 2 * t + 2 * √(N * t) := by
  have h1 : ∀ i ∈ range t, max 2 (√(N / ((i : ℝ) + 1))) ≤ 2 + √N * (1 / √((i : ℝ) + 1)) := by
    intro i _
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have : √(N / ((i : ℝ) + 1)) = √N * (1 / √((i : ℝ) + 1)) := by
      rw [Real.sqrt_div hN, div_eq_mul_one_div]
    refine max_le (by linarith [mul_nonneg (Real.sqrt_nonneg N) (by positivity : 0 ≤ 1 / √((i : ℝ) + 1))]) (by rw [this]; linarith)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have := CollList.reuse_sum t
  have h2 : √N * (2 * √(t : ℝ)) = 2 * √(N * t) := by
    rw [Real.sqrt_mul hN]; ring
  nlinarith [mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg N)]

/-- **Cost of FINDALL for one class** (the factor `a_G` is the cost of one trial step). -/
theorem findall_cost {N c a J : ℝ} {t : ℕ} (hN : 0 ≤ N) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hc : 1 ≤ c)
    (htc : (t : ℝ) ≤ c) (htN : (t : ℝ) ≤ N) :
    34 * a * (∑ i ∈ range t, max 2 (√(N / ((i : ℝ) + 1)))) + 2 * (8 + J) * a * √N
      ≤ (136 + 2 * (8 + J)) * a * √(N * c) := by
  have hs := findall_sum N hN t htN
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hNt : (t : ℝ) ≤ √(N * t) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hNc : √(N * t) ≤ √(N * c) := Real.sqrt_le_sqrt (by nlinarith)
  have hN1 : √N ≤ √(N * c) := Real.sqrt_le_sqrt (by nlinarith)
  have h1 : 34 * a * (∑ i ∈ range t, max 2 (√(N / ((i : ℝ) + 1)))) ≤ 34 * a * (4 * √(N * c)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h2 : 2 * (8 + J) * a * √N ≤ 2 * (8 + J) * a * √(N * c) :=
    mul_le_mul_of_nonneg_left hN1 (by positivity)
  nlinarith

/-- The `x₀ ≥ 2` known preimages make `t ≤ c - 2` unknown ones, and the sum over all classes is
`Õ(√N Σ √c_u)`. -/
theorem findall_total {N a J : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (t : ι → ℕ) (hN : 0 ≤ N)
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hc : ∀ i ∈ s, 1 ≤ c i) (htc : ∀ i ∈ s, (t i : ℝ) ≤ c i)
    (htN : ∀ i ∈ s, (t i : ℝ) ≤ N) :
    ∑ i ∈ s, (34 * a * (∑ k ∈ range (t i), max 2 (√(N / ((k : ℝ) + 1)))) + 2 * (8 + J) * a * √N)
      ≤ (136 + 2 * (8 + J)) * a * √N * ∑ i ∈ s, √(c i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (findall_cost hN ha hJ (hc i hi) (htc i hi) (htN i hi)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hN]; ring

/-! ## Non-vacuity -/

/-- One class of three elements, two known, `N = 4`: the hypotheses hold and the bound is not
trivially zero. -/
theorem findall_cost_content :
    34 * (1 : ℝ) * (∑ i ∈ range 1, max 2 (√((4 : ℝ) / ((i : ℝ) + 1)))) + 2 * (8 + 21) * 1 * √4
      ≤ (136 + 2 * (8 + 21)) * 1 * √(4 * 3) ∧ 0 < (136 + 2 * (8 + (21 : ℝ))) * 1 * √(4 * 3) :=
  ⟨findall_cost (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by positivity⟩

/-- Without `t ≤ c` the bound fails: `t = 100` unknown preimages of a class of size `1`. -/
theorem findall_cost_needs_t :
    ¬ (34 * (1 : ℝ) * (∑ i ∈ range 100, max 2 (√((100 : ℝ) / ((i : ℝ) + 1)))) + 2 * (8 + 0) * 1 * √100
      ≤ (136 + 2 * (8 + 0)) * 1 * √(100 * 1)) := by
  have h : ∑ i ∈ range 100, max 2 (√((100 : ℝ) / ((i : ℝ) + 1))) ≥ ∑ i ∈ range 100, (2 : ℝ) :=
    sum_le_sum fun i _ => le_max_left _ _
  simp only [sum_const, card_range] at h
  have : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [mul_one, show (100:ℝ) * 1 = 100 by norm_num, this]
  norm_num at h ⊢
  linarith

end U02T1
