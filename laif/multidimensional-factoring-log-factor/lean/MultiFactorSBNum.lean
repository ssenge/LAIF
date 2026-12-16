import Mathlib
import MultiFactorSBCount
namespace MultiFactor

open Finset Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false

/-- `4 n^5 (5/2)^n ≤ e^n` for large `n`. -/
lemma eventually_poly_le : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 4 * (n : ℝ) ^ 5 * (5 / 2 : ℝ) ^ n ≤ Real.exp n := by
  have hr : (1 : ℝ) < Real.exp 1 / (5 / 2) := by
    rw [lt_div_iff₀ (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have h := tendsto_pow_const_div_const_pow_of_one_lt 5 hr
  have h2 := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp h2
  refine ⟨n0, fun n hn => ?_⟩
  have h3 := hn0 n hn
  have hpos : (0 : ℝ) < (Real.exp 1 / (5 / 2)) ^ n := by positivity
  rw [div_lt_iff₀ hpos] at h3
  have e : Real.exp n = (Real.exp 1 / (5 / 2)) ^ n * (5 / 2 : ℝ) ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num), ← Real.exp_nat_mul]; simp
  rw [e]
  have h5 : (0 : ℝ) < (5 / 2 : ℝ) ^ n := by positivity
  nlinarith

/-- The arithmetic of the proof of [1, Thm 3.18]: `n^{3/2} M H₁ ≤ e^{42 n}`. -/
lemma norm_bound_arith (d r M : ℕ) (hd : 1 ≤ d)
    (hM : (M : ℝ) ≤ Real.exp (10 * (d : ℝ)))
    (hnum : 4 * ((d + r : ℕ) : ℝ) ^ 5 * (5 / 2 : ℝ) ^ (d + r) ≤ Real.exp ((d + r : ℕ) : ℝ)) :
    Real.sqrt ((d + r : ℕ) : ℝ) ^ 3 * M *
        ((⌈(d : ℝ) * ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)⌉₊ *
          (d * ⌈Real.exp (31 * ((d + r : ℕ) : ℝ))⌉₊ : ℕ) : ℕ) : ℝ) ≤
      Real.exp (42 * ((d : ℝ) + r)) := by
  set n : ℕ := d + r with hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hn1 : (1 : ℝ) ≤ n := hd1.trans hdn
  have hnr : (n : ℝ) = d + r := by rw [hn]; push_cast; rfl
  set A : ℝ := (d : ℝ) * n * (5 / 2 : ℝ) ^ n with hA
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hn1) this
  have hk : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A by linarith); linarith
  have hE1 : (1 : ℝ) ≤ Real.exp (31 * (n : ℝ)) := Real.one_le_exp (by positivity)
  have hceil : (⌈Real.exp (31 * (n : ℝ))⌉₊ : ℝ) ≤ 2 * Real.exp (31 * (n : ℝ)) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (31 * (n : ℝ)) by positivity); linarith
  have hsq : Real.sqrt n ^ 3 ≤ (n : ℝ) ^ 2 := by
    have h1 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    calc Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := by rw [h2]; gcongr
      _ = (n : ℝ) ^ 2 := by ring
  have hM' : (M : ℝ) ≤ Real.exp (10 * (n : ℝ)) :=
    hM.trans (Real.exp_le_exp.mpr (by nlinarith))
  push_cast
  have hpos1 : (0 : ℝ) ≤ (⌈A⌉₊ : ℝ) := by positivity
  have e42 : Real.exp (42 * ((d : ℝ) + r)) = Real.exp (10 * (n : ℝ)) * Real.exp (31 * (n : ℝ)) *
      Real.exp (n : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hnr]; ring
  rw [e42]
  have hexpn : 4 * (n : ℝ) ^ 5 * (5 / 2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := hnum
  have hbig : Real.sqrt n ^ 3 * M * (⌈A⌉₊ * (d * ⌈Real.exp (31 * (n : ℝ))⌉₊)) ≤
      (n : ℝ) ^ 2 * Real.exp (10 * (n : ℝ)) * ((2 * A) * (d * (2 * Real.exp (31 * (n : ℝ))))) := by
    gcongr <;> first | assumption | positivity
  refine hbig.trans ?_
  have : (n : ℝ) ^ 2 * Real.exp (10 * (n : ℝ)) * ((2 * A) * (d * (2 * Real.exp (31 * (n : ℝ))))) =
      (4 * (d : ℝ) ^ 2 * n ^ 3 * (5 / 2 : ℝ) ^ n) * (Real.exp (10 * (n : ℝ)) *
        Real.exp (31 * (n : ℝ))) := by rw [hA]; ring
  rw [this]
  have hd2 : (d : ℝ) ^ 2 * n ^ 3 ≤ (n : ℝ) ^ 5 := by
    calc (d : ℝ) ^ 2 * n ^ 3 ≤ (n : ℝ) ^ 2 * n ^ 3 := by gcongr
      _ = _ := by ring
  have hex : 0 < Real.exp (10 * (n : ℝ)) * Real.exp (31 * (n : ℝ)) := by positivity
  have h5 : (0 : ℝ) < (5 / 2 : ℝ) ^ n := by positivity
  have h4 : 4 * (d : ℝ) ^ 2 * n ^ 3 * (5 / 2 : ℝ) ^ n ≤ 4 * (n : ℝ) ^ 5 * (5 / 2 : ℝ) ^ n := by
    have h6 : 4 * ((d : ℝ) ^ 2 * n ^ 3) ≤ 4 * (n : ℝ) ^ 5 := by linarith [hd2]
    calc 4 * (d : ℝ) ^ 2 * n ^ 3 * (5 / 2 : ℝ) ^ n = (4 * ((d : ℝ) ^ 2 * n ^ 3)) * (5 / 2 : ℝ) ^ n := by ring
      _ ≤ (4 * (n : ℝ) ^ 5) * (5 / 2 : ℝ) ^ n := by gcongr
  calc (4 * (d : ℝ) ^ 2 * n ^ 3 * (5 / 2 : ℝ) ^ n) * (Real.exp (10 * (n : ℝ)) * Real.exp (31 * (n : ℝ)))
      ≤ (4 * (n : ℝ) ^ 5 * (5 / 2 : ℝ) ^ n) * (Real.exp (10 * (n : ℝ)) * Real.exp (31 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h4 hex.le
    _ ≤ Real.exp (n : ℝ) * (Real.exp (10 * (n : ℝ)) * Real.exp (31 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hexpn hex.le
    _ = _ := by ring

end MultiFactor
