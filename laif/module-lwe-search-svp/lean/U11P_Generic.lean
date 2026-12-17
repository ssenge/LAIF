import Mathlib

/-!
# Gaussian series on integer progressions
-/

namespace U11P

/-- The Gaussian of nonzero width is summable on the integers. -/
lemma summable_gaussian_int (s : ℝ) (hs : s ≠ 0) :
    Summable fun z : ℤ => Real.exp (-Real.pi * ((z : ℝ) / s) ^ 2) := by
  have hc : -Real.pi / s ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_ne_zero hs)
  have h := Real.summable_exp_nat_mul_of_ge hc (f := fun m => (m : ℝ) ^ 2)
    (fun m => by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) m))
  have hnat : Summable fun m : ℕ => Real.exp (-Real.pi * ((m : ℝ) / s) ^ 2) := by
    refine h.congr fun m => ?_
    simp only [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.cast_natCast] using hnat
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_div, neg_sq] using hnat

/-- Restriction to an arithmetic progression of nonzero step preserves summability. -/
lemma summable_gaussian_progression (b : ℤ) (n : ℕ) [NeZero n] (s : ℝ) (hs : s ≠ 0) :
    Summable fun k : ℤ =>
      Real.exp (-Real.pi * (((b : ℝ) + (k : ℝ) * n) / s) ^ 2) := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hi : Function.Injective (fun k : ℤ => b + k * (n : ℤ)) := by
    intro i j hij
    exact mul_right_cancel₀ hn (add_left_cancel hij)
  simpa only [Function.comp_def, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    (summable_gaussian_int s hs).comp_injective hi

end U11P
