import U05W1_Orders

/-!
# The tail bound for the real shape statistic
-/

open Polynomial Filter

namespace U05W1

/-- The tail bound for the lcm of the factorization shape follows from [1, Theorem 4]. -/
theorem shapeTail_of_dp (h : DixonPanarioThm1) : U05CM.ShapeTail shapeOrders := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨n0, hn0⟩ := H τ hτ
  refine Filter.eventually_atTop.mpr ⟨n0, fun n hn q hq => ?_⟩
  letI := (fieldOf q hq).fld
  letI := (fieldOf q hq).fin
  rw [count_shapeOrders hq τ]
  have h1 := hn0 n hn (fieldOf q hq).F
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h2 : Real.exp (-τ / 4) = Real.exp (-(τ / 4)) := by rw [neg_div]
  rw [h2] at h1
  calc (q : ℝ) ^ n * ∑ l ∈ Phi n τ, w n (fieldOf q hq).F l
      ≤ (q : ℝ) ^ n * (c * Real.exp (-(τ / 4))) := mul_le_mul_of_nonneg_left h1 hq0
    _ = c * Real.exp (-(τ / 4)) * (q : ℝ) ^ n := by ring

end U05W1
