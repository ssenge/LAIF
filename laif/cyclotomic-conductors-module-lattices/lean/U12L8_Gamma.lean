import Mathlib

/-!
# Gamma function bound `Γ(x+1) ≤ (x+1)^x`

Elementary upper bound for the Gamma function on `x ≥ 0`, used for the volume of the ball of radius `1/2`
in the Gaussian sum estimate over cosets (Lemma 8).
-/

open Real

namespace U12L8

/-- On `[0,1]`: `Γ(x+1) ≤ 1`, by log-convexity between `Γ(1) = Γ(2) = 1`. -/
theorem gamma_le_one_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.Gamma (x + 1) ≤ 1 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  rcases h1.eq_or_lt with rfl | hlt
  · norm_num [Real.Gamma_two]
  have hb : 0 < x := hpos
  have ha : 0 < 1 - x := by linarith
  have key := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 2) (a := 1 - x) (b := x)
    one_pos two_pos ha hb (by ring)
  have e : (1 - x) * 1 + x * 2 = x + 1 := by ring
  rw [e, Real.Gamma_one, Real.Gamma_two] at key
  simpa using key

/-- `Γ(x+1) ≤ (x+1)^x` for every `x ≥ 0`. -/
theorem gamma_upper (x : ℝ) (hx : 0 ≤ x) : Real.Gamma (x + 1) ≤ (x + 1) ^ x := by
  have main : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x < n → Real.Gamma (x + 1) ≤ (x + 1) ^ x := by
    intro n
    induction n with
    | zero => intro x h0 h1; simp at h1; linarith
    | succ n ih =>
      intro x h0 h1
      by_cases hx1 : x ≤ 1
      · exact (gamma_le_one_of_mem_Icc h0 hx1).trans
          (Real.one_le_rpow (by linarith) h0)
      · rw [not_le] at hx1
        have hxpos : 0 < x := by linarith
        have h2 : x - 1 < n := by push_cast at h1; linarith
        have ih' := ih (x - 1) (by linarith) h2
        have e : x - 1 + 1 = x := by ring
        rw [e] at ih'
        have hG : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hxpos.ne'
        have hxx : x * x ^ (x - 1) = x ^ x := by
          rw [← Real.rpow_one_add' hxpos.le (by linarith)]; congr 1; ring
        calc Real.Gamma (x + 1) = x * Real.Gamma x := hG
          _ ≤ x * x ^ (x - 1) := mul_le_mul_of_nonneg_left ih' hxpos.le
          _ = x ^ x := hxx
          _ ≤ (x + 1) ^ x := Real.rpow_le_rpow hxpos.le (by linarith) h0
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact main n x hx hn

end U12L8
