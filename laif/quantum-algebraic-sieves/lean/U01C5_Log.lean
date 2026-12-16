import Mathlib

/-!
Rigorous rational bounds for the natural logarithm on `q > 1`, from the series of
`log q = 2 Σ x^(2k+1)/(2k+1)` with `x = (q-1)/(q+1)`.
-/

namespace U01C5

/-- Partial sum of the series. -/
noncomputable def logPart (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)

lemma log_series (q : ℝ) (hq : 1 < q) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * ((q - 1) / (q + 1)) ^ (2 * k + 1))
      (Real.log q) := by
  have ha : 0 < 1 / (q - 1) := by apply div_pos one_pos; linarith
  have h := Real.hasSum_log_one_add_inv ha
  have e1 : 1 + (1 / (q - 1))⁻¹ = q := by
    rw [one_div, inv_inv]; ring
  have e2 : 1 / (2 * (1 / (q - 1)) + 1) = (q - 1) / (q + 1) := by
    have : q - 1 ≠ 0 := by linarith
    have : q + 1 ≠ 0 := by linarith
    field_simp; ring
  rw [e1, e2] at h
  exact h

/-- Two-sided bound for `log q`. -/
theorem log_bounds (q : ℝ) (hq : 1 < q) (n : ℕ) :
    logPart ((q - 1) / (q + 1)) n ≤ Real.log q ∧
    Real.log q ≤ logPart ((q - 1) / (q + 1)) n +
      2 * ((q - 1) / (q + 1)) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - ((q - 1) / (q + 1)) ^ 2)) := by
  set x : ℝ := (q - 1) / (q + 1) with hx
  have hx0 : 0 < x := by rw [hx]; apply div_pos <;> linarith
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hs := log_series q hq
  rw [← hx] at hs
  have hnn : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) := fun k => by positivity
  constructor
  · exact sum_le_hasSum (Finset.range n) (fun k _ => hnn k) hs
  · have hsm0 : True := trivial
    have hsm : Summable (fun k : ℕ => (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) := hs.summable
    have htail := (hsm.sum_add_tsum_nat_add n)
    rw [hs.tsum_eq] at htail
    have hx2 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
    have hgeo : HasSum (fun k : ℕ => (2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) * (x ^ 2) ^ k)
        (2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * (1 - x ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left _
    have hle : ∑' k : ℕ, (2 : ℝ) * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * x ^ (2 * (k + n) + 1)
        ≤ 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * (1 - x ^ 2)⁻¹ := by
      rw [← hgeo.tsum_eq]
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff n).2 hsm) hgeo.summable
      have h1 : (1 : ℝ) / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have h2 : x ^ (2 * (k + n) + 1) = x ^ (2 * n + 1) * (x ^ 2) ^ k := by
        rw [← pow_mul]; ring_nf
      rw [h2]
      have : (0 : ℝ) ≤ x ^ (2 * n + 1) * (x ^ 2) ^ k := by positivity
      calc (2 : ℝ) * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k)
          ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * (x ^ (2 * n + 1) * (x ^ 2) ^ k) := by gcongr
        _ = _ := by ring
    have heq : 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * (1 - x ^ 2)⁻¹
        = 2 * x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
      rw [div_mul_eq_mul_div, ← div_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]; ring
    unfold logPart
    linarith
end U01C5
