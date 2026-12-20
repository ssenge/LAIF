import Mathlib

/-!
# Factorial bound and the exponent correction `eta1`

* `factorial_succ_le_pow`: `t! + 1 ≤ t ^ t` for `t ≥ 2`.
* `eta1 t = log (log t) / log t` tends to `0`, and `t ^ (1 + eta1 t) = t * log t`, so
  `exp (t ^ (1 + eta1 t)) = t ^ t` for `t ≥ 3`.
-/

namespace U05M3
open Filter Topology

/-- `t! + 1 ≤ t ^ t` for `t ≥ 2`, so `t! + 1 ≤ exp (t * log t)`. -/
theorem factorial_succ_le_pow (t : ℕ) (ht : 2 ≤ t) : ((t.factorial + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ t := by
  have h1 : t.factorial < t ^ t := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have h2 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    have h3 : k ^ k < (k + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h3) (by omega)
  exact_mod_cast h1

/-- The correction exponent `log (log t) / log t`. -/
noncomputable def eta1 (t : ℕ) : ℝ := Real.log (Real.log t) / Real.log t

/-- `eta1 t → 0`. -/
theorem tendsto_eta1 : Tendsto eta1 atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- For `t ≥ 3`, `t ^ (1 + eta1 t) = t * log t`. -/
theorem rpow_one_add_eta1 (t : ℕ) (ht : 3 ≤ t) : (t : ℝ) ^ (1 + eta1 t) = t * Real.log t := by
  have ht0 : (0 : ℝ) < t := by positivity
  have h3 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hl : 0 < Real.log t := Real.log_pos h3
  rw [Real.rpow_def_of_pos ht0]
  have e : Real.log t * (1 + eta1 t) = Real.log t + Real.log (Real.log t) := by
    unfold eta1; field_simp
  rw [e, Real.exp_add, Real.exp_log ht0, Real.exp_log hl]

/-- For `t ≥ 3`, `exp (t ^ (1 + eta1 t)) = t ^ t`. -/
theorem exp_rpow_one_add_eta1 (t : ℕ) (ht : 3 ≤ t) :
    Real.exp ((t : ℝ) ^ (1 + eta1 t)) = (t : ℝ) ^ t := by
  have ht0 : (0 : ℝ) < t := by positivity
  rw [rpow_one_add_eta1 t ht, ← Real.rpow_natCast, Real.rpow_def_of_pos ht0, mul_comm]

/-- For `t ≥ 3`, `t! + 1 ≤ exp (t ^ (1 + eta1 t))`. -/
theorem factorial_succ_le_exp_eta1 (t : ℕ) (ht : 3 ≤ t) :
    ((t.factorial + 1 : ℕ) : ℝ) ≤ Real.exp ((t : ℝ) ^ (1 + eta1 t)) := by
  rw [exp_rpow_one_add_eta1 t ht]; exact factorial_succ_le_pow t (by omega)

end U05M3
