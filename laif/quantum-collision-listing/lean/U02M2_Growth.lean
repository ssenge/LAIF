import U02M2_Arith

/-!
# Existence of the tail parameters

For every price vector `P` there is a constant `a` such that for all `N ≥ 12` the step counts
`mT = mC = O(log N)` and the tail probability `δ = exp (-mT / 24000)` satisfy the three tail
conditions with total failure probability at most `1 / N`.
-/

namespace U02M2

open CollListG U02C10
open scoped ENNReal

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

/-- Dominance of a polynomial in `N` and `m` by an exponential, for logarithmic `m`. -/
theorem dom (c0 L N : ℕ) (hL : 1 ≤ L) (hN : N ≤ 2 ^ L) :
    ((c0 * ((N + 1) * (24000 * (2 * (c0 * 432000 ^ 9) + 36 * L) + 1)) ^ 9 : ℕ) : ℝ) ≤
      Real.exp ((2 * (c0 * 432000 ^ 9) + 36 * L : ℕ) : ℝ) := by
  set c' : ℕ := c0 * 432000 ^ 9 with hc'
  set k : ℝ := ((2 * c' + 36 * L : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  -- the factor `N + 1`
  have h1 : ((N : ℝ) + 1) ^ 9 ≤ Real.exp (18 * L) := by
    have hN' : (N : ℝ) + 1 ≤ 2 ^ (L + 1) := by
      have : (N : ℝ) ≤ 2 ^ L := by exact_mod_cast hN
      have h1L : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
      calc (N : ℝ) + 1 ≤ 2 ^ L + 2 ^ L := by linarith
        _ = 2 ^ (L + 1) := by ring
    have h2 : (2 : ℝ) ^ (L + 1) ≤ Real.exp (2 * L) := by
      calc (2 : ℝ) ^ (L + 1) ≤ (Real.exp 1) ^ (L + 1) :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp ((L + 1 : ℕ) * 1) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * L) := by
            apply Real.exp_le_exp.2
            have : (1 : ℝ) ≤ L := by exact_mod_cast hL
            push_cast; linarith
    calc ((N : ℝ) + 1) ^ 9 ≤ (Real.exp (2 * L)) ^ 9 :=
          pow_le_pow_left₀ (by positivity) (hN'.trans h2) 9
      _ = Real.exp (18 * L) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  -- the factor `m + 1`
  have h2 : (24000 * k + 1) ^ 9 ≤ 432000 ^ 9 * Real.exp (k / 2) := by
    have hexp : k / 18 + 1 ≤ Real.exp (k / 18) := Real.add_one_le_exp _
    have : 24000 * k + 1 ≤ 432000 * Real.exp (k / 18) := by linarith
    calc (24000 * k + 1) ^ 9 ≤ (432000 * Real.exp (k / 18)) ^ 9 :=
          pow_le_pow_left₀ (by positivity) this 9
      _ = 432000 ^ 9 * Real.exp (k / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h3 : (c' : ℝ) ≤ Real.exp c' := by
    have := Real.add_one_le_exp (c' : ℝ); linarith
  have hcast : ((c0 * ((N + 1) * (24000 * (2 * c' + 36 * L) + 1)) ^ 9 : ℕ) : ℝ) =
      (c0 : ℝ) * (((N : ℝ) + 1) ^ 9 * (24000 * k + 1) ^ 9) := by
    rw [hk]; push_cast; ring
  rw [hcast]
  have hc0 : (0 : ℝ) ≤ c0 := by positivity
  calc (c0 : ℝ) * (((N : ℝ) + 1) ^ 9 * (24000 * k + 1) ^ 9)
      ≤ (c0 : ℝ) * (Real.exp (18 * L) * (432000 ^ 9 * Real.exp (k / 2))) := by
        gcongr
    _ = (c' : ℝ) * (Real.exp (18 * L) * Real.exp (k / 2)) := by
        rw [hc']; push_cast; ring
    _ ≤ Real.exp c' * (Real.exp (18 * L) * Real.exp (k / 2)) := by gcongr
    _ = Real.exp k := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hk]; push_cast; ring

private theorem two_thirds_le (m : ℕ) : ((2 : ℝ) / 3) ^ m ≤ Real.exp (-(m : ℝ) / 24000) := by
  have h : (2 : ℝ) / 3 ≤ Real.exp (-1 / 3) := by
    have := Real.add_one_le_exp ((-1 : ℝ) / 3); linarith
  calc ((2 : ℝ) / 3) ^ m ≤ (Real.exp (-1 / 3)) ^ m := pow_le_pow_left₀ (by norm_num) h m
    _ = Real.exp (m * (-1 / 3)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-(m : ℝ) / 24000) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ m := by positivity
        linarith

/-- **Existence of the tail parameters.** For every price vector `P` there is `a` such that for
every `N ≥ 12` there are `mT, mC ≤ a * ⌈log₂ N⌉` and a tail probability `δ` with total failure
mass `numStages N * stageBound N * δ ≤ 1 / N`, the two tail conditions
`exp (-mT / 24000) ≤ δ` and `(2 / 3) ^ mC ≤ δ`, and `badCoeff * δ ≤ 1`. -/
theorem params_exist (P : Prm) : ∃ a : ℕ, ∀ N : ℕ, 12 ≤ N →
    ∃ (mT mC : ℕ) (δ : ℝ≥0∞), mT ≤ a * Nat.clog 2 N ∧ mC ≤ a * Nat.clog 2 N ∧
      ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ≤ ENNReal.ofReal (1 / (N : ℝ)) ∧
      ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ ∧
      ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ ∧
      ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1 := by
  obtain ⟨C, hC⟩ := arith_bound P
  refine ⟨24000 * (2 * (C * 432000 ^ 9) + 36), fun N hN => ?_⟩
  have hL : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hNL : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  set L := Nat.clog 2 N with hLdef
  set kk : ℕ := 2 * (C * 432000 ^ 9) + 36 * L with hkk
  set m : ℕ := 24000 * kk with hm
  have hmle : m ≤ 24000 * (2 * (C * 432000 ^ 9) + 36) * L := by
    rw [hm, hkk]; nlinarith
  have hD := hC N m hN
  have hdom := dom C L N hL hNL
  have hDe : (((N * (numStages N * stageBound N) + badCoeff P N m m (glueWF P m N) : ℕ)) : ℝ) ≤
      Real.exp (kk : ℝ) := by
    refine le_trans ?_ hdom
    exact_mod_cast hD
  have hmk : (-(m : ℝ) / 24000) = -(kk : ℝ) := by rw [hm]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨m, m, ENNReal.ofReal (Real.exp (-(m : ℝ) / 24000)), hmle, hmle, ?_, le_rfl, ?_, ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hmk, Real.exp_neg, le_div_iff₀ hN0]
    have hpos := Real.exp_pos (kk : ℝ)
    have : ((N * (numStages N * stageBound N) : ℕ) : ℝ) ≤ Real.exp (kk : ℝ) := by
      refine le_trans ?_ hDe
      exact_mod_cast Nat.le_add_right _ _
    have this2 : (N : ℝ) * ((numStages N * stageBound N : ℕ) : ℝ) ≤ Real.exp (kk : ℝ) := by
      have h := this
      push_cast at h ⊢
      exact h
    calc ((numStages N * stageBound N : ℕ) : ℝ) * (Real.exp ↑kk)⁻¹ * (N : ℝ)
        = ((N : ℝ) * ((numStages N * stageBound N : ℕ) : ℝ)) * (Real.exp ↑kk)⁻¹ := by ring
      _ ≤ Real.exp ↑kk * (Real.exp ↑kk)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  · exact ENNReal.ofReal_le_ofReal (two_thirds_le m)
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hmk, Real.exp_neg]
    have hpos := Real.exp_pos (kk : ℝ)
    have : ((badCoeff P N m m (glueWF P m N) : ℕ) : ℝ) ≤ Real.exp (kk : ℝ) := by
      refine le_trans ?_ hDe
      exact_mod_cast Nat.le_add_left _ _
    calc ((badCoeff P N m m (glueWF P m N) : ℕ) : ℝ) * (Real.exp ↑kk)⁻¹
        ≤ Real.exp ↑kk * (Real.exp ↑kk)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'

end U02M2
