import Mathlib
import Targets.Defs

/-!
# Unit T03: the number of bits for order finding, as in the README

Mathematics. The README uses `ℓ = ⌈(n/t) log₂ n⌉ + 1` bits. If all irreducible factors of a polynomial of degree at
most `n` have degree greater than `t` (`t > 0`), there are `r ≤ n/t` of them, each of degree at most `n`, so the lcm
of the degrees is at most `n^r ≤ 2^((n/t) log₂ n) < 2^ℓ`, so `ℓ` bits suffice. Moreover `ℓ ≤ (n/t) log₂ n + 2`, which is
the form in which the cost of one order finding call `ℓ * m^(1+o(1))` enters the cost model.

Proof: README, "Algorithm" step 2; existing Lean: `PolyFactor.lean`
(`length_le_div`, `lcmList_le_pow`, `lcmList_lt_two_pow` with the integer form `ell n t`).
Depends on: no other unit.
-/

namespace Targets
open PolyFactor

/-- The number of bits of the README, `⌈(n/t) log₂ n⌉ + 1`, with real division. -/
noncomputable def ellReal (n t : ℕ) : ℕ := ⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ + 1

/-- The lcm of the degrees is below `2^ℓ` with `ℓ = ellReal n t`. -/
theorem lcmList_lt_two_pow_real {t n : ℕ} (ht : 0 < t) {ds : List ℕ} (h : ∀ d ∈ ds, t < d)
    (hs : ds.sum ≤ n) : lcmList ds < 2 ^ ellReal n t := by
  rcases Nat.eq_zero_or_pos ds.length with h0 | hpos
  · have : ds = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp only [lcmList]
    exact Nat.one_lt_two_pow (by unfold ellReal; omega)
  have h1 := lcmList_le_pow h hs
  have hr : (ds.length : ℝ) ≤ (n : ℝ) / t := by
    rw [le_div_iff₀ (by exact_mod_cast ht)]
    exact_mod_cast length_mul_le h hs
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
  have hn1 : 1 ≤ n := by
    have := (List.le_sum_of_mem hd).trans hs
    have := h d hd
    omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hnR
  have hpow : ((n ^ ds.length : ℕ) : ℝ) ≤ 2 ^ ⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ := by
    push_cast
    have e : (n : ℝ) = 2 ^ Real.logb 2 n := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    calc (n : ℝ) ^ ds.length = (2 : ℝ) ^ (Real.logb 2 n * ds.length) := by
          conv_lhs => rw [e]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (((n : ℝ) / t) * Real.logb 2 n) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
      _ ≤ (2 : ℝ) ^ ((⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have hpow' : n ^ ds.length ≤ 2 ^ ⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ := by exact_mod_cast hpow
  have : 2 ^ ⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ < 2 ^ ellReal n t :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold ellReal; omega)
  omega

/-- The number of bits is at most `(n/t) log₂ n + 2`. -/
theorem ellReal_le (n t : ℕ) : (ellReal n t : ℝ) ≤ ((n : ℝ) / t) * Real.logb 2 n + 2 := by
  unfold ellReal
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hnR
  have h0 : 0 ≤ ((n : ℝ) / t) * Real.logb 2 n := mul_nonneg (by positivity) hlog
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

/-- Comparison with the integer form used by the Lean cost statements: `ellReal n t ≤ ell n t + ⌊log₂ n⌋ + 1` for
`t ≥ 1`, so the cost bounds stated with `ell n t` hold with `ellReal` up to the additive term `⌊log₂ n⌋ + 1`. -/
theorem ellReal_le_ell_add {n t : ℕ} (ht : 1 ≤ t) :
    ellReal n t ≤ ell n t + Nat.log 2 n + 1 := by
  unfold ellReal ell
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hnR
  have hq : (n : ℝ) / t ≤ ((n / t : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast ht)]
    have := Nat.lt_mul_div_succ n ht
    have : (n : ℝ) ≤ t * (((n / t : ℕ) : ℝ) + 1) := by exact_mod_cast this.le
    linarith
  have hl : Real.logb 2 n ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
    have h1 : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by linarith) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
  have hc : ⌈((n : ℝ) / t) * Real.logb 2 n⌉₊ ≤ (n / t + 1) * (Nat.log 2 n + 1) := by
    apply Nat.ceil_le.mpr
    push_cast
    calc ((n : ℝ) / t) * Real.logb 2 n ≤ (((n / t : ℕ) : ℝ) + 1) * (((Nat.log 2 n : ℕ) : ℝ) + 1) :=
          mul_le_mul hq hl hlog (by positivity)
      _ = _ := by push_cast; ring
  nlinarith

/-- Non-vacuity: `n = 4`, `t = 2`, degrees `[3]` give `3 < 2^ellReal 4 2 = 2^5`. -/
theorem lcmList_lt_two_pow_real_content :
    ellReal 4 2 = 5 ∧ lcmList [3] < 2 ^ ellReal 4 2 ∧ (∀ d ∈ [3], 2 < d) ∧ ([3] : List ℕ).sum ≤ 4 := by
  have h1 : ellReal 4 2 = 5 := by
    unfold ellReal
    have : ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * Real.logb 2 ((4 : ℕ) : ℝ) = 4 := by
      have : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
        have : ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [this]; norm_num
    rw [this]
    norm_num
  refine ⟨h1, ?_, by simp, by simp⟩
  rw [h1]
  simp [lcmList]

/-- The hypothesis `t < d` cannot be dropped: for `n = 28`, `t = 20` the degrees `[2, 3, 5, 7, 11]` have sum `28`
and lcm `2310`, but `ellReal 28 20 = 8` and `2310 ≥ 2^8`. -/
theorem lcmList_lt_two_pow_real_needs_big :
    ellReal 28 20 = 8 ∧ ¬ lcmList [2, 3, 5, 7, 11] < 2 ^ ellReal 28 20 ∧
      ([2, 3, 5, 7, 11] : List ℕ).sum ≤ 28 := by
  have h1 : ellReal 28 20 = 8 := by
    unfold ellReal
    have hl : Real.logb 2 ((28 : ℕ) : ℝ) < 5 := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0:ℝ) < ((28 : ℕ) : ℝ))
        (by norm_num : ((28 : ℕ) : ℝ) < 2 ^ (5 : ℕ))
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      simpa using this
    have hl2 : 9 / 2 < Real.logb 2 ((28 : ℕ) : ℝ) := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 2 ^ (9 : ℕ))
        (by norm_num : (2 : ℝ) ^ (9 : ℕ) < ((28 : ℕ) : ℝ) ^ (2 : ℕ))
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      push_cast at this
      linarith
    have hc : ⌈((28 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) * Real.logb 2 ((28 : ℕ) : ℝ)⌉₊ = 7 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      push_cast at hl hl2 ⊢
      constructor <;> linarith
    rw [hc]
  refine ⟨h1, ?_, by simp⟩
  rw [h1]
  simp [lcmList]
  decide

end Targets
