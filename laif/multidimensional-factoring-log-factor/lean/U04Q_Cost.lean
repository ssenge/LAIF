import Mathlib
import MultiFactorTheorem1

namespace U04Q

open MultiFactor

set_option linter.unusedSectionVars false

/-- [1, Lemma 4.1]: for `m ≥ 2` and `d ≥ 2`, the product of `d` numbers of at most `m` bits is
computed with `O(m d log d log (m d))` operations (`T m d` is the number of operations). -/
def ProductCostBound2 (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ m d : ℕ, 2 ≤ m → 2 ≤ d → 0 ≤ T m d ∧
    T m d ≤ c * ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d)

/-- The unrestricted bound `ProductCostBound` forces `T 0 d = 0` for every `d ≥ 2`. -/
theorem productCostBound_zero (T : ℕ → ℕ → ℝ) (hT : ProductCostBound T) (d : ℕ) (hd : 2 ≤ d) :
    T 0 d = 0 := by
  obtain ⟨c, -, h⟩ := hT
  obtain ⟨h0, hle⟩ := h 0 d hd
  simp only [zero_mul, Nat.cast_zero, mul_zero] at hle
  exact le_antisymm hle h0

/-- The quadratic cost `T m d = (m d)²` does not satisfy `ProductCostBound2`. -/
theorem productCostBound2_not_sq :
    ¬ ProductCostBound2 (fun m d => ((m * d : ℕ) : ℝ) ^ 2) := by
  rintro ⟨c, hc, h⟩
  let k : ℕ := ⌈c⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkc : c < (k : ℝ) := by
    have hceil : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
    have hkcast : (k : ℝ) = (⌈c⌉₊ : ℝ) + 1 := by simp [k]
    linarith
  let m : ℕ := 2 * k ^ 2
  have hm2 : 2 ≤ m := by
    have : 1 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨-, hle⟩ := h m 2 hm2 le_rfl
  push_cast at hle
  have hmR : (m : ℝ) = 2 * (k : ℝ) ^ 2 := by simp [m]
  rw [hmR] at hle
  have h4k : 2 * (k : ℝ) ^ 2 * 2 = (2 * (k : ℝ)) ^ 2 := by ring
  rw [h4k, Real.log_pow] at hle
  push_cast at hle
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))
    linarith
  have hlog2k_0 : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  have hprod : Real.log 2 * (2 * Real.log (2 * (k : ℝ))) ≤ 1 * (2 * (2 * (k : ℝ))) :=
    mul_le_mul hlog2_le (by linarith) (by linarith) (by norm_num)
  have hrhs : c * (2 * (k : ℝ)) ^ 2 * Real.log 2 * (2 * Real.log (2 * (k : ℝ))) ≤
      16 * c * (k : ℝ) ^ 3 := by
    calc c * (2 * (k : ℝ)) ^ 2 * Real.log 2 * (2 * Real.log (2 * (k : ℝ)))
        = c * (2 * (k : ℝ)) ^ 2 * (Real.log 2 * (2 * Real.log (2 * (k : ℝ)))) := by ring
      _ ≤ c * (2 * (k : ℝ)) ^ 2 * (1 * (2 * (2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 16 * c * (k : ℝ) ^ 3 := by ring
  have hlhs : ((2 * (k : ℝ)) ^ 2) ^ 2 = 16 * (k : ℝ) ^ 4 := by ring
  have hcomb : 16 * (k : ℝ) ^ 4 ≤ 16 * c * (k : ℝ) ^ 3 := by
    rw [← hlhs]
    exact hle.trans hrhs
  have hlt : 16 * c * (k : ℝ) ^ 3 < 16 * (k : ℝ) ^ 4 := by
    have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := pow_pos hkpos 3
    have hstep : 16 * c * (k : ℝ) ^ 3 < 16 * (k : ℝ) * (k : ℝ) ^ 3 := by nlinarith
    have hpow : 16 * (k : ℝ) * (k : ℝ) ^ 3 = 16 * (k : ℝ) ^ 4 := by ring
    linarith
  linarith

end U04Q
