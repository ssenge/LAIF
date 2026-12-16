import Mathlib
import CycA
import CycJ
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Number of steps in Theorem 1.

With `n' = 2^(a-1) ≤ n = φ(2^a m)` and the step bound of Theorems A of [1] at `(n', k')` with
`k' = k φ(m)`, the number of steps is at most `2^(C log² m*) β^C` and is quasi-polynomial in `n`
when `k φ(m) + 2 ≤ (ln 2n)^A`.
-/
namespace U12T1

/-- Theorem 1, number of steps: restatement of `CycJ.theorem1_steps` for `n' = 2^(a-1)`,
`n = φ(2^a m)`, `k' = k φ(m)`. -/
theorem theorem1_steps_conductor (C A : ℕ) (C' : ℝ) (a m k β : ℕ) (ha : 2 ≤ a) (hm : Odd m)
    (hC : 1 ≤ C) (hC' : 0 ≤ C') (S : ℕ → ℕ → ℕ → ℝ) (hA : CycB.ThmAOracleCost C' S) (hβ : 1 ≤ β)
    (hΛ : 1 ≤ Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)))
    (hK : ((k * Nat.totient m + 2 : ℕ) : ℝ) ≤ Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)) ^ A) :
    S (2 ^ (a - 1)) (CycB.mStar C (2 ^ (a - 1)) (k * Nat.totient m) 2) β ≤
      (2 : ℝ) ^ (2 * C' * (Real.logb 2 (CycB.mStar C (2 ^ (a - 1)) (k * Nat.totient m) 2)) ^ 2) *
        (β : ℝ) ^ C' ∧
    S (2 ^ (a - 1)) (CycB.mStar C (2 ^ (a - 1)) (k * Nat.totient m) 2) β ≤
      (2 : ℝ) ^ (18 * C' * (C : ℝ) ^ 2 * Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)) ^ (8 * A + 2)) *
        (β : ℝ) ^ C' := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have htot := CycA.totient_two_pow_mul b m hm
  have hn' : 1 ≤ 2 ^ (b + 1 - 1) := Nat.one_le_two_pow
  have hnn : 2 ^ (b + 1 - 1) ≤ Nat.totient (2 ^ (b + 1) * m) := by
    rw [htot]; simp
    exact Nat.totient_pos.2 hm.pos
  have := CycJ.theorem1_steps C A C' (Nat.totient (2 ^ (b + 1) * m)) (2 ^ (b + 1 - 1))
    (k * Nat.totient m) β hn' hnn hC hC' S hA hβ hΛ hK
  exact ⟨this.1, this.2.2⟩

end U12T1
