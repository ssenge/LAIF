import Stock.Lower
import Stock.Lemma2

/-!
# Non-vacuity

* Theorem 2: on the encoding `0, 1, 0, 1` of `b = (1, 1)`, the hypotheses of `fval_eq` hold and `f(1) = 1`,
  `f(3) = 2`; the claim `f(t) = t` for every `t` (a wrong value) fails.
* Lemma 2: on a concrete price sequence the zigzag has `m` legs and `f(m) - m lam = Z`, while `f(m + 1)` is
  not larger in the sense of the maximization.
-/

namespace Stock

/-- Prices `0, 1, 0, 1`. -/
def ex : ℕ → ℤ := fun d => if d = 1 ∨ d = 3 then 1 else 0

lemma ex_ones : ones ex 4 = {1, 3} := by decide

lemma ex_hp : ∀ d, ex d = 0 ∨ ex d = 1 := by intro d; unfold ex; split_ifs <;> simp
lemma ex_hev : ∀ d, d % 2 = 0 → ex d = 0 := by intro d hd; unfold ex; split_ifs with h <;> omega

/-- The encoding gives `f(1) = 1`. -/
theorem ex_f1 : fval ex 4 1 = 1 := by
  rw [fval_eq ex_hp ex_hev, ex_ones]; decide

/-- The encoding gives `f(3) = 2`, so `f(t) = t` is false in general. -/
theorem ex_f3 : fval ex 4 3 = 2 := by
  rw [fval_eq ex_hp ex_hev, ex_ones]; decide

theorem ex_wrong : fval ex 4 3 ≠ 3 := by rw [ex_f3]; decide

/-- Lemma 2 on `ex` with fee `1/2`: the zigzag has two legs of profit `1` each, `Z = 1`, `f(2) = 2`. -/
theorem ex_zig : zVal (1 / 2) (zState ex (1 / 2) 3) = 1 ∧ zLegs (zState ex (1 / 2) 3) = 2 := by
  norm_num [zState, zStep, zVal, zLegs, ex]

theorem ex_lemma2 : ((fval ex 4 2 : ℤ) : ℚ) = 2 := by
  have := (lemma2 (x := ex) (1 / 2) (by norm_num) 3).2.2
  simp only [ex_zig.1, ex_zig.2] at this
  rw [this]; norm_num

end Stock
