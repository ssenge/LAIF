import Targets.Common

/-!
# T11: binary search over the weight threshold

`bsearch ans lo hi fuel` is the least `W` in `[lo, hi]` with `ans W = true` found by bisection,
for a threshold test `ans` (the test of `T10`).  If `ans W = true` iff `w* ≤ W` (the answers are
correct), `lo ≤ w* ≤ hi`, and `fuel` is at least `Nat.log2 (hi - lo + 1) + 1`, the result is `w*`,
using at most `fuel` tests.  So a total weight `w` needs `Nat.log2 (w + 1) + 1` tests.  Written
proof: README, paragraph "TSP with small weights" ("Binary search over W
adds a factor log w").
-/

namespace Targets

/-- Bisection for the least threshold with a positive answer. -/
def bsearch (ans : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | lo, _, 0 => lo
  | lo, hi, fuel + 1 =>
    if lo < hi then
      (if ans ((lo + hi) / 2) then bsearch ans lo ((lo + hi) / 2) fuel
        else bsearch ans ((lo + hi) / 2 + 1) hi fuel)
    else lo

/-- Bisection finds the threshold whenever the interval has at most `2 ^ fuel` points. -/
theorem bsearch_correct_pow (ans : ℕ → Bool) (wstar : ℕ)
    (hans : ∀ W, ans W = true ↔ wstar ≤ W) :
    ∀ (fuel lo hi : ℕ), lo ≤ wstar → wstar ≤ hi → hi - lo + 1 ≤ 2 ^ fuel →
      bsearch ans lo hi fuel = wstar := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h1 h2 h3
    simp only [bsearch]
    simp at h3
    omega
  | succ k ih =>
    intro lo hi h1 h2 h3
    rw [pow_succ] at h3
    simp only [bsearch]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      by_cases hm : wstar ≤ (lo + hi) / 2
      · have : ans ((lo + hi) / 2) = true := (hans _).2 hm
        simp only [this, if_true]
        exact ih lo _ h1 hm (by omega)
      · have : ans ((lo + hi) / 2) ≠ true := fun h => hm ((hans _).1 h)
        simp only [this, if_false]
        exact ih _ hi (by omega) h2 (by omega)
    · simp only [hlt, ↓reduceIte]
      omega

theorem bsearch_correct (ans : ℕ → Bool) (wstar lo hi fuel : ℕ)
    (hans : ∀ W, ans W = true ↔ wstar ≤ W) (hlo : lo ≤ wstar) (hhi : wstar ≤ hi)
    (hfuel : Nat.log2 (hi - lo + 1) + 1 ≤ fuel) : bsearch ans lo hi fuel = wstar := by
  refine bsearch_correct_pow ans wstar hans fuel lo hi hlo hhi ?_
  have h1 := Nat.lt_log2_self (n := hi - lo + 1)
  have h2 : 2 ^ (Nat.log2 (hi - lo + 1) + 1) ≤ 2 ^ fuel := Nat.pow_le_pow_right (by norm_num) hfuel
  omega

/-- Non-vacuity: with `w* = 6` on `[0, 9]` and fuel `4` the result is `6`; with fuel `1` it is
not. -/
theorem bsearch_content :
    bsearch (fun W => decide (6 ≤ W)) 0 9 4 = 6 ∧ bsearch (fun W => decide (6 ≤ W)) 0 9 1 ≠ 6 := by
  decide

end Targets
