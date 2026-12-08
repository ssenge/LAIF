import Mathlib

/-!
# The parameter choice for self-stabilizing shortest paths with `S`-bit registers

The instance is `G(M)` of the batch-dynamic theorem: `p` paths of `Y = ℓ + 1 = 2 ^ h` nodes, a complete binary
tree on `2 Y - 1` nodes, `N` rows of `L`-bit entries, `W = 2 ^ L`. In the state model a node reads the registers of
its neighbours, so a boundary edge of the moving cut carries one register, `S + 1` bits, per round. With
`2 ≤ L`, `4 · 2 ^ L ≤ n`, `1 ≤ h ≤ L + 2`, `18 (S + 1) Y ^ 2 ≤ n`, `p = ⌊n / (4 Y)⌋` and
`4 (S + 1) Y ≤ L N ≤ 4 (S + 1) Y L`:

* the instance has at most `n` nodes: `1 + N + p + Q ≤ n` with `Q = p Y + 2 Y = |P| + 1`;
* the registers of `P` hold at most half of the bits of `M`: `2 (S + 1) Q ≤ N p L`;
* the counting inequality `N p L ≤ (S + 1) Q + N T h (S + 1)` forces `Y ≤ T`;
* the largest weight `2 W + Y + 1` is at most `n`.

`param_choice_ss_nonvacuous` shows that all hypotheses hold for `n = 2 ^ 40`, `S = 63`, with `Y = 2 ^ 14`.

For parent outputs every entry of `M` is one bit (`L = 1`). With `Y = 2 ^ h`, `2 ≤ h`, `9 h (S + 1) Y ^ 2 ≤ n`,
`p = ⌊n / (4 Y)⌋` and `N = 4 (S + 1) Y`, `param_choice_ss_bit` gives the same four statements, with largest
weight `Y + 6`, and `param_choice_ss_bit_nonvacuous` instantiates it for `n = 2 ^ 40`, `S = 63`, `Y = 2 ^ 13`.
-/

namespace BdspSpace

theorem param_choice_ss (n S L h Y p N T : ℕ)
    (hL : 2 ≤ L) (hW : 4 * 2 ^ L ≤ n) (hY : Y = 2 ^ h) (h1 : 1 ≤ h) (hhL : h ≤ L + 2)
    (hc : 18 * (S + 1) * Y ^ 2 ≤ n) (hp : p = n / (4 * Y))
    (hN1 : 4 * (S + 1) * Y ≤ L * N) (hN2 : N ≤ 4 * (S + 1) * Y) :
    1 + N + p + (p * Y + 2 * Y) ≤ n ∧
    2 * ((S + 1) * (p * Y + 2 * Y)) ≤ N * p * L ∧
    (N * p * L ≤ (S + 1) * (p * Y + 2 * Y) + N * (T * h * (S + 1)) → Y ≤ T) ∧
    2 * 2 ^ L + Y + 1 ≤ n := by
  have hY2 : 2 ≤ Y := by
    rw [hY]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) h1
  have hS1 : 1 ≤ S + 1 := by omega
  have h4Y : 0 < 4 * Y := by omega
  -- division facts for p
  have hdm := Nat.div_add_mod n (4 * Y)
  have hmod := Nat.mod_lt n h4Y
  rw [← hp] at hdm
  set r := n % (4 * Y) with hr
  -- Y ^ 2 ≤ n / 18 and related linear facts
  have hYY : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY2
  have hY2n : 18 * (Y * Y) ≤ n := by
    have : 18 * (Y * Y) ≤ 18 * (S + 1) * Y ^ 2 := by
      calc 18 * (Y * Y) = 18 * 1 * Y ^ 2 := by ring
        _ ≤ 18 * (S + 1) * Y ^ 2 := by gcongr
    omega
  have hp2 : 2 ≤ p := by
    by_contra hcon
    have hp1 : p ≤ 1 := by omega
    have : 4 * Y * p ≤ 4 * Y * 1 := Nat.mul_le_mul_left _ hp1
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- node count
    have e1 : 9 * N ≤ n := by
      have : 9 * N ≤ 36 * (S + 1) * Y := by nlinarith
      have : 36 * (S + 1) * Y ≤ 18 * (S + 1) * Y ^ 2 := by
        calc 36 * (S + 1) * Y = 18 * (S + 1) * (2 * Y) := by ring
          _ ≤ 18 * (S + 1) * (Y * Y) := Nat.mul_le_mul_left _ hYY
          _ = 18 * (S + 1) * Y ^ 2 := by ring
      omega
    have e2 : 8 * p ≤ n := by
      have : 8 * p ≤ 4 * Y * p := by nlinarith
      omega
    have e3 : 4 * (p * Y) ≤ n := by
      have : 4 * (p * Y) = 4 * Y * p := by ring
      omega
    have e4 : 9 * (2 * Y) ≤ n := by omega
    omega
  · -- half of the information
    calc 2 * ((S + 1) * (p * Y + 2 * Y)) = 2 * (S + 1) * Y * (p + 2) := by ring
      _ ≤ 2 * (S + 1) * Y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (S + 1) * Y * p := by ring
      _ ≤ L * N * p := Nat.mul_le_mul_right _ hN1
      _ = N * p * L := by ring
  · -- counting forces Y ≤ T
    intro hcount
    have hhalf : 2 * ((S + 1) * (p * Y + 2 * Y)) ≤ N * p * L := by
      calc 2 * ((S + 1) * (p * Y + 2 * Y)) = 2 * (S + 1) * Y * (p + 2) := by ring
        _ ≤ 2 * (S + 1) * Y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (S + 1) * Y * p := by ring
        _ ≤ L * N * p := Nat.mul_le_mul_right _ hN1
        _ = N * p * L := by ring
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0] at hN1; simp at hN1; omega
      · exact h0
    have hm : N * (p * L) ≤ N * (2 * (T * h * (S + 1))) := by
      have : N * p * L ≤ 2 * (N * (T * h * (S + 1))) := by omega
      calc N * (p * L) = N * p * L := by ring
        _ ≤ 2 * (N * (T * h * (S + 1))) := this
        _ = N * (2 * (T * h * (S + 1))) := by ring
    have hpl : p * L ≤ 2 * (T * h * (S + 1)) := Nat.le_of_mul_le_mul_left hm hNpos
    -- p L ≥ 2 Y h (S + 1)
    have hlow : 4 * Y * (2 * Y * h * (S + 1)) ≤ 4 * Y * (p * L) := by
      have a1 : 8 * Y ^ 2 * h * (S + 1) ≤ 16 * L * Y ^ 2 * (S + 1) := by
        have : h ≤ 2 * L := by omega
        calc 8 * Y ^ 2 * h * (S + 1) = 8 * Y ^ 2 * (S + 1) * h := by ring
          _ ≤ 8 * Y ^ 2 * (S + 1) * (2 * L) := Nat.mul_le_mul_left _ this
          _ = 16 * L * Y ^ 2 * (S + 1) := by ring
      have a2 : 16 * L * Y ^ 2 * (S + 1) + 4 * Y * L ≤ n * L := by
        have b1 : 4 * Y ≤ 2 * Y ^ 2 * (S + 1) := by
          calc 4 * Y = 2 * (2 * Y) * 1 := by ring
            _ ≤ 2 * (Y * Y) * (S + 1) := by gcongr
            _ = 2 * Y ^ 2 * (S + 1) := by ring
        calc 16 * L * Y ^ 2 * (S + 1) + 4 * Y * L = L * (16 * Y ^ 2 * (S + 1) + 4 * Y) := by ring
          _ ≤ L * (18 * (S + 1) * Y ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
          _ ≤ L * n := Nat.mul_le_mul_left _ hc
          _ = n * L := by ring
      have a3 : n * L ≤ 4 * Y * (p * L) + 4 * Y * L := by
        have : n ≤ 4 * Y * p + 4 * Y := by omega
        calc n * L ≤ (4 * Y * p + 4 * Y) * L := Nat.mul_le_mul_right _ this
          _ = 4 * Y * (p * L) + 4 * Y * L := by ring
      calc 4 * Y * (2 * Y * h * (S + 1)) = 8 * Y ^ 2 * h * (S + 1) := by ring
        _ ≤ 4 * Y * (p * L) := by omega
    have hlow' : 2 * Y * h * (S + 1) ≤ p * L := Nat.le_of_mul_le_mul_left hlow h4Y
    have hfin : (2 * h * (S + 1)) * Y ≤ (2 * h * (S + 1)) * T := by
      calc (2 * h * (S + 1)) * Y = 2 * Y * h * (S + 1) := by ring
        _ ≤ p * L := hlow'
        _ ≤ 2 * (T * h * (S + 1)) := hpl
        _ = (2 * h * (S + 1)) * T := by ring
    exact Nat.le_of_mul_le_mul_left hfin (by positivity)
  · -- weights
    omega

/-- All hypotheses of `param_choice_ss` hold for `n = 2 ^ 40` (so `L = 38`), `S = 63`, `Y = 2 ^ 14`,
`p = 2 ^ 24`, `N = ⌈2 ^ 22 / 38⌉`, and the conclusion `Y ≤ T` is then a bound of `16384` rounds. -/
theorem param_choice_ss_nonvacuous :
    ∃ n S L h Y p N : ℕ, 2 ≤ L ∧ 4 * 2 ^ L ≤ n ∧ Y = 2 ^ h ∧ 1 ≤ h ∧ h ≤ L + 2 ∧
      18 * (S + 1) * Y ^ 2 ≤ n ∧ p = n / (4 * Y) ∧ 4 * (S + 1) * Y ≤ L * N ∧ N ≤ 4 * (S + 1) * Y ∧
      Y = 16384 :=
  ⟨2 ^ 40, 63, 38, 14, 2 ^ 14, 2 ^ 24, 110377,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

theorem param_choice_ss_bit (n S h Y p N T : ℕ)
    (hY : Y = 2 ^ h) (h2 : 2 ≤ h) (hc : 9 * h * (S + 1) * Y ^ 2 ≤ n) (hp : p = n / (4 * Y))
    (hN : N = 4 * (S + 1) * Y) :
    1 + N + p + (p * Y + 2 * Y) ≤ n ∧
    2 * ((S + 1) * (p * Y + 2 * Y)) ≤ N * p ∧
    (N * p ≤ (S + 1) * (p * Y + 2 * Y) + N * (T * h * (S + 1)) → Y ≤ T) ∧
    Y + 6 ≤ n := by
  have hY4 : 4 ≤ Y := by
    rw [hY]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) h2
  have h4Y : 0 < 4 * Y := by omega
  have hdm := Nat.div_add_mod n (4 * Y)
  have hmod := Nat.mod_lt n h4Y
  rw [← hp] at hdm
  set r := n % (4 * Y) with hr
  have hYY : 4 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY4
  have hY2n : 18 * (Y * Y) ≤ n := by
    have : 18 * (Y * Y) ≤ 9 * h * (S + 1) * Y ^ 2 := by
      calc 18 * (Y * Y) = 9 * 2 * 1 * Y ^ 2 := by ring
        _ ≤ 9 * h * (S + 1) * Y ^ 2 := by gcongr; omega
    omega
  have hSY : (S + 1) * (Y * Y) * 18 ≤ n := by
    have : (S + 1) * (Y * Y) * 18 ≤ 9 * h * (S + 1) * Y ^ 2 := by
      calc (S + 1) * (Y * Y) * 18 = 9 * 2 * (S + 1) * Y ^ 2 := by ring
        _ ≤ 9 * h * (S + 1) * Y ^ 2 := by gcongr
    omega
  have hp2 : 2 ≤ p := by
    by_contra hcon
    have hp1 : p ≤ 1 := by omega
    have : 4 * Y * p ≤ 4 * Y * 1 := Nat.mul_le_mul_left _ hp1
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : 18 * N ≤ n := by
      have : 18 * N ≤ (S + 1) * (Y * Y) * 18 := by
        rw [hN]
        calc 18 * (4 * (S + 1) * Y) = (S + 1) * (4 * Y) * 18 := by ring
          _ ≤ (S + 1) * (Y * Y) * 18 := by gcongr
      omega
    have e2 : 16 * p ≤ n := by
      have : 16 * p ≤ 4 * Y * p := by nlinarith
      omega
    have e3 : 4 * (p * Y) ≤ n := by
      have : 4 * (p * Y) = 4 * Y * p := by ring
      omega
    have e4 : 18 * (2 * Y) ≤ n := by
      have : 2 * Y ≤ Y * Y := by omega
      omega
    omega
  · calc 2 * ((S + 1) * (p * Y + 2 * Y)) = 2 * (S + 1) * Y * (p + 2) := by ring
      _ ≤ 2 * (S + 1) * Y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
      _ = N * p := by rw [hN]; ring
  · intro hcount
    have hhalf : 2 * ((S + 1) * (p * Y + 2 * Y)) ≤ N * p := by
      calc 2 * ((S + 1) * (p * Y + 2 * Y)) = 2 * (S + 1) * Y * (p + 2) := by ring
        _ ≤ 2 * (S + 1) * Y * (2 * p) := Nat.mul_le_mul_left _ (by omega)
        _ = N * p := by rw [hN]; ring
    have hNpos : 0 < N := by rw [hN]; positivity
    have hm : N * p ≤ N * (2 * (T * h * (S + 1))) := by
      have : N * p ≤ 2 * (N * (T * h * (S + 1))) := by omega
      calc N * p ≤ 2 * (N * (T * h * (S + 1))) := this
        _ = N * (2 * (T * h * (S + 1))) := by ring
    have hpl : p ≤ 2 * (T * h * (S + 1)) := Nat.le_of_mul_le_mul_left hm hNpos
    have hlow : 4 * Y * (2 * Y * h * (S + 1)) ≤ 4 * Y * p := by
      have b1 : 4 * Y ≤ h * Y ^ 2 * (S + 1) := by
        calc 4 * Y = 2 * 1 * (2 * Y) * 1 := by ring
          _ ≤ h * 1 * (Y * Y) * (S + 1) := by gcongr <;> omega
          _ = h * Y ^ 2 * (S + 1) := by ring
      have b2 : 9 * h * (S + 1) * Y ^ 2 = 9 * (h * Y ^ 2 * (S + 1)) := by ring
      have b3 : n ≤ 4 * Y * p + 4 * Y := by omega
      calc 4 * Y * (2 * Y * h * (S + 1)) = 8 * (h * Y ^ 2 * (S + 1)) := by ring
        _ ≤ 4 * Y * p := by omega
    have hlow' : 2 * Y * h * (S + 1) ≤ p := Nat.le_of_mul_le_mul_left hlow h4Y
    have hfin : (2 * h * (S + 1)) * Y ≤ (2 * h * (S + 1)) * T := by
      calc (2 * h * (S + 1)) * Y = 2 * Y * h * (S + 1) := by ring
        _ ≤ p := hlow'
        _ ≤ 2 * (T * h * (S + 1)) := hpl
        _ = (2 * h * (S + 1)) * T := by ring
    exact Nat.le_of_mul_le_mul_left hfin (by positivity)
  · nlinarith

/-- All hypotheses of `param_choice_ss_bit` hold for `n = 2 ^ 40`, `S = 63`, `Y = 2 ^ 13`, `p = 2 ^ 25`,
`N = 2 ^ 21`, and the conclusion `Y ≤ T` is then a bound of `8192` rounds. -/
theorem param_choice_ss_bit_nonvacuous :
    ∃ n S h Y p N : ℕ, Y = 2 ^ h ∧ 2 ≤ h ∧ 9 * h * (S + 1) * Y ^ 2 ≤ n ∧ p = n / (4 * Y) ∧
      N = 4 * (S + 1) * Y ∧ Y = 8192 :=
  ⟨2 ^ 40, 63, 13, 2 ^ 13, 2 ^ 25, 2 ^ 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end BdspSpace
