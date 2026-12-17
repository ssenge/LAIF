import Targets.Common
import Units.T18Bridge
import Units.T18Chi
import Units.T18NonVac

/-!
# T18: set packing of 4-sets, exponent of the amplified search

For every `p ≥ 1` there are `p0 + p1 + p2 = p` with `L = 4 p0 + 3 p1 + 2 p2` labels and
`packP 4 p p0 p1 p2 > 0` such that `4 ^ L / packP ≤ (p + 1)^4 (5.976^2)^p`, that is
`2 ^ L / √P ≤ (p+1)^2 5.976^p`.  The optimal shares are `(p1/p, p2/p) ≈ (0.1658, 0.8216)`.

The proof bounds the multinomial from below and the binomial from above by central term estimates,
compares the resulting exponent with the reference shares `(0.01255, 0.16584, 0.82161)` and the
reference value `κ = 0.45226` by tangent-line bounds, and rounds the shares down to integers.
-/

open Real

namespace Targets

lemma cA_le : T18.cA (1255 / 100000) (45226 / 100000) ≤ (5.976 : ℝ) ^ 2 := by
  unfold T18.cA; norm_num

lemma cB_le : T18.cB (16584 / 100000) (45226 / 100000) ≤ (5.976 : ℝ) ^ 2 := by
  unfold T18.cB; norm_num

lemma cC_le : T18.cC (82161 / 100000) (45226 / 100000) ≤ (5.976 : ℝ) ^ 2 := by
  unfold T18.cC; norm_num

theorem pack_exponent_q4 (p : ℕ) (hp : 1 ≤ p) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧ 0 < packP 4 p p0 p1 p2 ∧
      (4 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) / packP 4 p p0 p1 p2
        ≤ ((p : ℝ) + 1) ^ 4 * ((5.976 : ℝ) ^ 2) ^ p := by
  have hP0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  set a : ℕ := ⌊(p : ℝ) * (1255 / 100000)⌋₊ with ha
  set b : ℕ := ⌊(p : ℝ) * (16584 / 100000)⌋₊ with hb
  have ha1 : (a : ℝ) ≤ p * (1255 / 100000) := Nat.floor_le (by positivity)
  have ha2 : (p : ℝ) * (1255 / 100000) < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ p * (16584 / 100000) := Nat.floor_le (by positivity)
  have hb2 : (p : ℝ) * (16584 / 100000) < b + 1 := Nat.lt_floor_add_one _
  have hab : a + b ≤ p := by
    have : (a : ℝ) + b ≤ p := by nlinarith
    exact_mod_cast this
  obtain ⟨c, hc⟩ : ∃ c, p = a + b + c := ⟨p - a - b, by omega⟩
  refine ⟨a, b, c, hc.symm, ?_⟩
  have hup := T18.ratio_upper a b c p (b + 2 * c) (4 * a + 3 * b + 2 * c) hc rfl rfl (by omega)
    (1255 / 100000) (16584 / 100000) (82161 / 100000) (45226 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hup.1, ?_⟩
  have hchi := T18.chi_bound p a b c hp hc.symm ha1 ha2 hb1 hb2
  have hABC : T18.cA (1255 / 100000) (45226 / 100000) ^ a * T18.cB (16584 / 100000) (45226 / 100000) ^ b *
      T18.cC (82161 / 100000) (45226 / 100000) ^ c ≤ ((5.976 : ℝ) ^ 2) ^ p := by
    have h0 : (0 : ℝ) ≤ T18.cA (1255 / 100000) (45226 / 100000) := by unfold T18.cA; norm_num
    have h1 : (0 : ℝ) ≤ T18.cB (16584 / 100000) (45226 / 100000) := by unfold T18.cB; norm_num
    have h2 : (0 : ℝ) ≤ T18.cC (82161 / 100000) (45226 / 100000) := by unfold T18.cC; norm_num
    calc _ ≤ ((5.976 : ℝ) ^ 2) ^ a * ((5.976 : ℝ) ^ 2) ^ b * ((5.976 : ℝ) ^ 2) ^ c :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ h0 cA_le a) (pow_le_pow_left₀ h1 cB_le b)
            (by positivity) (by positivity)) (pow_le_pow_left₀ h2 cC_le c) (by positivity)
            (by positivity)
      _ = ((5.976 : ℝ) ^ 2) ^ p := by rw [hc, pow_add, pow_add]
  have hEpos := Real.exp_pos
  have hABC0 : (0 : ℝ) ≤ T18.cA (1255 / 100000) (45226 / 100000) ^ a *
      T18.cB (16584 / 100000) (45226 / 100000) ^ b * T18.cC (82161 / 100000) (45226 / 100000) ^ c := by
    unfold T18.cA T18.cB T18.cC; positivity
  calc _ ≤ _ := hup.2
    _ ≤ ((p : ℝ) + 1) ^ 2 * (((p : ℝ) + 1) ^ 2 * ((5.976 : ℝ) ^ 2) ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hchi hABC hABC0 (by positivity)
    _ = _ := by ring

/-- Non-vacuity: `p = 200` is covered by the statement, and with the base `5.3` instead of `5.976`
no split of `p = 200` works (the base `5.976` cannot be lowered by more than a few percent). -/
theorem pack_exponent_q4_content :
    ¬ ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = 200 ∧
      (4 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) / packP 4 200 p0 p1 p2
        ≤ (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200 := by
  rintro ⟨a, b, c, hp, h⟩
  have hk : b + 2 * c ≤ 400 := by omega
  by_cases h1 : b + 2 * c ≤ 190
  · exact T18.node1 a b c hp (by positivity) (by exact_mod_cast h1) h
  by_cases h2 : b + 2 * c ≤ 310
  · exact T18.node2 a b c hp (by exact_mod_cast (by omega : 190 ≤ b + 2 * c))
      (by exact_mod_cast h2) h
  by_cases h3 : b + 2 * c ≤ 350
  · exact T18.node3 a b c hp (by exact_mod_cast (by omega : 310 ≤ b + 2 * c))
      (by exact_mod_cast h3) h
  · exact T18.node4 a b c hp (by exact_mod_cast (by omega : 350 ≤ b + 2 * c))
      (by exact_mod_cast hk) h

end Targets
