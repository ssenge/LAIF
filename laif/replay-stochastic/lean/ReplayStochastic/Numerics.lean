import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # The sum over the lengths of free subsequences -/

namespace ReplayStochastic

open Real

/-- Stirling-type bound for one length. -/
lemma term_le (d T k : ℕ) (hk : 1 ≤ k) :
    (T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial) ≤ (exp 1 ^ 2 * (d * T) / (k : ℝ) ^ 2) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 : (T.choose k : ℝ) ≤ (T : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k T
  have h2 : (k : ℝ) ^ k / k.factorial ≤ exp 1 ^ k := by
    rw [← exp_nat_mul, mul_one]; exact pow_div_factorial_le_exp _ hk0.le k
  have h3 : 1 / (k.factorial : ℝ) ≤ exp 1 ^ k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial)
      ≤ (T : ℝ) ^ k / k.factorial * ((d : ℝ) ^ k / k.factorial) := by gcongr
    _ = ((d : ℝ) * T) ^ k * ((1 / (k.factorial : ℝ)) * (1 / k.factorial)) := by
        rw [mul_pow]; ring
    _ ≤ ((d : ℝ) * T) ^ k * ((exp 1 ^ k / (k : ℝ) ^ k) * (exp 1 ^ k / (k : ℝ) ^ k)) := by gcongr
    _ = _ := by simp only [div_pow, mul_pow, ← pow_mul]; ring

/-- The sum of `min 1 (C(T,k) d^k / k!)` is at most `e √(dT) + 1`. -/
theorem sum_min_le (d T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))
      ≤ exp 1 * √(d * T) + 1 := by
  set a := exp 1 * √(d * T) with ha
  have ha0 : 0 ≤ a := by positivity
  have hs : √((d : ℝ) * T) ^ 2 = d * T := sq_sqrt (by positivity)
  have ha2 : exp 1 ^ 2 * ((d : ℝ) * T) = a ^ 2 := by rw [ha, mul_pow, hs]
  obtain ⟨n, hna, han⟩ : ∃ n : ℕ, (n : ℝ) ≤ a ∧ a < n + 1 :=
    ⟨⌊a⌋₊, Nat.floor_le ha0, Nat.lt_floor_add_one a⟩
  set c := exp (-(2 * ((n : ℝ) + 1 - a))) with hc
  have hc0 : 0 ≤ c := (exp_pos _).le
  have hq : exp (-2 : ℝ) ≤ 1 / 4 := by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have h4 : (4 : ℝ) ≤ exp 2 := by rw [h2]; nlinarith
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  have hterm : ∀ k ∈ Finset.Icc 1 T, min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))
      ≤ (if k ≤ n then 1 else 0) + (if k ≤ n then 0 else c * (1 / 4 : ℝ) ^ (k - (n + 1))) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    split_ifs with h
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - (n + 1), by omega⟩
      rw [zero_add, Nat.add_sub_cancel_left]
      refine (min_le_right _ _).trans ((term_le d T _ hk1).trans ?_)
      set k := n + 1 + j with hkj
      have hkr : (k : ℝ) = n + 1 + j := by rw [hkj]; push_cast; ring
      have h1 : a / k ≤ exp (a / k - 1) := by
        have := add_one_le_exp (a / k - 1); linarith
      have h2 : exp 1 ^ 2 * ((d : ℝ) * T) / (k : ℝ) ^ 2 = (a / k) ^ 2 := by rw [ha2, div_pow]
      calc (exp 1 ^ 2 * ((d : ℝ) * T) / (k : ℝ) ^ 2) ^ k = (a / k) ^ (2 * k) := by
            rw [h2, pow_mul]
        _ ≤ exp (a / k - 1) ^ (2 * k) := pow_le_pow_left₀ (by positivity) h1 _
        _ = exp (-(2 * ((n : ℝ) + 1 - a)) + j * (-2)) := by
            rw [← exp_nat_mul]
            congr 1
            push_cast
            field_simp
            rw [hkr]; ring
        _ = c * exp (-2) ^ j := by rw [exp_add, exp_nat_mul]
        _ ≤ c * (1 / 4) ^ j := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ Finset.Icc 1 T, (if k ≤ n then (1 : ℝ) else 0) ≤ n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.Icc 1 T).filter fun k => k ≤ n) ⊆ Finset.Icc 1 n := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    exact_mod_cast (Finset.card_le_card this).trans (by simp)
  have hgeom : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc 1 N, (if k ≤ n then (0 : ℝ) else c * (1 / 4 : ℝ) ^ (k - (n + 1)))
        = c * (4 / 3) * (1 - (1 / 4) ^ (N - n)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      split_ifs with h
      · rw [show N - n = 0 by omega, show N + 1 - n = 0 by omega]; simp
      · rw [show N + 1 - (n + 1) = N - n by omega, show N + 1 - n = (N - n) + 1 by omega, pow_succ]
        ring
  rw [hgeom]
  have hx : c * (1 + 2 * ((n : ℝ) + 1 - a)) ≤ 1 := by
    have h1 := add_one_le_exp (2 * ((n : ℝ) + 1 - a))
    calc c * (1 + 2 * ((n : ℝ) + 1 - a)) ≤ c * exp (2 * ((n : ℝ) + 1 - a)) := by
          gcongr; linarith
      _ = 1 := by rw [hc, ← exp_add]; simp
  have hlast : c * (4 / 3) ≤ a + 1 - n := by
    have hp : 0 < 1 + 2 * ((n : ℝ) + 1 - a) := by linarith
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith [mul_nonneg (sub_nonneg.2 hna) (sub_nonneg.2 han.le)]
  have hpow : (0 : ℝ) ≤ (1 / 4) ^ (T - n) := by positivity
  nlinarith [mul_nonneg hc0 hpow]

end ReplayStochastic
