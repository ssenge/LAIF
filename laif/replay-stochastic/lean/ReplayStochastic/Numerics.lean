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

/-- The sum of `min 1 (C(T,k) d^k / k!)` is at most `e² √(dT) + 1`. -/
theorem sum_min_le (d T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))
      ≤ exp 1 ^ 2 * √(d * T) + 1 := by
  set a := exp 1 ^ 2 * √(d * T) with ha
  have ha0 : 0 ≤ a := by positivity
  have he : (2 : ℝ) ≤ exp 1 ^ 2 := by nlinarith [add_one_le_exp (1 : ℝ)]
  have hterm : ∀ k ∈ Finset.Icc 1 T, min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))
      ≤ (if k ≤ ⌊a⌋₊ then 1 else 0) + (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    split_ifs with h
    · exact (min_le_left _ _).trans (by simp)
    · have hak : a ≤ k := ((Nat.floor_lt ha0).1 (not_le.1 h)).le
      rw [zero_add]
      refine (min_le_right _ _).trans ((term_le d T k hk1).trans ?_)
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [div_le_iff₀ (by positivity)]
      have hs : √((d : ℝ) * T) ^ 2 = d * T := sq_sqrt (by positivity)
      have h4 : a ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ ha0 hak 2
      have h5 : a ^ 2 = exp 1 ^ 2 * (exp 1 ^ 2 * (d * T)) := by rw [ha, mul_pow, hs]; ring
      have h6 : 0 ≤ exp 1 ^ 2 * ((d : ℝ) * T) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right he h6]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (Nat.floor_le ha0)
    have : ((Finset.Icc 1 T).filter fun k => k ≤ ⌊a⌋₊) ⊆ Finset.Icc 1 ⌊a⌋₊ := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    exact_mod_cast (Finset.card_le_card this).trans (by simp)
  · have hg : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    rw [hg]
    have : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    linarith

end ReplayStochastic
