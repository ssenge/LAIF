import Targets.Common

/-!
# T02: amplification cost exponent of Hamiltonicity for every n >= 6

With `V1` of size `a = n / 2`, `L = a + m` labels and the success probability
`P = C(a-1, s-1) C(n-a-1, s-1) / C(n, a)` with `s = a - m` (`cycleP`), there is `m < a` with
`4 ^ L / P ≤ (n + 1) ^ 6 (8/3) ^ n`, that is `2 ^ L / √P ≤ (n + 1) ^ 3 (8/3) ^ (n/2)`.
For even `n` this is `QuantumSieveAll.hamiltonicity_cost_all` (`cycleP n (n/2) m = hamP n m`);
this statement also covers odd `n`.
-/

namespace Targets

open Finset

/-- Exponent bookkeeping for `6 t ≤ n ≤ 6 t + 5`. -/
private lemma exp_bound (n t : ℕ) (h : 6 * t ≤ n) (hu : n ≤ 6 * t + 5) :
    (4 : ℝ) ^ (n / 2 + t) * 2 ^ n ≤
      (8 / 3 : ℝ) ^ n * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 := by
  have h1 : (4 : ℝ) ^ (n / 2 + t) ≤ 4 ^ (4 * t + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (6 * t) * (8 / 3 : ℝ) ^ (n - 6 * t) := by
    rw [show n = 6 * t + (n - 6 * t) by omega, pow_add]
    have : (2 : ℝ) ^ (n - 6 * t) ≤ (8 / 3 : ℝ) ^ (n - 6 * t) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have e : 6 * t + (n - 6 * t) - 6 * t = n - 6 * t := by omega
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e3 : (4 : ℝ) ^ (4 * t + 2) * (2 ^ (6 * t) * (8 / 3 : ℝ) ^ (n - 6 * t))
      = (8 / 3 : ℝ) ^ n * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 / 16 := by
    have hq := QuantumSieve.exponent_identity t
    have hn : (8 / 3 : ℝ) ^ n = (8 / 3) ^ (6 * t) * (8 / 3) ^ (n - 6 * t) := by
      rw [← pow_add]; congr 1; omega
    rw [hn, pow_add]
    have : (4 : ℝ) ^ (4 * t) * 2 ^ (6 * t) = (8 / 3) ^ (6 * t) * ((27 / 4) ^ t) ^ 2 := hq
    calc _ = ((4 : ℝ) ^ (4 * t) * 2 ^ (6 * t)) * 16 * (8 / 3 : ℝ) ^ (n - 6 * t) := by ring
      _ = _ := by rw [this]; ring
  calc (4 : ℝ) ^ (n / 2 + t) * 2 ^ n
      ≤ 4 ^ (4 * t + 2) * (2 ^ (6 * t) * (8 / 3 : ℝ) ^ (n - 6 * t)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := e3
    _ ≤ _ := by
      have : 0 ≤ (8 / 3 : ℝ) ^ n * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 := by positivity
      linarith

private lemma choose_bound (n t : ℕ) (ht : 1 ≤ t) (h : 6 * t ≤ n) :
    16 * ((27 : ℝ) / 4) ^ t ≤
      ((n : ℝ) + 1) ^ 3 * ((n / 2 - 1).choose (n / 2 - t - 1) : ℝ) := by
  have hc : ((3 * t - 1).choose (2 * t - 1) : ℝ) ≤
      ((n / 2 - 1).choose (n / 2 - t - 1) : ℝ) := by
    rw [Nat.choose_symm_of_eq_add (show 3 * t - 1 = (2 * t - 1) + t by omega),
        Nat.choose_symm_of_eq_add (show n / 2 - 1 = (n / 2 - t - 1) + t by omega)]
    exact_mod_cast Nat.choose_le_choose t (show 3 * t - 1 ≤ n / 2 - 1 by omega)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h' : 6 * (t : ℝ) ≤ n := by exact_mod_cast h
  have h16 : (16 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hp : (16 : ℝ) * (3 / 2 * (3 * (t : ℝ) + 1)) ≤ ((n : ℝ) + 1) ^ 3 := by
    rw [show ((n : ℝ) + 1) ^ 3 = ((n : ℝ) + 1) ^ 2 * (n + 1) by ring]
    exact mul_le_mul h16 (by linarith) (by positivity) (by positivity)
  calc
    _ ≤ 16 * (3 / 2 * (3 * (t : ℝ) + 1) * ((3 * t - 1).choose (2 * t - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left (QuantumSieve.prev_lower t ht) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul hp hc (by positivity) (by positivity)

theorem ham_cost_all_n (n : ℕ) (hn : 6 ≤ n) :
    ∃ m : ℕ, m < n / 2 ∧
      (4 : ℝ) ^ (n / 2 + m) / cycleP n (n / 2) m ≤ ((n : ℝ) + 1) ^ 6 * (8 / 3 : ℝ) ^ n := by
  let t := n / 6
  have ht : 1 ≤ t := by dsimp [t]; omega
  have h : 6 * t ≤ n := by dsimp [t]; omega
  have hu : n ≤ 6 * t + 5 := by dsimp [t]; omega
  refine ⟨t, by omega, ?_⟩
  set A : ℝ := (((n / 2 - 1).choose (n / 2 - t - 1) : ℕ) : ℝ) with hA
  have hApos : 0 < A := by
    rw [hA]; exact_mod_cast Nat.choose_pos (show n / 2 - t - 1 ≤ n / 2 - 1 by omega)
  -- the second binomial is at least the first
  have hB : A ≤ ((n - n / 2 - 1).choose (n / 2 - t - 1) : ℕ) := by
    rw [hA]
    exact_mod_cast Nat.choose_le_choose _ (show n / 2 - 1 ≤ n - n / 2 - 1 by omega)
  have hd : (n.choose (n / 2) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n / 2)
  have hdpos : (0 : ℝ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hP : A ^ 2 / (n.choose (n / 2) : ℝ) ≤ cycleP n (n / 2) t := by
    unfold cycleP
    rw [show n / 2 - t = n / 2 - t from rfl]
    apply div_le_div_of_nonneg_right _ hdpos.le
    rw [sq]
    exact mul_le_mul_of_nonneg_left hB hApos.le
  have hPpos : 0 < A ^ 2 / (n.choose (n / 2) : ℝ) := by positivity
  calc (4 : ℝ) ^ (n / 2 + t) / cycleP n (n / 2) t
      ≤ (4 : ℝ) ^ (n / 2 + t) / (A ^ 2 / (n.choose (n / 2) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hPpos hP
    _ = (4 : ℝ) ^ (n / 2 + t) * (n.choose (n / 2) : ℝ) / A ^ 2 := by
        rw [div_div_eq_mul_div]
    _ ≤ (4 : ℝ) ^ (n / 2 + t) * 2 ^ n / A ^ 2 := by
        gcongr
    _ ≤ ((n : ℝ) + 1) ^ 6 * (8 / 3 : ℝ) ^ n := by
        rw [div_le_iff₀ (pow_pos hApos 2)]
        calc (4 : ℝ) ^ (n / 2 + t) * 2 ^ n
            ≤ (8 / 3 : ℝ) ^ n * (16 * ((27 : ℝ) / 4) ^ t) ^ 2 := exp_bound n t h hu
          _ ≤ (8 / 3 : ℝ) ^ n * (((n : ℝ) + 1) ^ 3 * A) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (choose_bound n t ht h) 2) (by positivity)
          _ = _ := by ring

/-- Consistency with the even case: `cycleP n (n/2) m = hamP n m` for even `n ≥ 2`, `m < n/2`. -/
theorem cycleP_eq_hamP (n m : ℕ) (he : Even n) (hn : 2 ≤ n) (hm : m < n / 2) :
    cycleP n (n / 2) m = QuantumSieveAll.hamP n m := by
  obtain ⟨k, hk⟩ := he
  have e1 : n - n / 2 - 1 = n / 2 - 1 := by omega
  unfold cycleP QuantumSieveAll.hamP
  rw [e1, sq]

/-- Binomial bound `C(499, m) ≤ 2^m (3/2)^499`. -/
private lemma choose_499 (m : ℕ) :
    ((499).choose m : ℝ) ≤ 2 ^ m * (3 / 2 : ℝ) ^ 499 := by
  by_cases hm : m ≤ 499
  · have hs : (3 / 2 : ℝ) ^ 499 = ∑ k ∈ range 500, (1 / 2 : ℝ) ^ k * 1 ^ (499 - k) * (499).choose k := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, add_pow]
    have hle : (1 / 2 : ℝ) ^ m * 1 ^ (499 - m) * (499).choose m ≤
        ∑ k ∈ range 500, (1 / 2 : ℝ) ^ k * 1 ^ (499 - k) * (499).choose k :=
      Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) ^ k * 1 ^ (499 - k) * (499).choose k)
        (fun k _ => by positivity) (Finset.mem_range.2 (by omega))
    rw [← hs] at hle
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have : (1 / 2 : ℝ) ^ m = 1 / 2 ^ m := by rw [one_div, inv_pow, one_div]
    rw [this, one_pow, mul_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ h2] at hle
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]; positivity

private lemma central_lower (k : ℕ) :
    (2 : ℝ) ^ (2 * k) / (2 * k + 1) ≤ ((2 * k).choose k : ℝ) := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h2 : ((4 ^ k : ℕ) : ℝ) ≤ (((2 * k + 1) * (2 * k).choose k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  rw [div_le_iff₀ (by positivity), pow_mul]
  norm_num
  linarith

private lemma cycleP_even (k m : ℕ) (hm : m < k) :
    cycleP (2 * k) k m = (((k - 1).choose m : ℕ) : ℝ) ^ 2 / (((2 * k).choose k : ℕ) : ℝ) := by
  unfold cycleP
  have e2 : 2 * k - k - 1 = k - 1 := by omega
  have e4 : (k - 1).choose (k - m - 1) = (k - 1).choose m :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e2, e4, sq]

set_option exponentiation.threshold 2000 in
/-- Non-vacuity: for `n = 7` the choice `m = 0` works, `cycleP 7 3 0 = 3/35`; and with the base
`5/2` in place of `8/3` no `m` works at `n = 1000`. -/
theorem ham_cost_all_n_content :
    cycleP 7 3 0 = 3 / 35 ∧
      ¬ ∃ m : ℕ, m < 1000 / 2 ∧
        (4 : ℝ) ^ (1000 / 2 + m) / cycleP 1000 (1000 / 2) m
          ≤ ((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 := by
  refine ⟨?_, ?_⟩
  · unfold cycleP
    simp [Nat.choose]
  · rintro ⟨m, hm, h⟩
    have hm' : m < 500 := by omega
    have hcm : ((499).choose m : ℝ) ≤ 2 ^ m * (3 / 2 : ℝ) ^ 499 := choose_499 m
    have hpos : (0 : ℝ) < ((499).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hC : ((1000).choose 500 : ℝ) ≥ 2 ^ 1000 / 1001 := by
      have h := central_lower 500
      have e : (2 * 500 : ℕ) = 1000 := rfl
      rw [e] at h
      have e2 : (2 * ((500 : ℕ) : ℝ) + 1) = 1001 := by norm_num
      rw [e2] at h
      exact h
    have hcp : cycleP 1000 (1000 / 2) m =
        ((499).choose m : ℝ) ^ 2 / ((1000).choose 500 : ℝ) := cycleP_even 500 m hm'
    rw [hcp] at h
    have hCpos : (0 : ℝ) < ((1000).choose 500 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by norm_num)
    rw [show 1000 / 2 + m = 500 + m from by norm_num, div_div_eq_mul_div,
      div_le_iff₀ (by positivity)] at h
    have hsq : ((499).choose m : ℝ) ^ 2 ≤ 4 ^ m * (9 / 4 : ℝ) ^ 499 := by
      calc ((499).choose m : ℝ) ^ 2 ≤ (2 ^ m * (3 / 2 : ℝ) ^ 499) ^ 2 :=
            pow_le_pow_left₀ hpos.le hcm 2
        _ = _ := by
          have a : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have b : ((3 / 2 : ℝ) ^ 499) ^ 2 = (9 / 4) ^ 499 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, a, b]
    have key : (4 : ℝ) ^ (500 + m) * ((1000).choose 500 : ℝ) >
        ((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 * ((499).choose m : ℝ) ^ 2 := by
      have h4 : (4 : ℝ) ^ (500 + m) = 4 ^ 500 * 4 ^ m := pow_add _ _ _
      have hnum : ((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 * (9 / 4 : ℝ) ^ 499 <
          4 ^ 500 * (2 ^ 1000 / 1001) := by norm_num
      have h4m : (0 : ℝ) < 4 ^ m := by positivity
      calc ((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 * ((499).choose m : ℝ) ^ 2
          ≤ ((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 * (4 ^ m * (9 / 4 : ℝ) ^ 499) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 ^ m * (((1000 : ℝ) + 1) ^ 6 * (5 / 2 : ℝ) ^ 1000 * (9 / 4 : ℝ) ^ 499) := by ring
        _ < 4 ^ m * (4 ^ 500 * (2 ^ 1000 / 1001)) := mul_lt_mul_of_pos_left hnum h4m
        _ ≤ 4 ^ m * (4 ^ 500 * ((1000).choose 500 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (by positivity)) h4m.le
        _ = _ := by rw [h4]; ring
    linarith

end Targets
