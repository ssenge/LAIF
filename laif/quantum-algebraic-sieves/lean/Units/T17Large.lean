import Targets.Common
import Units.T17Chain

open Finset Real

namespace T17q3

/-- Large `p`: an explicit rounded split satisfies the bound. -/
lemma large (p : ℕ) (hp : 10 ≤ p) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧ 0 < Targets.packP 3 p p0 p1 p2 ∧
      (4 : ℝ) ^ (3 * p0 + 2 * p1 + p2) / Targets.packP 3 p p0 p1 p2
        ≤ ((p : ℝ) + 1) ^ 4 * ((2.804 : ℝ) ^ 2) ^ p := by
  have hpR : (10 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < p := by omega
  obtain ⟨q0, hq0⟩ : ∃ q : ℝ, q = 36481 / 5327797 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q : ℝ, q = 708228 / 5327797 := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q : ℝ, q = 4583088 / 5327797 := ⟨_, rfl⟩
  have hq0p : 0 < q0 := by rw [hq0]; norm_num
  have hq1p : 0 < q1 := by rw [hq1]; norm_num
  have hq2p : 0 < q2 := by rw [hq2]; norm_num
  have hqs : q0 + q1 + q2 = 1 := by rw [hq0, hq1, hq2]; norm_num
  -- rounding
  set n0 : ℕ := ⌊(p : ℝ) * q0 + 1 / 2⌋₊ with hn0
  set n1 : ℕ := ⌊(p : ℝ) * q1 + 1 / 2⌋₊ with hn1
  have a0 : (n0 : ℝ) ≤ p * q0 + 1 / 2 := Nat.floor_le (by positivity)
  have a1 : (n1 : ℝ) ≤ p * q1 + 1 / 2 := Nat.floor_le (by positivity)
  have b0 : (p : ℝ) * q0 + 1 / 2 < n0 + 1 := Nat.lt_floor_add_one _
  have b1 : (p : ℝ) * q1 + 1 / 2 < n1 + 1 := Nat.lt_floor_add_one _
  have hq2' : (1 : ℝ) ≤ p * q2 := by rw [hq2]; nlinarith
  have hle : n0 + n1 ≤ p := by
    have : ((n0 + n1 : ℕ) : ℝ) ≤ p := by
      push_cast
      have : (p : ℝ) * (q0 + q1 + q2) = p := by rw [hqs]; ring
      nlinarith
    exact_mod_cast this
  obtain ⟨n2, hn2⟩ : ∃ n2 : ℕ, n2 = p - n0 - n1 := ⟨_, rfl⟩
  have hsum : n0 + n1 + n2 = p := by omega
  have hsumR : (n0 : ℝ) + n1 + n2 = p := by exact_mod_cast hsum
  refine ⟨n0, n1, n2, hsum, ?_, ?_⟩
  · unfold Targets.packP
    have h1 : 0 < p.choose n0 := Nat.choose_pos (by omega)
    have h2 : 0 < (p - n0).choose n1 := Nat.choose_pos (by omega)
    have h3 : 0 < (3 * p).choose (n1 + 2 * n2) := Nat.choose_pos (by omega)
    have h4 : 0 < p.choose n0 * (p - n0).choose n1 * 3 ^ n1 * (Nat.choose 3 2) ^ n2 := by
      have : Nat.choose 3 2 = 3 := by decide
      rw [this]; positivity
    positivity
  · have hch := chain p n0 n1 n2 hsum hp0 (309 / 500) (1017609227 / 8000000000) q0 q1 q2
      (by norm_num) (by norm_num) (by norm_num) hq0p hq1p hq2p
      (by rw [hq0]; norm_num) (by rw [hq1]; norm_num) (by rw [hq2]; norm_num)
    have hg := gibbs_upper p q0 q1 q2 n0 n1 n2 (by positivity) hq0p hq1p hq2p hqs hsumR
    -- chi square bound
    have c0 : ((n0 : ℝ) - p * q0) ^ 2 / (p * q0) ≤ 3.66 := by
      have h : ((n0 : ℝ) - p * q0) ^ 2 ≤ (1 / 2) ^ 2 := by
        apply sq_le_sq'  <;> linarith
      calc _ ≤ (1 / 2) ^ 2 / (p * q0) := by gcongr
        _ ≤ (1 / 2) ^ 2 / (10 * q0) := by gcongr
        _ ≤ _ := by rw [hq0]; norm_num
    have c1 : ((n1 : ℝ) - p * q1) ^ 2 / (p * q1) ≤ 0.19 := by
      have h : ((n1 : ℝ) - p * q1) ^ 2 ≤ (1 / 2) ^ 2 := by
        apply sq_le_sq'  <;> linarith
      calc _ ≤ (1 / 2) ^ 2 / (p * q1) := by gcongr
        _ ≤ (1 / 2) ^ 2 / (10 * q1) := by gcongr
        _ ≤ _ := by rw [hq1]; norm_num
    have c2 : ((n2 : ℝ) - p * q2) ^ 2 / (p * q2) ≤ 0.12 := by
      have hp1 : (p : ℝ) * q0 + p * q1 + p * q2 = p := by
        have : (p : ℝ) * (q0 + q1 + q2) = p := by rw [hqs]; ring
        linarith
      have h : ((n2 : ℝ) - p * q2) ^ 2 ≤ 1 ^ 2 := by
        apply sq_le_sq'  <;> linarith
      calc _ ≤ 1 ^ 2 / (p * q2) := by gcongr
        _ ≤ 1 ^ 2 / (10 * q2) := by gcongr
        _ ≤ _ := by rw [hq2]; norm_num
    have hexp : Real.exp (((n0 : ℝ) - p * q0) ^ 2 / (p * q0) + ((n1 : ℝ) - p * q1) ^ 2 / (p * q1)
        + ((n2 : ℝ) - p * q2) ^ 2 / (p * q2)) ≤ ((p : ℝ) + 1) ^ 2 := by
      have h4 : Real.exp (((n0 : ℝ) - p * q0) ^ 2 / (p * q0) + ((n1 : ℝ) - p * q1) ^ 2 / (p * q1)
          + ((n2 : ℝ) - p * q2) ^ 2 / (p * q2)) ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr; linarith
      have h5 : Real.exp 4 ≤ 55 := by
        have h1 := Real.exp_one_lt_d9
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
          _ ≤ 55 := by norm_num
      nlinarith
    have hS : (1 / ((1017609227 / 8000000000 : ℝ))) ^ p ≤ ((2.804 : ℝ) ^ 2) ^ p := by
      gcongr; norm_num
    calc (4 : ℝ) ^ (3 * n0 + 2 * n1 + n2) / Targets.packP 3 p n0 n1 n2
        ≤ ((p : ℝ) + 1) ^ 2 * (1 / (1017609227 / 8000000000 : ℝ)) ^ p *
          (((n0 : ℝ) / (p * q0)) ^ n0 * ((n1 : ℝ) / (p * q1)) ^ n1 *
            ((n2 : ℝ) / (p * q2)) ^ n2) := hch
      _ ≤ ((p : ℝ) + 1) ^ 2 * ((2.804 : ℝ) ^ 2) ^ p * ((p + 1) ^ 2) := by
          gcongr
          exact hg.trans hexp
      _ = _ := by ring

end T17q3
