import Mathlib
import U01C2_Exponent
import U01C2_Frac

/-!
Total cost of the search.

One application of the evaluation oracle costs at most `N (n₁ K + 1) 2^K E + Q` gates, where
`N = 2^k - 1` is the size of the multiplicative group of the field, `K = ℓ` the number of labels,
`E` a bound for the gates of one term and `Q` the overhead of one search step.  A test makes at most
`ρ (τ + 2)` applications with `τ = 8 c₀ √(1/θ₀)`, `θ₀ = P_n / (2 (n+1))`, and the search makes at most
`B` tests.  The product is `O((w + n²) (8/3)^(n/2))` times a polynomial in `n`, `B`, `ρ`, `E`.
-/

open Finset

namespace U01C2

theorem Pn_le_one (n : ℕ) [NeZero n] (hn : 6 ≤ n) : Pn n ≤ 1 := by
  have h1 := admissible_count n hn
  have h2 : ((univ : Finset (Finset (Fin n))).filter fun S =>
      S.card = nOne n ∧ arcsInside S = mLab n).card ≤ n.choose (nOne n) := by
    calc _ ≤ ((univ : Finset (Finset (Fin n))).filter fun S => S.card = nOne n).card :=
          Finset.card_le_card (fun S hS => by simp only [mem_filter, mem_univ, true_and] at hS ⊢; exact hS.1)
      _ = n.choose (nOne n) := by
          have : (univ.filter fun S : Finset (Fin n) => S.card = nOne n) =
              powersetCard (nOne n) (univ : Finset (Fin n)) := by
            ext S; simp [mem_powersetCard]
          rw [this, card_powersetCard]; simp
  have hpos : 0 < n.choose (nOne n) := Nat.choose_pos (by simp only [nOne]; omega)
  unfold Pn
  rw [div_le_one (by exact_mod_cast hpos)]
  exact_mod_cast h1.trans h2

/-- The evaluation cost times the number of applications is `(w + n²) (8/3)^(n/2)` up to a
polynomial factor. -/
theorem cost_bound [NeZero n] (c₀ : ℝ) (hc₀ : 0 < c₀) (w E Q Bn ρ k : ℕ) (hn : 6 ≤ n) (hw : n ≤ w)
    (hk1 : 2 * (n + w) + n ^ 2 + 2 ≤ 2 ^ k) (hk2 : 2 ^ k ≤ 2 * (2 * (n + w) + n ^ 2 + 2))
    (hQ : Q ≤ E) :
    ((Bn : ℝ) * ρ) *
        ((8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) + 2) *
          (((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) * 2 ^ ell n * E + Q)) ≤
      (Bn : ℝ) * ρ * E * (16 * (w + n ^ 2) * (n ^ 2 + 1)) *
        ((8 * c₀ * Real.sqrt (2 * (n + 1)) + 2) * (6 * ((n : ℝ) / 2 + 1))) *
        Real.sqrt (8 / 3) ^ n := by
  have hP := Pn_pos n hn
  have hP1 := Pn_le_one n hn
  have hamp := amplified_cost n hn
  have hsP : 0 < Real.sqrt (Pn n) := Real.sqrt_pos.2 hP
  have hsP1 : Real.sqrt (Pn n) ≤ 1 := by rw [Real.sqrt_le_one]; exact hP1
  set S := Real.sqrt (8 / 3) ^ n with hS
  have hSpos : 0 < S := by positivity
  set Y := 6 * ((n : ℝ) / 2 + 1) * S with hY
  have h2l : (2 : ℝ) ^ ell n ≤ Y := by
    have : (2 : ℝ) ^ ell n ≤ 2 ^ ell n / Real.sqrt (Pn n) := by
      rw [le_div_iff₀ hsP]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (ell n)]
    exact this.trans hamp
  have hτ : 8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) * 2 ^ ell n ≤
      8 * c₀ * Real.sqrt (2 * (n + 1)) * Y := by
    have e1 : Real.sqrt (1 / (Pn n / (2 * (n + 1)))) = Real.sqrt (2 * (n + 1)) / Real.sqrt (Pn n) := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
    rw [e1]
    have : Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (Pn n) * 2 ^ ell n =
        Real.sqrt (2 * ((n : ℝ) + 1)) * (2 ^ ell n / Real.sqrt (Pn n)) := by ring
    calc 8 * c₀ * (Real.sqrt (2 * ((n : ℝ) + 1)) / Real.sqrt (Pn n)) * 2 ^ ell n
        = 8 * c₀ * (Real.sqrt (2 * ((n : ℝ) + 1)) * (2 ^ ell n / Real.sqrt (Pn n))) := by
          rw [mul_assoc, this]
      _ ≤ 8 * c₀ * (Real.sqrt (2 * ((n : ℝ) + 1)) * Y) := by
          gcongr
      _ = _ := by ring
  have hN : ((2 : ℝ) ^ k - 1) ≤ 8 * (w + n ^ 2) := by
    have : (2 ^ k : ℝ) ≤ 2 * (2 * (n + w) + n ^ 2 + 2) := by exact_mod_cast hk2
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hwn : (n : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have : ((2 * (n + w) + n ^ 2 + 2 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hk1
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; nlinarith
  have hK : (nOne n : ℝ) * ell n + 1 ≤ n ^ 2 + 1 := by
    have a1 : (nOne n : ℝ) ≤ n := by exact_mod_cast (by simp only [nOne]; omega : nOne n ≤ n)
    have a2 : (ell n : ℝ) ≤ n := by exact_mod_cast (by simp only [ell, nTwo, mLab]; omega : ell n ≤ n)
    nlinarith [Nat.cast_nonneg (α := ℝ) (nOne n), Nat.cast_nonneg (α := ℝ) (ell n)]
  have hK1 : (1 : ℝ) ≤ (nOne n : ℝ) * ell n + 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (nOne n), Nat.cast_nonneg (α := ℝ) (ell n)]
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hQE : (Q : ℝ) ≤ E := by exact_mod_cast hQ
  have hp2 : (1 : ℝ) ≤ 2 ^ ell n := one_le_pow₀ (by norm_num)
  -- per application
  set T : ℝ := ((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) * 2 ^ ell n with hT
  have hT1 : 1 ≤ T := by
    rw [hT]; calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hApp : T * E + Q ≤ 2 * (((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) * E) * 2 ^ ell n := by
    rw [hT]; nlinarith [mul_le_mul_of_nonneg_right hT1 hE]
  have hApp2 : T * E + Q ≤ 2 * (8 * (w + n ^ 2) * (n ^ 2 + 1) * E) * 2 ^ ell n := by
    refine hApp.trans ?_
    have h1 : ((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) ≤ 8 * (w + n ^ 2) * (n ^ 2 + 1) := by
      apply mul_le_mul hN hK (by positivity) (by positivity)
    have : ((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) * E ≤ 8 * (w + n ^ 2) * (n ^ 2 + 1) * E :=
      mul_le_mul_of_nonneg_right h1 hE
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (ell n)]
  have hτ2 : 0 ≤ 8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) := by positivity
  calc ((Bn : ℝ) * ρ) * ((8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) + 2) * (T * E + Q))
      ≤ ((Bn : ℝ) * ρ) * ((8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) + 2) *
          (2 * (8 * (w + n ^ 2) * (n ^ 2 + 1) * E) * 2 ^ ell n)) := by gcongr
    _ = ((Bn : ℝ) * ρ) * (2 * (8 * (w + n ^ 2) * (n ^ 2 + 1) * E)) *
          ((8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) * 2 ^ ell n) + 2 * 2 ^ ell n) := by ring
    _ ≤ ((Bn : ℝ) * ρ) * (2 * (8 * (w + n ^ 2) * (n ^ 2 + 1) * E)) *
          (8 * c₀ * Real.sqrt (2 * (n + 1)) * Y + 2 * Y) := by gcongr
    _ = _ := by rw [hY]; ring

end U01C2
