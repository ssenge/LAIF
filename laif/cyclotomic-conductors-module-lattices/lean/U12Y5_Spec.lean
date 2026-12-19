import Mathlib
import CycC
import CycD
import U12T18_Main
import U12Y5_Inst
import U12Y5_Oracle

/-!
# Specialisation to a prime conductor `p ≥ 5`

For a prime `p ≥ 5`, `4 ∤ p`, so the conductor `p` is never of the form `2^a m'` with `a ≥ 2` and
`m'` odd; the number of prime factors of a prime `q` that divide `lcm 2 p` is at most one; the constants
`τ_p`, `ν_p`, `μ_p` and the power basis Gram matrix have the stated closed forms.
-/

open CycD U12T18

namespace U12Y5

/-- A prime `p ≥ 5` is not divisible by `4` and is not of the form `2^a m'` with `a ≥ 2` and `m'`
odd. -/
theorem p_not_dvd4 (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    ¬ 4 ∣ p ∧ ¬ ∃ a m' : ℕ, 2 ≤ a ∧ Odd m' ∧ p = 2 ^ a * m' := by
  have hp : p.Prime := Fact.out
  have h4 : ¬ 4 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 2) hp).1
      (dvd_trans (by norm_num : 2 ∣ 4) h)
    omega
  refine ⟨h4, ?_⟩
  rintro ⟨a, m', ha, -, rfl⟩
  apply h4
  exact dvd_trans (by
    have : 4 = 2 ^ 2 := by norm_num
    rw [this]; exact pow_dvd_pow 2 ha) (dvd_mul_right _ _)

/-- A prime `q` has at most one prime factor dividing `lcm 2 p`. -/
theorem w_le_one (q p : ℕ) (hq : q.Prime) :
    ((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card ≤ 1 := by
  rw [Nat.Prime.primeFactors hq]
  rw [Finset.filter_singleton]
  split_ifs <;> simp

/-- The conductor `c̃ = 2 p`. -/
def ctilde (p : ℕ) : ℕ := 2 * p

/-- The constants of the conductor `p` that do not involve the algorithm. -/
def ConstantsP (p : ℕ) : Prop :=
    (tauP p) ^ 2 = (p : ℝ) / ((p : ℝ) - 1) ∧
    (nuP p) ^ 2 = NumberField.rootDiscr (CyclotomicField p ℚ) / ((p : ℝ) - 1) ∧
    (nuP p) ^ 2 = (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ∧
    tauP p / nuP p = (p : ℝ) ^ (1 / (2 * ((p : ℝ) - 1))) ∧
    (muP p) ^ 2 = 2 * ((p : ℝ) - 1) / p ∧ muP p * tauP p = Real.sqrt 2 ∧
    (∀ x : Fin (p - 1) → ℚ, x ⬝ᵥ (powGram (p - 1)).mulVec x ≤
      (1 + 1 / (((p - 1 : ℕ)) : ℚ)) * ∑ i, x i * x i) ∧
    (∃ x : Fin (p - 1) → ℚ, x ≠ 0 ∧ (powGram (p - 1)).mulVec x = (1 + 1 / (((p - 1 : ℕ)) : ℚ)) • x) ∧
    powGram (p - 1) * ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) = 1 ∧
    (∀ i : Fin (p - 1), ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) i i
      = 2 * ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + 1)) ∧
    (0 < nuP p ∧ nuP p ≤ 1 ∧ nuP p / nuP p = 1) ∧
    (∀ γ0 : ℝ, 2.1 / nuP p ≤ γ0 → γ0 ≤ 2.12 / nuP p →
      2 < γ0 * nuP p ∧ Real.sqrt 2 * (γ0 * nuP p) < 3) ∧
    (∀ (d m : ℕ) (q σ : ℝ), 1 ≤ d → m = d → 0 ≤ σ →
      4 * 10 ^ 4 * (Real.log ((p - 1 : ℕ) : ℝ) + 2) ^ 4 ≤ q →
      18 * (tauP p / (nuP p * nuP p)) ^ 2 * d * σ ^ 2 * ((p - 1 : ℕ) : ℝ) ≤ q →
      2 * (10 * (Real.log ((p - 1 : ℕ) : ℝ) + 2)) ^ (d + m) ≤ q ^ (((d : ℝ) * m) / ((d + m : ℕ) : ℝ)) ∧
      3 * tauP p * σ * Real.sqrt (((d + m : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) / (nuP p * nuP p) ≤
        q ^ ((m : ℝ) / ((d + m : ℕ) : ℝ)))

/-- The constants of the conductor `p`, proved from the closed forms. -/
theorem constants_p (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : ConstantsP p := by
  have h2 : 2 ≤ p := by omega
  have h3 : 3 ≤ p := by omega
  have hnu0 := nuP_pos p h2
  have hnu1 := nuP_le_one p h3
  refine ⟨?_, ?_, ?_, tauP_div_nuP p h2, ?_, ?_, fun x => powGram_quad_le _ x,
    powGram_eigen _ (by omega), powGram_inv _ (by omega), fun i => powGram_inv_diag _ i,
    ⟨hnu0, hnu1, div_self hnu0.ne'⟩, ?_, ?_⟩
  · unfold tauP; rw [Real.sq_sqrt (tau2_pos p h2).le]; rfl
  · unfold nuP; rw [Real.sq_sqrt (nu2_pos p h2).le]; exact nu2_eq_rootDiscr p (by omega)
  · unfold nuP; rw [Real.sq_sqrt (nu2_pos p h2).le]; rfl
  · unfold muP; rw [Real.sq_sqrt]; · rfl
    unfold mu2
    have : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    apply div_nonneg <;> linarith
  · unfold muP tauP
    rw [← Real.sqrt_mul]; · rw [mu2_mul_tau2 p h2]
    unfold mu2
    have : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    apply div_nonneg <;> linarith
  · intro γ0 h1 h2'
    have := CycC.theorem10d_numerics γ0 (nuP p) hnu0 h1 h2' 0 0 2 le_rfl
    exact ⟨this.1, this.2.1⟩
  · intro d m q σ hd hm hσ hq1 hq2
    have hn : 1 ≤ p - 1 := by omega
    exact CycC.theorem10d_q_conditions (p - 1) d m hn hd hm q σ (tauP p) (nuP p) (nuP p) hσ
      (tauP_pos p h2).le hnu0 hnu0 hq1 hq2

end U12Y5
