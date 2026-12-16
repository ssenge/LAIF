import Mathlib
/-!
Module-LWE and Module-SIS over Z[zeta_c]: Lemmas 12-14, Theorems 10-11 (arithmetic content).


-- Statements, all in namespace `CycC`:
--  * `lemma12_nuInvSq_le`, `nu_inv_sq`, `lemma12_ratio`, `lemma12_tauSq`  : Lemma 12
--      (`ν_c^{-2} = ∏(1-1/p)p^{1/(p-1)} ≤ 1.25^ω`, `τ_c² ≤ 3^{ω+1}`, `τ_c/ν_c ≤ √3 2^ω`).
--  * `lemma13a_arith`, `wallis_lower`, `lemma13b_prime_not_dvd`, `lemma13c_count_le`, `lemma13d_window` : Lemma 13 (a)-(d)
--  * `lemma14_zero`, `lemma14_ratio` : Lemma 14 (final step and norm identity)
--  * `theorem10d_arith` (+ `theorem10d_q_conditions`, `theorem10d_numerics`) : Theorem 10(d) arithmetic
--  * `theorem11_arith`, `theorem11_field` : Theorem 11 arithmetic ((a) sampling, (c) Gram determinant and threshold, `ν/ν' ≤ 1`)
-- Non-vacuity: `theorem10d_nonvacuous`, `theorem10d_conclusion_can_fail`, `theorem11_nonvacuous`, `discrFormula_three`,
--  `lemma12_instance_three`, `lemma12_tau_instance`, `lemma13d_instance`.

-- HYPOTHESES (defs, not axioms):
--  * `DiscrFormula c` : `|Δ_K| = c^n ∏_{p|c} p^{-n/(p-1)}` (classical, [5]); instance `discrFormula_three`.
--  * `GramRowSum` is passed as the argument `hR` of `lemma12_tauSq`: absolute row sums of the power-basis Gram matrix
--    are at most `rowSumBound c` (Ramanujan sums and counting, classical).

-- NOT formalized here (they rest on [1, Theorems B, C, D], [1, Lemma 12.13] and quantum algorithms, which are not
-- stated in Lean): the probability/algorithmic parts of Theorems 10 and 11, the counting statement of Lemma 14,
-- the ideal-theoretic factorisation counts in the proof of Lemma 13 (a),(b), and the definition of `θ_q`, `α_e`.
-/
open Finset
namespace CycC

lemma rpow_inv_nat_le (x b : ℝ) (k : ℕ) (hk : 0 < k) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ b ^ k) : x ^ ((1:ℝ) / k) ≤ b := by
  calc x ^ ((1:ℝ) / k) ≤ (b ^ k) ^ ((1:ℝ) / k) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = b := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
        have : (k:ℝ) ≠ 0 := by positivity
        simp [this]

lemma pow_le_geom (p : ℕ) (hp : 13 ≤ p) : (p:ℝ) ≤ (5/4:ℝ) ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [h1, pow_succ]
    push_cast
    have : (0:ℝ) ≤ n := by positivity
    have hn' : (13:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith


/-- Local factor `(1 - 1/p) p^(1/(p-1))` of `ν_c^{-2}`. -/
noncomputable def nuInvSqFactor (p : ℕ) : ℝ :=
  (1 - 1 / (p:ℝ)) * (p:ℝ) ^ ((1:ℝ) / ((p - 1 : ℕ) : ℝ))

/-- `ν_c^{-2} = ∏_{p | c} (1 - 1/p) p^{1/(p-1)}` (right side). -/
noncomputable def nuInvSq (c : ℕ) : ℝ := ∏ p ∈ c.primeFactors, nuInvSqFactor p

/-- `ω(c)`, the number of prime factors of `c`. -/
def omega (c : ℕ) : ℕ := c.primeFactors.card

lemma nuInvSqFactor_le (p : ℕ) (hp : p.Prime) : nuInvSqFactor p ≤ 5/4 := by
  unfold nuInvSqFactor
  have h2 := hp.two_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hle : (1 - 1 / (p:ℝ)) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / (p:ℝ) := by positivity
    linarith
  have hnn : (0:ℝ) ≤ 1 - 1 / (p:ℝ) := by
    rw [sub_nonneg, div_le_one hp0]; exact hp1
  by_cases h13 : 13 ≤ p
  · have hb := rpow_inv_nat_le (p:ℝ) (5/4) (p-1) (by omega) hp0.le (by norm_num) (pow_le_geom p h13)
    have hpos : 0 ≤ (p:ℝ) ^ ((1:ℝ) / ((p - 1 : ℕ) : ℝ)) := by positivity
    calc (1 - 1 / (p:ℝ)) * (p:ℝ) ^ ((1:ℝ) / ((p - 1 : ℕ) : ℝ))
        ≤ 1 * (5/4) := mul_le_mul hle hb hpos (by norm_num)
      _ = 5/4 := by norm_num
  · have hpl : p ≤ 12 := by omega
    interval_cases p
    · norm_num
    · -- p = 3
      have := rpow_inv_nat_le (3:ℝ) (15/8) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      nlinarith
    · exact absurd hp (by norm_num)
    · -- p = 5
      have := rpow_inv_nat_le (5:ℝ) (25/16) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      nlinarith
    · exact absurd hp (by norm_num)
    · -- p = 7
      have := rpow_inv_nat_le (7:ℝ) (35/24) 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      nlinarith
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · -- p = 11
      have := rpow_inv_nat_le (11:ℝ) (11/8) 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢
      nlinarith
    · exact absurd hp (by norm_num)

lemma nuInvSqFactor_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ nuInvSqFactor p := by
  unfold nuInvSqFactor
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hnn : (0:ℝ) ≤ 1 - 1 / (p:ℝ) := by
    rw [sub_nonneg, div_le_one hp0]; exact hp1
  positivity

/-- Lemma 12, second bound: `ν_c^{-2} ≤ 1.25^{ω(c)}`, in terms of the product formula. -/
theorem lemma12_nuInvSq_le (c : ℕ) : nuInvSq c ≤ (5/4:ℝ) ^ omega c := by
  unfold nuInvSq omega
  calc ∏ p ∈ c.primeFactors, nuInvSqFactor p ≤ ∏ p ∈ c.primeFactors, (5/4:ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp; exact nuInvSqFactor_nonneg p (Nat.prime_of_mem_primeFactors hp)
        · intro p hp; exact nuInvSqFactor_le p (Nat.prime_of_mem_primeFactors hp)
    _ = (5/4:ℝ) ^ c.primeFactors.card := Finset.prod_const _

/-- Lemma 12, third bound: from `τ² ≤ 3^{ω+1}` and `ν^{-2} ≤ 1.25^ω`, `τ/ν ≤ √3 · 2^ω`. -/
theorem lemma12_ratio (τ ν : ℝ) (w : ℕ) (hτ : 0 ≤ τ) (hν : 0 < ν)
    (h1 : τ ^ 2 ≤ 3 ^ (w + 1)) (h2 : ν⁻¹ ^ 2 ≤ (5/4:ℝ) ^ w) :
    τ / ν ≤ Real.sqrt 3 * 2 ^ w := by
  have hsq : (τ / ν) ^ 2 ≤ (Real.sqrt 3 * 2 ^ w) ^ 2 := by
    have e1 : (τ / ν) ^ 2 = τ ^ 2 * ν⁻¹ ^ 2 := by rw [div_eq_mul_inv, mul_pow]
    have e2 : (Real.sqrt 3 * 2 ^ w) ^ 2 = 3 * 4 ^ w := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm w 2, pow_mul]; norm_num
    rw [e1, e2]
    have h5 : (3:ℝ) ^ (w + 1) * (5/4) ^ w ≤ 3 * 4 ^ w := by
      rw [pow_succ, mul_comm ((3:ℝ)^w) 3, mul_assoc, ← mul_pow]
      have : (3:ℝ) * (5/4) = 15/4 := by norm_num
      rw [this]
      have : ((15/4:ℝ)) ^ w ≤ 4 ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
      linarith
    calc τ ^ 2 * ν⁻¹ ^ 2 ≤ 3 ^ (w + 1) * (5/4) ^ w :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 3 * 4 ^ w := h5
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq


section Nu
variable (c : ℕ) [NeZero c]

/-- Root discriminant `rd_K = |Δ_K|^{1/n}` of `K = Q(ζ_c)`, `n = φ(c)`. -/
noncomputable def rd : ℝ :=
  |(NumberField.discr (CyclotomicField c ℚ) : ℝ)| ^ ((1:ℝ) / (c.totient : ℝ))

/-- `ν_c = (rd_K / n)^{1/2}`. -/
noncomputable def nu : ℝ := Real.sqrt (rd c / (c.totient : ℝ))

/-- Discriminant of the cyclotomic field: `|Δ_K| = c^n ∏_{p | c} p^{-n/(p-1)}`.
Classical, [5, Prop. 2.7] (taken as hypothesis, not proved). -/
def DiscrFormula : Prop :=
  |(NumberField.discr (CyclotomicField c ℚ) : ℝ)| =
    (c:ℝ) ^ c.totient * ∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(c.totient:ℝ) / ((p - 1 : ℕ) : ℝ))

end Nu


section NuProof
variable (c : ℕ) [NeZero c]

lemma totient_real_eq : (c.totient : ℝ) = c * ∏ p ∈ c.primeFactors, (1 - 1 / (p:ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors c
  have h2 := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at h2
  simpa [one_div] using h2

lemma prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (by simp)) (Finset.prod_nonneg (fun i hi => hf i (by simp [hi]))),
      ih (fun i hi => hf i (by simp [hi]))]

lemma rd_eq (h : DiscrFormula c) :
    rd c = c * ∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(1:ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hc : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  unfold rd
  rw [h, Real.mul_rpow (by positivity) (Finset.prod_nonneg (fun p _ => by positivity)),
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le, prod_rpow' _ _ (fun p _ => by positivity)]
  have hne : (c.totient : ℝ) ≠ 0 := hn.ne'
  rw [mul_one_div_cancel hne, Real.rpow_one]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

theorem nu_inv_sq (h : DiscrFormula c) : (nu c)⁻¹ ^ 2 = nuInvSq c := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hc : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hrd := rd_eq c h
  have hprodpos : 0 < ∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(1:ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    Finset.prod_pos (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)
  have hrdpos : 0 < rd c := by rw [hrd]; positivity
  have hnu : nu c ^ 2 = rd c / c.totient := by
    unfold nu; rw [Real.sq_sqrt (by positivity)]
  rw [inv_pow, hnu, inv_div, hrd, totient_real_eq c]
  unfold nuInvSq nuInvSqFactor
  rw [Finset.prod_mul_distrib]
  have : ∏ p ∈ c.primeFactors, (p:ℝ) ^ (1 / ((p - 1 : ℕ) : ℝ)) =
      (∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(1:ℝ) / ((p - 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    rw [← Real.rpow_neg hp0.le]
    congr 1
    ring
  rw [this]
  field_simp

end NuProof


/-! ### Lemma 12, first bound: Gram matrix of the power basis -/
section Tau

/-- `τ²`: the largest eigenvalue of a real symmetric matrix, as the supremum of the quadratic form on the unit sphere. -/
noncomputable def tauSq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {t | ∃ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 ∧ t = ∑ i, ∑ j, x i * G i j * x j}

/-- Schur test: a symmetric matrix with all absolute row sums at most `R` has quadratic form at most `R |x|²`. -/
lemma quad_le_rowsum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, G i j = G j i)
    (R : ℝ) (hR : ∀ i, ∑ j, |G i j| ≤ R) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * G i j * x j ≤ R * ∑ i, x i ^ 2 := by
  have h1 : ∀ i j, x i * G i j * x j ≤ |G i j| * (x i ^ 2 + x j ^ 2) / 2 := by
    intro i j
    have : x i * G i j * x j ≤ |G i j| * |x i * x j| := by
      calc x i * G i j * x j = G i j * (x i * x j) := by ring
        _ ≤ |G i j * (x i * x j)| := le_abs_self _
        _ = |G i j| * |x i * x j| := abs_mul _ _
    have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
    calc x i * G i j * x j ≤ |G i j| * |x i * x j| := this
      _ ≤ |G i j| * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |G i j| * (x i ^ 2 + x j ^ 2) / 2 := by ring
  calc ∑ i, ∑ j, x i * G i j * x j
      ≤ ∑ i, ∑ j, |G i j| * (x i ^ 2 + x j ^ 2) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j))
    _ = (∑ i, ∑ j, |G i j| * x i ^ 2) / 2 + (∑ i, ∑ j, |G i j| * x j ^ 2) / 2 := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ R * ∑ i, x i ^ 2 := by
        have e1 : ∑ i, ∑ j, |G i j| * x i ^ 2 ≤ R * ∑ i, x i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
        have e2 : ∑ i, ∑ j, |G i j| * x j ^ 2 = ∑ i, ∑ j, |G i j| * x i ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [hG j i]
        rw [e2]; linarith

/-- The supremum defining `τ²` is at most the maximal absolute row sum. -/
theorem tauSq_le_rowsum {n : ℕ} [NeZero n] (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j, G i j = G j i) (R : ℝ) (hR : ∀ i, ∑ j, |G i j| ≤ R) : tauSq G ≤ R := by
  unfold tauSq
  apply csSup_le
  · refine ⟨_, Pi.single 0 1, ?_, rfl⟩
    simp [Pi.single_apply]
  · rintro t ⟨x, hx, rfl⟩
    have := quad_le_rowsum G hG R hR x
    rwa [hx, mul_one] at this

/-- Sum over squarefree divisors of `c` (as subsets `t` of the prime divisors, `u = ∏ t`),
`∑_u (2 u + 1)/φ(u)`, the row-sum bound. -/
noncomputable def rowSumBound (c : ℕ) : ℝ :=
  ∑ t ∈ c.primeFactors.powerset,
    (2 * ∏ p ∈ t, (p:ℝ) / ((p - 1 : ℕ) : ℝ) + ∏ p ∈ t, 1 / ((p - 1 : ℕ) : ℝ))

lemma rowSumBound_le (c : ℕ) : rowSumBound c ≤ 2 * 3 ^ omega c + 2 ^ omega c := by
  unfold rowSumBound omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : ∑ t ∈ c.primeFactors.powerset, ∏ p ∈ t, (p:ℝ) / ((p - 1 : ℕ) : ℝ)
      = ∏ p ∈ c.primeFactors, (1 + (p:ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    (Finset.prod_one_add _).symm
  have hB : ∑ t ∈ c.primeFactors.powerset, ∏ p ∈ t, 1 / ((p - 1 : ℕ) : ℝ)
      = ∏ p ∈ c.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ)) :=
    (Finset.prod_one_add _).symm
  rw [hA, hB]
  have key : ∀ p ∈ c.primeFactors, (p:ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 2 ∧ 1 / ((p - 1 : ℕ) : ℝ) ≤ 1 ∧
      0 ≤ (p:ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hc : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast h2
    rw [hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [div_le_one (by linarith)]; linarith
    · exact div_nonneg (by linarith) (by linarith)
  have h1 : ∏ p ∈ c.primeFactors, (1 + (p:ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ 3 ^ c.primeFactors.card := by
    calc _ ≤ ∏ p ∈ c.primeFactors, (3:ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p hp; have := (key p hp).2.2; positivity
          · intro p hp; have := (key p hp).1; linarith
      _ = _ := Finset.prod_const _
  have h2 : ∏ p ∈ c.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ)) ≤ 2 ^ c.primeFactors.card := by
    calc _ ≤ ∏ p ∈ c.primeFactors, (2:ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
            have : (0:ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by positivity
            linarith
          · intro p hp; have := (key p hp).2.1; linarith
      _ = _ := Finset.prod_const _
  linarith

/-- Lemma 12, first bound: if the absolute row sums of the (symmetric) Gram matrix of the power basis are at most the
row-sum bound, then `τ_c² ≤ 3^{ω(c)+1}`. -/
theorem lemma12_tauSq {n : ℕ} [NeZero n] (c : ℕ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j, G i j = G j i) (hR : ∀ i, ∑ j, |G i j| ≤ rowSumBound c) :
    tauSq G ≤ 3 ^ (omega c + 1) := by
  refine (tauSq_le_rowsum G hG _ hR).trans ((rowSumBound_le c).trans ?_)
  have : (2:ℝ) ^ omega c ≤ 3 ^ omega c := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_succ]; linarith

end Tau


/-! ### Lemma 13 -/
section Lemma13

/-- Lemma 13(a), final estimate: with `ℓ ≤ ln q / ln 3`, `e^{2w} max{1, e ℓ} ≤ 3 e^{2w} ln(2q)`. -/
theorem lemma13a_arith (w : ℕ) (q ℓ : ℝ) (hq : 2 ≤ q) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ Real.log q / Real.log 3) :
    Real.exp (2 * w) * max 1 (Real.exp 1 * ℓ) ≤ 3 * Real.exp (2 * w) * Real.log (2 * q) := by
  have hq0 : 0 < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hl2 : (0.69:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2q : Real.log (2 * q) = Real.log 2 + Real.log q := Real.log_mul (by norm_num) hq0.ne'
  have hl3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hmax : max 1 (Real.exp 1 * ℓ) ≤ 3 * Real.log (2 * q) := by
    apply max_le
    · rw [hlog2q]; linarith
    · have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      have h1 : ℓ ≤ Real.log q := by
        calc ℓ ≤ Real.log q / Real.log 3 := hℓ
          _ ≤ Real.log q / 1 := div_le_div_of_nonneg_left hlq (by norm_num) hl3.le
          _ = Real.log q := by simp
      calc Real.exp 1 * ℓ ≤ 3 * Real.log q :=
            mul_le_mul he h1 hℓ0 (by norm_num)
        _ ≤ 3 * Real.log (2 * q) := by rw [hlog2q]; linarith
  have := Real.exp_pos (2 * (w:ℝ))
  nlinarith

/-- Lemma 13(b): `∏_{i ≤ ℓ} (1 - 1/(2i)) ≥ 1/(2 √ℓ)`. -/
theorem wallis_lower (ℓ : ℕ) :
    1 / (2 * Real.sqrt ℓ) ≤ ∏ i ∈ Finset.Icc 1 ℓ, (1 - 1 / (2 * (i:ℝ))) := by
  have key : ∀ ℓ : ℕ, 1 ≤ ℓ → 1 / (4 * (ℓ:ℝ)) ≤ (∏ i ∈ Finset.Icc 1 ℓ, (1 - 1 / (2 * (i:ℝ)))) ^ 2 := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega), mul_pow]
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      have hq : (1 - 1 / (2 * ((m:ℝ) + 1))) ^ 2 = ((2 * m + 1) / (2 * m + 2)) ^ 2 := by
        congr 1; field_simp; ring
      rw [hq]
      calc 1 / (4 * ((m:ℝ) + 1)) ≤ 1 / (4 * (m:ℝ)) * ((2 * m + 1) / (2 * m + 2)) ^ 2 := by
            rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hP : 0 ≤ ∏ i ∈ Finset.Icc 1 ℓ, (1 - 1 / (2 * (i:ℝ))) :=
      Finset.prod_nonneg (fun i hi => by
        have : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
        have : 1 / (2 * (i:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith)
    have h := key ℓ hℓ
    have hℓ' : (0:ℝ) < ℓ := by exact_mod_cast hℓ
    have hs : (1 / (2 * Real.sqrt ℓ)) ^ 2 = 1 / (4 * (ℓ:ℝ)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hℓ'.le]; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) hP two_ne_zero).1 (hs ▸ h)

/-- Lemma 13(b), last part: `(1 - 1/N)^g ≥ 1/2` when `2 g ≤ N` (here `N = q^f - 1 ≥ c̃ ≥ 2n`, `g = n/f ≤ n`). -/
theorem lemma13b_prime_not_dvd (N g : ℕ) (hN : 2 * g ≤ N) (hN0 : 0 < N) :
    (1:ℝ) / 2 ≤ (1 - 1 / (N:ℝ)) ^ g := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have h := one_add_mul_le_pow (a := -(1 / (N:ℝ))) (by
    have : 1 / (N:ℝ) ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast hN0
    linarith) g
  have h2 : (g:ℝ) * (1 / N) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hN']
    have : (2 * g : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have e : (1 - 1 / (N:ℝ)) = 1 + -(1 / (N:ℝ)) := by ring
  rw [e]
  have : (1:ℝ) + g * -(1 / (N:ℝ)) = 1 - g * (1 / N) := by ring
  linarith

/-- Lemma 13(c), counting: the number of ideals `∏ (e_i + 1)` dividing `q` is at most `2^{∑ e_i}`, hence at most `2^n`
when `∑ e_i ≤ n`. -/
theorem lemma13c_count {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    ∏ i ∈ s, (e i + 1) ≤ 2 ^ (∑ i ∈ s, e i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => Nat.succ_le_of_lt (Nat.lt_two_pow_self))

theorem lemma13c_count_le {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ) (h : ∑ i ∈ s, e i ≤ n) :
    ∏ i ∈ s, (e i + 1) ≤ 2 ^ n :=
  (lemma13c_count s e).trans (Nat.pow_le_pow_right (by norm_num) h)

end Lemma13


/-! ### Lemma 13(d): windows of coefficients in an ideal of `F_q[x]/(Φ_c)` -/
section Lemma13d
open Polynomial
variable {F : Type*} [Field F]

/-- Lemma 13(d), core: let `g` be a monic divisor of `f` with `f(0) ≠ 0`, `deg g = n - κ`, and `p` a multiple of `g`
of degree `< n`. If the coefficients of `X^j` vanish for `j ≥ n - κ`, or for `j < κ`, then `p = 0`. -/
theorem lemma13d_window (f g p : F[X]) (n κ : ℕ) (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f)
    (hg : g.natDegree + κ = n) (hgm : g.Monic) (hp : p.degree < n) (hdvd : g ∣ p) :
    ((∀ j, n - κ ≤ j → p.coeff j = 0) → p = 0) ∧ ((∀ j, j < κ → p.coeff j = 0) → p = 0) := by
  have hg0 : g ≠ 0 := hgm.ne_zero
  have hgdeg : g.degree = ((n - κ : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hg0]; congr 1; omega
  constructor
  · intro h
    have : p.degree < g.degree := by
      rw [hgdeg, degree_lt_iff_coeff_zero]
      intro m hm; exact h m hm
    exact eq_zero_of_dvd_of_degree_lt hdvd this
  · intro h
    have hX : (X : F[X]) ^ κ ∣ p := (X_pow_dvd_iff).2 h
    obtain ⟨w, hw⟩ := hX
    have hcop : IsCoprime g (X ^ κ) := by
      apply IsCoprime.pow_right
      have hnd : ¬ (X : F[X]) ∣ g := by
        intro hX
        have : (X : F[X]) ∣ f := hX.trans hgf
        exact hf0 (X_dvd_iff.1 this)
      exact ((irreducible_X (R := F)).coprime_iff_not_dvd.2 hnd).symm
    have hgw : g ∣ w := by
      have : g ∣ X ^ κ * w := hw ▸ hdvd
      exact hcop.dvd_of_dvd_mul_left this
    by_contra hp0
    have hw0 : w ≠ 0 := by rintro rfl; apply hp0; simpa using hw
    have hdw : w.degree < g.degree := by
      have h1 : p.degree = (κ : WithBot ℕ) + w.degree := by
        rw [hw, degree_mul, degree_X_pow]
      have hwd : w.degree ≠ ⊥ := by simpa [degree_eq_bot] using hw0
      rw [hgdeg]
      rw [h1] at hp
      obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hwd
      rw [← hd] at hp ⊢
      have h3 : κ + d < n := by
        simp only [Nat.cast_withBot] at hp
        rw [← WithBot.coe_add, WithBot.coe_lt_coe] at hp; exact hp
      simp only [Nat.cast_withBot]
      exact WithBot.coe_lt_coe.2 (by omega)
    exact hw0 (eq_zero_of_dvd_of_degree_lt hgw hdw)

end Lemma13d

/-! ### Lemma 14 -/
section Lemma14

/-- Lemma 14, last step: a vector `y ≡ 0 mod q` with coefficients of absolute value at most `2 B_e < q` is `0`
(the power basis is a `Z`-basis of `R`, so `y ≡ 0 mod q` means every coefficient is divisible by `q`). -/
theorem lemma14_zero {n : ℕ} (q B : ℤ) (hB : 2 * B < q) (y : Fin n → ℤ)
    (hdvd : ∀ j, q ∣ y j) (hbd : ∀ j, |y j| ≤ 2 * B) : y = 0 := by
  funext j
  exact Int.eq_zero_of_abs_lt_dvd (hdvd j) (lt_of_le_of_lt (hbd j) hB)

/-- `Nm(a_x)/q^n = (nd(a_x)/(ν q))^n` when `Nm(a_x) = (nd(a_x)/ν)^n`. -/
theorem lemma14_ratio (nd ν q : ℝ) (n : ℕ) (hν : 0 < ν) (hq : 0 < q) :
    (nd / ν) ^ n / q ^ n = (nd / (ν * q)) ^ n := by
  rw [← div_pow, div_div]

end Lemma14


/-! ### `ν_c ≤ 1` -/
section NuLeOne

lemma nuInvSqFactor_ge_one (p : ℕ) (hp : p.Prime) : 1 ≤ nuInvSqFactor p := by
  unfold nuInvSqFactor
  have h2 := hp.two_le
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast h2
  have hc : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp0 : (0:ℝ) < p := by linarith
  rw [hc]
  rcases eq_or_lt_of_le h2 with h | h
  · subst h; norm_num
  · have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h
    have hlog : 1 ≤ Real.log p := by
      rw [Real.le_log_iff_exp_le hp0]
      have := Real.exp_one_lt_d9; linarith
    have hpos : (0:ℝ) < p - 1 := by linarith
    have hexp : 1 / ((p:ℝ) - 1) + 1 ≤ (p:ℝ) ^ ((1:ℝ) / ((p:ℝ) - 1)) := by
      rw [Real.rpow_def_of_pos hp0]
      refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
      have : 0 ≤ 1 / ((p:ℝ) - 1) := by positivity
      nlinarith
    have hf : (1 - 1 / (p:ℝ)) * (1 / ((p:ℝ) - 1) + 1) = 1 := by field_simp; ring
    have hnn : (0:ℝ) ≤ 1 - 1 / (p:ℝ) := by
      rw [sub_nonneg, div_le_one hp0]; linarith
    calc (1:ℝ) = (1 - 1 / (p:ℝ)) * (1 / ((p:ℝ) - 1) + 1) := hf.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hnn

theorem one_le_nuInvSq (c : ℕ) : 1 ≤ nuInvSq c := by
  unfold nuInvSq
  calc (1:ℝ) = ∏ p ∈ c.primeFactors, (1:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      (fun p hp => nuInvSqFactor_ge_one p (Nat.prime_of_mem_primeFactors hp))

end NuLeOne


/-! ### Theorems 10(d) and 11: the arithmetic -/
section Main
variable (c : ℕ) [NeZero c]

theorem nu_pos (h : DiscrFormula c) : 0 < nu c := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hc : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hrd := rd_eq c h
  have hprodpos : 0 < ∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(1:ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    Finset.prod_pos (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)
  have : 0 < rd c := by rw [hrd]; positivity
  unfold nu; exact Real.sqrt_pos.2 (by positivity)

/-- `ν_c ≤ 1`. -/
theorem nu_le_one (h : DiscrFormula c) : nu c ≤ 1 := by
  have hpos := nu_pos c h
  have h1 := one_le_nuInvSq c
  rw [← nu_inv_sq c h] at h1
  by_contra hlt
  push_neg at hlt
  have : (nu c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
  have h0 : 0 ≤ (nu c)⁻¹ := by positivity
  nlinarith

/-- `ν^{2n} = |Δ_K| / n^n`. -/
theorem nu_pow_two_n (h : DiscrFormula c) :
    nu c ^ (2 * c.totient) = |(NumberField.discr (CyclotomicField c ℚ) : ℝ)| / (c.totient : ℝ) ^ c.totient := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hrd := rd_eq c h
  have hprodpos : 0 < ∏ p ∈ c.primeFactors, (p:ℝ) ^ (-(1:ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    Finset.prod_pos (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)
  have hc : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hrdpos : 0 < rd c := by rw [hrd]; positivity
  have hnu : nu c ^ 2 = rd c / c.totient := by
    unfold nu; rw [Real.sq_sqrt (by positivity)]
  rw [pow_mul, hnu, div_pow]
  congr 1
  unfold rd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  rw [one_div_mul_cancel hn.ne', Real.rpow_one]

end Main

/-- Theorem 10(d), arithmetic: for `m = d`, `k = d + m`, the two conditions on `q` (large modulus and the bound
`3 τ σ (kn)^{1/2}/(ν ν') ≤ q^{m/k}`) follow from `q ≥ 4·10⁴ (ln n + 2)⁴` and `q ≥ 18 (τ/(ν ν'))² d σ² n`. -/
theorem theorem10d_q_conditions (n d m : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : m = d)
    (q σ τ ν ν' : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hν : 0 < ν) (hν' : 0 < ν')
    (hq1 : 4 * 10 ^ 4 * (Real.log n + 2) ^ 4 ≤ q)
    (hq2 : 18 * (τ / (ν * ν')) ^ 2 * d * σ ^ 2 * n ≤ q) :
    2 * (10 * (Real.log n + 2)) ^ (d + m) ≤ q ^ (((d:ℝ) * m) / ((d + m : ℕ) : ℝ)) ∧
    3 * τ * σ * Real.sqrt (((d + m : ℕ) : ℝ) * n) / (ν * ν') ≤ q ^ ((m:ℝ) / ((d + m : ℕ) : ℝ)) := by
  have hm' : d = m := hm.symm
  subst hm'
  have hL : 0 < Real.log n + 2 := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hdd : (((d + d : ℕ) : ℝ)) = 2 * d := by push_cast; ring
  have hq0 : 0 ≤ q := le_trans (by positivity) hq1
  constructor
  · rw [hdd]
    have e : ((d:ℝ) * d) / (2 * d) = (d:ℝ) / 2 := by field_simp
    rw [e]
    have hX0 : 0 < 10 * (Real.log n + 2) := by positivity
    have hq1' : (2 * (10 * (Real.log n + 2)) ^ 2) ^ 2 ≤ q := by
      have : (2 * (10 * (Real.log n + 2)) ^ 2) ^ 2 = 4 * 10 ^ 4 * (Real.log n + 2) ^ 4 := by ring
      linarith
    generalize 10 * (Real.log n + 2) = X at hX0 hq1' ⊢
    have hA : 0 ≤ 2 * X ^ 2 := by positivity
    have h1 : (2 * X ^ 2) ^ d ≤ q ^ ((d:ℝ) / 2) := by
      calc (2 * X ^ 2) ^ d = ((2 * X ^ 2) ^ 2) ^ ((d:ℝ) / 2) := by
            rw [← Real.rpow_natCast (2 * X ^ 2) 2, ← Real.rpow_mul hA,
              ← Real.rpow_natCast (2 * X ^ 2) d]
            congr 1; push_cast; ring
        _ ≤ q ^ ((d:ℝ) / 2) := Real.rpow_le_rpow (by positivity) hq1' (by positivity)
    have h2 : 2 * X ^ (d + d) ≤ (2 * X ^ 2) ^ d := by
      have e : (2 * X ^ 2) ^ d = 2 ^ d * X ^ (d + d) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      rw [e]
      have : (2:ℝ) ≤ 2 ^ d := by
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      nlinarith [pow_pos hX0 (d + d)]
    linarith
  · rw [hdd]
    have e : (d:ℝ) / (2 * d) = 1 / 2 := by field_simp
    rw [e, ← Real.sqrt_eq_rpow, div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ 3 * τ * σ * Real.sqrt (2 * d * n) := by positivity
    have : 3 * τ * σ * Real.sqrt (2 * d * n) ≤ Real.sqrt q * (ν * ν') := by
      rw [← div_le_iff₀ (by positivity), Real.le_sqrt (by positivity) hq0]
      have e2 : (3 * τ * σ * Real.sqrt (2 * d * n) / (ν * ν')) ^ 2
          = 18 * (τ / (ν * ν')) ^ 2 * d * σ ^ 2 * n := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      rw [e2]; exact hq2
    exact this

/-- Theorem 10(d), numerical side conditions: `γ0 ν'_c ∈ [2.1, 2.12]` gives `γ0 ν'_c > 2` and `√2 γ0 ν'_c < 3`, and
`(7 A + 1) ≤ 8 A` for the probability bound `A = e^{2w} (3/2)^k ln(2q) ≥ 1`. -/
theorem theorem10d_numerics (γ0 ν' : ℝ) (hν' : 0 < ν') (h1 : 2.1 / ν' ≤ γ0) (h2 : γ0 ≤ 2.12 / ν')
    (w k : ℕ) (q : ℝ) (hq : 2 ≤ q) :
    2 < γ0 * ν' ∧ Real.sqrt 2 * (γ0 * ν') < 3 ∧
      7 * (Real.exp (2 * w) * ((3/2:ℝ) ^ k * Real.log (2 * q))) + 1 ≤
        8 * (Real.exp (2 * w) * ((3/2:ℝ) ^ k * Real.log (2 * q))) := by
  have hg1 : 2.1 ≤ γ0 * ν' := by rwa [div_le_iff₀ hν'] at h1
  have hg2 : γ0 * ν' ≤ 2.12 := by rwa [le_div_iff₀ hν'] at h2
  refine ⟨by linarith, ?_, ?_⟩
  · have hs : Real.sqrt 2 < 1.4143 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have := Real.sqrt_nonneg 2
    nlinarith
  · have hl : 1 ≤ Real.log (2 * q) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have h3 : (1:ℝ) ≤ (3/2:ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h4 : (1:ℝ) ≤ Real.exp (2 * w) := Real.one_le_exp (by positivity)
    have : 1 ≤ Real.exp (2 * w) * ((3/2:ℝ) ^ k * Real.log (2 * q)) := by
      calc (1:ℝ) = 1 * (1 * 1) := by norm_num
        _ ≤ _ := mul_le_mul h4 (mul_le_mul h3 hl zero_le_one (by linarith)) (by norm_num) (by linarith)
    linarith

/-- Theorem 10(d), all arithmetic steps together (given [1, Theorem C] / Theorem 10(a) for the rest). -/
theorem theorem10d_arith (n d m : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : m = d)
    (q σ τ ν ν' γ0 : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hν : 0 < ν) (hν' : 0 < ν')
    (hq1 : 4 * 10 ^ 4 * (Real.log n + 2) ^ 4 ≤ q)
    (hq2 : 18 * (τ / (ν * ν')) ^ 2 * d * σ ^ 2 * n ≤ q)
    (h1 : 2.1 / ν' ≤ γ0) (h2 : γ0 ≤ 2.12 / ν') (w : ℕ) :
    (2 * (10 * (Real.log n + 2)) ^ (d + m) ≤ q ^ (((d:ℝ) * m) / ((d + m : ℕ) : ℝ)) ∧
      3 * τ * σ * Real.sqrt (((d + m : ℕ) : ℝ) * n) / (ν * ν') ≤ q ^ ((m:ℝ) / ((d + m : ℕ) : ℝ))) ∧
    (2 < γ0 * ν' ∧ Real.sqrt 2 * (γ0 * ν') < 3 ∧
      7 * (Real.exp (2 * w) * ((3/2:ℝ) ^ (d + m) * Real.log (2 * q))) + 1 ≤
        8 * (Real.exp (2 * w) * ((3/2:ℝ) ^ (d + m) * Real.log (2 * q)))) := by
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hq2' : (2:ℝ) ≤ q := by
    have : (1:ℝ) ≤ (Real.log n + 2) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  exact ⟨theorem10d_q_conditions n d m hn hd hm q σ τ ν ν' hσ hτ hν hν' hq1 hq2,
    theorem10d_numerics γ0 ν' hν' h1 h2 w (d + m) q hq2'⟩

/-- Theorem 10(d), non-vacuity: concrete parameters (`n = 1`, `d = m = 1`, `q = 10^7`, `σ = τ = ν = ν' = 1`,
`γ0 = 2.1`) satisfy all hypotheses, so the conclusion holds for them. -/
theorem theorem10d_nonvacuous :
    ∃ (n d m : ℕ) (q σ τ ν ν' γ0 : ℝ), 1 ≤ n ∧ 1 ≤ d ∧ m = d ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 < ν ∧ 0 < ν' ∧
      4 * 10 ^ 4 * (Real.log n + 2) ^ 4 ≤ q ∧ 18 * (τ / (ν * ν')) ^ 2 * d * σ ^ 2 * n ≤ q ∧
      2.1 / ν' ≤ γ0 ∧ γ0 ≤ 2.12 / ν' ∧
      (2 * (10 * (Real.log n + 2)) ^ (d + m) ≤ q ^ (((d:ℝ) * m) / ((d + m : ℕ) : ℝ))) := by
  refine ⟨1, 1, 1, 10 ^ 7, 1, 1, 1, 1, 2.1, le_refl _, le_refl _, rfl, zero_le_one, zero_le_one,
    one_pos, one_pos, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · simp; norm_num
  · simp; norm_num
  · exact (theorem10d_q_conditions 1 1 1 le_rfl le_rfl rfl (10 ^ 7) 1 1 1 1 zero_le_one zero_le_one one_pos
      one_pos (by simp; norm_num) (by simp; norm_num)).1

/-- Theorem 10(d), the hypotheses are needed: for `q = 1` the large-modulus inequality fails. -/
theorem theorem10d_conclusion_can_fail :
    ¬ (2 * (10 * (Real.log 1 + 2)) ^ (1 + 1) ≤ (1:ℝ) ^ (((1:ℝ) * 1) / ((1 + 1 : ℕ) : ℝ))) := by
  simp; norm_num

/-- Theorem 11, arithmetic (sampling in (a), the Gram determinant and the NTRU threshold in (c), and `ν_c/ν'_c ≤ 1`). -/
theorem theorem11_arith :
    -- (a) a sample passes all tests with probability above `0.055`, and `25` samples all fail with probability `< 1/4`
    ((0.055:ℝ) < 1 - 3/4 - Real.exp (-5) - 1/8 - 2⁻¹ ^ 4 ∧ (0.945:ℝ) ^ 25 < 1/4) ∧
    -- (c) threshold: `ν N^{1/(2n)} ≤ ‖z‖ < ν q^{1/2}` gives `N^{1/n} < q`
    (∀ (n : ℕ) (hn : 1 ≤ n) (ν N Z q : ℝ), 0 < ν → 0 ≤ N → 0 < q →
        ν * N ^ ((1:ℝ) / (2 * n)) ≤ Z → Z < ν * q ^ ((1:ℝ) / 2) → N ^ ((1:ℝ) / n) < q) := by
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · have h : Real.exp 5 > 148 := by
      have h1 := Real.exp_one_gt_d9
      have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h2 : (2.7182818283:ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
      norm_num at h2 ⊢; linarith
    have : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
    have h3 : Real.exp (-5) < 1 / 148 := by
      rw [this]
      have : (0:ℝ) < Real.exp 5 := Real.exp_pos 5
      rw [inv_eq_one_div, div_lt_div_iff₀ this (by norm_num)]; linarith
    norm_num; linarith
  · intro n hn ν N Z q hν hN hq h1 h2
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hlt : N ^ ((1:ℝ) / (2 * n)) < q ^ ((1:ℝ) / 2) := by
      have : ν * N ^ ((1:ℝ) / (2 * n)) < ν * q ^ ((1:ℝ) / 2) := lt_of_le_of_lt h1 h2
      exact lt_of_mul_lt_mul_left this hν.le
    have e1 : N ^ ((1:ℝ) / n) = (N ^ ((1:ℝ) / (2 * n))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]; congr 1; push_cast; field_simp
    have e2 : q = (q ^ ((1:ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    rw [e1]
    calc (N ^ ((1:ℝ) / (2 * n))) ^ 2 < (q ^ ((1:ℝ) / 2)) ^ 2 :=
          pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      _ = q := e2.symm

/-- Theorem 11, the field-dependent steps: `ν_c ≤ 1`, hence `ν_c/ν'_c ≤ 1` for both choices `ν'_c ∈ {1, ν_c}`, and
the Gram determinant `Nm(u) |Δ_K|/n^n = Nm(u) ν_c^{2n}`. -/
theorem theorem11_field (c : ℕ) [NeZero c] (h : DiscrFormula c) :
    nu c ≤ 1 ∧ (∀ ν', (ν' = 1 ∨ ν' = nu c) → nu c / ν' ≤ 1) ∧
    (∀ Nm : ℝ, Nm * (|(NumberField.discr (CyclotomicField c ℚ) : ℝ)| / (c.totient : ℝ) ^ c.totient)
        = Nm * nu c ^ (2 * c.totient)) := by
  have hp := nu_pos c h
  refine ⟨nu_le_one c h, ?_, fun Nm => by rw [nu_pow_two_n c h]⟩
  rintro ν' (rfl | rfl)
  · simpa using nu_le_one c h
  · rw [div_self hp.ne']

/-- Theorem 11, non-vacuity of the threshold step: `n = 1`, `ν = 1`, `N = 4`, `Z = 2.1`, `q = 5`. -/
theorem theorem11_nonvacuous :
    ∃ (n : ℕ) (ν N Z q : ℝ), 1 ≤ n ∧ 0 < ν ∧ 0 ≤ N ∧ 0 < q ∧
      ν * N ^ ((1:ℝ) / (2 * n)) ≤ Z ∧ Z < ν * q ^ ((1:ℝ) / 2) ∧ N ^ ((1:ℝ) / n) < q := by
  refine ⟨1, 1, 4, 21/10, 5, le_rfl, one_pos, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have : (4:ℝ) ^ ((1:ℝ) / (2 * (1:ℕ))) = 2 := by
      have : (4:ℝ) = 2 ^ (2:ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; norm_num
  · have : (21/10:ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [Real.sqrt_eq_rpow] at this; simpa using this
  · norm_num


/-! ### Non-vacuity of the field-level hypotheses and of Lemma 12 / 13 -/
section NonVac

instance : NeZero (3:ℕ) := ⟨by norm_num⟩

/-- `DiscrFormula` holds for `c = 3` (`Δ = -3`). -/
theorem discrFormula_three : DiscrFormula 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hd : NumberField.discr (CyclotomicField 3 ℚ) = -3 := by
    have : IsCyclotomicExtension {3 ^ 1} ℚ (CyclotomicField 3 ℚ) := by
      rw [pow_one]
      have h0 := CyclotomicField.isCyclotomicExtension 3 ℚ
      convert h0 using 2 <;> first | rfl | exact Subsingleton.elim _ _
    have h := IsCyclotomicExtension.Rat.discr_prime_pow (p := 3) (k := 1) (K := CyclotomicField 3 ℚ)
    convert h using 1
    decide +kernel
  unfold DiscrFormula
  rw [hd]
  have h3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors (by norm_num)
  have ht : Nat.totient 3 = 2 := by decide
  rw [h3, ht]
  simp
  rw [Real.rpow_neg_one]; norm_num

/-- Lemma 12 is non-vacuous for `c = 3`: `ν_3^{-2} = (2/3)·√3`, and `ν_3 ≤ 1`. -/
theorem lemma12_instance_three : (nu 3)⁻¹ ^ 2 = nuInvSq 3 ∧ nu 3 ≤ 1 ∧ nuInvSq 3 ≤ (5/4) ^ omega 3 :=
  ⟨nu_inv_sq 3 discrFormula_three, nu_le_one 3 discrFormula_three, lemma12_nuInvSq_le 3⟩

/-- Row-sum hypothesis of Lemma 12 holds for the `1 × 1` matrix `(1)` with `c = 2` (the case `n = 1`), so Lemma 12's
first bound has an instance; and the Schur bound is attained, `τ² = 1`. -/
theorem lemma12_tau_instance :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ), (∀ i j, G i j = G j i) ∧ (∀ i, ∑ j, |G i j| ≤ rowSumBound 2) ∧
      tauSq G ≤ 3 ^ (omega 2 + 1) := by
  have hrow : ∀ i : Fin 1, ∑ j : Fin 1, |(1 : Matrix (Fin 1) (Fin 1) ℝ) i j| ≤ rowSumBound 2 := by
    intro i
    have h := rowSumBound_le 2
    have hω : omega 2 = 1 := by
      unfold omega; rw [Nat.Prime.primeFactors Nat.prime_two]; simp
    rw [hω] at h
    have h1 : (1:ℝ) ≤ rowSumBound 2 := by
      unfold rowSumBound
      have hmem : (∅ : Finset ℕ) ∈ (Nat.primeFactors 2).powerset := Finset.empty_mem_powerset _
      refine le_trans ?_ (Finset.single_le_sum (f := fun t : Finset ℕ =>
        (2 * ∏ p ∈ t, (p:ℝ) / ((p - 1 : ℕ) : ℝ) + ∏ p ∈ t, 1 / ((p - 1 : ℕ) : ℝ))) (fun t _ => by
          have : ∀ p ∈ t, (0:ℝ) ≤ (p:ℝ) / ((p - 1 : ℕ) : ℝ) := fun p _ => by positivity
          have : ∀ p ∈ t, (0:ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) := fun p _ => by positivity
          have := Finset.prod_nonneg ‹∀ p ∈ t, (0:ℝ) ≤ (p:ℝ) / ((p - 1 : ℕ) : ℝ)›
          have := Finset.prod_nonneg ‹∀ p ∈ t, (0:ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ)›
          positivity) hmem)
      simp
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simpa [Matrix.one_apply] using h1
  refine ⟨1, fun i j => by simp [Matrix.one_apply, eq_comm], hrow, ?_⟩
  exact lemma12_tauSq 2 1 (fun i j => by simp [Matrix.one_apply, eq_comm]) hrow

/-- Lemma 13(d) is non-vacuous: `F = ℚ`, `f = X + 1`, `g = X + 1`, `n = 1`, `κ = 0`, `p = 0`. -/
theorem lemma13d_instance :
    ∃ (f g p : Polynomial ℚ) (n κ : ℕ), f.coeff 0 ≠ 0 ∧ g ∣ f ∧ g.natDegree + κ = n ∧ g.Monic ∧
      p.degree < n ∧ g ∣ p := by
  refine ⟨Polynomial.X + 1, Polynomial.X + 1, 0, 1, 0, by simp, dvd_rfl, ?_, Polynomial.monic_X_add_C 1, ?_, dvd_zero _⟩
  · simp
  · simp

end NonVac

end CycC

#print axioms CycC.nu_inv_sq
#print axioms CycC.lemma12_nuInvSq_le
#print axioms CycC.lemma12_ratio
#print axioms CycC.lemma12_tauSq
#print axioms CycC.lemma13a_arith
#print axioms CycC.wallis_lower
#print axioms CycC.lemma13b_prime_not_dvd
#print axioms CycC.lemma13c_count_le
#print axioms CycC.lemma13d_window
#print axioms CycC.lemma14_zero
#print axioms CycC.theorem10d_arith
#print axioms CycC.theorem10d_nonvacuous
#print axioms CycC.theorem11_arith
#print axioms CycC.theorem11_field
#print axioms CycC.theorem11_nonvacuous
#print axioms CycC.discrFormula_three
#print axioms CycC.lemma12_tau_instance
#print axioms CycC.lemma13d_instance
