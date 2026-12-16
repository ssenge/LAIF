import Mathlib
import U12L13_SumA
import U12L13_ProbB
import U12L13_RealB

/-!
# Lemma 13(b): the probability that a uniform square matrix over `R / q R` is invertible
-/

open Ideal NumberField RingOfIntegers

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

/-- The proportion of invertible `d × d` matrices over `R / q R`: the probability that a uniform
matrix is invertible. -/
noncomputable def invProb (q d : ℕ) : ℝ :=
  (nInv d (𝓞 K ⧸ qI K q) : ℝ) / (Nat.card (𝓞 K ⧸ qI K q) : ℝ) ^ (d * d)

include hK in
lemma invProb_group (q d : ℕ) (hq : q ≠ 0) :
    invProb K q d = ∏ p ∈ q.primeFactors,
      (∏ l ∈ Finset.Icc 1 d, (1 - 1 / (((p ^ fP K p : ℕ) : ℝ)) ^ l)) ^ gP K p := by
  unfold invProb
  rw [inv_ratio (qI_ne_bot K hq) d]
  rw [prod_pf_qI K hq (fun P => ∏ l ∈ Finset.Icc 1 d, (1 - 1 / ((absNorm P : ℕ) : ℝ) ^ l))]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [Finset.prod_congr rfl (fun P hP => by rw [norm_of_mem_T c K p hpp P hP])]
  rw [Finset.prod_const]
  rfl

include hK in
theorem invProb_ge (q d : ℕ) (hq : q ≠ 0) :
    Real.exp (-4 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) *
      (if ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card = 0 then 1
        else 1 / (2 * Real.sqrt ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card)) ≤
      invProb K q d := by
  rw [invProb_group c K q d hq]
  apply prob_assembly (Nat.lcm 2 c) c.totient d (Nat.totient_pos.2 (NeZero.pos c))
    (two_totient_le_lcm c (NeZero.pos c)) q.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (gP K) (fP K)
    (fun p hp => (data_p c K p (Nat.prime_of_mem_primeFactors hp)).1)
    (fun p hp _ => (data_p c K p (Nat.prime_of_mem_primeFactors hp)).2.1)
  intro p hp hnd
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpc : ¬ p ∣ c := fun h => hnd (h.trans (Nat.dvd_lcm_right 2 c))
  have hp2 : ¬ p ∣ 2 := fun h => hnd (h.trans (Nat.dvd_lcm_left 2 c))
  obtain ⟨hgf, hdvd⟩ := (data_p c K p hpp).2.2 hpc
  refine ⟨Nat.lcm_dvd ?_ hdvd, hgf⟩
  have hodd : Odd p := by
    rcases hpp.eq_two_or_odd' with h | h
    · exact absurd (by rw [h]) hp2
    · exact h
  have hf := (data_p c K p hpp).1
  have : Odd (p ^ fP K p) := hodd.pow
  obtain ⟨t, ht⟩ := this
  exact ⟨t, by omega⟩

include hK in
/-- Lemma 13(b), first part: for uniform `A₁ ∈ R_q^{d × d}` the probability of invertibility is at
least `e^{-4w} / (2 (ln (2q))^{1/2})`, with `w` the number of primes dividing both `q` and
`lcm 2 c`. -/
theorem lemma13b_general (q d : ℕ) (hq : 0 < q) :
    Real.exp (-4 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) /
      (2 * Real.sqrt (Real.log (2 * q))) ≤ invProb K q d := by
  refine le_trans ?_ (invProb_ge c K q d hq.ne')
  set w := ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card
  set ℓ := ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog2 : (0.69:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
  have hs : (1:ℝ) / 2 < Real.sqrt (Real.log (2 * q)) := by
    rw [show (1:ℝ) / 2 = Real.sqrt (1 / 4) by
      rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos : 0 < 2 * Real.sqrt (Real.log (2 * q)) := by linarith
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  split_ifs with h0
  · rw [div_le_one hpos]; linarith
  · have hℓ : (ℓ : ℝ) ≤ Real.log (2 * q) := by
      have h3 := three_pow_le c q hq.ne'
      have h' : ((3:ℝ) ^ ℓ) ≤ q := by exact_mod_cast h3
      have : (ℓ : ℝ) * Real.log 3 ≤ Real.log q := by
        calc (ℓ : ℝ) * Real.log 3 = Real.log (3 ^ ℓ) := by rw [Real.log_pow]
          _ ≤ Real.log q := Real.log_le_log (by positivity) h'
      have hl3 : (1:ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have hℓ0 : (0:ℝ) ≤ ℓ := by positivity
      have : (ℓ:ℝ) ≤ Real.log q := by nlinarith
      have : Real.log q ≤ Real.log (2 * q) := Real.log_le_log (by linarith) (by linarith)
      linarith
    have hℓpos : (0:ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hsq : Real.sqrt ℓ ≤ Real.sqrt (Real.log (2 * q)) := Real.sqrt_le_sqrt hℓ
    have hsq0 : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓpos
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

include hK in
/-- Lemma 13(b), second part: if `q` is a prime not dividing `lcm 2 c`, the probability is at
least `1/2`. -/
theorem lemma13b_prime (q d : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ Nat.lcm 2 c) :
    (1:ℝ) / 2 ≤ invProb K q d := by
  refine le_trans ?_ (invProb_ge c K q d hq.ne_zero)
  rw [hq.primeFactors]
  have h1 : ({q} : Finset ℕ).filter (· ∣ Nat.lcm 2 c) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h⟩; exact hnd h
  have h2 : ({q} : Finset ℕ).filter (fun p => ¬ p ∣ Nat.lcm 2 c) = {q} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact hnd
  rw [h1, h2]
  simp

end U12L13
