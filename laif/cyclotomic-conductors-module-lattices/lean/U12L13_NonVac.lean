import Mathlib
import U12L13_Lemma13

/-!
# Lemma 13: ideal-count quantity and instances of the hypotheses

`θ_q` is the `n`-th root of the number of ideals of `R = 𝓞 K` dividing `q`, with `n = φ(c)`.
-/

open Ideal NumberField RingOfIntegers

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

/-- `θ_q`: the `n`-th root of the number of ideals of `R` dividing `q`. -/
noncomputable def thetaQ (q : ℕ) : ℝ := (((divs (qI K q)).card : ℕ) : ℝ) ^ ((1 : ℝ) / c.totient)

include hK in
/-- Lemma 13(c), in terms of `θ_q`: for `q` prime, `θ_q ≤ 2`. -/
theorem thetaQ_le_two (q : ℕ) (hq : q.Prime) : thetaQ c K q ≤ 2 := by
  have hc := lemma13c c K q hq (divs (qI K q)) (fun a => mem_divs_iff (qI_ne_bot K hq.ne_zero))
  have hn : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos c)
  unfold thetaQ
  calc (((divs (qI K q)).card : ℕ) : ℝ) ^ ((1 : ℝ) / c.totient)
      ≤ ((2 : ℝ) ^ c.totient) ^ ((1 : ℝ) / c.totient) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hc) (by positivity)
    _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [mul_one_div_cancel hn.ne', Real.rpow_one]

include hK in
/-- Hypotheses of (a) and (c) are met by the set of divisors. -/
theorem divs_sat (q : ℕ) (hq : 0 < q) :
    ∀ a, a ∈ divs (qI K q) ↔ a ∣ qI K q := fun _ => mem_divs_iff (qI_ne_bot K hq.ne')

instance cyc2 : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 2 ℚ

/-- Case `c = 2`, `K = ℚ`: the prime `2` is ramified, `g = f = 1`. -/
theorem gP_fP_two : gP (CyclotomicField 2 ℚ) 2 = 1 ∧ fP (CyclotomicField 2 ℚ) 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := gef_eq 2 (CyclotomicField 2 ℚ) 2
  have ht : (2 : ℕ).totient = 1 := by decide
  rw [ht] at h
  have h1 : gP (CyclotomicField 2 ℚ) 2 = (primesOver (span {((2 : ℕ) : ℤ)}) (𝓞 (CyclotomicField 2 ℚ))).ncard :=
    card_T (CyclotomicField 2 ℚ) 2
  have h2 : (span {((2 : ℕ) : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField 2 ℚ)) = fP (CyclotomicField 2 ℚ) 2 := rfl
  rw [h2] at h
  rw [← h1] at h
  have hg := (mul_eq_one.1 h)
  exact ⟨hg.1, (mul_eq_one.1 hg.2).2⟩

/-- Non-vacuity of (b), prime part: if `q ∣ lcm 2 c` is allowed, the bound `1/2` fails
(`c = 2`, `q = 2`, `d = 2`, where the probability is `3/8`). -/
theorem lemma13b_prime_fails_without_hyp :
    invProb (CyclotomicField 2 ℚ) 2 2 < 1 / 2 := by
  rw [invProb_group 2 (CyclotomicField 2 ℚ) 2 2 (by norm_num)]
  obtain ⟨hg, hf⟩ := gP_fP_two
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton, hg, hf]
  simp [Finset.sum_Icc_succ_top, Finset.prod_Icc_succ_top]
  norm_num

/-- Non-vacuity of (b), prime part: the hypotheses hold, e.g. for `c = 2`, `q = 3`. -/
theorem lemma13b_prime_hyp_sat : Nat.Prime 3 ∧ ¬ 3 ∣ Nat.lcm 2 2 := by
  refine ⟨by norm_num, by decide⟩

end U12L13
