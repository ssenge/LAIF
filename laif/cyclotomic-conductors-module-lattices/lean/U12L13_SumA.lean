import Mathlib
import U12L13_Split
import U12L13_Count
import U12L13_Real
import CycC

/-!
# Lemma 13(a): the sum of `Nm(a)^{-1}` over the ideals dividing `q`
-/

open Ideal NumberField RingOfIntegers

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

/-- Per-prime arithmetic: `g f = φ m`, `p^f ≡ 1 mod m`, hence `g ≤ p^f` and `f ≥ 1`. -/
lemma g_le_pow (p g f m : ℕ) (hp : p.Prime) (hm : 0 < m) (hgf : g * f = m.totient)
    (hmod : p ^ f ≡ 1 [MOD m]) : 1 ≤ f ∧ g ≤ p ^ f := by
  have htot : 0 < m.totient := Nat.totient_pos.2 hm
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h] at hgf; simp at hgf; omega
    · exact h
  refine ⟨hf, ?_⟩
  have hpf : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  by_cases hm3 : 3 ≤ m
  · have hlt : m.totient < m := Nat.totient_lt m (by omega)
    have hg : g ≤ m.totient := by rw [← hgf]; exact Nat.le_mul_of_pos_right g hf
    -- p^f = m k + 1 with k ≥ 1
    have hdvd : m ∣ p ^ f - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    have : m ≤ m * k := Nat.le_mul_of_pos_right m hk1
    omega
  · have hm12 : m.totient = 1 := by
      interval_cases m <;> simp
    rw [hm12] at hgf
    have : g = 1 := (mul_eq_one.1 hgf).1
    omega

lemma two_totient_le_of_even : ∀ c : ℕ, 0 < c → Even c → 2 * c.totient ≤ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc hev
    obtain ⟨d, rfl⟩ := hev
    have hd : 0 < d := by omega
    by_cases hd2 : 2 ∣ d
    · have hdv : d < d + d := by omega
      have h1 := ih d hdv hd (even_iff_two_dvd.2 hd2)
      have : (d + d).totient = 2 * d.totient := by
        have := Nat.totient_mul_of_prime_of_dvd Nat.prime_two hd2
        rw [← two_mul]; exact this
      omega
    · have : (d + d).totient = d.totient := by
        have := Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hd2
        rw [← two_mul]; simpa using this
      have := Nat.totient_le d
      omega

lemma two_totient_le_lcm (c : ℕ) (hc : 0 < c) : 2 * c.totient ≤ Nat.lcm 2 c := by
  by_cases h : Even c
  · have : Nat.lcm 2 c = c := Nat.lcm_eq_right (even_iff_two_dvd.1 h)
    rw [this]; exact two_totient_le_of_even c hc h
  · have h2 : Nat.Coprime 2 c := (Nat.coprime_two_left).2 (Nat.not_even_iff_odd.1 h)
    rw [h2.lcm_eq_mul]
    have := Nat.totient_le c
    omega

/-- The per-prime data used in the product: number of primes and inertia degree above `p`. -/
noncomputable def gP (p : ℕ) : ℕ := (T K p).card
/-- Inertia degree of `p` in `K`. -/
noncomputable def fP (p : ℕ) : ℕ := (span {(p:ℤ)}).inertiaDegIn (𝓞 K)

include hK in
lemma norm_of_mem_T (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P ∈ T K p) :
    absNorm P = p ^ fP K p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2⟩ := (mem_T K hp).1 hP
  exact absNorm_primeOver c K p P

include hK in
lemma data_p (p : ℕ) (hp : p.Prime) :
    1 ≤ fP K p ∧ gP K p ≤ p ^ fP K p ∧
      (¬ p ∣ c → gP K p * fP K p = c.totient ∧ c ∣ p ^ fP K p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm0, hpm, hcase, hgf, hmod⟩ := split_data c K p
  have hg : gP K p * fP K p = m.totient := by rw [gP, fP, card_T]; exact hgf
  have hmod' : p ^ fP K p ≡ 1 [MOD m] := hmod
  obtain ⟨h1, h2⟩ := g_le_pow p (gP K p) (fP K p) m hp hm0 hg hmod'
  refine ⟨h1, h2, fun hpc => ?_⟩
  have hmc : m = c := hcase.resolve_left hpc
  subst hmc
  refine ⟨hg, ?_⟩
  have hpf : 1 ≤ p ^ fP K p := Nat.one_le_pow _ _ hp.pos
  exact (Nat.modEq_iff_dvd' hpf).1 hmod'.symm

lemma geom_le (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (((N ^ j : ℕ) : ℝ))⁻¹ ≤ (1 - 1 / (N : ℝ))⁻¹ := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := 1 / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have hsum : ∑ j ∈ Finset.range (m + 1), (((N ^ j : ℕ) : ℝ))⁻¹ = ∑ j ∈ Finset.range (m + 1), x ^ j := by
    apply Finset.sum_congr rfl; intro j _
    rw [hx, one_div, inv_pow]; push_cast; rfl
  rw [hsum]
  have h1 : (∑ j ∈ Finset.range (m + 1), x ^ j) * (1 - x) = 1 - x ^ (m + 1) := by
    have := geom_sum_mul_neg x (m + 1)
    linarith
  have hpos : 0 < 1 - x := by linarith
  rw [← one_div, le_div_iff₀ hpos, h1]
  linarith [pow_nonneg hx0 (m + 1)]

include hK in
/-- The Euler product over the primes of `R` dividing `q`, grouped by the rational prime below. -/
lemma euler_group (q : ℕ) (hq : q ≠ 0) :
    ∏ P : pf (qI K q), (1 - 1 / ((absNorm P.1 : ℕ) : ℝ))⁻¹ =
      ∏ p ∈ q.primeFactors, (1 - 1 / (((p ^ fP K p : ℕ)) : ℝ)) ^ (-(gP K p : ℤ)) := by
  rw [prod_pf_qI K hq (fun P => (1 - 1 / ((absNorm P : ℕ) : ℝ))⁻¹)]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [Finset.prod_congr rfl (fun P hP => by rw [norm_of_mem_T c K p hpp P hP])]
  rw [Finset.prod_const, zpow_neg, zpow_natCast, inv_pow]
  rfl

include hK in
theorem lemma13a_aux (q : ℕ) (hq : q ≠ 0) :
    ∑ a ∈ divs (qI K q), (((absNorm a : ℕ) : ℝ))⁻¹ ≤
      Real.exp (2 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) *
        max 1 (Real.exp 1 * ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card) := by
  have hI := qI_ne_bot K hq
  rw [sum_divs (qI K q) (M := ℝ) (fun a => (((absNorm a : ℕ) : ℝ))⁻¹) (by
    intro k
    unfold expIdeal
    rw [map_prod, Nat.cast_prod, Finset.prod_inv_distrib])]
  have hN2 : ∀ P : pf (qI K q), 2 ≤ absNorm P.1 := by
    intro P
    have := (mem_pf_qI K hq).1 P.2
    obtain ⟨p, hp, hT⟩ := this
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [norm_of_mem_T c K p hpp P.1 hT]
    have := (data_p c K p hpp).1
    exact le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
  calc ∏ P : pf (qI K q), ∑ j ∈ Finset.range (mult (qI K q) P + 1),
          (((absNorm ((P : Ideal (𝓞 K)) ^ j) : ℕ) : ℝ))⁻¹
      ≤ ∏ P : pf (qI K q), (1 - 1 / ((absNorm P.1 : ℕ) : ℝ))⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro P _; exact Finset.sum_nonneg (fun j _ => by positivity)
        · intro P _
          have := geom_le (absNorm P.1) (hN2 P) (mult (qI K q) P)
          simpa [map_pow] using this
    _ = _ := euler_group c K q hq
    _ ≤ _ := by
        apply euler_assembly (Nat.lcm 2 c) c.totient (Nat.totient_pos.2 (NeZero.pos c)) ?_
          q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) (gP K) (fP K)
          (fun p hp => (data_p c K p (Nat.prime_of_mem_primeFactors hp)).1)
          (fun p hp _ => (data_p c K p (Nat.prime_of_mem_primeFactors hp)).2.1)
          ?_
        · exact two_totient_le_lcm c (NeZero.pos c)
        · intro p hp hnd
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpc : ¬ p ∣ c := fun h => hnd (h.trans (Nat.dvd_lcm_right 2 c))
          have hp2 : ¬ p ∣ 2 := fun h => hnd (h.trans (Nat.dvd_lcm_left 2 c))
          obtain ⟨hgf, hdvd⟩ := (data_p c K p hpp).2.2 hpc
          refine ⟨Nat.lcm_dvd ?_ hdvd, hgf⟩
          -- 2 divides p^f - 1 since p is odd
          have hodd : Odd p := by
            rcases hpp.eq_two_or_odd' with h | h
            · exact absurd (by rw [h]) hp2
            · exact h
          have hf := (data_p c K p hpp).1
          have : Odd (p ^ fP K p) := hodd.pow
          obtain ⟨t, ht⟩ := this
          exact ⟨t, by omega⟩

lemma three_pow_le (c q : ℕ) (hq : q ≠ 0) :
    3 ^ ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card ≤ q := by
  set B := (q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)
  have h1 : ∀ p ∈ B, 3 ≤ p := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    have : p ≠ 2 := by
      rintro rfl; exact hp'.2 (Nat.dvd_lcm_left 2 c)
    have := hpp.two_le
    omega
  calc 3 ^ B.card = ∏ _p ∈ B, 3 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' h1
    _ ≤ ∏ p ∈ q.primeFactors, p :=
        Nat.le_of_dvd (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    _ ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

include hK in
/-- Lemma 13(a): the sum of `Nm(a)^{-1}` over the ideals `a` of `R` dividing `q` is at most
`3 e^{2w} ln (2q)`, where `w` is the number of primes dividing both `q` and `lcm 2 c`. -/
theorem lemma13a (q : ℕ) (hq : 0 < q) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ a, a ∈ S ↔ a ∣ qI K q) :
    ∑ a ∈ S, (((absNorm a : ℕ) : ℝ))⁻¹ ≤
      3 * Real.exp (2 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) * Real.log (2 * q) := by
  have hI := qI_ne_bot K hq.ne'
  have hSd : S = divs (qI K q) := by ext a; rw [hS, mem_divs_iff hI]
  rw [hSd]
  refine (lemma13a_aux c K q hq.ne').trans ?_
  set w := ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card
  set ℓ := ((q.primeFactors).filter (fun p => ¬ p ∣ Nat.lcm 2 c)).card
  by_cases hq1 : q = 1
  · subst hq1
    simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty, ℓ, w]
    simp
    have := Real.log_two_gt_d9
    norm_num
    linarith
  · have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have h3 : (ℓ : ℝ) ≤ Real.log q / Real.log 3 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have := three_pow_le c q hq.ne'
      have h' : ((3:ℝ) ^ ℓ) ≤ q := by exact_mod_cast this
      calc (ℓ : ℝ) * Real.log 3 = Real.log (3 ^ ℓ) := by rw [Real.log_pow]
        _ ≤ Real.log q := Real.log_le_log (by positivity) h'
    exact CycC.lemma13a_arith w q ℓ hq2 (by positivity) h3

end U12L13
