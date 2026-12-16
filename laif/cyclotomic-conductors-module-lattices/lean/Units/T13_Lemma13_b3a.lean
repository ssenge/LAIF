import Mathlib
import Targets.Common

/-!
# Lemma 13(b), step 3a: the primes above the primes dividing `c̃`

With `CycSplitting` and `ln(1 - y) ≥ -2y` for `y ≤ 1/2`: a prime `P ∣ c̃` with `c' ≥ 3` contributes
`∏_l (1 - Nm(P)^(-l)) ≥ exp(-2 g Σ_l p^(-f l)) ≥ exp(-4 g/p^f) ≥ e^(-4)` per rational prime `p` (using
`g < p^f`), and one with `c' ≤ 2` contributes `∏_{l ≥ 1}(1 - 2^(-l)) > e^(-4)`. Hence the primes above the
`w` primes dividing both `q` and `c̃` contribute at least `e^(-4w)`.

Proof: README, proof of Lemma 13(b), second sentence.
Cited hypothesis: `CycSplitting c` ([5, Theorem 2.13]).
-/

open scoped NumberField

namespace Targets

/-- `exp(-2y) ≤ 1 - y` for `0 ≤ y ≤ 1/2`. -/
lemma exp_neg_two_mul_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    Real.exp (-(2 * y)) ≤ 1 - y := by
  have hy : 0 < 1 - y := by linarith
  have h := Real.add_one_le_exp (y / (1 - y))
  have h2 : 1 / (1 - y) ≤ Real.exp (y / (1 - y)) := by
    have : y / (1 - y) + 1 = 1 / (1 - y) := by field_simp; ring
    linarith
  have h3 : Real.exp (-(y / (1 - y))) ≤ 1 - y := by
    rw [Real.exp_neg]
    have hp := Real.exp_pos (y / (1 - y))
    rw [inv_le_comm₀ hp hy]
    simpa [one_div] using h2
  have h4 : y / (1 - y) ≤ 2 * y := by
    rw [div_le_iff₀ hy]; nlinarith
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) h3

/-- Partial geometric sum bound. -/
lemma geom_Icc_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
    ∑ l ∈ Finset.Icc 1 d, x ^ l ≤ x / (1 - x) := by
  have hx : 0 < 1 - x := by linarith
  have key : ∀ d : ℕ, ∑ l ∈ Finset.Icc 1 d, x ^ l = (x - x ^ (d + 1)) / (1 - x) := by
    intro d
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      field_simp
      ring
  rw [key]
  apply div_le_div_of_nonneg_right _ hx.le
  have : 0 ≤ x ^ (d + 1) := pow_nonneg h0 _
  linarith

/-- Local factor of a prime of norm `N ≥ 2`. -/
lemma prod_Icc_ge (N : ℝ) (hN : 2 ≤ N) (d : ℕ) :
    Real.exp (-(4 / N)) ≤ ∏ l ∈ Finset.Icc 1 d, (1 - (N ^ l)⁻¹) := by
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ N⁻¹ := by positivity
  have hx1 : N⁻¹ < 1 := by
    rw [inv_lt_one₀ hN0]; linarith
  have hxh : N⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hN
  have hterm : ∀ l ∈ Finset.Icc 1 d, Real.exp (-(2 * (N⁻¹) ^ l)) ≤ 1 - (N ^ l)⁻¹ := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [← inv_pow]
    apply exp_neg_two_mul_le _ (by positivity)
    calc (N⁻¹) ^ l ≤ N⁻¹ := pow_le_of_le_one hx0 hx1.le (by omega)
      _ ≤ 1 / 2 := hxh
  have hprod : ∏ l ∈ Finset.Icc 1 d, Real.exp (-(2 * (N⁻¹) ^ l)) ≤
      ∏ l ∈ Finset.Icc 1 d, (1 - (N ^ l)⁻¹) :=
    Finset.prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) (fun l hl => hterm l hl)
  rw [← Real.exp_sum] at hprod
  refine le_trans (Real.exp_le_exp.mpr ?_) hprod
  have hs := geom_Icc_le N⁻¹ hx0 hx1 d
  have hsum : ∑ l ∈ Finset.Icc 1 d, -(2 * (N⁻¹) ^ l) = -(2 * ∑ l ∈ Finset.Icc 1 d, (N⁻¹) ^ l) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hsum]
  have h2 : N⁻¹ / (1 - N⁻¹) ≤ 2 / N := by
    have hN1 : 0 < N - 1 := by linarith
    have : N⁻¹ / (1 - N⁻¹) = 1 / (N - 1) := by field_simp
    rw [this, div_le_div_iff₀ hN1 hN0]; linarith
  have : 4 / N = 2 * (2 / N) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left (hs.trans h2) (by norm_num : (0:ℝ) ≤ 2)
  linarith

/-- Primes of `R` containing the rational prime `p`. -/
def primesAbove (c : ℕ) [NeZero c] (p : ℕ) : Set (Ideal (Rc c)) :=
  {P | P.IsPrime ∧ P ≠ ⊥ ∧ (p : Rc c) ∈ P}

lemma coprime_mem_false (c : ℕ) [NeZero c] (P : Ideal (Rc c)) (hP : P.IsPrime) (a b : ℕ)
    (hab : Nat.Coprime a b) (ha : (a : Rc c) ∈ P) (hb : (b : Rc c) ∈ P) : False := by
  obtain ⟨u, v, h⟩ := hab.isCoprime
  have h2 := congrArg (Int.cast : ℤ → Rc c) h
  push_cast at h2
  have : (1 : Rc c) ∈ P := by
    rw [← h2]
    exact P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr this)

lemma primesAbove_finite (c : ℕ) [NeZero c] (p : ℕ) (hp : p.Prime) :
    (primesAbove c p).Finite := by
  have hp0 : Ideal.span {(p : Rc c)} ≠ 0 := by
    intro h
    exact (by exact_mod_cast hp.ne_zero : (p : Rc c) ≠ 0) (Ideal.span_singleton_eq_bot.mp h)
  refine (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : Rc c)})).toFinset.finite_toSet.subset ?_
  intro P ⟨hP, hbot, hpP⟩
  have hdvd : P ∣ Ideal.span {(p : Rc c)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hpP
  have hirr : Irreducible P := (Ideal.prime_of_isPrime hbot hP).irreducible
  obtain ⟨Q, hQ, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hp0 hirr hdvd
  rw [associated_iff_eq] at hass
  rw [Finset.mem_coe, Multiset.mem_toFinset, hass]
  exact hQ

lemma primesAbove_disjoint (c : ℕ) [NeZero c] (p p' : ℕ) (hp : p.Prime) (hp' : p'.Prime)
    (hne : p ≠ p') : Disjoint (primesAbove c p) (primesAbove c p') := by
  rw [Set.disjoint_left]
  intro P ⟨hP, _, h1⟩ ⟨_, _, h2⟩
  exact coprime_mem_false c P hP p p' ((Nat.coprime_primes hp hp').mpr hne) h1 h2

/-- The index set of the target is the union of the sets of primes above the `p ∈ T`. -/
lemma target_set_eq (c : ℕ) [NeZero c] (q : ℕ) (hq : 2 ≤ q) :
    {P : Ideal (Rc c) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ qI c q ∧
          ∃ p ∈ (Nat.lcm 2 c).primeFactors, (p : Rc c) ∈ P} =
      ⋃ p ∈ ((q.primeFactors ∩ (Nat.lcm 2 c).primeFactors : Finset ℕ) : Set ℕ), primesAbove c p := by
  ext P
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.coe_inter, Set.mem_inter_iff,
    Finset.mem_coe, exists_prop, primesAbove]
  constructor
  · rintro ⟨hP, hbot, hdvd, p, hpc, hpP⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpc
    have hqP : (q : Rc c) ∈ P := by
      rw [qI, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd; exact hdvd
    have hpq : p ∣ q := by
      by_contra hn
      exact coprime_mem_false c P hP p q ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hn) hpP hqP
    exact ⟨p, ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpq, by omega⟩, hpc⟩, hP, hbot, hpP⟩
  · rintro ⟨p, ⟨hpq, hpc⟩, hP, hbot, hpP⟩
    refine ⟨hP, hbot, ?_, p, hpc, hpP⟩
    obtain ⟨k, hk⟩ := (Nat.mem_primeFactors.mp hpq).2.1
    rw [qI, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, hk]
    push_cast
    exact P.mul_mem_right _ hpP

/-- Per rational prime `p`: the primes above `p` contribute at least `e^(-4)`. -/
lemma local_factor_prime (c : ℕ) [NeZero c] (hS : CycSplitting c) (p : ℕ) (hp : p.Prime) (d : ℕ) :
    Real.exp (-4) ≤ ∏ᶠ P ∈ primesAbove c p,
        ∏ l ∈ Finset.Icc 1 d, (1 - (((Ideal.absNorm P : ℕ) : ℝ) ^ l)⁻¹) := by
  have hfin := primesAbove_finite c p hp
  rcases (primesAbove c p).eq_empty_or_nonempty with he | ⟨P0, hP0⟩
  · rw [he, finprod_mem_empty]
    have : Real.exp (-4) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
    simpa using this
  set f := orderOf (p : ZMod (Nat.lcm 2 c / p ^ (Nat.lcm 2 c).factorization p)) with hf
  set c' := Nat.lcm 2 c / p ^ (Nat.lcm 2 c).factorization p with hc'
  obtain ⟨hcard, hnorm⟩ := hS p hp
  have hN : ∀ P ∈ primesAbove c p, Ideal.absNorm P = p ^ f := fun P ⟨h1, h2, h3⟩ =>
    (hnorm P h1 h2 h3).1
  have hN2 : 2 ≤ p ^ f := by
    obtain ⟨h1, h2, h3⟩ := hP0
    rw [← hN P0 ⟨h1, h2, h3⟩]
    have h0 : Ideal.absNorm P0 ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h2
    have h1' : Ideal.absNorm P0 ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact h1.ne_top
    omega
  -- `c' < p ^ f`
  have hlt : c' < p ^ f := by
    have hpow : ((p ^ f : ℕ) : ZMod c') = ((1 : ℕ) : ZMod c') := by
      push_cast
      exact pow_orderOf_eq_one _
    have hmod : p ^ f ≡ 1 [MOD c'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hpow
    have hd : c' ∣ p ^ f - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hg : (primesAbove c p).ncard ≤ p ^ f := by
    have h1 : (primesAbove c p).ncard = c'.totient / f := by
      rw [← Nat.card_coe_set_eq]; exact hcard
    rw [h1]
    calc c'.totient / f ≤ c'.totient := Nat.div_le_self _ _
      _ ≤ c' := Nat.totient_le _
      _ ≤ p ^ f := hlt.le
  have hconst : ∏ᶠ P ∈ primesAbove c p,
        ∏ l ∈ Finset.Icc 1 d, (1 - (((Ideal.absNorm P : ℕ) : ℝ) ^ l)⁻¹) =
      (∏ l ∈ Finset.Icc 1 d, (1 - ((((p ^ f : ℕ)) : ℝ) ^ l)⁻¹)) ^ (primesAbove c p).ncard := by
    rw [finprod_mem_congr rfl (fun P hP => by rw [hN P hP]),
      finprod_mem_eq_finite_toFinset_prod _ hfin, Finset.prod_const, Set.ncard_eq_toFinset_card _ hfin]
  rw [hconst]
  have hN2' : (2 : ℝ) ≤ ((p ^ f : ℕ) : ℝ) := by exact_mod_cast hN2
  have hgN : ((primesAbove c p).ncard : ℝ) ≤ ((p ^ f : ℕ) : ℝ) := by exact_mod_cast hg
  generalize ((p ^ f : ℕ) : ℝ) = N at hN2' hgN ⊢
  have hK := prod_Icc_ge N hN2' d
  have hN0 : 0 < N := by linarith
  calc Real.exp (-4) ≤ Real.exp (-(4 / N)) ^ (primesAbove c p).ncard := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have : (↑(primesAbove c p).ncard) * (4 / N) ≤ 4 := by
          rw [mul_div_assoc', div_le_iff₀ hN0]; nlinarith
        linarith
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hK _

/-- Lower bound for the factor at the primes above `c̃`. -/
theorem local_factor_ctilde_ge (c : ℕ) [NeZero c] (hS : CycSplitting c) (q : ℕ) (hq : 2 ≤ q) (d : ℕ) :
    Real.exp (-4 * wq c q) ≤
      ∏ᶠ P ∈ {P : Ideal (Rc c) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ qI c q ∧
          ∃ p ∈ (Nat.lcm 2 c).primeFactors, (p : Rc c) ∈ P},
        ∏ l ∈ Finset.Icc 1 d, (1 - (((Ideal.absNorm P : ℕ) : ℝ) ^ l)⁻¹) := by
  rw [target_set_eq c q hq]
  set T : Finset ℕ := q.primeFactors ∩ (Nat.lcm 2 c).primeFactors with hT
  have hprime : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
  rw [finprod_mem_biUnion (t := primesAbove c)
    (fun p hp p' hp' hne => primesAbove_disjoint c p p' (hprime p hp) (hprime p' hp') hne)
    T.finite_toSet (fun p hp => primesAbove_finite c p (hprime p hp)),
    finprod_mem_coe_finset]
  have : Real.exp (-4 * (wq c q : ℝ)) = ∏ p ∈ T, Real.exp (-4) := by
    rw [Finset.prod_const, ← Real.exp_nat_mul, wq]
    congr 1
    simp [hT, mul_comm]
  rw [this]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun p hp => local_factor_prime c hS p (hprime p hp) d)

/-- Non-vacuity: `c = 3`, `q = 3`, `d = 1`: the factor at the prime of norm `3` is `2/3 ≥ e^(-4)`; and
the bound is not `1`: `2/3 < 1`. -/
theorem local_factor_ctilde_instance :
    Real.exp (-4 * wq 3 3) ≤ 2 / 3 ∧ (2 / 3 : ℝ) < 1 := by
  refine ⟨?_, by norm_num⟩
  have hw : wq 3 3 = 1 := by decide +kernel
  rw [hw]
  have h1 : Real.exp (-4 * ((1 : ℕ) : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (-1) ≤ 2 / 3 := by
    have := Real.add_one_le_exp 1
    have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h3]
    have : (2:ℝ) ≤ Real.exp 1 := by linarith
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_comm₀ hp (by norm_num)]
    -- exp 1 ≥ 3/2
    linarith
  exact h1.trans h2

end Targets
