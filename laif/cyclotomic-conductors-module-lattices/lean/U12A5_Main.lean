import Mathlib
import U12A5_Markov
import U12L13_SumA

/-!
# Gaussian mass of the random q-ary lattice over `R = O_K`

Probability that the first minimum of the random lattice is small, in terms of the ideals of `R`
dividing `q`.
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

section Main

variable {Ω : Type*} [MeasurableSpace Ω] (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {c} ℚ K]

include hK in
/-- The `n`-th power of `θ_q` is the number of divisors of `q R`. -/
lemma thetaQ_pow (q : ℕ) (hcard : 0 < (divs (qI K q)).card) :
    thetaQ c K q ^ c.totient = ((divs (qI K q)).card : ℝ) := by
  have hn : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos c)
  unfold thetaQ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne',
    Real.rpow_one]

include hK in
/-- The hypothesis `hlarge` forces `q ≠ 0`. -/
lemma q_ne_zero {q d m k : ℕ} (hk : k = d + m) (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : ℝ} (hω0 : 0 < ω)
    (hlarge : ((q : ℝ) / ω) ^ ((d : ℝ) * m / k) ≥
      thetaQ c K q * (10 * (Real.log c.totient + 2)) ^ k) : q ≠ 0 := by
  have hk0 : 0 < k := by omega
  have ht0 : 0 < 10 * (Real.log c.totient + 2) := by
    have := Real.log_natCast_nonneg c.totient
    linarith
  rintro rfl
  have hc1 : (divs (qI K 0)).card = 1 := by
    have h0 : qI K 0 = 0 := by simp [qI]
    have hpf : pf (qI K 0) = ∅ := by
      unfold pf; rw [h0, UniqueFactorizationMonoid.normalizedFactors_zero]; rfl
    rw [card_divs]
    have : (Finset.univ : Finset (pf (qI K 0))) = ∅ := by
      rw [hpf]; exact Finset.univ_eq_empty
    rw [this]; simp
  have hdm : (d : ℝ) * m / k ≠ 0 := by positivity
  have : thetaQ c K 0 = 1 := by unfold thetaQ; rw [hc1]; simp
  rw [this] at hlarge
  simp only [Nat.cast_zero, zero_div] at hlarge
  rw [Real.zero_rpow hdm] at hlarge
  have : 0 < (10 * (Real.log c.totient + 2)) ^ k := by positivity
  linarith

include hK in
/-- **Probability of a small minimum.** -/
theorem prop127_R (μ : Measure Ω) (q d m k : ℕ) (hk : k = d + m) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (IL : Ideal (𝓞 K) → EucLat) (LatA : Ω → EucLat) (wA : Ideal (𝓞 K) → ENNReal)
    (ν ω lam0 : ℝ)
    (hRM : RevMinkowski) (hP : PoissonEq) (hM : PoissonMono)
    (hid : IdealFacts K c.totient q IL ν) (hlat : LatFacts c.totient LatA lam0)
    (hexp : ExpectFacts μ K c.totient q d m IL LatA wA ω lam0)
    (hlam0 : lam0 = ν * (ω ^ ((d : ℝ) / k) * (q : ℝ) ^ ((m : ℝ) / k)))
    (ω1 : 1 ≤ ω)
    (hlarge : ((q : ℝ) / ω) ^ ((d : ℝ) * m / k) ≥
      thetaQ c K q * (10 * (Real.log c.totient + 2)) ^ k)
    (η : ℝ) (hη : 0 < η) :
    μ {x | ndmin (LatA x) ≤ Real.exp (-η) * lam0} ≤
      ENNReal.ofReal ((3 / 2) ^ k * (2 * (∑ a ∈ divs (qI K q), (Nm a)⁻¹) + 1) *
        Real.exp (-η * c.totient)) := by
  set n := c.totient with hn_def
  have hn : 0 < n := Nat.totient_pos.2 (NeZero.pos c)
  have hk0 : 0 < k := by omega
  set t0 : ℝ := 10 * (Real.log n + 2) with ht0_def
  have ht0 : 0 < t0 := by
    have := Real.log_natCast_nonneg n
    rw [ht0_def]; linarith
  have hω0 : 0 < ω := by linarith
  have hq : q ≠ 0 := q_ne_zero c K hk hd hm hω0 hlarge
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hI := qI_ne_bot K hq
  have hcard : 0 < (divs (qI K q)).card := Finset.card_pos.2 ⟨⊤, (mem_divs_iff hI).2 (by simp)⟩
  have hΘ := thetaQ_pow c K q hcard
  have hΘpos : 0 < thetaQ c K q := by
    unfold thetaQ; positivity
  -- ν is positive
  have hν : 0 < ν := by
    obtain ⟨h1, -⟩ := hid ⊤ ((mem_divs_iff hI).2 (by simp))
    have := nd_pos (IL ⊤) ⊤
    rw [h1] at this
    have h2 : Nm (⊤ : Ideal (𝓞 K)) = 1 := by simp [Nm]
    rw [h2, Real.one_rpow, mul_one] at this
    exact this
  have hlam0pos : 0 < lam0 := by rw [hlam0]; positivity
  have hIM := idealMass_of_RM hRM hid
  obtain ⟨hmeas, hint, hw⟩ := hexp
  -- each term
  have hterm : ∀ a ∈ divs (qI K q),
      wA a * (rho (IL a) (lam0 / ω) ⊤) ^ d * (rho (IL a) lam0 ⊤) ^ m ≤
        ENNReal.ofReal ((3 / 2) ^ k * ((Nm a)⁻¹ ^ d + (Nm a / (q : ℝ) ^ n) ^ m +
          (thetaQ c K q ^ n)⁻¹)) := by
    intro a ha
    rw [hw a ha]
    obtain ⟨h1, -, -, -, h5⟩ := hid a ha
    have hA := Nm_pos K hq ha
    have hna := nd_pos (IL a) ⊤
    have hnapow : nd (IL a) ⊤ ^ n = ν ^ n * Nm a := by
      rw [h1, mul_pow, ← Real.rpow_natCast (Nm a ^ ((1 : ℝ) / n)) n, ← Real.rpow_mul (by linarith)]
      rw [one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
    have hs1 : 0 < lam0 / ω := by positivity
    obtain ⟨a1, a2⟩ := lemma126a hP hM hid ht0 hIM ha hs1
    obtain ⟨b1, b2⟩ := lemma126a hP hM hid ht0 hIM ha hlam0pos
    exact term_le hn hk hk0 hν ω1 hqR ht0 hΘpos hlam0 hA hna hnapow hlarge a1 a2 b1 b2
  have hsum := sum_bound c K hq hd hm k hΘ
  have h1 : ∫⁻ x, rho (LatA x) lam0 ⊤ ∂μ ≤
      ENNReal.ofReal ((3 / 2) ^ k * (2 * (∑ a ∈ divs (qI K q), (Nm a)⁻¹) + 1)) :=
    hint.trans ((Finset.sum_le_sum hterm).trans hsum)
  have h2 := markov_step μ hlat hmeas η
  refine h2.trans ?_
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

/-- The ring-transfer shape of the bound: the event has probability at most
`(3/2)^k (2 S + 1) exp(-η n / 5)`. -/
def RTP127 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) : Prop :=
  μ E1 ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-η / 5 * n))

include hK in
/-- **Ring-transfer form.** With `S` the sum of `Nm(a)⁻¹` over the divisors of `q R`, the first
minimum is at most `exp(-η/5) lam0` with probability at most `(3/2)^k (2 S + 1) exp(-η n / 5)`,
and `S ≤ 3 e^{2w} ln(2q)`, `w` the number of primes dividing both `q` and `lcm(2, c)`. -/
theorem prop127_R_ring_shape (μ : Measure Ω) (q d m k : ℕ) (hk : k = d + m) (hd : 1 ≤ d)
    (hm : 1 ≤ m)
    (IL : Ideal (𝓞 K) → EucLat) (LatA : Ω → EucLat) (wA : Ideal (𝓞 K) → ENNReal)
    (ν ω lam0 : ℝ)
    (hRM : RevMinkowski) (hP : PoissonEq) (hM : PoissonMono)
    (hid : IdealFacts K c.totient q IL ν) (hlat : LatFacts c.totient LatA lam0)
    (hexp : ExpectFacts μ K c.totient q d m IL LatA wA ω lam0)
    (hlam0 : lam0 = ν * (ω ^ ((d : ℝ) / k) * (q : ℝ) ^ ((m : ℝ) / k)))
    (ω1 : 1 ≤ ω)
    (hlarge : ((q : ℝ) / ω) ^ ((d : ℝ) * m / k) ≥
      thetaQ c K q * (10 * (Real.log c.totient + 2)) ^ k)
    (η : ℝ) (hη : 0 < η) :
    RTP127 μ {x | ndmin (LatA x) ≤ Real.exp (-η / 5) * lam0} k c.totient η
      (∑ a ∈ divs (qI K q), (Nm a)⁻¹) ∧
    (∑ a ∈ divs (qI K q), (Nm a)⁻¹) ≤
      3 * Real.exp (2 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) * Real.log (2 * q) := by
  have hω0 : 0 < ω := by linarith
  have hq := q_ne_zero c K hk hd hm hω0 hlarge
  refine ⟨?_, ?_⟩
  · have := prop127_R c K μ q d m k hk hd hm IL LatA wA ν ω lam0 hRM hP hM hid hlat hexp hlam0 ω1
      hlarge (η / 5) (by positivity)
    unfold RTP127
    have e : -(η / 5) * (c.totient : ℝ) = -η / 5 * c.totient := by ring
    rw [e] at this
    have e2 : -(η / 5) = -η / 5 := by ring
    rw [e2] at this
    exact this
  · exact lemma13a c K q (Nat.pos_of_ne_zero hq) (divs (qI K q))
      (fun a => mem_divs_iff (qI_ne_bot K hq))

end Main

end U12A5
