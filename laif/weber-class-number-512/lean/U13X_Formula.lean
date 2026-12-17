import U13R6_Transfer
import U13X_Generic

open NumberField IsDedekindDomain Real MeasureTheory

noncomputable section
namespace Weber512

def gaussian (c x : ℝ) : ℝ := exp (-((x / c) ^ 2))

/-- The archimedean kernel is exp(x/2) / sinh(x), equivalently
half the sum of the reciprocals of sinh(x/2) and cosh(x/2) for x positive. -/
def archIntegrand (c x : ℝ) : ℝ :=
  (1 - gaussian c x) * (2 * exp (-(1/2) * x) / (1 - exp (-2 * x)))

def archIntegral (c : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), archIntegrand c x

def archConstant : ℝ := π / 2 + eulerMascheroniConstant + log (8 * π)

/-- The term with exponent m+1 in the sum over powers of a prime ideal. -/
def powerTerm (c : ℝ) (p m : ℕ) : ℝ :=
  log p / (√(p : ℝ)) ^ (m+1) * gaussian c (((m : ℝ) + 1) * log p)

def primeWeight (c : ℝ) (p : ℕ) : ℝ := ∑' m, powerTerm c p m

def classDenom (K : Type) [Field K] [NumberField K] (c : ℝ) (S : Finset ℕ) : ℝ :=
  archConstant - archIntegral c - log (rootDiscr K) + 2 * ∑ p ∈ S, primeWeight c p

abbrev FinitePrime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def primeNorm {K : Type} [Field K] [NumberField K] (P : FinitePrime K) : ℕ :=
  Ideal.absNorm P.asIdeal

/-- Complete splitting into principal prime ideals of residue degree one. -/
def SplitsPrincipally (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ t : Finset (FinitePrime K), t.card = Module.finrank ℚ K ∧
    ∀ P ∈ t, primeNorm P = p ∧ Submodule.IsPrincipal P.asIdeal

/-- [9], class field theory, R4. In the wide class field, each principal prime
splits completely with unchanged absolute norm. -/
def PrincipalSplitting (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (H : Type) [Field H] [NumberField H] [Algebra K H], IsWideHilbertClassField K H →
    ∀ P : FinitePrime K, Submodule.IsPrincipal P.asIdeal →
      ∃ t : Finset (FinitePrime H), t.card = Module.finrank K H ∧
        ∀ Q ∈ t, primeNorm Q = primeNorm P ∧
          Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) Q.asIdeal = P.asIdeal

def stripSum (c : ℝ) (Z : ℂ → ℂ) : ℝ :=
  ∑' s : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ Z s = 0},
    (analyticOrderNatAt Z s.val : ℝ) * gaussianTransform c s.val

/-- [2, Section 4], explicit formula R6 for a totally real field and an even Gaussian,
with the two poles combined and the real parts of the zero terms counted with multiplicity. -/
def GaussianExplicitFormula : Prop :=
  ∀ (H : Type) [Field H] [NumberField H] [IsTotallyReal H]
    (Z : ℂ → ℂ), PoleRemovedZeta H Z → ∀ c : ℝ, 0 < c →
      Summable (fun P : FinitePrime H => primeWeight c (primeNorm P)) ∧
      log |(discr H : ℝ)| =
        (Module.finrank ℚ H : ℝ) * (archConstant - archIntegral c) -
          2 * gaussianTransform c 1 + stripSum c Z +
          2 * ∑' P : FinitePrime H, primeWeight c (primeNorm P)

lemma powerTerm_pos (c : ℝ) {p : ℕ} (hp : 1 < p) (m : ℕ) : 0 < powerTerm c p m := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_pos hp'
  have hp0 : 0 < (p : ℝ) := by linarith
  unfold powerTerm gaussian
  positivity

lemma first_power_le (c : ℝ) {p : ℕ} (hp : 1 < p) :
    powerTerm c p 0 ≤ primeWeight c p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hs : 1 < √(p : ℝ) := Real.lt_sqrt_of_sq_lt (by simpa using hp')
  have hr : 0 < √(p : ℝ) := by linarith
  have h := (summable_geometric_of_lt_one (inv_nonneg.mpr hr.le)
    (inv_lt_one_of_one_lt₀ hs)).mul_left (log p / √(p : ℝ))
  have hsum : Summable (powerTerm c p) := by
    refine Summable.of_nonneg_of_le (fun m => (powerTerm_pos c hp m).le) ?_ h
    intro m
    unfold powerTerm
    have hg : gaussian c (((m : ℝ) + 1) * log p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have ht : 0 ≤ log p / (√(p : ℝ)) ^ (m+1) :=
      div_nonneg (Real.log_pos hp').le (by positivity)
    apply le_trans (mul_le_of_le_one_right ht hg)
    rw [pow_succ, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    exact le_of_eq (by ring)
  exact hsum.le_tsum 0 fun m _ => (powerTerm_pos c hp m).le

lemma primeNorm_gt {K : Type} [Field K] [NumberField K] (P : FinitePrime K) :
    1 < primeNorm P :=
  NumberField.HeightOneSpectrum.one_lt_absNorm P

lemma omitted_prime (K : Type) [Field K] [NumberField K] (S : Finset ℕ) :
    ∃ P : FinitePrime K, primeNorm P ∉ S := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hn : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hne : Ideal.span {(q : 𝓞 K)} ≠ ⊤ := by
    intro he
    have hh := Ideal.absNorm_eq_one_iff.mpr he
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hh
    exact (one_lt_pow₀ hp.one_lt hn).ne' hh
  obtain ⟨I, hi, hle⟩ := Ideal.exists_le_maximal _ hne
  have hm : (q : 𝓞 K) ∈ I := hle (Ideal.subset_span (Set.mem_singleton _))
  have hI : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hm
  let P : FinitePrime K := ⟨I, hi.isPrime, hI⟩
  have hd : primeNorm P ∣ q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, pow_zero] at hk
    exact (primeNorm_gt P).ne' hk
  have hqp : q ≤ primeNorm P := by
    rw [hk]
    simpa using pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ k by omega)
  refine ⟨P, fun h => ?_⟩
  have hh : primeNorm P ≤ S.sup id := Finset.le_sup (f := id) h
  omega

lemma lift_splitting (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] (hH : IsWideHilbertClassField K H) (hsp : PrincipalSplitting K)
    {p : ℕ} (hp : SplitsPrincipally K p) :
    ∃ t : Finset (FinitePrime H), t.card = Module.finrank ℚ H ∧
      ∀ Q ∈ t, primeNorm Q = p := by
  classical
  obtain ⟨s, hs, hps⟩ := hp
  have hh := fun (P : FinitePrime K) (hP : P ∈ s) => hsp H hH P (hps P hP).2
  choose! t ht he using hh
  have hd : (↑s : Set (FinitePrime K)).PairwiseDisjoint t := by
    intro P hP R hR hne
    refine Finset.disjoint_left.mpr fun Q hQ hQ' => hne ?_
    exact IsDedekindDomain.HeightOneSpectrum.ext
      ((he P hP Q hQ).2.symm.trans (he R hR Q hQ').2)
  refine ⟨s.biUnion t, ?_, ?_⟩
  · rw [Finset.card_biUnion hd, ← Module.finrank_mul_finrank ℚ K H, ← hs]
    calc
      _ = ∑ _P ∈ s, Module.finrank K H := Finset.sum_congr rfl ht
      _ = _ := by simp
  · intro Q hQ
    obtain ⟨P, hP, h⟩ := Finset.mem_biUnion.mp hQ
    exact (he P hP Q h).1.trans (hps P hP).1

lemma prime_sum_strict (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] (hH : IsWideHilbertClassField K H) (hsp : PrincipalSplitting K)
    (c : ℝ) (S : Finset ℕ) (hs : ∀ p ∈ S, SplitsPrincipally K p)
    (hsum : Summable (fun P : FinitePrime H => primeWeight c (primeNorm P))) :
    (Module.finrank ℚ H : ℝ) * ∑ p ∈ S, primeWeight c p <
      ∑' P : FinitePrime H, primeWeight c (primeNorm P) := by
  obtain ⟨t, ht, he⟩ := sum_over_fibres S (@primeNorm H _ _) (Module.finrank ℚ H)
    (fun p h => lift_splitting K H hH hsp (hs p h)) (primeWeight c)
  obtain ⟨Q, hQ⟩ := omitted_prime H S
  rw [← he]
  exact strict_sum_of_omitted _ hsum (fun P =>
    (powerTerm_pos c (primeNorm_gt P) 0).trans_le (first_power_le c (primeNorm_gt P)))
      t (fun h => hQ (ht Q h))

lemma wide_log_discr (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] (hH : IsWideHilbertClassField K H) (hD : HilbertClassFieldData K) :
    log |(discr H : ℝ)| = (Module.finrank ℚ H : ℝ) * log (rootDiscr K) := by
  have hd : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos.ne' : Module.finrank ℚ K ≠ 0)
  simp only [rootDiscr_def, Int.cast_abs]
  rw [(hD H hH).2, Real.log_pow, Real.log_rpow (by positivity),
    ← Module.finrank_mul_finrank ℚ K H, Nat.cast_mul]
  field_simp <;> ring

/-- Theorem D. The Gaussian class number bound of [2, Lemma 5.2] for totally real fields. -/
theorem theoremD (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hEF : GaussianExplicitFormula)
    (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : HilbertClassFieldExists K) (hD : HilbertClassFieldData K)
    (hsp : PrincipalSplitting K) (c : ℝ) (hc : 0 < c)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ SplitsPrincipally K p)
    (hB : 0 < classDenom K c S) :
    (classNumber K : ℝ) < 2 * c * √π * exp (c ^ 2 / 16) /
      ((Module.finrank ℚ K : ℝ) * classDenom K c S) := by
  obtain ⟨H, _, _, _, hH⟩ := hK
  haveI : IsTotallyReal H := hH.1.2.2.2
  obtain ⟨Z, hZ, hz⟩ := grh_of_erh hERH hFE H
  obtain ⟨hsum, he⟩ := hEF H Z hZ c hc
  have hzero : 0 ≤ stripSum c Z := by
    apply tsum_nonneg
    intro s
    exact mul_nonneg (Nat.cast_nonneg _) (gaussianTransform_line hc
      (hz s.val s.property.1 s.property.2.1 s.property.2.2)).le
  have hp := prime_sum_strict K H hH hsp c S (fun p h => (hs p h).2) hsum
  rw [wide_log_discr K H hH hD, gaussianTransform_pole hc] at he
  have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [lt_div_iff₀ (mul_pos hn hB), ← mul_assoc, mul_comm (classNumber K : ℝ),
    ← (hD H hH).1, ← Nat.cast_mul, Module.finrank_mul_finrank]
  unfold classDenom
  linarith only [he, hp, hzero]

end Weber512
