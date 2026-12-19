import Mathlib
import U12A8_Hoef
import U12A8_Ten_a
import U12XT10_Ring

/-!
# Theorem 10 (c): the failure bound for rounded samples

The union bound with two half window tail events and the event that the secret vanishes, and the derivation of the
uniformity of the windows from the norm bound on the secret coefficients.
-/

open MeasureTheory NumberField RingOfIntegers U12L13 U12XT10

namespace U12A8

/-- The union bound with general events for the sum of squares and for the large coefficients. -/
theorem core_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n k d m : ℕ) (hk : k = d + m) (hkpos : 0 < k) (hn : 0 < n) (w : ℕ)
    (η γ0 ν τ q ω σe α : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hτ : 0 < τ) (hq : 2 ≤ q) (hω : 1 ≤ ω)
    (hσ : 0 < σe)
    (hσα : σe = α * q)
    (hα : α ≤ ν * q ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)))
    (SX nrm ndmin : Ω → ℝ) (inList : ℝ → Ω → Prop)
    (S : ℝ) (hSS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (E1 : Set Ω) (hE1 : E1 = {ω' | ndmin ω' ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)})
    (hI2 : RTP127 μ E1 k n η S)
    (E2 E3 : Set Ω)
    (hSX : ∀ ω', ω' ∉ E2 → ω' ∉ E3 → SX ω' < (1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2)
    (hnorm : ∀ ω', ω' ∉ E3 → nrm ω' ≤ τ * Real.sqrt (SX ω'))
    (hdec : DecoderSpecR γ0 nrm ndmin inList) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      μ {ω' | ¬ inList ρ ω'} ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n))
        + μ E2 + μ E3 := by
  have hq0 : 0 < q := by linarith
  have hω0 : 0 < ω := by linarith
  have hkn : (0:ℝ) < ((k * n : ℕ) : ℝ) := by positivity
  have hlam := lamq_pos ω q d m k hω0 hq0
  have hV : 0 < ν * lamq ω q d m k := by positivity
  obtain ⟨ρ, r, hr, h1, h2⟩ := exists_rho η γ0 (ν * lamq ω q d m k) hη hγ hV
  refine ⟨ρ, r, hr, h1, h2, ?_⟩
  have hsub : {ω' | ¬ inList ρ ω'} ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω' hω'
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1', h2'⟩, h3'⟩ := hnot
    apply hω'
    refine hdec ρ r hr ω' ?_ ?_
    · have : Real.exp (-η / 4) * (ν * lamq ω q d m k) < Real.exp (-η / 5) * (ν * lamq ω q d m k) :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hV
      have h1'' : Real.exp (-η / 5) * (ν * lamq ω q d m k) < ndmin ω' := by
        rw [hE1] at h1'; exact not_le.1 h1'
      linarith
    · have hSX' := hSX ω' h2' h3'
      have hsq : Real.sqrt (SX ω') ≤ Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt ((k * n : ℕ) : ℝ) * σe := by
        calc Real.sqrt (SX ω') ≤ Real.sqrt ((1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2) :=
              Real.sqrt_le_sqrt hSX'.le
          _ = _ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have hN : nrm ω' ≤ τ * Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt ((k * n : ℕ) : ℝ) * σe := by
        have := mul_le_mul_of_nonneg_left hsq hτ.le
        calc nrm ω' ≤ τ * Real.sqrt (SX ω') := hnorm ω' h3'
          _ ≤ _ := by linarith
      have hsk : 0 < Real.sqrt ((k * n : ℕ) : ℝ) := Real.sqrt_pos.2 hkn
      have hD : 0 < (2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ) := by positivity
      have hσle : σe ≤ ν * q ^ ((m:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)) := by
        rw [hσα]
        have := mul_le_mul_of_nonneg_right hα hq0.le
        refine this.trans (le_of_eq ?_)
        have e : q ^ (-(d:ℝ) / k) * q = q ^ ((m:ℝ) / k) := by
          rw [← q_one_sub q d m k hk hkpos hq0, ← Real.rpow_add_one hq0.ne']
          congr 1; ring
        rw [div_mul_eq_mul_div, mul_assoc, e]
      have hchain := step4_chain η γ0 τ ν (q ^ ((m:ℝ) / k)) (lamq ω q d m k) σe (nrm ω')
        ((k * n : ℕ) : ℝ) hη hγ hτ hν (by positivity) (qpow_le_lamq ω q d m k hω hq0) hkn hN hσle
      have : Real.exp (-η / 3) * ν * lamq ω q d m k / γ0 ≤ ρ := by
        rw [div_le_iff₀ hγ]; nlinarith [h1]
      linarith
  have hmeas : μ {ω' | ¬ inList ρ ω'} ≤ μ E1 + μ E2 + μ E3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
  have hb1 : μ E1 ≤ ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n)) := by
    refine hI2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (step2_const k w q S hq hSS) (Real.exp_pos _).le
  calc μ {ω' | ¬ inList ρ ω'} ≤ μ E1 + μ E2 + μ E3 := hmeas
    _ ≤ _ := by gcongr

/-- The norm bound for pairs follows from the norm bound for single ring elements. -/
def NormBound1P (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    (τ : ℝ) : Prop :=
  ∀ z : Fin (nn c K) → ℤ, Nrm K (ofCoef c K z) ≤ τ ^ 2 * ∑ j, ((z j : ℤ) : ℝ) ^ 2

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

theorem normBound_of_one (τ : ℝ) (hτ : 0 ≤ τ) (h1 : NormBound1P c K τ) (ω B0 σe : ℝ) :
    NormBoundP c K q (d := d) (m := m) ω τ B0 σe := by
  intro x _
  unfold nrmOf
  rw [show τ * Real.sqrt (SXof c K q ω x) = Real.sqrt (τ ^ 2 * SXof c K q ω x) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]]
  refine Real.sqrt_le_sqrt ?_
  unfold NrmW SXof sOf eOf
  calc ω ^ 2 * ∑ i, Nrm K (ofCoef c K (x.2.1 i)) + ∑ i, Nrm K (ofCoef c K (x.2.2 i))
      ≤ ω ^ 2 * ∑ i, τ ^ 2 * ∑ j, ((x.2.1 i j : ℤ) : ℝ) ^ 2 +
        ∑ i, τ ^ 2 * ∑ j, ((x.2.2 i j : ℤ) : ℝ) ^ 2 := by
        gcongr with i hi i hi
        · exact h1 _
        · exact h1 _
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- The uniformity of the window coordinates of `A a` for a nonzero secret whose some entry has a principal ideal of
norm at most `q^{n/2}`: for the lower and the upper half window, every value has the probability `q^{-m |J|}`. -/
def WindowUniformP : Prop :=
  ∀ J : Finset (Fin (nn c K)), (J = Jlo c K ∨ J = Jhi c K) → ∀ a : Fin d → Fin (nn c K) → ℤ,
    (∃ l, ofCoef c K (a l) ≠ 0 ∧
      (Ideal.absNorm (Ideal.span {ofCoef c K (a l)}) : ℝ) ≤ Real.sqrt q ^ Fintype.card (K →+* ℂ)) →
    ∀ w : Fin m → Fin (nn c K) → ZMod q,
      μA K q d m {A | ∀ i, ∀ j ∈ J, winOf c K q A (fun l => ofCoef c K (a l)) i j = w i j} =
        ((q : ENNReal)⁻¹) ^ (m * J.card)

theorem ofCoef_ne_zero {z : Fin (nn c K) → ℤ} {j : Fin (nn c K)} (h : z j ≠ 0) : ofCoef c K z ≠ 0 := by
  intro h0
  have := ofCoef_repr c K z j
  rw [h0, map_zero] at this
  exact h (by simpa using this.symm)

/-- A nonzero secret with small coefficients has an entry whose principal ideal has norm at most `q^{n/2}`. -/
theorem guard_of_small (τ ν B0σs : ℝ) (hτ : 0 < τ) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hX0 : 0 ≤ B0σs)
    (hN1 : NormBound1P c K τ) (hq : 0 ≤ (q : ℝ))
    (hXb : B0σs ≤ (ν / τ) * Real.sqrt ((q : ℝ) / nn c K))
    (a : Fin d → Fin (nn c K) → ℤ) (hsm : ∀ i j, |((a i j : ℤ) : ℝ)| ≤ B0σs)
    (hnz : ∃ i j, a i j ≠ 0) :
    ∃ l, ofCoef c K (a l) ≠ 0 ∧
      (Ideal.absNorm (Ideal.span {ofCoef c K (a l)}) : ℝ) ≤ Real.sqrt q ^ Fintype.card (K →+* ℂ) := by
  obtain ⟨i, j, hij⟩ := hnz
  refine ⟨i, ofCoef_ne_zero c K hij, ?_⟩
  set x := ofCoef c K (a i) with hx
  have hn : (0 : ℝ) < nn c K := by exact_mod_cast nn_pos c K
  have hNx : 0 ≤ Nrm K x := by
    unfold Nrm; positivity
  have hsum : ∑ j, ((a i j : ℤ) : ℝ) ^ 2 ≤ (nn c K : ℝ) * B0σs ^ 2 := by
    calc ∑ j, ((a i j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin (nn c K), B0σs ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ((a i j : ℤ) : ℝ) ^ 2 = |((a i j : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ B0σs ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hsm i j) 2
      _ = _ := by simp
  have hτX : (τ * B0σs) ^ 2 ≤ ν ^ 2 * ((q : ℝ) / nn c K) := by
    have h1 : τ * B0σs ≤ ν * Real.sqrt ((q : ℝ) / nn c K) := by
      calc τ * B0σs ≤ τ * ((ν / τ) * Real.sqrt ((q : ℝ) / nn c K)) :=
            mul_le_mul_of_nonneg_left hXb hτ.le
        _ = _ := by field_simp
    calc (τ * B0σs) ^ 2 ≤ (ν * Real.sqrt ((q : ℝ) / nn c K)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hNle : Nrm K x ≤ ν ^ 2 * q := by
    calc Nrm K x ≤ τ ^ 2 * ∑ j, ((a i j : ℤ) : ℝ) ^ 2 := hN1 _
      _ ≤ τ ^ 2 * ((nn c K : ℝ) * B0σs ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (nn c K : ℝ) * (τ * B0σs) ^ 2 := by ring
      _ ≤ (nn c K : ℝ) * (ν ^ 2 * ((q : ℝ) / nn c K)) := mul_le_mul_of_nonneg_left hτX hn.le
      _ = ν ^ 2 * q := by field_simp
  have hxq : Real.sqrt (Nrm K x) ≤ ν * Real.sqrt q := by
    rw [← Real.sqrt_sq hν, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hNle
  have := (thm10c_ii (Ideal.span {x}) x (ofCoef_ne_zero c K hij) (Ideal.mem_span_singleton_self x)
    (Real.sqrt (Nrm K x)) ν q (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hNx]; rfl) hν hν1 hq hxq).1
  exact this

theorem coef_small_of_support (laws_s : Fin d → Fin (nn c K) → Measure ℤ) [∀ i j, IsProbabilityMeasure (laws_s i j)]
    (X : ℝ) (hs : ∀ i j, laws_s i j {x : ℤ | X < |((x : ℤ) : ℝ)|} = 0)
    (a : Fin d → Fin (nn c K) → ℤ) (ha : (Measure.pi fun i => Measure.pi fun j => laws_s i j) {a} ≠ 0) :
    ∀ i j, |((a i j : ℤ) : ℝ)| ≤ X := by
  rw [Measure.pi_singleton] at ha
  intro i j
  have hi : (Measure.pi fun j => laws_s i j) {a i} ≠ 0 := (Finset.prod_ne_zero_iff.1 ha) i (Finset.mem_univ _)
  rw [Measure.pi_singleton] at hi
  have hj : laws_s i j {a i j} ≠ 0 := (Finset.prod_ne_zero_iff.1 hi) j (Finset.mem_univ _)
  by_contra hcon
  apply hj
  exact measure_mono_null (fun y hy => by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact not_le.1 hcon) (hs i j)

/-- **Theorem 10 (c)** on the explicit space: the secret is a nonzero vector of small coefficients, the error is
rounded as `e = e' + χ(A s + e')` coefficientwise, and the decoder with radius `ϱ` fails with probability at most
`7 e^{2w} (3/2)^k ln(2q) e^{-η n/5} + 2 exp(-η² k n / (2 B0⁴)) + P(s = 0)`. -/
theorem theorem10c_lean (hc : 3 ≤ c) (hq : q.Prime)
    (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) (χ : ZMod q → ℤ)
    (k : ℕ) (hk : k = d + m) (hkpos : 0 < k) (w : ℕ)
    (η γ0 ν τ ω σs σe α B0 S : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) (hω : 1 ≤ ω)
    (hσs : 0 ≤ σs) (hσ : 0 < σe) (hB : 0 < B0) (hγν : 2 < γ0 * ν) (hωσ : ω * σs ≤ σe)
    (hσα : σe = α * q)
    (hα : α ≤ ν * (q : ℝ) ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * nn c K : ℕ) : ℝ)))
    (hlarge : LargeModulus c K q (d := d) (m := m) ω)
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (hI2 : RTP127 (mu c K q d m laws_s laws_e)
      {x | I.ndmin x.1 ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)} k (nn c K) η S)
    (hN1 : NormBound1P c K τ)
    (hs : ∀ i j, laws_s i j {x : ℤ | B0 * σs < |((x : ℤ) : ℝ)|} = 0)
    (hsb : B0 * σs ≤ (ν / τ) * Real.sqrt ((q : ℝ) / nn c K))
    (hsmom : ∀ i j, ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hr1 : ∀ i j, ∫ v : ℤ × ZMod q, (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2 ∂((laws_e i j).prod (uq q)) ≤ σe ^ 2)
    (hr2 : ∀ i j, laws_e i j {x : ℤ | ∃ y : ZMod q, B0 * σe < |(((x + χ y : ℤ)) : ℝ)|} = 0)
    (hwin : WindowUniformP c K q (d := d) (m := m))
    (hhalf : SumsqTailP)
    (hdec : DecoderClauses K q I ν ω dec) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      mu c K q d m laws_s laws_e (FailC c K q χ I dec ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * nn c K))
        + ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / (2 * B0 ^ 4))))
        + mu c K q d m laws_s laws_e (Zero0 c K q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hω0 : 0 < ω := by linarith
  have hn0 : 0 < nn c K := nn_pos c K
  have heven : Even (nn c K) := by
    rw [nn_eq]; exact Nat.totient_even (by omega)
  obtain ⟨M, hM⟩ := heven
  set μ := mu c K q d m laws_s laws_e with hμ
  haveI : IsProbabilityMeasure μ := mu_prob c K q d m laws_s laws_e
  -- the window uniformity for supported secrets
  have hW : ∀ J : Finset (Fin (nn c K)), (J = Jlo c K ∨ J = Jhi c K) →
      ∀ a : Fin d → Fin (nn c K) → ℤ, (Measure.pi fun i => Measure.pi fun j => laws_s i j) {a} ≠ 0 →
      (∃ i j, a i j ≠ 0) → ∀ w : Fin m → Fin (nn c K) → ZMod q,
        μA K q d m {A | ∀ i, ∀ j ∈ J, winOf c K q A (fun l => ofCoef c K (a l)) i j = w i j} =
          ((q : ENNReal)⁻¹) ^ (m * J.card) := by
    intro J hJ a ha hnz
    exact hwin J hJ a (guard_of_small c K q τ ν (B0 * σs) hτ hν.le hν1 (by positivity) hN1 (by positivity) hsb a
      (coef_small_of_support c K laws_s (B0 * σs) hs a ha) hnz)
  -- the half window tails
  set ES1 : ℕ → ℝ := fun N => (N : ℝ) * σe ^ 2 with hES1
  have hcardlo : (Jlo c K).card = M := by rw [card_Jlo c K ⟨M, hM⟩]; omega
  have hcardhi : (Jhi c K).card = M := by rw [card_Jhi c K ⟨M, hM⟩]; omega
  have hNpos : (0 : ℝ) < (((d + m) * M : ℕ) : ℝ) := by
    have : 0 < (d + m) * M := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have htail : ∀ J : Finset (Fin (nn c K)), (J = Jlo c K ∨ J = Jhi c K) → J.card = M →
      μ {z | z ∉ Zero0 c K q ∧ η / Real.sqrt 2 * (((d + m) * M : ℕ) : ℝ) * σe ^ 2 ≤
          SXJ c K q χ ω J z - (((d + m) * M : ℕ) : ℝ) * σe ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / (2 * B0 ^ 4)))) := by
    intro J hJ hJc
    have h := half_tail c K q laws_s laws_e hhalf χ ω σs σe B0 (η / Real.sqrt 2 * (((d + m) * M : ℕ) : ℝ) * σe ^ 2) J
      (by linarith) hσs hB hσ (by positivity) hs hωσ hsmom hr1 hr2 (hW J hJ)
    rw [hJc] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    have := hoeffding_exponent η (((d + m) * M : ℕ) : ℝ) σe B0 hNpos hσ hB
    rw [this]
    have hkn : ((k * nn c K : ℕ) : ℝ) = 2 * (((d + m) * M : ℕ) : ℝ) := by
      rw [hk, hM]; push_cast; ring
    rw [hkn]; field_simp
  -- the union bound
  set tt : ℝ := η / Real.sqrt 2 * (((d + m) * M : ℕ) : ℝ) * σe ^ 2 with htt
  set NN : ℝ := (((d + m) * M : ℕ) : ℝ) with hNN
  have hkn : ((k * nn c K : ℕ) : ℝ) = 2 * NN := by
    rw [hk, hM, hNN]; push_cast; ring
  set A1 : Set (Omega c K q d m) := {z | z ∉ Zero0 c K q ∧ tt ≤ SXJ c K q χ ω (Jlo c K) z - NN * σe ^ 2} with hA1
  set A2 : Set (Omega c K q d m) := {z | z ∉ Zero0 c K q ∧ tt ≤ SXJ c K q χ ω (Jhi c K) z - NN * σe ^ 2} with hA2
  have hμA1 := htail (Jlo c K) (Or.inl rfl) hcardlo
  have hμA2 := htail (Jhi c K) (Or.inr rfl) hcardhi
  set E3 : Set (Omega c K q d m) := Zero0 c K q ∪ toE c K q χ ⁻¹' E3of c K q ω B0 σe with hE3
  have hE3null : μ (toE c K q χ ⁻¹' E3of c K q ω B0 σe) = 0 := by
    refine measure_mono_null ?_ (mu_null_coords c K q laws_s laws_e (fun _ _ => {x : ℤ | B0 * σs < |((x : ℤ) : ℝ)|})
      (fun _ _ => {x : ℤ | ∃ y : ZMod q, B0 * σe < |(((x + χ y : ℤ)) : ℝ)|}) hs hr2)
    intro x hx
    rcases hx with ⟨i, j, h⟩ | ⟨i, j, h⟩
    · left
      refine ⟨i, j, ?_⟩
      show B0 * σs < |((x.2.1 i j : ℤ) : ℝ)|
      by_contra hcon
      have h1 : |((x.2.1 i j : ℤ) : ℝ)| ≤ B0 * σs := not_lt.1 hcon
      have h2 : B0 * σe < |ω * ((x.2.1 i j : ℤ) : ℝ)| := h
      rw [abs_mul, abs_of_pos hω0] at h2
      have : ω * |((x.2.1 i j : ℤ) : ℝ)| ≤ ω * (B0 * σs) := mul_le_mul_of_nonneg_left h1 hω0.le
      have h3 : B0 * (ω * σs) ≤ B0 * σe := mul_le_mul_of_nonneg_left hωσ hB.le
      nlinarith
    · right
      exact ⟨i, j, cfQ c K q (uQ c K q x i) j, h⟩
  have hZ3 : μ E3 ≤ μ (Zero0 c K q) := by
    calc μ E3 ≤ μ (Zero0 c K q) + μ (toE c K q χ ⁻¹' E3of c K q ω B0 σe) := measure_union_le _ _
      _ = _ := by rw [hE3null, add_zero]
  have hSX : ∀ x : Omega c K q d m, x ∉ A1 ∪ A2 → x ∉ E3 →
      SXof c K q ω (toE c K q χ x) < (1 + η / Real.sqrt 2) * ((k * nn c K : ℕ) : ℝ) * σe ^ 2 := by
    intro x h2 h3
    have hz : x ∉ Zero0 c K q := fun h => h3 (Or.inl h)
    simp only [Set.mem_union, not_or, hA1, hA2, Set.mem_setOf_eq, not_and, not_le] at h2
    obtain ⟨h21, h22⟩ := h2
    have e1 := h21 hz
    have e2 := h22 hz
    rw [SX_toE_split, hkn]
    have : tt * 2 = η / Real.sqrt 2 * (2 * NN) * σe ^ 2 := by rw [htt]; ring
    nlinarith
  have hnorm : ∀ x : Omega c K q d m, x ∉ E3 →
      nrmOf c K q ω (toE c K q χ x) ≤ τ * Real.sqrt (SXof c K q ω (toE c K q χ x)) := by
    intro x hx
    exact normBound_of_one c K q τ hτ.le hN1 ω B0 σe _ (fun h => hx (Or.inr h))
  have hdec' : DecoderSpecR γ0 (fun x : Omega c K q d m => nrmOf c K q ω (toE c K q χ x))
      (fun x : Omega c K q d m => I.ndmin x.1) (fun ρ x => InList c K q I dec ρ (toE c K q χ x)) := by
    intro ρ r hr x h1 h2
    exact decoderSpec_of_clauses c K q I dec ν ω γ0 hν hγν hdec ρ r hr (toE c K q χ x) h1 h2
  obtain ⟨ρ, r, hr, h1, h2, hb⟩ := core_gen μ (nn c K) k d m hk hkpos hn0 w η γ0 ν τ q ω σe α hη hγ hν hτ hq2 hω hσ hσα hα
    (fun x => SXof c K q ω (toE c K q χ x)) (fun x => nrmOf c K q ω (toE c K q χ x)) (fun x => I.ndmin x.1)
    (fun ρ x => InList c K q I dec ρ (toE c K q χ x)) S hS _ rfl hI2 (A1 ∪ A2) E3 hSX hnorm hdec'
  refine ⟨ρ, r, hr, h1, h2, ?_⟩
  have hE2 : μ (A1 ∪ A2) ≤ ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / (2 * B0 ^ 4)))) := by
    calc μ (A1 ∪ A2) ≤ μ A1 + μ A2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / (2 * B0 ^ 4)))) +
          ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / (2 * B0 ^ 4)))) := add_le_add hμA1 hμA2
      _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  calc μ (FailC c K q χ I dec ρ) ≤ _ := hb
    _ ≤ _ := by gcongr

end U12A8
