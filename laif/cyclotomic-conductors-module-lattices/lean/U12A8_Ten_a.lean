import Mathlib
import U12A8_Args
import U12XT10_Main

/-!
# Theorem 10 (a): the failure bound on the explicit probability space

The union bound of the three bad events (small first minimum, large sum of squares of the coefficients, a large
coefficient) with a radius `ϱ` that the decoder receives as an input.
-/

open MeasureTheory NumberField RingOfIntegers U12L13 U12XT10

namespace U12A8

/-- The decoder property with a radius dependent list property. -/
def DecoderSpecR {Ω : Type*} (γ0 : ℝ) (nrm ndmin : Ω → ℝ) (inList : ℝ → Ω → Prop) : Prop :=
  ∀ ρ : ℝ, ∀ r : ℚ, ρ ^ 2 = r → ∀ ω', γ0 * ρ < ndmin ω' → nrm ω' ≤ ρ → inList ρ ω'

/-- A radius independent list property is the same decoder property as `DecoderSpecL`. -/
theorem decoderSpecR_const {Ω : Type*} (γ0 : ℝ) (nrm ndmin : Ω → ℝ) (inList : Ω → Prop) :
    DecoderSpecR γ0 nrm ndmin (fun _ => inList) ↔ DecoderSpecL γ0 nrm ndmin inList := Iff.rfl

/-- The union bound with a radius dependent list property. -/
theorem core_rho {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n k d m : ℕ) (hk : k = d + m) (hkpos : 0 < k) (hn : 0 < n) (w : ℕ)
    (η γ0 ν τ q ω σe α B0 p0 S ES : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hτ : 0 < τ) (hq : 2 ≤ q) (hω : 1 ≤ ω)
    (hσ : 0 < σe) (hB : 0 < B0)
    (hσα : σe = α * q)
    (hα : α ≤ ν * q ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)))
    (SX nrm ndmin : Ω → ℝ) (inList : ℝ → Ω → Prop)
    (hES : ES ≤ ((k * n : ℕ) : ℝ) * σe ^ 2)
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (E1 : Set Ω) (hE1 : E1 = {ω' | ndmin ω' ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)})
    (hI2 : RTP127 μ E1 k n η S)
    (hC5 : OneSidedTailP μ SX ES (η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2) (B0 ^ 2 * σe ^ 2) (k * n))
    (E3 : Set Ω) (hE3 : CoefficientBoundP μ E3 p0)
    (hnorm : ∀ ω', ω' ∉ E3 → nrm ω' ≤ τ * Real.sqrt (SX ω'))
    (hdec : DecoderSpecR γ0 nrm ndmin inList) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      μ {ω' | ¬ inList ρ ω'} ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n))
        + ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / B0 ^ 4))) + ENNReal.ofReal p0 := by
  have hq0 : 0 < q := by linarith
  have hω0 : 0 < ω := by linarith
  have hkn : (0:ℝ) < ((k * n : ℕ) : ℝ) := by positivity
  have hlam := lamq_pos ω q d m k hω0 hq0
  have hV : 0 < ν * lamq ω q d m k := by positivity
  obtain ⟨ρ, r, hr, h1, h2⟩ := exists_rho η γ0 (ν * lamq ω q d m k) hη hγ hV
  refine ⟨ρ, r, hr, h1, h2, ?_⟩
  set E2 : Set Ω := {ω' | η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2 ≤ SX ω' - ES} with hE2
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
    · have hSX : SX ω' < (1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2 :=
        step3_sum η _ σe ES (SX ω') hES (not_le.1 h2')
      have hsq : Real.sqrt (SX ω') ≤ Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt ((k * n : ℕ) : ℝ) * σe := by
        calc Real.sqrt (SX ω') ≤ Real.sqrt ((1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2) :=
              Real.sqrt_le_sqrt hSX.le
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
    exact mul_le_mul_of_nonneg_right (step2_const k w q S hq hS) (Real.exp_pos _).le
  have hb2 : μ E2 ≤ ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / B0 ^ 4))) := by
    have := hoeffding_exponent η ((k * n : ℕ) : ℝ) σe B0 hkn hσ hB
    unfold OneSidedTailP at hC5
    rw [this] at hC5; exact hC5
  calc μ {ω' | ¬ inList ρ ω'} ≤ μ E1 + μ E2 + μ E3 := hmeas
    _ ≤ _ := by gcongr; exact hE3

section Concrete

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

/-- The list property: the decoder with radius `ρ` returns a list that contains the point of the sample. -/
def InList (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) (ρ : ℝ)
    (x : Omega c K q d m) : Prop :=
  ∃ L, dec x.1 (uOf c K q x) ρ = DecOut.list L ∧ I.pt x.1 (pointOf c K q x) ∈ L

theorem fail_eq (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) (ρ : ℝ) :
    Fail c K q I dec ρ = {x | ¬ InList c K q I dec ρ x} := rfl

theorem nrmOf_nonneg (ω : ℝ) (x : Omega c K q d m) : 0 ≤ nrmOf c K q ω x := Real.sqrt_nonneg _

/-- From the clauses of the decoder and `γ0 ν > 2` the decoder property `DecoderSpecR`: below the first minimum a
solution of norm at most `ρ` is in the list. -/
theorem decoderSpec_of_clauses (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A))
    (ν ω γ0 : ℝ) (hν : 0 < ν) (hγν : 2 < γ0 * ν) (hdec : DecoderClauses K q I ν ω dec) :
    DecoderSpecR γ0 (nrmOf c K q ω) (fun x : Omega c K q d m => I.ndmin x.1) (InList c K q I dec) := by
  intro ρ r hr x h1 h2
  have hρ : 0 ≤ ρ := (nrmOf_nonneg c K q ω x).trans h2
  have h3 : 2 * ρ / ν < I.ndmin x.1 := by
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ hν]
    nlinarith
  obtain ⟨hi, -, hiii⟩ := hdec x.1 (uOf c K q x) ρ r hr
  obtain ⟨L, hL, -⟩ := hiii h3
  refine ⟨L, hL, ?_⟩
  exact hi L hL (pointOf c K q x) (by simpa [pointOf, nrmOf] using h2)

theorem nn_pos : 0 < nn c K := by
  rw [nn_eq]; exact Nat.totient_pos.2 (NeZero.pos c)

/-- **Theorem 10 (a)** on the explicit space: with `n = φ(c)`, there is a radius `ϱ` with `ϱ²` rational and
`e^{-η/3} ν λ_q ≤ γ0 ϱ ≤ e^{-η/4} ν λ_q`, and under the small ratio condition the probability that the decoder with
radius `ϱ` does not return a list containing `(s, e)` is at most
`7 e^{2w} (3/2)^k ln(2q) e^{-η n/5} + exp(-η² k n / B0⁴) + p0`. -/
theorem theorem10a_lean (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A))
    (k : ℕ) (hk : k = d + m) (hkpos : 0 < k) (w : ℕ)
    (η γ0 ν τ ω σe α B0 p0 S ES : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hτ : 0 < τ) (hq : 2 ≤ (q : ℝ)) (hω : 1 ≤ ω)
    (hσ : 0 < σe) (hB : 0 < B0) (hγν : 2 < γ0 * ν)
    (hσα : σe = α * q)
    (hα : α ≤ ν * (q : ℝ) ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * nn c K : ℕ) : ℝ)))
    (hlarge : LargeModulus c K q (d := d) (m := m) ω)
    (hES : ES ≤ ((k * nn c K : ℕ) : ℝ) * σe ^ 2)
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (hI2 : RTP127 (mu c K q d m laws_s laws_e)
      {x | I.ndmin x.1 ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)} k (nn c K) η S)
    (hC5 : OneSidedTailP (mu c K q d m laws_s laws_e) (SXof c K q ω) ES
      (η / Real.sqrt 2 * ((k * nn c K : ℕ) : ℝ) * σe ^ 2) (B0 ^ 2 * σe ^ 2) (k * nn c K))
    (hE3 : CoefficientBoundP (mu c K q d m laws_s laws_e) (E3of c K q ω B0 σe) p0)
    (hnorm : NormBoundP c K q (d := d) (m := m) ω τ B0 σe)
    (hdec : DecoderClauses K q I ν ω dec) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      mu c K q d m laws_s laws_e (Fail c K q I dec ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * nn c K))
        + ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / B0 ^ 4))) + ENNReal.ofReal p0 :=
  core_rho (mu c K q d m laws_s laws_e) (nn c K) k d m hk hkpos (nn_pos c K) w η γ0 ν τ q ω σe α B0 p0 S ES hη hγ hν
    hτ hq hω hσ hB hσα hα (SXof c K q ω) (nrmOf c K q ω) (fun x => I.ndmin x.1) (InList c K q I dec) hES hS _ rfl hI2 hC5
    (E3of c K q ω B0 σe) hE3 hnorm (decoderSpec_of_clauses c K q I dec ν ω γ0 hν hγν hdec)

/-- **Theorem 10 (a), the case `c = 2^a m'` with `a ≥ 2`, `J = 1`**: the decoder is any function with the clauses of the
reduction of list decoding to the canonical filtration for `J = 1` and `v_J = 2 / ν'`; with `γ0 ν' > 2` the same bound
holds for the event that the decoder does not return a list of at most `(1 + 2/v_J)^{J-1} = 1` elements that contains
`(s, e)`. -/
theorem theorem10a_4dvd (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A))
    (k : ℕ) (hk : k = d + m) (hkpos : 0 < k) (w : ℕ)
    (η γ0 ν' τ ω σe α B0 p0 S ES : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν') (hτ : 0 < τ) (hq : 2 ≤ (q : ℝ)) (hω : 1 ≤ ω)
    (hσ : 0 < σe) (hB : 0 < B0) (hγν : 2 < γ0 * ν')
    (hσα : σe = α * q)
    (hα : α ≤ ν' * (q : ℝ) ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * nn c K : ℕ) : ℝ)))
    (hlarge : LargeModulus c K q (d := d) (m := m) ω)
    (hES : ES ≤ ((k * nn c K : ℕ) : ℝ) * σe ^ 2)
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (hI2 : RTP127 (mu c K q d m laws_s laws_e)
      {x | I.ndmin x.1 ≤ Real.exp (-η / 5) * (ν' * lamq ω q d m k)} k (nn c K) η S)
    (hC5 : OneSidedTailP (mu c K q d m laws_s laws_e) (SXof c K q ω) ES
      (η / Real.sqrt 2 * ((k * nn c K : ℕ) : ℝ) * σe ^ 2) (B0 ^ 2 * σe ^ 2) (k * nn c K))
    (hE3 : CoefficientBoundP (mu c K q d m laws_s laws_e) (E3of c K q ω B0 σe) p0)
    (hnorm : NormBoundP c K q (d := d) (m := m) ω τ B0 σe)
    (hdec : Thm1114aSpec K q I ω (2 / ν') 1 dec) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν' * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν' * lamq ω q d m k) ∧
      mu c K q d m laws_s laws_e {x | ¬ ∃ L, dec x.1 (uOf c K q x) ρ = DecOut.list L ∧
          I.pt x.1 (pointOf c K q x) ∈ L ∧ (L.length : ℝ) ≤ (1 + 2 / (2 / ν')) ^ (1 - 1)} ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * nn c K))
        + ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * nn c K : ℕ) : ℝ) / B0 ^ 4))) + ENNReal.ofReal p0 := by
  have hdec' : DecoderSpecR γ0 (nrmOf c K q ω) (fun x : Omega c K q d m => I.ndmin x.1)
      (fun ρ x => ∃ L, dec x.1 (uOf c K q x) ρ = DecOut.list L ∧
          I.pt x.1 (pointOf c K q x) ∈ L ∧ (L.length : ℝ) ≤ (1 + 2 / (2 / ν')) ^ (1 - 1)) := by
    intro ρ r hr x h1 h2
    have hρ : 0 ≤ ρ := (nrmOf_nonneg c K q ω x).trans h2
    have h3 : (2 / ν') * ρ < I.ndmin x.1 := by
      refine lt_of_le_of_lt ?_ h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hν]
      nlinarith
    obtain ⟨hi, -, hiii⟩ := hdec x.1 (uOf c K q x) ρ r hr
    obtain ⟨L, hL, hlen⟩ := hiii h3
    refine ⟨L, hL, ?_, hlen⟩
    exact hi L hL (pointOf c K q x) (by simpa [pointOf, nrmOf] using h2)
  exact core_rho (mu c K q d m laws_s laws_e) (nn c K) k d m hk hkpos (nn_pos c K) w η γ0 ν' τ q ω σe α B0 p0 S ES hη hγ
    hν hτ hq hω hσ hB hσα hα (SXof c K q ω) (nrmOf c K q ω) (fun x => I.ndmin x.1) _ hES hS _ rfl hI2 hC5
    (E3of c K q ω B0 σe) hE3 hnorm hdec'

end Concrete

end U12A8
