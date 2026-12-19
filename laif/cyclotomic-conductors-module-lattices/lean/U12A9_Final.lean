import Mathlib
import U12A9_Discharge
import U12A8_Ten_a
import U12A8_Ten_c
import U12Y2_Main
import U12Y5_Main

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Final assembly of Theorems 10(a), 10(a) with 4 | c, 10(c), and 18

Assembles the concrete cyclotomic module lattices (`U12A2`), semistability and Gaussian mass
lower bounds (`U12A3`), uniform matrix expectations and coefficient windows (`U12A4`), the ring
transfer bound (`U12A5`), the norm and Hoeffding tail bounds (`U12A7`), and the failure bounds
on the explicit probability space (`U12A8`).

The classical statements of `U12A1_Hyp` (`PoissonFacts`, `ReverseMinkowski`, `CanonSpec`,
`Cor112`, `Lemma105`) remain explicit parameters. For `theorem10a_final` and `theorem10c_final`,
the decoder `dec` and its single-level rank-one clauses `U12A8.DecoderClauses` remain explicit
parameters (the explicit decoder `decode1` of `U12A6` satisfies the clauses by `U12A6.decode1_correct`,
and `U12A10` states the theorems for it); for `theorem10a_4dvd_final`, `U12A8.Thm1114aSpec`
enters as an explicit parameter: it is the generalisation to arbitrary conductors of the statement
of [1, Theorem 11.14(a)], which is for a power-of-two ring degree.

Part B instantiates `U12Y5.Thm1011Args` at a prime conductor `p ≥ 5` with `theorem10a_final`,
`theorem10c_final`, `U12Y2.theorem11b`, `U12Y2.theorem11c`, `U12Y2.norm_uOf`, `U12Y2.sq_len`,
and `U12Y5.constants_p`, proving `theorem18_final`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers MeasureTheory

namespace U12A9

section Theorem10

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q]

/-- **Theorem 10 (a)** over `R = 𝓞 K`: for `c ≥ 3`, `d, m ≥ 1`, rational weight `ω2 ≥ 1`,
`γ0 ν_c > 2`, the small-ratio condition, the large-modulus condition, and second-moment bounds on
the independent integer coefficient laws, there is a radius `ϱ` with `ϱ² ∈ ℚ` in
`[e^{-η/3} ν_c λ_q / γ0, e^{-η/4} ν_c λ_q / γ0]` such that any decoder satisfying
`U12A8.DecoderClauses` on the concrete lattice `Λ_A^ω` fails with probability at most
`7 e^{2w} (3/2)^(d+m) ln(2q) e^{-η φ(c)/5} + exp(-η² (d+m) φ(c) / B0⁴) + p0`. -/
theorem theorem10a_final (hc : 3 ≤ c) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec)
    (dec : ∀ A, (Fin m → 𝓞 K) → ℝ →
      U12A8.DecOut ((concreteLatIface c K q d m ω2 (by linarith)).LatA A))
    (hdec : U12A8.DecoderClauses K q (concreteLatIface c K q d m ω2 (by linarith))
      (CycC.nu c) (Real.sqrt (ω2 : ℝ)) dec)
    (η γ0 σs σe α B0 p0 : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hq : 2 ≤ (q : ℝ))
    (hσs : 0 ≤ σs) (hσ : 0 < σe) (hB : 0 < B0) (hγν : 2 < γ0 * CycC.nu c)
    (hωσ : Real.sqrt (ω2 : ℝ) * σs ≤ σe) (hσα : σe = α * q)
    (hα : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * c.totient : ℕ) : ℝ)))
    (hlarge : U12A8.LargeModulus c K q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)))
    (hsmom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_s i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hemom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_e i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_e i j ≤ σe ^ 2)
    (hp0 : U12A8.mu c K q d m laws_s laws_e
      (U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe) ≤ ENNReal.ofReal p0) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ∧
      U12A8.mu c K q d m laws_s laws_e
        (U12A8.Fail c K q (concreteLatIface c K q d m ω2 (by linarith)) dec ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card : ℕ)) *
          (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * c.totient)) +
        ENNReal.ofReal (Real.exp (-(η ^ 2 * (((d + m) * c.totient : ℕ) : ℝ) / B0 ^ 4))) +
        ENNReal.ofReal p0 := by
  have hω1 : (1 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := by
    have : (1 : ℝ) ≤ (ω2 : ℝ) := by exact_mod_cast hω2
    simpa using Real.sqrt_le_sqrt this
  have hω0 : (0 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := Real.sqrt_nonneg _
  obtain ⟨hI2, hS⟩ :=
    ringTransfer_mu c K q hc hd hm laws_s laws_e ω2 hω2 hlarge η hη hP hRM hcan
  have hES := EStrunc_le c K laws_s laws_e (Real.sqrt (ω2 : ℝ)) σs σe B0 hω0 hσs hωσ hsmom hemom
  have ht_nn : 0 ≤ η / Real.sqrt 2 * (((d + m) * U12A8.nn c K : ℕ) : ℝ) * σe ^ 2 := by positivity
  have hC5 := oneSidedTail_trunc_mu c K q laws_s laws_e (Real.sqrt (ω2 : ℝ)) B0 σe
    (η / Real.sqrt 2 * (((d + m) * U12A8.nn c K : ℕ) : ℝ) * σe ^ 2) hB hσ ht_nn
  have hnorm : ∀ x : U12A8.Omega c K q d m,
      x ∉ U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe →
        U12A8.nrmOf c K q (Real.sqrt (ω2 : ℝ)) x ≤
          U12L12.tauC c * Real.sqrt (SXtrunc c K q (Real.sqrt (ω2 : ℝ)) B0 σe x) := by
    intro x hx
    rw [SXtrunc_eq_of_not_mem c K q (Real.sqrt (ω2 : ℝ)) B0 σe x hx]
    exact normBound_concrete c K q (Real.sqrt (ω2 : ℝ)) B0 σe x hx
  have hdecR := U12A8.decoderSpec_of_clauses c K q (concreteLatIface c K q d m ω2 (by linarith))
    dec (CycC.nu c) (Real.sqrt (ω2 : ℝ)) γ0 (U12A2.nu_pos c) hγν hdec
  have hα' : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * U12A8.nn c K : ℕ) : ℝ)) := by
    rwa [U12A8.nn_eq c K]
  have hres := U12A8.core_rho (U12A8.mu c K q d m laws_s laws_e) (U12A8.nn c K) (d + m) d m rfl
    (by omega) (U12A8.nn_pos c K) (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card)
    η γ0 (CycC.nu c) (U12L12.tauC c) (q : ℝ) (Real.sqrt (ω2 : ℝ)) σe α B0 p0
    (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹)
    (EStrunc c K laws_s laws_e (Real.sqrt (ω2 : ℝ)) B0 σe)
    hη hγ (U12A2.nu_pos c) (tauC_pos c) hq hω1 hσ hB hσα hα'
    (SXtrunc c K q (Real.sqrt (ω2 : ℝ)) B0 σe)
    (U12A8.nrmOf c K q (Real.sqrt (ω2 : ℝ)))
    (fun x => (concreteLatIface c K q d m ω2 (by linarith)).ndmin x.1)
    (U12A8.InList c K q (concreteLatIface c K q d m ω2 (by linarith)) dec)
    hES hS _ rfl hI2 hC5 (U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe) hp0 hnorm hdecR
  obtain ⟨ρ, r, hr, h1, h2, hfail⟩ := hres
  refine ⟨ρ, r, hr, h1, h2, hfail.trans_eq ?_⟩
  congr 1
  rw [U12A8.nn_eq c K]

/-- **Theorem 10 (a) for `4 ∣ c` (`J = 1`)**: same setting as `theorem10a_final`, with any decoder
satisfying `U12A8.Thm1114aSpec` at `v_1 = 2 / ν_c` and `J = 1`. -/
theorem theorem10a_4dvd_final (hc : 3 ≤ c) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec)
    (dec : ∀ A, (Fin m → 𝓞 K) → ℝ →
      U12A8.DecOut ((concreteLatIface c K q d m ω2 (by linarith)).LatA A))
    (hdec : U12A8.Thm1114aSpec K q (concreteLatIface c K q d m ω2 (by linarith))
      (Real.sqrt (ω2 : ℝ)) (2 / CycC.nu c) 1 dec)
    (η γ0 σs σe α B0 p0 : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hq : 2 ≤ (q : ℝ))
    (hσs : 0 ≤ σs) (hσ : 0 < σe) (hB : 0 < B0) (hγν : 2 < γ0 * CycC.nu c)
    (hωσ : Real.sqrt (ω2 : ℝ) * σs ≤ σe) (hσα : σe = α * q)
    (hα : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * c.totient : ℕ) : ℝ)))
    (hlarge : U12A8.LargeModulus c K q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)))
    (hsmom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_s i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hemom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_e i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_e i j ≤ σe ^ 2)
    (hp0 : U12A8.mu c K q d m laws_s laws_e
      (U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe) ≤ ENNReal.ofReal p0) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ∧
      U12A8.mu c K q d m laws_s laws_e
        {x | ¬ ∃ L, dec x.1 (U12A8.uOf c K q x) ρ = U12A8.DecOut.list L ∧
          (concreteLatIface c K q d m ω2 (by linarith)).pt x.1 (U12A8.pointOf c K q x) ∈ L ∧
          (L.length : ℝ) ≤ (1 + 2 / (2 / CycC.nu c)) ^ (1 - 1)} ≤
        ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card : ℕ)) *
          (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * c.totient)) +
        ENNReal.ofReal (Real.exp (-(η ^ 2 * (((d + m) * c.totient : ℕ) : ℝ) / B0 ^ 4))) +
        ENNReal.ofReal p0 := by
  have hω1 : (1 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := by
    have : (1 : ℝ) ≤ (ω2 : ℝ) := by exact_mod_cast hω2
    simpa using Real.sqrt_le_sqrt this
  have hω0 : (0 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := Real.sqrt_nonneg _
  have hν : 0 < CycC.nu c := U12A2.nu_pos c
  obtain ⟨hI2, hS⟩ :=
    ringTransfer_mu c K q hc hd hm laws_s laws_e ω2 hω2 hlarge η hη hP hRM hcan
  have hES := EStrunc_le c K laws_s laws_e (Real.sqrt (ω2 : ℝ)) σs σe B0 hω0 hσs hωσ hsmom hemom
  have ht_nn : 0 ≤ η / Real.sqrt 2 * (((d + m) * U12A8.nn c K : ℕ) : ℝ) * σe ^ 2 := by positivity
  have hC5 := oneSidedTail_trunc_mu c K q laws_s laws_e (Real.sqrt (ω2 : ℝ)) B0 σe
    (η / Real.sqrt 2 * (((d + m) * U12A8.nn c K : ℕ) : ℝ) * σe ^ 2) hB hσ ht_nn
  have hnorm : ∀ x : U12A8.Omega c K q d m,
      x ∉ U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe →
        U12A8.nrmOf c K q (Real.sqrt (ω2 : ℝ)) x ≤
          U12L12.tauC c * Real.sqrt (SXtrunc c K q (Real.sqrt (ω2 : ℝ)) B0 σe x) := by
    intro x hx
    rw [SXtrunc_eq_of_not_mem c K q (Real.sqrt (ω2 : ℝ)) B0 σe x hx]
    exact normBound_concrete c K q (Real.sqrt (ω2 : ℝ)) B0 σe x hx
  have hω2_pos : (0 : ℚ) < ω2 := by linarith
  let inList : ℝ → U12A8.Omega c K q d m → Prop := fun ρ x =>
    ∃ L, dec x.1 (U12A8.uOf c K q x) ρ = U12A8.DecOut.list L ∧
      (concreteLatIface c K q d m ω2 hω2_pos).pt x.1 (U12A8.pointOf c K q x) ∈ L ∧
      (L.length : ℝ) ≤ (1 + 2 / (2 / CycC.nu c)) ^ (1 - 1)
  have hdecR : U12A8.DecoderSpecR γ0 (U12A8.nrmOf c K q (Real.sqrt (ω2 : ℝ)))
      (fun x : U12A8.Omega c K q d m =>
        (concreteLatIface c K q d m ω2 hω2_pos).ndmin x.1)
      inList := by
    intro ρ r hr x h1 h2
    have hρ : 0 ≤ ρ := (U12A8.nrmOf_nonneg c K q (Real.sqrt (ω2 : ℝ)) x).trans h2
    have h3 : (2 / CycC.nu c) * ρ < (concreteLatIface c K q d m ω2 hω2_pos).ndmin x.1 := by
      refine lt_of_le_of_lt ?_ h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hν]
      nlinarith
    obtain ⟨hi, -, hiii⟩ := hdec x.1 (U12A8.uOf c K q x) ρ r hr
    obtain ⟨L, hL, hlen⟩ := hiii h3
    refine ⟨L, hL, ?_, hlen⟩
    exact hi L hL (U12A8.pointOf c K q x) (by simpa [U12A8.pointOf, U12A8.nrmOf] using h2)
  have hα' : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * U12A8.nn c K : ℕ) : ℝ)) := by
    rwa [U12A8.nn_eq c K]
  have hres := U12A8.core_rho (U12A8.mu c K q d m laws_s laws_e) (U12A8.nn c K) (d + m) d m rfl
    (by omega) (U12A8.nn_pos c K) (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card)
    η γ0 (CycC.nu c) (U12L12.tauC c) (q : ℝ) (Real.sqrt (ω2 : ℝ)) σe α B0 p0
    (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹)
    (EStrunc c K laws_s laws_e (Real.sqrt (ω2 : ℝ)) B0 σe)
    hη hγ hν (tauC_pos c) hq hω1 hσ hB hσα hα'
    (SXtrunc c K q (Real.sqrt (ω2 : ℝ)) B0 σe)
    (U12A8.nrmOf c K q (Real.sqrt (ω2 : ℝ)))
    (fun x => (concreteLatIface c K q d m ω2 hω2_pos).ndmin x.1) inList
    hES hS _ rfl hI2 hC5 (U12A8.E3of c K q (Real.sqrt (ω2 : ℝ)) B0 σe) hp0 hnorm hdecR
  obtain ⟨ρ, r, hr, h1, h2, hfail⟩ := hres
  refine ⟨ρ, r, hr, h1, h2, hfail.trans_eq ?_⟩
  congr 1
  rw [U12A8.nn_eq c K]

/-- **Theorem 10 (c)** over `R = 𝓞 K` for prime modulus `q` and rounded samples
`e = e' + χ(A s + e')`: discharges `RTP127`, `NormBound1P`, `CycC.nu c ≤ 1`, `WindowUniformP`,
and `SumsqTailP` from `PoissonFacts`, `ReverseMinkowski`, and `CanonSpec`. -/
theorem theorem10c_final (hc : 3 ≤ c) (hq : q.Prime) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec)
    (dec : ∀ A, (Fin m → 𝓞 K) → ℝ →
      U12A8.DecOut ((concreteLatIface c K q d m ω2 (by linarith)).LatA A))
    (hdec : U12A8.DecoderClauses K q (concreteLatIface c K q d m ω2 (by linarith))
      (CycC.nu c) (Real.sqrt (ω2 : ℝ)) dec)
    (χ : ZMod q → ℤ)
    (η γ0 σs σe α B0 : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hσs : 0 ≤ σs) (hσ : 0 < σe) (hB : 0 < B0)
    (hγν : 2 < γ0 * CycC.nu c) (hωσ : Real.sqrt (ω2 : ℝ) * σs ≤ σe) (hσα : σe = α * q)
    (hα : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * c.totient : ℕ) : ℝ)))
    (hlarge : U12A8.LargeModulus c K q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)))
    (hs : ∀ i j, laws_s i j {x : ℤ | B0 * σs < |((x : ℤ) : ℝ)|} = 0)
    (hsb : B0 * σs ≤ (CycC.nu c / U12L12.tauC c) * Real.sqrt ((q : ℝ) / c.totient))
    (hsmom : ∀ i j, ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hr1 : ∀ i j, ∫ v : ℤ × ZMod q, (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2
      ∂((laws_e i j).prod (U12A8.uq q)) ≤ σe ^ 2)
    (hr2 : ∀ i j, laws_e i j {x : ℤ | ∃ y : ZMod q, B0 * σe < |(((x + χ y : ℤ)) : ℝ)|} = 0) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ∧
      U12A8.mu c K q d m laws_s laws_e
        (U12A8.FailC c K q χ (concreteLatIface c K q d m ω2 (by linarith)) dec ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card : ℕ)) *
          (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * c.totient)) +
        ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * (((d + m) * c.totient : ℕ) : ℝ) / (2 * B0 ^ 4)))) +
        U12A8.mu c K q d m laws_s laws_e (U12A8.Zero0 c K q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hω1 : (1 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := by
    have : (1 : ℝ) ≤ (ω2 : ℝ) := by exact_mod_cast hω2
    simpa using Real.sqrt_le_sqrt this
  obtain ⟨hI2, hS⟩ :=
    ringTransfer_mu c K q hc hd hm laws_s laws_e ω2 hω2 hlarge η hη hP hRM hcan
  have hα' : α ≤ CycC.nu c * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
      ((2 : ℝ) ^ η * γ0 * U12L12.tauC c * Real.sqrt (((d + m) * U12A8.nn c K : ℕ) : ℝ)) := by
    rwa [U12A8.nn_eq c K]
  have hsb' : B0 * σs ≤ (CycC.nu c / U12L12.tauC c) * Real.sqrt ((q : ℝ) / U12A8.nn c K) := by
    rwa [U12A8.nn_eq c K]
  have hres := U12A8.theorem10c_lean c K q hc hq laws_s laws_e
    (concreteLatIface c K q d m ω2 (by linarith)) dec χ (d + m) rfl (by omega)
    (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card)
    η γ0 (CycC.nu c) (U12L12.tauC c) (Real.sqrt (ω2 : ℝ)) σs σe α B0
    (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹)
    hη hγ (U12A2.nu_pos c) (nu_le_one_of_canon c hc hcan) (tauC_pos c) hω1
    hσs hσ hB hγν hωσ hσα hα' hlarge hS hI2 (normBound1_concrete c K)
    hs hsb' hsmom hr1 hr2 (windowUniform_concrete c hc K q) sumsqTail_concrete hdec
  obtain ⟨ρ, r, hr, h1, h2, hfail⟩ := hres
  refine ⟨ρ, r, hr, h1, h2, hfail.trans_eq ?_⟩
  congr 1
  rw [U12A8.nn_eq c K]

end Theorem10

section PartB_Theorem18

/-- Concrete instantiation of `U12Y5.Thm1011Args p` at a prime conductor `p ≥ 5` with the proved
statements `theorem10a_final`, `U12Y5.w_le_one`, `theorem10c_final`, `U12Y5.constants_p`,
`U12Y2.norm_uOf` / `U12Y2.sq_len`, `U12Y2.theorem11b`, `U12Y2.theorem11c`, and the oracle cost
bound `U12Y5.theorem18_cost`. -/
noncomputable def thm1011Args_p (p : ℕ) [NeZero p] [Fact p.Prime] (_h5 : 5 ≤ p) :
    U12Y5.Thm1011Args p where
  th10a O T :=
    (∀ (α : Type) (hT : ∀ β r r', r ≤ r' → T r β ≤ T r' β) (x : U12Y5.FiltInst p)
        (a b : ℕ) (f : U12Y5.FiltAns → α) (β r0 : ℕ),
      x.bits ≤ β → x.r ≤ r0 →
        ((U12Y5.oneQuery x a b f).trace (U12Y5.oracleOf O)).own +
          ((U12Y5.oneQuery x a b f).trace (U12Y5.oracleOf O)).osteps ≤ (a + b) + T r0 β) ∧
    (∀ (q : ℕ) [NeZero q] (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m) (ω2 : ℚ) (hω2 : 1 ≤ ω2)
        (laws_s : Fin d → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        (laws_e : Fin m → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
        (dec : ∀ A, (Fin m → 𝓞 (Targets.Kc p)) → ℝ →
          U12A8.DecOut ((concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)).LatA A)),
      U12A8.DecoderClauses (Targets.Kc p) q
        (concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)) (CycC.nu p)
        (Real.sqrt (ω2 : ℝ)) dec →
      ∀ (η γ0 σs σe α B0 p0 : ℝ),
        0 < η → 0 < γ0 → 2 ≤ (q : ℝ) → 0 ≤ σs → 0 < σe → 0 < B0 → 2 < γ0 * CycC.nu p →
        Real.sqrt (ω2 : ℝ) * σs ≤ σe → σe = α * q →
        α ≤ CycC.nu p * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
          ((2 : ℝ) ^ η * γ0 * U12L12.tauC p * Real.sqrt (((d + m) * p.totient : ℕ) : ℝ)) →
        U12A8.LargeModulus p (Targets.Kc p) q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)) →
        (∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_s i j) ∧
          ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2) →
        (∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_e i j) ∧
          ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_e i j ≤ σe ^ 2) →
        U12A8.mu p (Targets.Kc p) q d m laws_s laws_e
          (U12A8.E3of p (Targets.Kc p) q (Real.sqrt (ω2 : ℝ)) B0 σe) ≤ ENNReal.ofReal p0 →
        ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
          Real.exp (-η / 3) * (CycC.nu p * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ≤ γ0 * ρ ∧
          γ0 * ρ ≤ Real.exp (-η / 4) * (CycC.nu p * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ∧
          U12A8.mu p (Targets.Kc p) q d m laws_s laws_e
            (U12A8.Fail p (Targets.Kc p) q
              (concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)) dec ρ) ≤
            ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card : ℕ)) *
              (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * p.totient)) +
            ENNReal.ofReal (Real.exp (-(η ^ 2 * (((d + m) * p.totient : ℕ) : ℝ) / B0 ^ 4))) +
            ENNReal.ofReal p0)
  th10b _ _ := ∀ q : ℕ, q.Prime → ((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card ≤ 1
  th10c _ _ :=
    ∀ (q : ℕ) [NeZero q] (_hq : q.Prime) (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m)
        (ω2 : ℚ) (hω2 : 1 ≤ ω2)
        (laws_s : Fin d → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        (laws_e : Fin m → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
        (dec : ∀ A, (Fin m → 𝓞 (Targets.Kc p)) → ℝ →
          U12A8.DecOut ((concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)).LatA A)),
      U12A8.DecoderClauses (Targets.Kc p) q
        (concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)) (CycC.nu p)
        (Real.sqrt (ω2 : ℝ)) dec →
      ∀ (χ : ZMod q → ℤ) (η γ0 σs σe α B0 : ℝ),
        0 < η → 0 < γ0 → 0 ≤ σs → 0 < σe → 0 < B0 → 2 < γ0 * CycC.nu p →
        Real.sqrt (ω2 : ℝ) * σs ≤ σe → σe = α * q →
        α ≤ CycC.nu p * (q : ℝ) ^ (-(d : ℝ) / ((d + m : ℕ) : ℝ)) /
          ((2 : ℝ) ^ η * γ0 * U12L12.tauC p * Real.sqrt (((d + m) * p.totient : ℕ) : ℝ)) →
        U12A8.LargeModulus p (Targets.Kc p) q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)) →
        (∀ i j, laws_s i j {x : ℤ | B0 * σs < |((x : ℤ) : ℝ)|} = 0) →
        B0 * σs ≤ (CycC.nu p / U12L12.tauC p) * Real.sqrt ((q : ℝ) / p.totient) →
        (∀ i j, ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2) →
        (∀ i j, ∫ v : ℤ × ZMod q, (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2
          ∂((laws_e i j).prod (U12A8.uq q)) ≤ σe ^ 2) →
        (∀ i j, laws_e i j {x : ℤ | ∃ y : ZMod q, B0 * σe < |(((x + χ y : ℤ)) : ℝ)|} = 0) →
        ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
          Real.exp (-η / 3) * (CycC.nu p * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ≤ γ0 * ρ ∧
          γ0 * ρ ≤ Real.exp (-η / 4) * (CycC.nu p * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ∧
          U12A8.mu p (Targets.Kc p) q d m laws_s laws_e
            (U12A8.FailC p (Targets.Kc p) q χ
              (concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith)) dec ρ) ≤
            ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card : ℕ)) *
              (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * p.totient)) +
            ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * (((d + m) * p.totient : ℕ) : ℝ) / (2 * B0 ^ 4)))) +
            U12A8.mu p (Targets.Kc p) q d m laws_s laws_e (U12A8.Zero0 p (Targets.Kc p) q)
  th10d _ _ := U12Y5.ConstantsP p
  th11a _ _ :=
    ∀ z : (U12Y2.Rsq (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p))).Λ,
      ((Algebra.norm ℚ (U12Y2.uOf (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) z) : ℚ) : ℝ) =
        ∏ σ : Targets.Kc p →ₐ[ℚ] ℂ,
          U12Y2.Dw (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) z σ ∧
      (((U12Y2.Rsq (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p))).B z z : ℚ) : ℝ) =
        (1 / (Nat.totient p : ℝ)) * ∑ σ : Targets.Kc p →ₐ[ℚ] ℂ,
          U12Y2.Dw (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) z σ
  th11b O T :=
    (∀ (x : U12Y5.FiltInst p) (β : ℕ), x.bits ≤ β →
      IsCanonChain x.toEuc (O x).1 ∧ (O x).2 ≤ T x.r β) ∧
    (∀ (CF : U12A1.FiltOracle), IsCanonFilt CF → ∀ {L : EucLat} (M : ModLat L p 2),
      (U12Y2.rank2Out CF L = none ↔ SemistableQ L ⊥ ⊤) ∧
      (SemistableQ L ⊥ ⊤ → ∀ W, U12Y2.Line M W → nd L ⊤ ≤ nd L W) ∧
      (∀ Lx, U12Y2.rank2Out CF L = some Lx → U12Y2.Line M Lx ∧ nd L Lx < nd L ⊤ ∧
        (∀ W, U12Y2.Line M W → nd L W < nd L ⊤ → W = Lx) ∧
        (∀ W, U12Y2.Line M W → nd L W < nd L ⊤ ^ 2 / nd L Lx → W ≤ Lx) ∧
        (∀ z : L.Λ, z ≠ 0 → nd L (U12Y2.Rz M z) < nd L ⊤ ^ 2 / nd L Lx → z ∈ Lx)))
  th11c _ _ :=
    ∀ (CF : U12A1.FiltOracle), IsCanonFilt CF → ∀ {q : ℕ} (hq : 0 < q)
      (h : ↥(U12L19.Rd p p (IsCyclotomicExtension.zeta p ℚ (Targets.Kc p))))
      (z : (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h).Λ), z ≠ 0 →
      ((((Algebra.norm ℚ (U12Y2.uOf (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p))
          (U12Y2.zv (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h z)) : ℚ) : ℝ)) ^
          (1 / (Nat.totient p : ℝ)) < q ∨
        (CycC.nu p ≤ 1 ∧
          Real.sqrt (((U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h).B z z : ℚ) : ℝ) <
            CycC.nu p * (q : ℝ) ^ (1 / (2 : ℝ)))) →
      nd (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h) ⊤ =
        CycC.nu p * (q : ℝ) ^ (1 / (2 : ℝ)) ∧
      detSq (U12Y2.Rsq (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)))
          (U12Y2.Rz (U12Y2.Msq (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)))
            (U12Y2.zv (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h z)) =
        ((Algebra.norm ℚ (U12Y2.uOf (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p))
          (U12Y2.zv (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h z)) : ℚ) : ℝ) *
          CycC.nu p ^ (2 * Nat.totient p) ∧
      nd (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h)
          (U12Y2.Rz (U12Y2.ntruMod (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) hq h) z) <
        nd (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h) ⊤ ∧
      ∃ Lx, U12Y2.rank2Out CF (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h) = some Lx ∧
        U12Y2.Line (U12Y2.ntruMod (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) hq h) Lx ∧ z ∈ Lx ∧
        nd (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h) Lx <
          nd (U12Y2.ntruLat (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) q h) ⊤

/-- **Theorem 18 (final assembly)** for a prime conductor `p ≥ 5`: discharges `U12Y5.Thm1011Args`
with the proved theorems `theorem10a_final`, `theorem10c_final`, `U12Y2.theorem11b`,
`U12Y2.theorem11c`, and `U12Y5.constants_p`, leaving only the filtration oracle with its
specification and the five named statements of `U12A1_Hyp`. -/
theorem theorem18_final (p : ℕ) [NeZero p] [Fact p.Prime] (h5 : 5 ≤ p)
    (O : U12Y5.FiltOracle p) (T : ℕ → ℕ → ℕ) (hO : O.Spec T)
    (hP : PoissonFacts) (hRM : ReverseMinkowski)
    (h112 : Cor112) (h105 : Lemma105) (hcan : CanonSpec) :
    U12Y5.Thm1011 p (thm1011Args_p p h5) O T ∧ ¬ 4 ∣ p ∧ U12Y5.ConstantsP p := by
  have hp3 : 3 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hU : U12Y2.CanonUnique := (canonSpec_frag hcan).2.2.2
  have h112s : U12Y2.Cor112aSemi := (cor112_frag h112).2
  have h105i : U12Y2.L105Idx := lemma105_frag h105
  refine U12Y5.theorem18_transfer p h5 (thm1011Args_p p h5) ?_ O T hO
  intro O' T' hO'
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro α hT x a b f β r0 hx hr
    exact U12Y5.theorem18_cost hO' hT x a b f β r0 hx hr
  · intro q _ d m hd hm ω2 hω2 laws_s laws_e _ _ dec hdec η γ0 σs σe α B0 p0
      hη hγ hq hσs hσ hB hγν hωσ hσα hα hlarge hsmom hemom hp0
    exact theorem10a_final p (Targets.Kc p) q hp3 hd hm ω2 hω2 laws_s laws_e hP hRM hcan dec hdec
      η γ0 σs σe α B0 p0 hη hγ hq hσs hσ hB hγν hωσ hσα hα hlarge hsmom hemom hp0
  · intro q hq
    exact U12Y5.w_le_one q p hq
  · intro q _ hq d m hd hm ω2 hω2 laws_s laws_e _ _ dec hdec χ η γ0 σs σe α B0
      hη hγ hσs hσ hB hγν hωσ hσα hα hlarge hs hsb hsmom hr1 hr2
    exact theorem10c_final p (Targets.Kc p) q hp3 hq hd hm ω2 hω2 laws_s laws_e hP hRM hcan dec hdec
      χ η γ0 σs σe α B0 hη hγ hσs hσ hB hγν hωσ hσα hα hlarge hs hsb hsmom hr1 hr2
  · exact U12Y5.constants_p p h5
  · intro z
    exact ⟨U12Y2.norm_uOf (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) z,
      U12Y2.sq_len (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) z⟩
  · intro x β hβ
    exact hO' x β hβ
  · intro CF hCF L M
    exact U12Y2.theorem11b hU h112s h105i hCF M hp0
  · intro CF hCF q hq h z hz hcond
    exact U12Y2.theorem11c (IsCyclotomicExtension.zeta_spec p ℚ (Targets.Kc p)) hU h112s h105i
      hCF hq h z hz hcond

end PartB_Theorem18

end U12A9
