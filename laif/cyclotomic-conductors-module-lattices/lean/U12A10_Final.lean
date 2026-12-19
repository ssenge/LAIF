import Mathlib
import U12A9_Final
import U12A10_Decode

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Theorems 10(a), 10(c), and 18 for the explicit one-query decoder

Instantiates the failure probability bounds of `U12A9.theorem10a_final`,
`U12A9.theorem10c_final`, and `U12A9.theorem18_final` with the explicit one-query decoder
`explicitDec` over `R = 𝓞 K` obtained from `U12A6.decode1` and a canonical filtration oracle `CF`.
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers MeasureTheory

namespace U12A10

section Theorem10Explicit

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q]

/-- **Theorem 10 (a)** for the explicit one-query decoder `explicitDec` over `R = 𝓞 K`:
under `c ≥ 3`, `d, m ≥ 1`, rational weight `ω2 ≥ 1`, a canonical filtration oracle `CF`,
the named lattice filtration properties, `γ0 ν_c > 2`, the small-ratio condition, the
large-modulus condition, and second-moment bounds on the independent integer coefficient laws,
there is a radius `ϱ` with `ϱ² ∈ ℚ` in
`[e^{-η/3} ν_c λ_q / γ0, e^{-η/4} ν_c λ_q / γ0]` such that `explicitDec CF` fails on `Λ_A^ω`
with probability at most
`7 e^{2w} (3/2)^(d+m) ln(2q) e^{-η φ(c)/5} + exp(-η² (d+m) φ(c) / B0⁴) + p0`. -/
theorem theorem10a_explicit (hc : 3 ≤ c) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (CF : U12A1.FiltOracle) (hCF : U12A1.IsCanonFilt CF)
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec)
    (h112a : U12A6.Cor112a) (h112b : U12A6.Cor112b)
    (h112c : U12A6.Cor112c) (h112p : U12A6.Cor112p)
    (hImg : U12A6.L105Img)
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
        (U12A8.Fail c K q (U12A9.concreteLatIface c K q d m ω2 (by linarith))
          (explicitDec CF c K q d m ω2 (by linarith)) ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card : ℕ)) *
          (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * c.totient)) +
        ENNReal.ofReal (Real.exp (-(η ^ 2 * (((d + m) * c.totient : ℕ) : ℝ) / B0 ^ 4))) +
        ENNReal.ofReal p0 :=
  U12A9.theorem10a_final c K q hc hd hm ω2 hω2 laws_s laws_e hP hRM hcan
    (explicitDec CF c K q d m ω2 (by linarith))
    (decoder_clauses_of_decode1 CF hCF c K q ω2 (by linarith)
      h112a h112b h112c h112p hImg (U12A9.nu_le_one_of_canon c hc hcan))
    η γ0 σs σe α B0 p0 hη hγ hq hσs hσ hB hγν hωσ hσα hα hlarge hsmom hemom hp0

/-- **Theorem 10 (c)** for the explicit one-query decoder `explicitDec` over `R = 𝓞 K` with prime
modulus `q` and rounded samples `e = e' + χ(A s + e')`: for a canonical filtration oracle `CF`,
under the named lattice filtration properties and coefficient bounds, there is a radius `ϱ` with
`ϱ² ∈ ℚ` in `[e^{-η/3} ν_c λ_q / γ0, e^{-η/4} ν_c λ_q / γ0]` such that `explicitDec CF` fails with
probability at most
`7 e^{2w} (3/2)^(d+m) ln(2q) e^{-η φ(c)/5} + 2 exp(-η² (d+m) φ(c) / (2 B0⁴)) + P(s = 0)`. -/
theorem theorem10c_explicit (hc : 3 ≤ c) (hq : q.Prime) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (CF : U12A1.FiltOracle) (hCF : U12A1.IsCanonFilt CF)
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec)
    (h112a : U12A6.Cor112a) (h112b : U12A6.Cor112b)
    (h112c : U12A6.Cor112c) (h112p : U12A6.Cor112p)
    (hImg : U12A6.L105Img)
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
        (U12A8.FailC c K q χ (U12A9.concreteLatIface c K q d m ω2 (by linarith))
          (explicitDec CF c K q d m ω2 (by linarith)) ρ) ≤
        ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card : ℕ)) *
          (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * c.totient)) +
        ENNReal.ofReal (2 * Real.exp (-(η ^ 2 * (((d + m) * c.totient : ℕ) : ℝ) / (2 * B0 ^ 4)))) +
        U12A8.mu c K q d m laws_s laws_e (U12A8.Zero0 c K q) :=
  U12A9.theorem10c_final c K q hc hq hd hm ω2 hω2 laws_s laws_e hP hRM hcan
    (explicitDec CF c K q d m ω2 (by linarith))
    (decoder_clauses_of_decode1 CF hCF c K q ω2 (by linarith)
      h112a h112b h112c h112p hImg (U12A9.nu_le_one_of_canon c hc hcan))
    χ η γ0 σs σe α B0 hη hγ hσs hσ hB hγν hωσ hσα hα hlarge hs hsb hsmom hr1 hr2

end Theorem10Explicit

section Theorem18Explicit

/-- Concrete instantiation of `U12Y5.Thm1011Args p` at a prime conductor `p ≥ 5` with the
explicit one-query decoder `explicitDec` in both `th10a` and `th10c`, together with
`U12Y5.w_le_one`, `U12Y5.constants_p`, `U12Y2.norm_uOf` and `U12Y2.sq_len`, `U12Y2.theorem11b`,
`U12Y2.theorem11c`, and the oracle cost bound `U12Y5.theorem18_cost`. -/
noncomputable def thm1011Args_explicit_p (p : ℕ) [NeZero p] [Fact p.Prime] (_h5 : 5 ≤ p) :
    U12Y5.Thm1011Args p where
  th10a O T :=
    (∀ (α : Type) (hT : ∀ β r r', r ≤ r' → T r β ≤ T r' β) (x : U12Y5.FiltInst p)
        (a b : ℕ) (f : U12Y5.FiltAns → α) (β r0 : ℕ),
      x.bits ≤ β → x.r ≤ r0 →
        ((U12Y5.oneQuery x a b f).trace (U12Y5.oracleOf O)).own +
          ((U12Y5.oneQuery x a b f).trace (U12Y5.oracleOf O)).osteps ≤ (a + b) + T r0 β) ∧
    (∀ (CF : U12A1.FiltOracle), IsCanonFilt CF →
      ∀ (q : ℕ) [NeZero q] (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m) (ω2 : ℚ) (hω2 : 1 ≤ ω2)
        (laws_s : Fin d → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        (laws_e : Fin m → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
        (η γ0 σs σe α B0 p0 : ℝ),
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
              (U12A9.concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith))
              (explicitDec CF p (Targets.Kc p) q d m ω2 (by linarith)) ρ) ≤
            ENNReal.ofReal (7 * Real.exp (2 * (((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card : ℕ)) *
              (3 / 2) ^ (d + m) * Real.log (2 * q) * Real.exp (-η / 5 * p.totient)) +
            ENNReal.ofReal (Real.exp (-(η ^ 2 * (((d + m) * p.totient : ℕ) : ℝ) / B0 ^ 4))) +
            ENNReal.ofReal p0)
  th10b _ _ := ∀ q : ℕ, q.Prime → ((q.primeFactors).filter (· ∣ Nat.lcm 2 p)).card ≤ 1
  th10c _ _ :=
    ∀ (CF : U12A1.FiltOracle), IsCanonFilt CF →
      ∀ (q : ℕ) [NeZero q] (_hq : q.Prime) (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m)
        (ω2 : ℚ) (hω2 : 1 ≤ ω2)
        (laws_s : Fin d → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        (laws_e : Fin m → Fin (U12A8.nn p (Targets.Kc p)) → Measure ℤ)
        [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
        (χ : ZMod q → ℤ) (η γ0 σs σe α B0 : ℝ),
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
              (U12A9.concreteLatIface p (Targets.Kc p) q d m ω2 (by linarith))
              (explicitDec CF p (Targets.Kc p) q d m ω2 (by linarith)) ρ) ≤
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

/-- **Theorem 18** for the explicit one-query decoder at a prime conductor `p ≥ 5`: holds for
every filtration oracle satisfying `O.Spec T` together with the five named statements of
`U12A1_Hyp`, with `th10a` and `th10c` stated directly for `explicitDec`. -/
theorem theorem18_explicit (p : ℕ) [NeZero p] [Fact p.Prime] (h5 : 5 ≤ p)
    (O : U12Y5.FiltOracle p) (T : ℕ → ℕ → ℕ) (hO : O.Spec T)
    (hP : PoissonFacts) (hRM : ReverseMinkowski)
    (h112 : Cor112) (h105 : Lemma105) (hcan : CanonSpec) :
    U12Y5.Thm1011 p (thm1011Args_explicit_p p h5) O T ∧ ¬ 4 ∣ p ∧ U12Y5.ConstantsP p := by
  have hp3 : 3 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hU : U12Y2.CanonUnique := (U12A9.canonSpec_frag hcan).2.2.2
  have h112s : U12Y2.Cor112aSemi := (U12A9.cor112_frag h112).2
  have h105i : U12Y2.L105Idx := U12A9.lemma105_frag h105
  obtain ⟨h112a, h112b, h112c, h112p⟩ := cor112_A6_of_A1 h112
  have hImg : U12A6.L105Img := l105Img_of_A1 h105
  refine U12Y5.theorem18_transfer p h5 (thm1011Args_explicit_p p h5) ?_ O T hO
  intro O' T' hO'
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro α hT x a b f β r0 hx hr
    exact U12Y5.theorem18_cost hO' hT x a b f β r0 hx hr
  · intro CF hCF q _ d m hd hm ω2 hω2 laws_s laws_e _ _ η γ0 σs σe α B0 p0
      hη hγ hq hσs hσ hB hγν hωσ hσα hα hlarge hsmom hemom hp0
    exact theorem10a_explicit p (Targets.Kc p) q hp3 hd hm ω2 hω2 laws_s laws_e CF hCF
      hP hRM hcan h112a h112b h112c h112p hImg
      η γ0 σs σe α B0 p0 hη hγ hq hσs hσ hB hγν hωσ hσα hα hlarge hsmom hemom hp0
  · intro q hq
    exact U12Y5.w_le_one q p hq
  · intro CF hCF q _ hq d m hd hm ω2 hω2 laws_s laws_e _ _ χ η γ0 σs σe α B0
      hη hγ hσs hσ hB hγν hωσ hσα hα hlarge hs hsb hsmom hr1 hr2
    exact theorem10c_explicit p (Targets.Kc p) q hp3 hq hd hm ω2 hω2 laws_s laws_e CF hCF
      hP hRM hcan h112a h112b h112c h112p hImg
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

end Theorem18Explicit

end U12A10
