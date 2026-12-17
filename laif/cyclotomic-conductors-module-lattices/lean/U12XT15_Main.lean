import Mathlib
import CycD
import U12XT15_Field
import U12XT15_Prime
import U12XT15_Chain
import U12XT15_Arith
/-! # Theorem 15 (prime conductors)

For a prime `p ≥ 5`, `n = p - 1`, `N = n/2`, `K = Q(ζ_p)`, `E = K^+`.

* `Lemma16Facts p g N'`: for the subfield `F` of `K` fixed by `⟨g^{N'}⟩` (degree `N'`), the periods
  `η_0, ..., η_{N'-1}` are a `Z`-basis of `O_F`, `|Δ_F| = p^{N'-1}`, `rd_F/N' = c_F²`, and
  `𝔭 = p O_F + Σ_i (η_i - f) O_F` is maximal with residue field `F_p`.
* `theorem15`: under the conductor-discriminant formula `CondDiscFormula` (hypothesis, source cited there)
  these facts hold for every `N' ∣ N`, the fields increase along divisibility, the ratios `(c_{F'}/c_F)²`
  lie in `[r'/p, r']`, and the statements of Theorem 3 with `m*` follow from the named hypothesis
  `PrimeConductorAlgorithm`. -/
open CycD NumberField Module IntermediateField

namespace U12XT15

section
variable (p : ℕ) [hp : Fact p.Prime]

local instance : NeZero p := ⟨hp.out.ne_zero⟩
local instance : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.out.ne_zero⟩

/-- `Q(ζ_p)`. -/
abbrev KK := CyclotomicField p ℚ

local instance isCycKK : IsCyclotomicExtension {p} ℚ (KK p) :=
  CyclotomicField.isCyclotomicExtension p ℚ

/-- The ring-theoretic facts of Lemma 16 for the subfield of `Q(ζ_p)` of degree `N'` determined by `g`. -/
def Lemma16Facts (g : (ZMod p)ˣ) (N' : ℕ) : Prop :=
  PeriodData p g (Subgroup.zpowers (g ^ N')) N' ∧
  finrank ℚ (FF p (K := KK p) (Subgroup.zpowers (g ^ N'))) = N' ∧
  LinearIndependent ℤ (bper p (K := KK p) g (Subgroup.zpowers (g ^ N')) N') ∧
  Submodule.span ℤ (Set.range (bper p (K := KK p) g (Subgroup.zpowers (g ^ N')) N')) = ⊤ ∧
  |NumberField.discr (FF p (K := KK p) (Subgroup.zpowers (g ^ N')))| = (p : ℤ) ^ (N' - 1) ∧
  NumberField.rootDiscr (FF p (K := KK p) (Subgroup.zpowers (g ^ N'))) / N' = cF2 p N' ∧
  (primeAbove p (K := KK p) g (Subgroup.zpowers (g ^ N')) N').IsMaximal ∧
  Nonempty ((𝓞 (FF p (K := KK p) (Subgroup.zpowers (g ^ N'))) ⧸
    primeAbove p (K := KK p) g (Subgroup.zpowers (g ^ N')) N') ≃+* ZMod p)


/-- Lemma 16 for the real subfields: under the conductor-discriminant formula, for a generator `g` and every
`N' ∣ (p-1)/2` all facts of `Lemma16Facts` hold. -/
theorem lemma16_facts (hI1 : CondDiscFormula) (h5 : 5 ≤ p) (g : (ZMod p)ˣ)
    (hg : ∀ u, u ∈ Subgroup.zpowers g) (N' : ℕ) (hN' : N' ∣ (p - 1) / 2) : Lemma16Facts p g N' := by
  have hd := periodData_zpowers p h5 g hg N' hN'
  have hpos : 1 ≤ N' := Nat.pos_of_dvd_of_pos hN' (by omega)
  have hfr := finrank_FF p (K := KK p) g (Subgroup.zpowers (g ^ N')) N' hd
  have hdisc : |NumberField.discr (FF p (K := KK p) (Subgroup.zpowers (g ^ N')))| = (p : ℤ) ^ (N' - 1) := by
    rw [hI1 p (FF p (K := KK p) (Subgroup.zpowers (g ^ N'))), hfr]
  obtain ⟨hli, hsp⟩ := periods_zbasis p (K := KK p) g (Subgroup.zpowers (g ^ N')) N' hd hpos hdisc
  obtain ⟨hmax, hq⟩ := prime_above_p_FF p (K := KK p) g (Subgroup.zpowers (g ^ N')) N' hsp
  exact ⟨hd, hfr, hli, hsp, hdisc,
    lemma16b_cF2 hI1 p (FF p (K := KK p) (Subgroup.zpowers (g ^ N'))) N' hfr hpos, hmax, hq⟩

/-- **Theorem 15 (prime conductors).** Let `p ≥ 5` be prime, `N = (p-1)/2`, `r = P(N)`.

1. There is a generator `g` of `(Z/pZ)^*` such that for every `N' ∣ N`: the facts of Lemma 16 hold for the
   subfield `F_{N'}` of degree `N'` (periods are a `Z`-basis of `O_F`, `|Δ_F| = p^{N'-1}`, `c_F² = cF2 p N'`,
   the prime above `p` has residue field `F_p`); the fields increase with `N'` along divisibility; and for
   `N' ∣ N''` the ratio `c²_{F_{N'}} / c²_{F_{N''}}` lies in `[(N''/N')/p, N''/N']` (Lemma 16(d)).
2. The statements (a), (b) of Theorem 3 hold for conductor `p`, rank `k`, chain parameter `r` with
   `m* = ⌈(2n)^{C(k+r)²} 2^{C(k+r)⁴}⌉` (relative to the named hypothesis `PrimeConductorAlgorithm`), the chain
   of prime quotients at most `r` exists, and `ln m* ≤ C((k+r)² ln 2n + (k+r)⁴ ln 2) + ln 2`.
3. The threshold of Find and Verify: `1/(3N) < (ln p / 2)/N`. -/
theorem theorem15 (hI1 : CondDiscFormula) (Holds : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hAlg : PrimeConductorAlgorithm Holds C) (k : ℕ) (h5 : 5 ≤ p) :
    (∃ g : (ZMod p)ˣ, (∀ u, u ∈ Subgroup.zpowers g) ∧ ∀ N' : ℕ, N' ∣ (p - 1) / 2 →
      Lemma16Facts p g N' ∧
      (∀ N'' : ℕ, N' ∣ N'' → N'' ∣ (p - 1) / 2 →
        FF p (K := KK p) (Subgroup.zpowers (g ^ N')) ≤ FF p (K := KK p) (Subgroup.zpowers (g ^ N'')) ∧
        ((N'' : ℝ) / N') / p ≤ cF2 p N' / cF2 p N'' ∧ cF2 p N' / cF2 p N'' ≤ (N'' : ℝ) / N')) ∧
    ((∃ (t : ℕ) (D : ℕ → ℕ), D 0 = 1 ∧ D t = (p - 1) / 2 ∧
      ∀ i < t, D i ∣ D (i + 1) ∧ (D (i + 1) / D i).Prime ∧ D (i + 1) / D i ≤ bigP ((p - 1) / 2)) ∧
    bigP ((p - 1) / 2) ≤ (p - 1) / 2 ∧ (p - 1) / 2 < p ∧
    Holds p k (bigP ((p - 1) / 2)) (mstar C (p - 1) k (bigP ((p - 1) / 2))) ∧
    Real.log (mstar C (p - 1) k (bigP ((p - 1) / 2)) : ℝ) ≤
      C * ((k : ℝ) + bigP ((p - 1) / 2)) ^ 2 * Real.log (2 * ((p - 1 : ℕ) : ℝ)) +
        C * ((k : ℝ) + bigP ((p - 1) / 2)) ^ 4 * Real.log 2 + Real.log 2) ∧
    1 / (3 * (((p - 1) / 2 : ℕ) : ℝ)) < (Real.log p / 2) / (((p - 1) / 2 : ℕ) : ℝ) := by
  haveI : Fact p.Prime := hp
  have hN : 1 ≤ (p - 1) / 2 := by omega
  refine ⟨?_, CycD.theorem15 Holds C hC hAlg p k hp.out h5, change10_eta p _ h5 hN⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg' : ∀ u, u ∈ Subgroup.zpowers g := fun u => hg u
  refine ⟨g, hg', fun N' hN' => ⟨lemma16_facts p hI1 h5 g hg' N' hN', fun N'' h1 h2 => ?_⟩⟩
  have hpos : 1 ≤ N' := Nat.pos_of_dvd_of_pos hN' (by omega)
  have hpos'' : 1 ≤ N'' := Nat.pos_of_dvd_of_pos h2 (by omega)
  exact ⟨FF_chain_mono p g h1, cF2_ratio_bounds p N'' N' hp.out.one_le hpos'' hpos h1⟩

end

/-- Non-vacuity of Theorem 15. The algorithmic hypothesis is satisfiable (`Holds` trivial) and not implied by
the rest (`Holds` empty fails it); the conductor-discriminant formula holds at `F = Q(ζ_p)`, where
`|Δ_K| = p^{p-2}`; for `p = 701` the chain has degrees `1, 2, 10, 50, 350` with `r = 7`; and the period
formula for the trace fails once `-1 ∉ H` (`p = 5`, `H = 1`), so the hypothesis `-1 ∈ H` of the field facts
is needed. -/
theorem theorem15_content (C : ℝ) :
    PrimeConductorAlgorithm (fun _ _ _ _ => True) C ∧ ¬ PrimeConductorAlgorithm (fun _ _ _ _ => False) C ∧
    (∀ (p : ℕ) [hp : Fact p.Prime], p ≠ 2 →
      |NumberField.discr (CyclotomicField p ℚ)| = (p : ℤ) ^ (Module.finrank ℚ (CyclotomicField p ℚ) - 1)) ∧
    ((List.range 5).map (chainDeg 350) = [1, 2, 10, 50, 350] ∧ bigP 350 = 7) ∧
    (haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
      ∃ (ζ : CyclotomicField 5 ℚ), IsPrimitiveRoot ζ 5 ∧
        Algebra.trace ℚ (CyclotomicField 5 ℚ) (ζ ^ 2) = -1 ∧ (-1 : ℚ) ≠ 5 * 1 - 1 ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := CycD.theorem15_content C
  exact ⟨h1, h2, fun p _ hp2 => condDisc_K p hp2, h3, lemma16_fails_without_minus_one⟩

end U12XT15
