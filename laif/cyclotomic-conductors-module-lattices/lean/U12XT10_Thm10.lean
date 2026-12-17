import Mathlib
import U12XT10_Num
import U12XT10_Unif
import U12XT10_Main
import U12XT10_Ring
import U12XT10_Final

/-!
# Theorem 10 (a) to (c) over `Z[ζ_c]`

Results of [1] enter as named hypotheses (`def ... : Prop`); everything specific to the ring `Z[ζ_c]` is proved.
-/

namespace U12XT10

open MeasureTheory

section Cited

variable {Ω : Type*} [MeasurableSpace Ω]

/-- [1, Proposition 12.7], ring-transfer form: the probability over the uniform matrix `A` that the first minimum
of the lattice `Λ_A^ω` is at most `e^{-η/5} ν_c λ_q` is at most `(3/2)^k (2 S + 1) e^{-η n / 5}`, where `S` is the sum
of `Nm(a)^{-1}` over the ideals `a` of `R` dividing `q`. -/
def RingTransferProp127 (μ : Measure Ω) (E1 : Set Ω) (k n : ℕ) (η S : ℝ) : Prop :=
  μ E1 ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-η / 5 * n))

/-- The one-sided tail inequality for sums of independent bounded variables, in the form used for the truncated
squared coefficients: `P(S - E S ≥ t) ≤ exp(-2 t² / ∑ b_j²)`, here with `kn` summands of range `b`. -/
def OneSidedTail (μ : Measure Ω) (SX : Ω → ℝ) (ES t b : ℝ) (kn : ℕ) : Prop :=
  μ {ω' | t ≤ SX ω' - ES} ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / ((kn : ℝ) * b ^ 2))))

/-- The coefficients of the secret and the error are bounded by `B0 σ_e` except with probability `p0`. -/
def CoefficientBound (μ : Measure Ω) (E3 : Set Ω) (p0 : ℝ) : Prop := μ E3 ≤ ENNReal.ofReal p0

/-- The decoder of [1, Corollary 12.2, Theorem 11.14]: if the first minimum of the lattice exceeds `γ0 ϱ`, it returns
the list of all lattice points within distance `ϱ` of the target, so a solution of norm at most `ϱ` is in the list. -/
def DecoderSpec {Ω : Type*} (γ0 : ℝ) (nrm ndmin : Ω → ℝ) (inList : Ω → Prop) : Prop :=
  ∀ ρ : ℝ, ∀ r : ℚ, ρ ^ 2 = r → ∀ ω', γ0 * ρ < ndmin ω' → nrm ω' ≤ ρ → inList ω'

end Cited

/-- **Theorem 10 (a)** over `Z[ζ_c]`: with the numbers `ν = ν_c`, `τ = τ_c` of the conductor `c`, `n = φ(c)`, the radius
`ϱ` with `ϱ²` rational lies in `[e^{-η/3} ν_c λ_q / γ0, e^{-η/4} ν_c λ_q / γ0]`, and, under the small ratio condition
`α_e ≤ ν_c q^{-d/k} / (2^η γ0 τ_c (kn)^{1/2})`, the probability that the list does not contain the sample is at most
`7 e^{2w} (3/2)^k ln(2q) e^{-η n/5} + exp(-η² kn / B0⁴) + p0`. -/
theorem theorem10_a {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n k d m : ℕ) (hk : k = d + m) (hkpos : 0 < k) (hn : 0 < n) (w : ℕ)
    (η γ0 ν τ q ω σe α B0 p0 S ES : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hτ : 0 < τ) (hq : 2 ≤ q) (hω : 1 ≤ ω)
    (hσ : 0 < σe) (hB : 0 < B0)
    (hσα : σe = α * q)
    (hα : α ≤ ν * q ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)))
    (SX nrm ndmin : Ω → ℝ) (inList : Ω → Prop) (E3 : Set Ω)
    (hES : ES ≤ ((k * n : ℕ) : ℝ) * σe ^ 2)
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    (hI2 : RingTransferProp127 μ {ω' | ndmin ω' ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)} k n η S)
    (hC5 : OneSidedTail μ SX ES (η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2) (B0 ^ 2 * σe ^ 2) (k * n))
    (hE3 : CoefficientBound μ E3 p0)
    (hnorm : ∀ ω', ω' ∉ E3 → nrm ω' ≤ τ * Real.sqrt (SX ω'))
    (hdec : DecoderSpec γ0 nrm ndmin inList) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      μ {ω' | ¬ inList ω'} ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n))
        + ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / B0 ^ 4))) + ENNReal.ofReal p0 :=
  thm10a_core μ n k d m hk hkpos hn w η γ0 ν τ q ω σe α B0 p0 S ES hη hγ hν hτ hq hω hσ hB hσα hα
    SX nrm ndmin inList hES hS hI2 hC5 E3 hE3 hnorm hdec

/-- **Theorem 10 (b)**: the probability that the square block `A1` is invertible is at least
`e^{-4w} / (2 (ln 2q)^{1/2})` (Lemma 13(b)), and a failure of the full recovery has probability at most
`1 - e^{-4w} / (2 (ln 2q)^{1/2}) + β`, where `β` bounds the probability of a failure with `A1` invertible (which is
part (a) for the transformed instance, see `nf_instance`, `nfEquiv`). -/
theorem theorem10_b {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Inv Fail : Set Ω) (hInv : MeasurableSet Inv)
    (w ℓ d : ℕ) (q β : ℝ) (hq : 2 ≤ q) (hℓ : (ℓ:ℝ) ≤ Real.log (2 * q))
    (x : Fin w → ℝ) (g : Fin w → ℕ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1 / 2)
    (hg : ∀ j, (g j : ℝ) * x j ≤ 1)
    (Q : ℕ → ℝ) (N : ℕ → ℕ) (hQ : ∀ i ∈ Finset.Icc 1 ℓ, 2 ≤ Q i)
    (hN : ∀ i ∈ Finset.Icc 1 ℓ, 2 * (N i : ℝ) * i ≤ Q i - 1)
    -- the product formula for the invertibility probability, from the decomposition of `qR` into prime
    -- ideals, the Chinese remainder theorem and the count of invertible matrices over a finite field
    (hprod : ENNReal.ofReal ((∏ j : Fin w, (∏ l ∈ Finset.range d, (1 - x j ^ (l + 1))) ^ g j) *
      ∏ i ∈ Finset.Icc 1 ℓ, (∏ l ∈ Finset.range d, (1 - ((Q i)⁻¹) ^ (l + 1))) ^ N i) ≤ μ Inv)
    (hcond : μ (Inv ∩ Fail) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q)))) ≤ μ Inv ∧
    μ Fail ≤ ENNReal.ofReal (1 - Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q)))) + ENNReal.ofReal β := by
  have hb := thm10b_inv_bound w ℓ d q hq hℓ x g hx0 hx1 hg Q N hQ hN
  have h1 : ENNReal.ofReal (Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q)))) ≤ μ Inv :=
    (ENNReal.ofReal_le_ofReal hb).trans hprod
  refine ⟨h1, ?_⟩
  have hle1 : Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q))) ≤ 1 := by
    have := (h1.trans prob_le_one)
    rwa [ENNReal.ofReal_le_one] at this
  have hnn : 0 ≤ Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q))) := by positivity
  have hc : μ Invᶜ ≤ ENNReal.ofReal (1 - Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q)))) := by
    rw [prob_compl_eq_one_sub hInv, ENNReal.ofReal_sub _ hnn, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h1 _
  calc μ Fail ≤ μ Invᶜ + μ (Inv ∩ Fail) := by
        refine (measure_mono (fun ω hω => ?_)).trans (measure_union_le _ _)
        by_cases h : ω ∈ Inv
        · exact Or.inr ⟨h, hω⟩
        · exact Or.inl h
    _ ≤ _ := by gcongr

/-- **Theorem 10 (b), second bound**: for a prime `q` not dividing the conductor the probability is at least `1/2`. -/
theorem theorem10_b_half (Q : ℝ) (N d : ℕ) (hQ : 2 ≤ Q) (hN : 2 * (N:ℝ) ≤ Q - 1) :
    1 / 2 ≤ (∏ l ∈ Finset.range d, (1 - (Q⁻¹) ^ (l + 1))) ^ N :=
  thm10b_inv_half Q N d hQ hN


open NumberField in
/-- **Theorem 10 (c)**: for a prime `q`, a secret entry `s ≠ 0` with `‖s‖ ≤ ν_c √q`, in an ideal `a ⊇ qR` containing `s`:
`Nm(a) ≤ q^{n/2}` and `nd(a) = ν_c Nm(a)^{1/n} ≤ ν_c q^{1/2}`; and, in the polynomial model `R_q = F_q[x]/(f)`, `f(0) ≠ 0`,
of a monic divisor `g` with `Nm(a) = q^{deg g} ≤ q^{n/2}` the coefficient vector of the lower half window is uniform. -/
theorem theorem10_c {K : Type*} [Field K] [NumberField K] {F : Type*} [Field F]
    (a : Ideal (𝓞 K)) (s : 𝓞 K) (hs : s ≠ 0) (hsa : s ∈ a) (nrm ν q : ℝ) (hnrm : 0 ≤ nrm)
    (h : nrm ^ 2 = (∑ φ : K →+* ℂ, ‖φ s‖ ^ 2) / Fintype.card (K →+* ℂ))
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hq : 0 ≤ q) (hxq : nrm ≤ ν * Real.sqrt q)
    (f g : Polynomial F) (n qn : ℕ) (hqn : 2 ≤ qn) (hn : Even n) (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f)
    (hgm : g.Monic) (hdeg : g.natDegree ≤ n) (hNm : qn ^ g.natDegree ≤ qn ^ (n / 2)) :
    ((Ideal.absNorm a : ℝ) ≤ Real.sqrt q ^ Fintype.card (K →+* ℂ) ∧
      ν * (Ideal.absNorm a : ℝ) ^ (1 / (Fintype.card (K →+* ℂ) : ℝ)) ≤ ν * Real.sqrt q) ∧
    ∃ κ : ℕ, g.natDegree + κ = n ∧ n / 2 ≤ κ ∧ n - κ ≤ n / 2 ∧ ∃ hh : n / 2 ≤ κ,
      (∀ t t' : Fin (n / 2) → F,
        Nat.card {p : mult g κ //
          (LinearMap.funLeft F F (Fin.castLE hh) ∘ₗ (botWin κ).domRestrict (mult g κ)) p = t} =
        Nat.card {p : mult g κ //
          (LinearMap.funLeft F F (Fin.castLE hh) ∘ₗ (botWin κ).domRestrict (mult g κ)) p = t'}) :=
  ⟨thm10c_ii a s hs hsa nrm ν q hnrm h hν hν1 hq hxq,
    thm10c_windows f g n qn hqn hn hf0 hgf hgm hdeg hNm⟩

end U12XT10
