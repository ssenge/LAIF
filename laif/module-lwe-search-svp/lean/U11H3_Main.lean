import U11H3_PartC
import U11H3_Moments

/-!
# Proposition 20.9(c) and (d) for slot parameter triples

`prop209cd_slot` combines
* (c): the pairs of the experiment have the law of samples with secret `0` and slot noise
  rates `ς_j = χ_j (1 + m_j)^{1/2}`, up to a factor in `[(1-ε')/(1+ε'), (1+ε')/(1-ε')]` per
  sample, when `X` is `s`-smooth with `s ≤ σ/c̄`; hence `|ln F - ln F₀| ≤ 3 m ε'` for
  `ε' ≤ 1/3`;
* (d): `E ‖Ξ‖_F²` and `E (tr Ξ)²` conditioned on an event of probability at least `1/2` are at
  most `K₀ = 38 m (n+N)²`.

The classical facts that enter are the named hypotheses `Fact23a` (Poisson summation bound
for Gaussian coset masses), `LinearImages` (smoothness of linear images) and `Fact23c`
(fourth moment of Gaussian masses).
-/

open MeasureTheory ProbabilityTheory ENNReal Real

namespace U11H3

variable {n N : ℕ} {S : Type*} [MeasurableSpace S]

/-- **Proposition 20.9(c) and (d) for slot parameter triples.** -/
theorem prop209cd_slot (hF : Fact23a) (hLI : LinearImages) (hMom : Fact23c)
    -- data of the parameter triple
    (D : SlotData n N) {σ : ℝ} (hσ : 0 < σ) {χ : Fin N → ℝ} (hχ : ∀ j, 0 < χ j)
    {b : Fin n → Vn n} (hb : LinearIndependent ℝ b) {cb : ℝ} (hc : 0 < cb)
    (hJ : ∀ p : Vn n, ‖D.J p‖ ≤ cb * ‖p‖)
    -- smoothness of `X`
    {ε' s : ℝ} (hε : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3) (hs : 0 < s) (hsm : Smooth ε' b s)
    (hsσ : s ≤ σ / cb)
    -- (c): the sample space, the two laws and an acceptance test on `m` samples
    (ν : Measure S) {pa : S → Vn n} {bt : S → Rn N} (hpa : Measurable pa)
    (hbt : Measurable bt) {K K0 : ℝ≥0∞}
    (hP : IsProbabilityMeasure (expLaw ν K D σ χ b pa bt))
    (hP0 : IsProbabilityMeasure (noiseLaw ν K0 D χ bt)) {m : ℕ}
    {φ : (Fin m → S) → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    -- (d): independent vectors `g_i` with the Gaussian law and an event of probability `≥ 1/2`
    {bY : Fin n → Vn n} (hY : LinearIndependent ℝ bY)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Fin m → Ω → Vn n × Rn N} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g μ)
    (hlaw : ∀ i, μ.map (g i) = gaussLaw bY N)
    {A : Set Ω} (hA : MeasurableSet A) (hμA : 1 / 2 ≤ (μ A).toReal) :
    -- (c)
    ((∀ s, K * expDens D σ χ b (pa s) (bt s) ≤
        ENNReal.ofReal ((1 + ε') / (1 - ε')) * (K0 * noiseDens D χ (bt s)) ∧
      K0 * noiseDens D χ (bt s) ≤
        ENNReal.ofReal ((1 + ε') / (1 - ε')) * (K * expDens D σ χ b (pa s) (bt s))) ∧
    (accProb (expLaw ν K D σ χ b pa bt) φ ≤
        ((1 + ε') / (1 - ε')) ^ m * accProb (noiseLaw ν K0 D χ bt) φ ∧
      accProb (noiseLaw ν K0 D χ bt) φ ≤
        ((1 + ε') / (1 - ε')) ^ m * accProb (expLaw ν K D σ χ b pa bt) φ) ∧
    |Real.log (accProb (expLaw ν K D σ χ b pa bt) φ) -
        Real.log (accProb (noiseLaw ν K0 D χ bt) φ)| ≤
      m * Real.log ((1 + ε') / (1 - ε')) ∧
    |Real.log (accProb (expLaw ν K D σ χ b pa bt) φ) -
        Real.log (accProb (noiseLaw ν K0 D χ bt) φ)| ≤ 3 * m * ε') ∧
    -- (d)
    ((∫ ω, frobSq μ g ω ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2 ∧
        ∫ ω, trXi μ g ω ^ 2 ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2) ∧
      ((μ A).toReal⁻¹ * ∫ ω in A, frobSq μ g ω ∂μ ≤ 38 * m * ((n : ℝ) + N) ^ 2 ∧
        (μ A).toReal⁻¹ * ∫ ω in A, trXi μ g ω ^ 2 ∂μ ≤ 38 * m * ((n : ℝ) + N) ^ 2)) :=
  ⟨prop209c_slot hF hLI D hσ hχ hb hc hJ hε hε3 hs hsm hsσ ν hpa hbt hP hP0 hφ h0 h1,
    moments_d hMom hY hg hind hlaw hA hμA⟩

end U11H3
