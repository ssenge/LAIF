import Mathlib
import U12A5_Ranges

/-!
# Summation of the three ranges and the Markov step
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

section SumBound

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {c} ℚ K]

include hK in
/-- The sum of the three range bounds over the divisors of `q` is at most `(3/2)^k (2 S + 1)`,
`S = ∑ Nm(a)⁻¹`. -/
theorem sum_bound {q : ℕ} (hq : q ≠ 0) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (k : ℕ) {Θ : ℝ}
    (hΘ : Θ ^ c.totient = ((divs (qI K q)).card : ℝ)) :
    ∑ a ∈ divs (qI K q),
      ENNReal.ofReal ((3 / 2) ^ k * ((Nm a)⁻¹ ^ d + (Nm a / (q : ℝ) ^ c.totient) ^ m +
        (Θ ^ c.totient)⁻¹)) ≤
    ENNReal.ofReal ((3 / 2) ^ k * (2 * ∑ a ∈ divs (qI K q), (Nm a)⁻¹ + 1)) := by
  have hI := qI_ne_bot K hq
  have hcard : 0 < (divs (qI K q)).card :=
    Finset.card_pos.2 ⟨⊤, (mem_divs_iff hI).2 (by simp)⟩
  have hcardR : (0 : ℝ) < ((divs (qI K q)).card : ℝ) := by exact_mod_cast hcard
  have hQ : (0 : ℝ) < (q : ℝ) ^ c.totient := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    positivity
  have hnn : ∀ a ∈ divs (qI K q), 0 ≤ (3 / 2 : ℝ) ^ k * ((Nm a)⁻¹ ^ d +
      (Nm a / (q : ℝ) ^ c.totient) ^ m + (Θ ^ c.totient)⁻¹) := by
    intro a ha
    have h1 := Nm_pos K hq ha
    rw [hΘ]
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : ∑ a ∈ divs (qI K q), (Nm a)⁻¹ ^ d ≤ ∑ a ∈ divs (qI K q), (Nm a)⁻¹ := by
    refine Finset.sum_le_sum fun a ha => ?_
    have h1 := Nm_pos K hq ha
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by omega)
  have e2 := sum_flip_le c K hq hm
  have e3 : ∑ a ∈ divs (qI K q), (Θ ^ c.totient)⁻¹ = 1 := by
    rw [Finset.sum_const, hΘ, nsmul_eq_mul]
    field_simp
  linarith

end SumBound

/-- Markov step: the event that the first minimum is small has probability at most the expected
Gaussian mass divided by `exp(η n)`. -/
theorem markov_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {LatA : Ω → EucLat} {lam0 : ℝ} (hlat : LatFacts n LatA lam0)
    (hmeas : AEMeasurable (fun x => rho (LatA x) lam0 ⊤) μ) (η : ℝ) :
    μ {x | ndmin (LatA x) ≤ Real.exp (-η) * lam0} ≤
      (∫⁻ x, rho (LatA x) lam0 ⊤ ∂μ) / ENNReal.ofReal (Real.exp (η * n)) := by
  obtain ⟨h1, h2, h3⟩ := hlat
  have hε0 : ENNReal.ofReal (Real.exp (η * n)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  refine le_trans (measure_mono ?_)
    (meas_ge_le_lintegral_div hmeas hε0 ENNReal.ofReal_ne_top)
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  have hpos := h2 x
  have hnd := h1 x
  have hlam : 0 < lam0 := by rw [← hnd]; exact nd_pos _ _
  have hge : Real.exp η ≤ lam0 / ndmin (LatA x) := by
    rw [le_div_iff₀ hpos]
    have := Real.exp_pos η
    have e : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp η * ndmin (LatA x) ≤ Real.exp η * (Real.exp (-η) * lam0) := by gcongr
      _ = lam0 := by rw [← mul_assoc, e, one_mul]
  have h4 := h3 x
  rw [hnd] at h4
  refine le_trans ?_ h4
  refine ENNReal.ofReal_le_ofReal ?_
  have : Real.exp (η * n) = (Real.exp η) ^ n := by rw [← Real.exp_nat_mul, mul_comm]
  rw [this]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hge n

end U12A5
