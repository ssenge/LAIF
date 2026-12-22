import U13V1_Schwartz

open NumberField IsDedekindDomain Real MeasureTheory Set

noncomputable section
namespace Weber512

open NumberField.InfinitePlace

/-- The bilateral transform `Φ(s) = ∫ F(x) exp ((s - 1/2) x) dx`. -/
def poitouPhi (F : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, (F x : ℂ) * Complex.exp ((s - 1 / 2) * x)

/-- The zeros of the pole removed zeta function in the strip `0 < Re s < 1`. -/
abbrev StripZero (Z : ℂ → ℂ) := {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ Z s = 0}

/-- The term of the prime sum for the prime `P` and the exponent `m + 1`. -/
def poitouPrimeTerm {K : Type} [Field K] [NumberField K] (F : ℝ → ℝ)
    (P : FinitePrime K) (m : ℕ) : ℝ :=
  log (primeNorm P) / (√(primeNorm P : ℝ)) ^ (m + 1) *
    F (((m : ℝ) + 1) * log (primeNorm P))

/-- The conclusion of the explicit formula for the field `K`, the pole removed zeta function `Z`
and the test function `F`: both sums converge, and the formula holds. -/
def PoitouIdentity (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) (F : ℝ → ℝ) : Prop :=
  Summable (fun ρ : StripZero Z => (analyticOrderNatAt Z ρ.val : ℂ) * poitouPhi F ρ.val) ∧
  Summable (fun q : FinitePrime K × ℕ => poitouPrimeTerm F q.1 q.2) ∧
  ((log |(discr K : ℝ)| : ℝ) : ℂ) =
    (((nrRealPlaces K : ℝ) * (π / 2) +
      (Module.finrank ℚ K : ℝ) * (eulerMascheroniConstant + log (8 * π)) -
      (Module.finrank ℚ K : ℝ) * (∫ x in Ioi (0 : ℝ), (1 - F x) / (2 * sinh (x / 2))) -
      (nrRealPlaces K : ℝ) * (∫ x in Ioi (0 : ℝ), (1 - F x) / (2 * cosh (x / 2))) -
      4 * ∫ x in Ioi (0 : ℝ), F x * cosh (x / 2) : ℝ) : ℂ) +
    (∑' ρ : StripZero Z, (analyticOrderNatAt Z ρ.val : ℂ) * poitouPhi F ρ.val) +
    ((2 * ∑' P : FinitePrime K, ∑' m, poitouPrimeTerm F P m : ℝ) : ℂ)

/-- Exponential decay of `F` and of its derivative at a rate faster than `exp (-|x|/2)`. -/
def PoitouDecay (F : ℝ → ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ C : ℝ, ∀ x, |F x| ≤ C * exp (-(1 / 2 + ε) * |x|) ∧
    |deriv F x| ≤ C * exp (-(1 / 2 + ε) * |x|)

/-- [2, Section 4]: "Let F be a Schwartz class function on R with F(0) = 1 and F(-x) = F(x).
Let Phi be defined by Phi(s) = integral over R of F(x) e^{(s-1/2)x} dx. Let K be a number field
of degree n with r1 real embeddings. Poitou's version [7] of Weil's explicit formula for the
Dedekind zeta function of K states that log d(K) = r1 pi/2 + n(gamma + log 8 pi)
- n int_0^inf (1 - F(x))/(2 sinh(x/2)) dx - r1 int_0^inf (1 - F(x))/(2 cosh(x/2)) dx
- 4 int_0^inf F(x) cosh(x/2) dx + sum_rho Phi(rho)
+ 2 sum_P sum_{m>=1} (log NP / NP^{m/2}) F(m log NP), where gamma is Euler's constant. The first
sum is over the nontrivial zeros of the Dedekind zeta function of K, and the second sum is over
the prime ideals of K."

The growth condition `PoitouDecay F` is added to the quoted text: the Schwartz property alone
does not make the sum over primes converge. The nontrivial zeros are the zeros `ρ` of the pole
removed zeta function `(s - 1) ζ_K` with `0 < Re ρ < 1`, counted with multiplicity. The point
`s = 1` is not a zero of this function, and there are no nontrivial zeros with `Re ρ = 0` (by the
functional equation and the absence of zeros on `Re s = 1`). -/
def PoitouExplicitFormula : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), PoleRemovedZeta K Z →
    ∀ F : SchwartzMap ℝ ℝ, F 0 = 1 → (∀ x, F (-x) = F x) → PoitouDecay F →
      PoitouIdentity K Z F

lemma gaussian_zero (c : ℝ) : gaussian c 0 = 1 := by simp [gaussian]

lemma gaussian_neg (c x : ℝ) : gaussian c (-x) = gaussian c x := by
  simp [gaussian, neg_div]

/-- The Gaussian times an exponential is bounded by a constant. -/
lemma gaussian_le_exp (c a x : ℝ) (hc : 0 < c) :
    gaussian c x ≤ exp (a ^ 2 * c ^ 2 / 4) * exp (-a * |x|) := by
  rw [gaussian, ← Real.exp_add, Real.exp_le_exp]
  have h : a ^ 2 * c ^ 2 / 4 + -a * |x| - -((x / c) ^ 2) = (|x| / c - a * c / 2) ^ 2 := by
    rw [div_pow x, ← sq_abs x]
    field_simp
    ring
  nlinarith [sq_nonneg (|x| / c - a * c / 2)]

lemma gaussian_decay (c : ℝ) (hc : 0 < c) : PoitouDecay (gaussian c) := by
  refine ⟨1 / 2, by norm_num, exp (1 ^ 2 * c ^ 2 / 4) + 2 / c ^ 2 * exp (2 ^ 2 * c ^ 2 / 4),
    fun x => ?_⟩
  rw [show -(1 / 2 + 1 / 2 : ℝ) * |x| = -1 * |x| by ring]
  have h0 : 0 < gaussian c x := exp_pos _
  have h1 := gaussian_le_exp c 1 x hc
  have h2 := gaussian_le_exp c 2 x hc
  have hA : 0 ≤ 2 / c ^ 2 * exp (2 ^ 2 * c ^ 2 / 4) := by positivity
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos h0, add_mul]
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hA (exp_pos _).le))
  · have hd : HasDerivAt (gaussian c) (gaussian c x * (-(2 * x / c ^ 2))) x := by
      have h := (((hasDerivAt_id x).div_const c).pow 2).neg.exp
      refine h.congr_deriv ?_
      simp only [gaussian, id_eq, Pi.neg_apply, Pi.pow_apply]
      push_cast; ring
    rw [hd.deriv, abs_mul, abs_of_pos h0, abs_neg, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < c ^ 2), abs_two]
    have hx : |x| ≤ exp (|x|) := by linarith [Real.add_one_le_exp (|x|)]
    calc gaussian c x * (2 * |x| / c ^ 2)
        ≤ (exp (2 ^ 2 * c ^ 2 / 4) * exp (-2 * |x|)) * (2 * exp (|x|) / c ^ 2) := by
          gcongr
      _ = 2 / c ^ 2 * exp (2 ^ 2 * c ^ 2 / 4) * exp (-1 * |x|) := by
          rw [show -1 * |x| = -2 * |x| + |x| by ring, Real.exp_add]; ring
      _ ≤ _ := by
          rw [add_mul]
          exact le_add_of_nonneg_left (by positivity)

lemma integrable_gaussian_cexp (c : ℝ) (hc : 0 < c) (s : ℂ) :
    Integrable (fun x : ℝ => (gaussian c x : ℂ) * Complex.exp ((s - 1 / 2) * x)) ∧
    poitouPhi (gaussian c) s = ∫ x : ℝ, Complex.exp (((-(1 / c ^ 2) : ℝ) : ℂ) * x ^ 2 +
      (s - 1 / 2) * x + 0) := by
  have hb : (((-(1 / c ^ 2) : ℝ) : ℂ)).re < 0 := by
    rw [Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have he : (fun x : ℝ => (gaussian c x : ℂ) * Complex.exp ((s - 1 / 2) * x)) =
      fun x : ℝ => Complex.exp (((-(1 / c ^ 2) : ℝ) : ℂ) * x ^ 2 + (s - 1 / 2) * x + 0) := by
    funext x
    rw [gaussian, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨?_, by rw [poitouPhi, he]⟩
  rw [he]
  exact integrable_cexp_quadratic' hb _ _

lemma poitouPhi_gaussian_re (c : ℝ) (hc : 0 < c) (s : ℂ) :
    (poitouPhi (gaussian c) s).re = gaussianTransform c s := by
  rw [(integrable_gaussian_cexp c hc s).2, gaussianTransform]

lemma poitouPhi_one (F : ℝ → ℝ) :
    poitouPhi F 1 = ((∫ x, F x * exp (x / 2) : ℝ) : ℂ) := by
  rw [poitouPhi, ← integral_complex_ofReal]
  congr 1
  funext x
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

lemma integrable_gaussian_exp (c : ℝ) (hc : 0 < c) (a : ℝ) :
    Integrable (fun x => gaussian c x * exp (a * x)) := by
  have h := (integrable_gaussian_cexp c hc ((a : ℂ) + 1 / 2)).1.re
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [add_sub_cancel_right, RCLike.re_to_complex]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `Φ(1)` for the Gaussian is real and equals `gaussianTransform c 1`. -/
theorem poitouPhi_gaussian_one (c : ℝ) (hc : 0 < c) :
    poitouPhi (gaussian c) 1 = (gaussianTransform c 1 : ℂ) := by
  rw [← poitouPhi_gaussian_re c hc, poitouPhi_one, Complex.ofReal_re]

/-- The pole term of an even Gaussian is twice `Φ(1)`. -/
theorem gaussian_pole_integral (c : ℝ) (hc : 0 < c) :
    4 * ∫ x in Ioi (0 : ℝ), gaussian c x * cosh (x / 2) = 2 * gaussianTransform c 1 := by
  have h1 := integrable_gaussian_exp c hc (1 / 2)
  have h2 := integrable_gaussian_exp c hc (-(1 / 2))
  have hsum : (∫ x, gaussian c x * exp (1 / 2 * x)) = gaussianTransform c 1 := by
    rw [← poitouPhi_gaussian_re c hc, poitouPhi_one, Complex.ofReal_re]
    congr 1; funext x; congr 2; ring
  have hneg : (∫ x in Ioi (0 : ℝ), gaussian c x * exp (-(1 / 2) * x)) =
      ∫ x in Iic (0 : ℝ), gaussian c x * exp (1 / 2 * x) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x => gaussian c x * exp (1 / 2 * x))
    rw [neg_zero] at h
    rw [← h]
    congr 1; funext x
    rw [gaussian_neg]; congr 2; ring
  have hcosh : (fun x => gaussian c x * cosh (x / 2)) = fun x =>
      (1 / 2) * (gaussian c x * exp (1 / 2 * x) + gaussian c x * exp (-(1 / 2) * x)) := by
    funext x
    rw [Real.cosh_eq, show (1 / 2 : ℝ) * x = x / 2 by ring,
      show (-(1 / 2) : ℝ) * x = -(x / 2) by ring]
    ring
  rw [hcosh, integral_const_mul, integral_add h1.integrableOn h2.integrableOn, hneg,
    add_comm (∫ x in Ioi (0 : ℝ), _), intervalIntegral.integral_Iic_add_Ioi
      h1.integrableOn h1.integrableOn, hsum]
  ring

/-- Pointwise form of the archimedean kernel. -/
lemma archIntegrand_eq (c x : ℝ) (hx : 0 < x) :
    archIntegrand c x = (1 - gaussian c x) / (2 * sinh (x / 2)) +
      (1 - gaussian c x) / (2 * cosh (x / 2)) := by
  have hs : 0 < sinh (x / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc := Real.cosh_pos (x / 2)
  have hE : 1 < exp (x / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have h1 : exp (-(1 / 2) * x) = (exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h2 : exp (-2 * x) = ((exp (x / 2)) ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  unfold archIntegrand
  rw [h1, h2, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  set E := exp (x / 2)
  have h3 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : E ^ 4 - 1 ≠ 0 := by
    have : E ^ 4 - 1 = (E ^ 2 - 1) * (E ^ 2 + 1) := by ring
    rw [this]
    exact mul_ne_zero h3 (by positivity)
  have h5 : E ^ 2 + 1 ≠ 0 := by positivity
  have h6 : E ≠ 0 := by positivity
  field_simp
  ring

lemma one_sub_gaussian_bounds (c x : ℝ) :
    0 ≤ 1 - gaussian c x ∧ 1 - gaussian c x ≤ 1 ∧ 1 - gaussian c x ≤ (x / c) ^ 2 := by
  have h1 : gaussian c x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have h2 : -((x / c) ^ 2) + 1 ≤ gaussian c x := Real.add_one_le_exp _
  have h3 : 0 < gaussian c x := exp_pos _
  exact ⟨by linarith, by linarith, by linarith⟩

lemma integrable_cosh_piece (c : ℝ) :
    IntegrableOn (fun x => (1 - gaussian c x) / (2 * cosh (x / 2))) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (Measurable.aestronglyMeasurable (by unfold gaussian; fun_prop)) ?_
  filter_upwards with x
  have h := one_sub_gaussian_bounds c x
  have hc := Real.cosh_pos (x / 2)
  rw [Real.norm_of_nonneg (div_nonneg h.1 (by positivity)), div_le_iff₀ (by positivity)]
  have he : exp (x / 2) ≤ 2 * cosh (x / 2) := by
    rw [Real.cosh_eq]; linarith [exp_pos (-(x / 2))]
  have h1 : exp (-(1 / 2) * x) * exp (x / 2) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  calc 1 - gaussian c x ≤ 1 := h.2.1
    _ = exp (-(1 / 2) * x) * exp (x / 2) := h1.symm
    _ ≤ exp (-(1 / 2) * x) * (2 * cosh (x / 2)) :=
        mul_le_mul_of_nonneg_left he (exp_pos _).le

lemma integrable_sinh_piece (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x => (1 - gaussian c x) / (2 * sinh (x / 2))) (Ioi 0) := by
  have he1 : exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set M := exp (1 / 2) / c ^ 2 + (1 - exp (-1))⁻¹ with hM
  have hM1 : 0 ≤ (1 - exp (-1))⁻¹ := inv_nonneg.mpr (by linarith)
  have hM2 : 0 ≤ exp (1 / 2) / c ^ 2 := by positivity
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M)
    (Measurable.aestronglyMeasurable (by unfold gaussian; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h := one_sub_gaussian_bounds c x
  have hs : 0 < sinh (x / 2) := Real.sinh_pos_iff.mpr (by linarith)
  rw [Real.norm_of_nonneg (div_nonneg h.1 (by positivity)), div_le_iff₀ (by positivity)]
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ≤ 2 * sinh (x / 2) := by
      have := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ x / 2)
      linarith
    have h2 : 1 ≤ exp (1 / 2) * exp (-(1 / 2) * x) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h3 : (x / c) ^ 2 ≤ x / c ^ 2 := by
      rw [div_pow]; gcongr; nlinarith
    calc 1 - gaussian c x ≤ x / c ^ 2 := h.2.2.trans h3
      _ = 1 / c ^ 2 * x := by ring
      _ ≤ (exp (1 / 2) * exp (-(1 / 2) * x)) / c ^ 2 * (2 * sinh (x / 2)) := by gcongr
      _ = exp (1 / 2) / c ^ 2 * exp (-(1 / 2) * x) * (2 * sinh (x / 2)) := by ring
      _ ≤ M * exp (-(1 / 2) * x) * (2 * sinh (x / 2)) := by
          gcongr
          exact le_add_of_nonneg_right hM1
  · have h1 : (1 - exp (-1)) ≤ exp (-(1 / 2) * x) * (2 * sinh (x / 2)) := by
      have : exp (-(1 / 2) * x) * (2 * sinh (x / 2)) = 1 - exp (-x) := by
        rw [Real.sinh_eq, show (2 : ℝ) * ((exp (x / 2) - exp (-(x / 2))) / 2) =
          exp (x / 2) - exp (-(x / 2)) by ring, mul_sub, ← Real.exp_add, ← Real.exp_add]
        congr 1
        · rw [Real.exp_eq_one_iff]; ring
        · congr 1; ring
      rw [this]
      linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ -1)]
    have h2 : 1 ≤ (1 - exp (-1))⁻¹ * (exp (-(1 / 2) * x) * (2 * sinh (x / 2))) := by
      rw [inv_mul_eq_div, one_le_div (by linarith)]; exact h1
    calc 1 - gaussian c x ≤ 1 := h.2.1
      _ ≤ (1 - exp (-1))⁻¹ * (exp (-(1 / 2) * x) * (2 * sinh (x / 2))) := h2
      _ = (1 - exp (-1))⁻¹ * exp (-(1 / 2) * x) * (2 * sinh (x / 2)) := by ring
      _ ≤ M * exp (-(1 / 2) * x) * (2 * sinh (x / 2)) := by
          gcongr
          exact le_add_of_nonneg_left hM2

lemma integrable_archIntegrand (c : ℝ) (hc : 0 < c) :
    IntegrableOn (archIntegrand c) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrable_sinh_piece c hc).add (integrable_cosh_piece c))
    (fun x hx => (archIntegrand_eq c x hx).symm) measurableSet_Ioi

/-- The archimedean integral splits into its two convergent parts. -/
theorem archIntegral_split (c : ℝ) (hc : 0 < c) :
    archIntegral c = (∫ x in Ioi (0 : ℝ), (1 - gaussian c x) / (2 * sinh (x / 2))) +
      ∫ x in Ioi (0 : ℝ), (1 - gaussian c x) / (2 * cosh (x / 2)) := by
  rw [archIntegral, ← integral_add (integrable_sinh_piece c hc) (integrable_cosh_piece c)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => archIntegrand_eq c x hx)

/-- For a totally real field and `r1 = n` the archimedean terms combine. -/
theorem gaussian_arch_terms (c : ℝ) (hc : 0 < c) (n : ℝ) :
    n * (archConstant - archIntegral c) =
      n * (π / 2) + n * (eulerMascheroniConstant + log (8 * π)) -
      n * (∫ x in Ioi (0 : ℝ), (1 - gaussian c x) / (2 * sinh (x / 2))) -
      n * (∫ x in Ioi (0 : ℝ), (1 - gaussian c x) / (2 * cosh (x / 2))) := by
  rw [archIntegral_split c hc, archConstant]
  ring

/-- The Gaussian explicit formula follows from the general explicit formula. -/
theorem gaussianExplicitFormula_of_poitou :
    PoitouExplicitFormula → GaussianExplicitFormula := by
  intro hP H _ _ _ Z hZ c hc
  obtain ⟨F, hF⟩ := gaussian_schwartz c hc
  have hFg : (F : ℝ → ℝ) = gaussian c := funext hF
  have h := hP H Z hZ F (by rw [hFg]; exact gaussian_zero c)
    (fun x => by rw [hFg]; exact gaussian_neg c x) (by rw [hFg]; exact gaussian_decay c hc)
  rw [hFg] at h
  obtain ⟨hz, hp, he⟩ := h
  have hterm : ∀ P : FinitePrime H,
      (∑' m, poitouPrimeTerm (gaussian c) P m) = primeWeight c (primeNorm P) := fun P => rfl
  have hps : Summable (fun P : FinitePrime H => primeWeight c (primeNorm P)) := hp.prod
  refine ⟨hps, ?_⟩
  have hr : nrRealPlaces H = Module.finrank ℚ H := by
    have h1 := InfinitePlace.card_add_two_mul_card_eq_rank H
    rw [IsTotallyReal.nrComplexPlaces_eq_zero] at h1
    omega
  have hre := congrArg Complex.re he
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.re_tsum hz, tsum_congr hterm, hr, gaussian_pole_integral c hc] at hre
  have hstrip : (∑' ρ : StripZero Z,
      ((analyticOrderNatAt Z ρ.val : ℂ) * poitouPhi (gaussian c) ρ.val).re) = stripSum c Z := by
    refine tsum_congr fun ρ => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, poitouPhi_gaussian_re c hc]
  rw [hstrip] at hre
  rw [gaussian_arch_terms c hc]
  exact hre

end Weber512
