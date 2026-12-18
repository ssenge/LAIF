import Mathlib

/-!
# Logarithmic derivative of the acceptance probability along a parameter path

Abstract probability model: a sample is a family `g = (g_1, ..., g_m)` of vectors in `R^N`, and for
each parameter `t` the expectation is a linear functional `Ex t` on real functions of samples.
The acceptance probability is `F t = Ex t Phi`.  The derivative formula of the cited lemma enters as
the named hypothesis `Lemma57`; everything else is proved here.
-/

open scoped BigOperators Matrix
open MeasureTheory Set

namespace U11J

/-- Samples: `m` vectors of `R^N`. -/
abbrev Samp (m N : ℕ) := Fin m → Fin N → ℝ

variable {m N : ℕ}

/-- The matrix `sum_k g_k g_k^T` of a sample. -/
def Smat (g : Samp m N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => ∑ k, g k a * g k b

/-- The total exponent derivative `tau(g) = 2 pi sum_k <g_k, A g_k>` for `m` copies of a map
with logarithmic derivative `A = Mdot M^{-1}`. -/
noncomputable def tauTot (A : Matrix (Fin N) (Fin N) ℝ) (g : Samp m N) : ℝ :=
  2 * Real.pi * ∑ k, (g k) ⬝ᵥ (A *ᵥ g k)

/-- Second-moment difference `Gamma = 2 pi ( E[Phi sum g_i g_i^T] / F - E[sum g_i g_i^T] )`,
entrywise, for the expectation functional `E` and the acceptance function `Phi`. -/
noncomputable def Gam (E : (Samp m N → ℝ) →ₗ[ℝ] ℝ) (Φ : Samp m N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b =>
    2 * Real.pi * (E (fun g => Φ g * Smat g a b) / E Φ - E (fun g => Smat g a b))

/-- Derivative of an expectation under a smooth family of invertible linear maps: for the
expectations `Ex t` of the `m` independent samples `g_k = M_t y_k` (centre `c = 0`), with
`Mdot_t M_t^{-1} = A t` and acceptance function `Phi t (g) = Phi(M_t^{-1} g)`, the function
`F t = Ex t (Phi t)` is continuously differentiable and `F' = F * E tau - E[Phi tau]`, where
`tau = 2 pi sum_k <g_k, A g_k>`. -/
def Lemma57 (Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ) (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → Samp m N → ℝ) : Prop :=
  ContDiff ℝ 1 (fun t => Ex t (Φ t)) ∧
  ∀ t, HasDerivAt (fun s => Ex s (Φ s))
    (Ex t (Φ t) * Ex t (tauTot (A t)) - Ex t (fun g => Φ t g * tauTot (A t) g)) t

lemma trace_mul_Smat (A : Matrix (Fin N) (Fin N) ℝ) (g : Samp m N) :
    Matrix.trace (A * Smat g) = ∑ k, (g k) ⬝ᵥ (A *ᵥ g k) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Smat, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  calc _ = ∑ i, ∑ k, ∑ j, A i j * (g k j * g k i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, A i j * (g k j * g k i) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      ring

lemma tauTot_eq (A : Matrix (Fin N) (Fin N) ℝ) (g : Samp m N) :
    tauTot A g = 2 * Real.pi * Matrix.trace (A * Smat g) := by
  rw [trace_mul_Smat, tauTot]

/-- Trace of `A Gamma` in terms of expectations of the scalar `tr(A sum g_k g_k^T)`. -/
lemma trace_mul_Gam (E : (Samp m N → ℝ) →ₗ[ℝ] ℝ) (Φ : Samp m N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.trace (A * Gam E Φ) =
      2 * Real.pi * (E (fun g => Φ g * Matrix.trace (A * Smat g)) / E Φ - E (fun g => Matrix.trace (A * Smat g))) := by
  have key : ∀ f : Samp m N → ℝ,
      E (fun g => f g * Matrix.trace (A * Smat g)) = ∑ a, ∑ b, A a b * E (fun g => f g * Smat g b a) := by
    intro f
    have : (fun g => f g * Matrix.trace (A * Smat g)) =
        ∑ a, ∑ b, A a b • (fun g => f g * Smat g b a) := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h1 := key Φ
  have h0 := key (fun _ => 1)
  simp only [one_mul] at h0
  rw [h1, h0]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Gam, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Algebra of step (1): the logarithmic derivative `F'/F` equals `- tr(A Gamma)`. -/
theorem logderiv_alg (E : (Samp m N → ℝ) →ₗ[ℝ] ℝ) (Φ : Samp m N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hF : 0 < E Φ) :
    (E Φ * E (tauTot A) - E (fun g => Φ g * tauTot A g)) / E Φ = - Matrix.trace (A * Gam E Φ) := by
  rw [trace_mul_Gam]
  have e1 : tauTot A = (2 * Real.pi) • (fun g : Samp m N => Matrix.trace (A * Smat g)) := by
    funext g; simp [tauTot_eq]
  have e2 : (fun g => Φ g * tauTot A g) =
      (2 * Real.pi) • (fun g : Samp m N => Φ g * Matrix.trace (A * Smat g)) := by
    funext g; simp [tauTot_eq]; ring
  rw [e2, e1, map_smul, map_smul]
  field_simp
  simp only [smul_eq_mul]
  ring

/-- Pointwise logarithmic derivative of the acceptance probability. -/
theorem hasDerivAt_logF {Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ} {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → Samp m N → ℝ} (h : Lemma57 Ex A Φ) {μ : ℝ} (hpos : 0 < Ex μ (Φ μ)) :
    HasDerivAt (fun s => Real.log (Ex s (Φ s))) (- Matrix.trace (A μ * Gam (Ex μ) (Φ μ))) μ := by
  have := (h.2 μ).log hpos.ne'
  rwa [logderiv_alg (Ex μ) (Φ μ) (A μ) hpos] at this

/-- Continuity of `mu -> tr(B Gamma(mu))` where `F > 0`, assuming the derivative formula. -/
theorem continuousOn_trace {Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ} {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → Samp m N → ℝ} (h : Lemma57 Ex A Φ) {s : Set ℝ} (hpos : ∀ μ ∈ s, 0 < Ex μ (Φ μ)) :
    ContinuousOn (fun μ => - Matrix.trace (A μ * Gam (Ex μ) (Φ μ))) s := by
  have hd : Continuous (deriv (fun t => Ex t (Φ t))) := (contDiff_one_iff_deriv.mp h.1).2
  have hF : Continuous (fun t => Ex t (Φ t)) := h.1.continuous
  have : ContinuousOn (fun μ => deriv (fun t => Ex t (Φ t)) μ / Ex μ (Φ μ)) s :=
    hd.continuousOn.div hF.continuousOn fun μ hμ => (hpos μ hμ).ne'
  refine this.congr fun μ hμ => ?_
  have := hasDerivAt_logF h (hpos μ hμ)
  have h2 := (h.2 μ).deriv
  show _ = deriv (fun t => Ex t (Φ t)) μ / Ex μ (Φ μ)
  rw [h2, logderiv_alg (Ex μ) (Φ μ) (A μ) (hpos μ hμ)]

/-- Change of `ln F` over `[0,h]` from the derivative: Cauchy-Schwarz bound
`|ln F(h) - ln F(0)| <= h * sqrt((1/h) int_0^h t^2)`. -/
theorem lnF_change {L t : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ μ ∈ Icc 0 h, HasDerivAt L (t μ) μ) (hc : ContinuousOn t (Icc 0 h)) :
    |L h - L 0| ≤ h * Real.sqrt ((1 / h) * ∫ μ in (0:ℝ)..h, t μ ^ 2) := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp
  have hint : IntervalIntegrable t volume 0 h :=
    hc.intervalIntegrable_of_Icc hh
  have hint2 : IntervalIntegrable (fun μ => t μ ^ 2) volume 0 h :=
    (hc.pow 2).intervalIntegrable_of_Icc hh
  have hftc : ∫ μ in (0:ℝ)..h, t μ = L h - L 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hh]) hint
  set I1 := ∫ μ in (0:ℝ)..h, t μ with hI1
  set I2 := ∫ μ in (0:ℝ)..h, t μ ^ 2 with hI2
  have hcs : I1 ^ 2 ≤ h * I2 := by
    set c := I1 / h
    have hnn : 0 ≤ ∫ μ in (0:ℝ)..h, (t μ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hh fun μ _ => sq_nonneg _
    have : ∫ μ in (0:ℝ)..h, (t μ - c) ^ 2 = I2 - 2 * c * I1 + c ^ 2 * h := by
      have e : (fun μ => (t μ - c) ^ 2) = fun μ => t μ ^ 2 - 2 * c * t μ + c ^ 2 := by
        funext μ; ring
      rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · simp [hI2, hI1]; ring
      · exact hint2
      · exact hint.const_mul _
      · exact hint2.sub (hint.const_mul _)
      · exact intervalIntegrable_const
    rw [this] at hnn
    have hc : c * h = I1 := by simp only [c]; field_simp
    nlinarith [hc, hnn, hpos]
  rw [← hftc]
  have hI2nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hh fun μ _ => sq_nonneg _
  have e3 : h * Real.sqrt ((1 / h) * I2) = Real.sqrt (h * I2) := by
    rw [show h * I2 = h ^ 2 * ((1 / h) * I2) by field_simp,
      Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]
  rw [e3]
  exact Real.abs_le_sqrt hcs

/-- Slot segment (step 5): with `Mdot M^{-1} = -E_i` the derivative of `ln F` is
`t_i(mu) = tr(E_i Gamma(mu))` on `[0,h]` wherever `F > 0`; consequently
`|ln F(h) - ln F(0)| <= h * Theta_i^{1/2}` with `Theta_i = (1/h) int_0^h t_i^2`. -/
theorem deriv_slot {Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ} {Φ : ℝ → Samp m N → ℝ}
    (Ei : Matrix (Fin N) (Fin N) ℝ) (h : Lemma57 Ex (fun _ => -Ei) Φ) {H : ℝ} (hH : 0 ≤ H)
    (hpos : ∀ μ ∈ Icc 0 H, 0 < Ex μ (Φ μ)) :
    (∀ μ ∈ Icc 0 H, HasDerivAt (fun s => Real.log (Ex s (Φ s)))
        (Matrix.trace (Ei * Gam (Ex μ) (Φ μ))) μ) ∧
    ContinuousOn (fun μ => Matrix.trace (Ei * Gam (Ex μ) (Φ μ))) (Icc 0 H) ∧
    |Real.log (Ex H (Φ H)) - Real.log (Ex 0 (Φ 0))| ≤
      H * Real.sqrt ((1 / H) * ∫ μ in (0:ℝ)..H, Matrix.trace (Ei * Gam (Ex μ) (Φ μ)) ^ 2) := by
  have e : ∀ μ, - Matrix.trace ((-Ei) * Gam (Ex μ) (Φ μ)) = Matrix.trace (Ei * Gam (Ex μ) (Φ μ)) := by
    intro μ; simp
  have hd : ∀ μ ∈ Icc 0 H, HasDerivAt (fun s => Real.log (Ex s (Φ s)))
      (Matrix.trace (Ei * Gam (Ex μ) (Φ μ))) μ := fun μ hμ => by
    have := hasDerivAt_logF h (hpos μ hμ); rwa [e] at this
  have hc : ContinuousOn (fun μ => Matrix.trace (Ei * Gam (Ex μ) (Φ μ))) (Icc 0 H) := by
    have := continuousOn_trace h hpos
    simpa [e] using this
  exact ⟨hd, hc, lnF_change hH hd hc⟩

/-- Whole-scale derivative (`Mdot M^{-1} = -Id`): `d/dmu ln F = tr Gamma`. -/
theorem deriv_scale {Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ} {Φ : ℝ → Samp m N → ℝ}
    (h : Lemma57 Ex (fun _ => -1) Φ) {μ : ℝ} (hpos : 0 < Ex μ (Φ μ)) :
    HasDerivAt (fun s => Real.log (Ex s (Φ s))) (Matrix.trace (Gam (Ex μ) (Φ μ))) μ := by
  have := hasDerivAt_logF h hpos
  simpa using this

/-- Derivative in the second parameter (`Mdot M^{-1} = -J K^T`):
`d/dlambda ln F = tr(K^T Gamma J) = tr(J K^T Gamma)`. -/
theorem deriv_lambda {Ex : ℝ → (Samp m N → ℝ) →ₗ[ℝ] ℝ} {Φ : ℝ → Samp m N → ℝ}
    {n : ℕ} (J K : Matrix (Fin N) (Fin n) ℝ) (h : Lemma57 Ex (fun _ => -(J * Kᵀ)) Φ) {μ : ℝ}
    (hpos : 0 < Ex μ (Φ μ)) :
    HasDerivAt (fun s => Real.log (Ex s (Φ s))) (Matrix.trace (Kᵀ * Gam (Ex μ) (Φ μ) * J)) μ := by
  have := hasDerivAt_logF h hpos
  rw [Matrix.neg_mul, Matrix.trace_neg, neg_neg] at this
  rwa [Matrix.trace_mul_comm (Kᵀ * Gam (Ex μ) (Φ μ)) J, ← Matrix.mul_assoc,
    show Matrix.trace (J * Kᵀ * Gam (Ex μ) (Φ μ)) = Matrix.trace (J * Kᵀ * Gam (Ex μ) (Φ μ)) from rfl]

end U11J
