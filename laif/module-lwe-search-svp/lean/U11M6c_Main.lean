import Mathlib
import U11M6c_Deriv

/-!
# Differentiability of the acceptance probability along the path `M_a`

For `Ei` an orthogonal projection, the Gaussian weight `wt Ei a y = exp (-π ∑ ‖M_a y_i‖²)`, the
measure `νm b N m` and a measurable test function `Φ0` with values in `[1/2, 1]`, the numerator
`Fnum` and the denominator `Fden` are differentiable, and the quotient `F = Fnum / Fden` is `C^1`
with `F' = F · E[τ] - E_Φ[τ]`, where `τ = -2π ∑ ⟨x_i, E x_i⟩`.
The hypotheses are exactly the fields of an experiment that are used: linear independence of the
lattice basis, `Ei` self-adjoint and idempotent, and `Φ0` measurable with values in `[1/2, 1]`.
-/

noncomputable section

open Real MeasureTheory Set Filter Topology U11G U11H3

namespace U11M6

variable {n N m : ℕ}

/-- The acceptance probability `F(a) = Fnum a / Fden a`. -/
def Fquot (b : Fin n → VS n) (Ei : ES n N →L[ℝ] ES n N) (Φ0 : (Fin m → VS n × RN N) → ℝ)
    (a : ℝ) : ℝ :=
  Fnum b Ei Φ0 a / Fden b Ei m a

/-- The expectation `E[τ]` under the normalized Gaussian weight. -/
def Etau (b : Fin n → VS n) (Ei : ES n N →L[ℝ] ES n N) (m : ℕ) (a : ℝ) : ℝ :=
  (∫ y : Fin m → VS n × RN N, tau Ei a y * wt Ei a y ∂(νm b N m)) / Fden b Ei m a

/-- The expectation `E_Φ[τ]`, the unnormalized `Φ0`-weighted version divided by `Fden`. -/
def EPhiTau (b : Fin n → VS n) (Ei : ES n N →L[ℝ] ES n N) (Φ0 : (Fin m → VS n × RN N) → ℝ)
    (a : ℝ) : ℝ :=
  (∫ y : Fin m → VS n × RN N, tau Ei a y * Φ0 y * wt Ei a y ∂(νm b N m)) / Fden b Ei m a

private theorem abs_le_one_of_bd {m : ℕ} {Φ0 : (Fin m → VS n × RN N) → ℝ}
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) (y : Fin m → VS n × RN N) : |Φ0 y| ≤ 1 := by
  rw [abs_le]; have := hΦbd y; constructor <;> linarith

/-- Derivative of the numerator. -/
theorem hasDerivAt_Fnum {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0)
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) (μ : ℝ) :
    HasDerivAt (Fnum b Ei Φ0) (∫ y, (-(tau Ei μ y)) * Φ0 y * wt Ei μ y ∂(νm b N m)) μ :=
  hasDerivAt_integral_wt hb hsa hid hΦm (abs_le_one_of_bd hΦbd) μ

/-- Derivative of the denominator. -/
theorem hasDerivAt_Fden {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    (m : ℕ) (μ : ℝ) :
    HasDerivAt (Fden b Ei m) (∫ y : Fin m → VS n × RN N, (-(tau Ei μ y)) * wt Ei μ y ∂(νm b N m)) μ := by
  have := hasDerivAt_integral_wt (b := b) (m := m) hb hsa hid (g := fun _ => (1 : ℝ))
    measurable_const (fun _ => by norm_num) μ
  have e : Fden b Ei m = fun a => ∫ y : Fin m → VS n × RN N, (fun _ => (1 : ℝ)) y * wt Ei a y ∂(νm b N m) := by
    funext a; simp [Fden]
  rw [e]
  convert this using 1
  simp

private theorem integral_neg_tau (Ei : ES n N →L[ℝ] ES n N) (b : Fin n → VS n) (g : (Fin m → VS n × RN N) → ℝ)
    (μ : ℝ) :
    ∫ y, (-(tau Ei μ y)) * g y * wt Ei μ y ∂(νm b N m) =
      -∫ y, tau Ei μ y * g y * wt Ei μ y ∂(νm b N m) := by
  rw [← integral_neg]; congr 1; funext y; ring

/-- Continuity of the derivative of the numerator. -/
theorem continuous_Fnum_deriv {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0)
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) :
    Continuous fun μ => ∫ y, (-(tau Ei μ y)) * Φ0 y * wt Ei μ y ∂(νm b N m) :=
  continuous_integral_deriv hb hsa hid hΦm (abs_le_one_of_bd hΦbd)

theorem continuous_Fden_deriv {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (m : ℕ) :
    Continuous fun μ => ∫ y : Fin m → VS n × RN N, (-(tau Ei μ y)) * wt Ei μ y ∂(νm b N m) := by
  have := continuous_integral_deriv (b := b) (m := m) hb hsa hid (g := fun _ => (1 : ℝ))
    measurable_const (fun _ => by norm_num)
  simpa using this

/-- Derivative of the quotient: `F' = F · E[τ] - E_Φ[τ]` (Lemma 5.7 in the slot case). -/
theorem hasDerivAt_Fquot {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0)
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) (μ : ℝ) :
    HasDerivAt (Fquot b Ei Φ0)
      (Fquot b Ei Φ0 μ * Etau b Ei m μ - EPhiTau b Ei Φ0 μ) μ := by
  have hD := Fden_pos hb hsa hid m μ
  have h := (hasDerivAt_Fnum hb hsa hid hΦm hΦbd μ).div (hasDerivAt_Fden hb hsa hid m μ) hD.ne'
  show HasDerivAt (Fnum b Ei Φ0 / Fden b Ei m) _ μ
  refine HasDerivAt.congr_deriv h ?_
  rw [integral_neg_tau, show (fun y => (-(tau Ei μ y)) * wt Ei μ y) =
      fun y => (-(tau Ei μ y)) * (fun _ => (1 : ℝ)) y * wt Ei μ y from by funext y; simp]
  rw [integral_neg_tau]
  simp only [Fquot, Etau, EPhiTau, mul_one]
  field_simp
  ring

/-- `F` is continuously differentiable, with `F' = F · E[τ] - E_Φ[τ]`. -/
theorem contDiff_Fquot {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0)
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) :
    ContDiff ℝ 1 (Fquot b Ei Φ0) ∧
      ∀ μ, HasDerivAt (Fquot b Ei Φ0)
        (Fquot b Ei Φ0 μ * Etau b Ei m μ - EPhiTau b Ei Φ0 μ) μ := by
  have hd := hasDerivAt_Fquot hb hsa hid hΦm hΦbd
  refine ⟨?_, hd⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun μ => (hd μ).differentiableAt, ?_⟩
  have hderiv : deriv (Fquot b Ei Φ0) = fun μ =>
      ((∫ y, (-(tau Ei μ y)) * Φ0 y * wt Ei μ y ∂(νm b N m)) * Fden b Ei m μ -
        Fnum b Ei Φ0 μ * ∫ y : Fin m → VS n × RN N, (-(tau Ei μ y)) * wt Ei μ y ∂(νm b N m)) /
        Fden b Ei m μ ^ 2 := by
    funext μ
    exact ((hasDerivAt_Fnum hb hsa hid hΦm hΦbd μ).div (hasDerivAt_Fden hb hsa hid m μ)
      (Fden_pos hb hsa hid m μ).ne').deriv
  rw [hderiv]
  have hN : Continuous (Fnum b Ei Φ0) := continuous_iff_continuousAt.2 fun μ =>
    (hasDerivAt_Fnum hb hsa hid hΦm hΦbd μ).continuousAt
  have hDc : Continuous (Fden b Ei m) := continuous_iff_continuousAt.2 fun μ =>
    (hasDerivAt_Fden hb hsa hid m μ).continuousAt
  exact (((continuous_Fnum_deriv hb hsa hid hΦm hΦbd).mul hDc).sub
    (hN.mul (continuous_Fden_deriv hb hsa hid m))).div (hDc.pow 2)
    (fun μ => (pow_pos (Fden_pos hb hsa hid m μ) 2).ne')

/-! ## Non-vacuity and failing case -/

/-- Constant acceptance function: `F ≡ 1` and the derivative formula gives `0`. -/
theorem Fquot_const {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (m : ℕ) (μ : ℝ) :
    Fquot b Ei (fun _ : Fin m → VS n × RN N => (1 : ℝ)) μ = 1 ∧
      Fquot b Ei (fun _ : Fin m → VS n × RN N => (1 : ℝ)) μ * Etau b Ei m μ -
        EPhiTau b Ei (fun _ : Fin m → VS n × RN N => (1 : ℝ)) μ = 0 := by
  have hD := (Fden_pos hb hsa hid m μ).ne'
  have h1 : Fquot b Ei (fun _ : Fin m → VS n × RN N => (1 : ℝ)) μ = 1 := by
    simp only [Fquot, Fnum, one_mul]
    exact div_self hD
  refine ⟨h1, ?_⟩
  rw [h1]
  simp [Etau, EPhiTau]

/-- Concrete instance: standard basis of `VS 1`, the projection onto the noise plane of `ES 1 2`,
the constant acceptance function. All hypotheses hold and the conclusions follow. -/
theorem nonvac_deriv :
    ∃ (b : Fin 1 → VS 1) (Ei : ES 1 2 →L[ℝ] ES 1 2) (Φ0 : (Fin 2 → VS 1 × RN 2) → ℝ),
      LinearIndependent ℝ b ∧ IsSelfAdjoint Ei ∧ Ei ∘L Ei = Ei ∧ Measurable Φ0 ∧
      (∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) ∧
      ContDiff ℝ 1 (Fquot b Ei Φ0) ∧
      ∀ μ, HasDerivAt (Fquot b Ei Φ0)
        (Fquot b Ei Φ0 μ * Etau b Ei 2 μ - EPhiTau b Ei Φ0 μ) μ :=
  ⟨exBasis 1, exProj, fun _ => 1, exBasis_li 1, exProj_sa, exProj_idem, measurable_const,
    fun _ => by norm_num,
    contDiff_Fquot (exBasis_li 1) exProj_sa exProj_idem measurable_const (fun _ => by norm_num)⟩

private theorem νY_zero_singleton :
    νY (fun _ : Fin 1 => (0 : VS 1)) {0} = ⊤ := by
  unfold νY
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  have : ∀ z : Fin 1 → ℤ, (Measure.dirac (latPt (fun _ : Fin 1 => (0 : VS 1)) z)) {0} = 1 := by
    intro z
    simp [latPt]
  simp only [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Dropping linear independence of `b` destroys the integrability of the Gaussian weight: for
`b = 0` the counting measure has an atom of infinite mass, and `wt 0 0` is not integrable. In
this case `Fden` is the junk value `0`. -/
theorem not_integrable_wt_dep :
    ∃ b : Fin 1 → VS 1, ¬ LinearIndependent ℝ b ∧
      ¬ Integrable (wt (0 : ES 1 1 →L[ℝ] ES 1 1) 0 : (Fin 1 → VS 1 × RN 1) → ℝ) (νm b 1 1) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro h
    have := h.ne_zero 0
    exact this rfl
  intro hint
  set b0 : Fin 1 → VS 1 := fun _ => 0
  have hmp := measurePreserving_funUnique (ν1 b0 1) (Fin 1)
  have hg : Integrable (fun v : VS 1 × RN 1 => Real.exp (-π * ‖toES 1 1 v‖ ^ 2)) (ν1 b0 1) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    convert hint using 1
    · funext y
      simp [wt, Mμ]
    · rfl
  -- the set `{0} × closedBall 0 1` has infinite mass and `g ≥ exp (-π)` on it
  set S : Set (VS 1 × RN 1) := {0} ×ˢ Metric.closedBall (0 : RN 1) 1 with hS
  have hSm : MeasurableSet S := (measurableSet_singleton _).prod Metric.isClosed_closedBall.measurableSet
  have hνS : ν1 b0 1 S = ⊤ := by
    rw [ν1, hS, Measure.prod_prod, νY_zero_singleton]
    exact ENNReal.top_mul (Metric.measure_closedBall_pos _ _ one_pos).ne'
  have hind : Integrable (S.indicator fun _ => Real.exp (-π)) (ν1 b0 1) := by
    refine hg.mono' ((measurable_const.indicator hSm).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Real.norm_of_nonneg (Real.exp_pos _).le]
      obtain ⟨h1, h2⟩ := hv
      have h1' : v.1 = 0 := h1
      have h2' : ‖v.2‖ ≤ 1 := by simpa using h2
      apply Real.exp_le_exp.2
      rw [norm_toES_sq, h1']
      simp only [norm_zero]
      have : ‖v.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.2]
      nlinarith [Real.pi_pos]
    · rw [Set.indicator_of_notMem hv]
      simp only [norm_zero]
      exact (Real.exp_pos _).le
  rw [integrable_indicator_iff hSm] at hind
  have hfin := (integrable_const_iff.1 hind).resolve_left (Real.exp_pos _).ne'
  have := hfin.measure_univ_lt_top
  rw [Measure.restrict_apply_univ, hνS] at this
  exact lt_irrefl ⊤ this

end U11M6

end
