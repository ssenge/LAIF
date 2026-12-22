import Mathlib

/-!
# Two prototypes: global dynamics of the head flow

With `σ` the logistic function, `φ(b) = E σ′(bG)` for a standard Gaussian `G` and `ψ(b) = b φ(b)`, the two
prototype head flow on jointly Gaussian whitened views with cross moment `R` is
`w′ = (2/τ_s) [(1/τ_t) φ(2|w|/τ_t) R w - (1/τ_s) φ(2|w|/τ_s) w]`.

* `stein_views`, `flow_closed_form`: Gaussian integration by parts and the closed form of the flow.
* `phi_pos`, `continuous_phi`, `phi_strictAntiOn`, `psi_strictMonoOn`, `tendsto_psi_div`, `tendsto_psi_atTop`.
* `ratio_strictAnti`: for `κ > 1`, `b ↦ ψ(κb)/ψ(b)` is strictly decreasing on `(0, ∞)`.
* `fixed_point_unique`, `no_fixed_point`: the positive roots of `ρ ψ(2r/τ_t) = ψ(2r/τ_s)`.
* `collapse`, `converge_nonzero`: global behaviour of every solution.
-/

namespace DinoTemp
namespace TwoProto

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology RealInnerProductSpace

/-! ## The derivative of the logistic function -/

/-- `σ′ = σ (1 - σ)`. -/
noncomputable def sig' (x : ℝ) : ℝ := sigmoid x * (1 - sigmoid x)

/-- `σ″`. -/
noncomputable def sig'' (x : ℝ) : ℝ := sig' x * (1 - 2 * sigmoid x)

theorem sig'_eq (x : ℝ) : sig' x = 1 / (2 * cosh x + 2) := by
  have h1 : (0 : ℝ) < 1 + exp (-x) := by positivity
  have h2 : (0 : ℝ) < 2 * cosh x + 2 := by have := cosh_pos x; positivity
  have he : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  unfold sig' sigmoid
  rw [cosh_eq]
  rw [cosh_eq] at h2
  field_simp
  linear_combination he

theorem sig'_pos (x : ℝ) : 0 < sig' x := by
  rw [sig'_eq]; have := cosh_pos x; positivity

theorem sig'_le (x : ℝ) : sig' x ≤ 1 / 4 := by
  rw [sig'_eq]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_cosh x])

theorem abs_sig'_le (x : ℝ) : ‖sig' x‖ ≤ 1 / 4 := by
  rw [Real.norm_of_nonneg (sig'_pos x).le]; exact sig'_le x

theorem abs_sig''_le (x : ℝ) : ‖sig'' x‖ ≤ 1 / 4 := by
  have h1 : ‖1 - 2 * sigmoid x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sigmoid_pos x, sigmoid_lt_one x]
  unfold sig''
  rw [norm_mul]
  calc ‖sig' x‖ * ‖1 - 2 * sigmoid x‖ ≤ (1 / 4) * 1 :=
        mul_le_mul (abs_sig'_le x) h1 (norm_nonneg _) (by norm_num)
    _ = 1 / 4 := by ring

theorem hasDerivAt_sig (x : ℝ) : HasDerivAt sigmoid (sig' x) x := hasDerivAt_sigmoid x

theorem hasDerivAt_sig' (x : ℝ) : HasDerivAt sig' (sig'' x) x := by
  have h := (hasDerivAt_sig x).mul ((hasDerivAt_sig x).const_sub 1)
  refine h.congr_deriv ?_
  unfold sig'' sig'; ring

@[fun_prop] theorem continuous_sig : Continuous sigmoid :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_sig x).continuousAt

@[fun_prop] theorem continuous_sig' : Continuous sig' :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_sig' x).continuousAt

@[fun_prop] theorem continuous_sig'' : Continuous sig'' := by
  unfold sig''; fun_prop

/-! ## Gaussian integration by parts in one variable -/

/-- The standard Gaussian law. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The standard Gaussian density. -/
noncomputable def dens (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem dens_eq (x : ℝ) : dens x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [dens, gaussianPDFReal]

theorem dens_pos (x : ℝ) : 0 < dens x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem dens_le (x : ℝ) : dens x ≤ (√(2 * π))⁻¹ := by
  rw [dens_eq]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  nlinarith [sq_nonneg x]

@[fun_prop] theorem continuous_dens : Continuous dens := by
  have : dens = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext dens_eq
  rw [this]; fun_prop

theorem hasDerivAt_dens (x : ℝ) : HasDerivAt dens (-x * dens x) x := by
  have : dens = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext dens_eq
  rw [this]
  have h := ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).const_mul (√(2 * π))⁻¹
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  push_cast; ring

theorem integral_γ (f : ℝ → ℝ) : ∫ x, f x ∂γ = ∫ x, dens x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

theorem integrable_γ_iff (f : ℝ → ℝ) : Integrable f γ ↔ Integrable (fun x => dens x * f x) := by
  unfold γ
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp [gaussianPDF, dens, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]

/-- `E[G g(G)] = E[g′(G)]`. -/
theorem stein_std (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : Integrable g γ)
    (h1 : Integrable g' γ) (h2 : Integrable (fun x => x * g x) γ) :
    ∫ x, x * g x ∂γ = ∫ x, g' x ∂γ := by
  rw [integrable_γ_iff] at h0 h1 h2
  rw [integral_γ, integral_γ]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := dens) (u' := g')
    (v' := fun x => -x * dens x) (fun x _ => hg x) (fun x _ => hasDerivAt_dens x)
    (h2.neg.congr (ae_of_all _ fun x => by simp; ring))
    (h1.congr (ae_of_all _ fun x => by simp [mul_comm]))
    (h0.congr (ae_of_all _ fun x => by simp [mul_comm]))
  have e1 : ∫ x, g x * (-x * dens x) = -∫ x, dens x * (x * g x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  have e2 : ∫ x, g' x * dens x = ∫ x, dens x * g' x := by simp only [mul_comm]
  rw [e1, e2] at key
  linarith

/-! ## The functions `φ` and `ψ` -/

/-- `φ(b) = E σ′(bG)`. -/
noncomputable def phi (b : ℝ) : ℝ := ∫ x, sig' (b * x) ∂γ

/-- `ψ(b) = b φ(b)`. -/
noncomputable def psi (b : ℝ) : ℝ := b * phi b

/-- `E[G² σ′(bG)]`. -/
noncomputable def mom (b : ℝ) : ℝ := ∫ x, x ^ 2 * sig' (b * x) ∂γ

theorem integrable_of_le (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) : Integrable f γ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

theorem integrable_id_γ : Integrable (fun x : ℝ => x) γ :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

theorem integrable_sq_γ : Integrable (fun x : ℝ => x ^ 2) γ :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

theorem integrable_phi (b : ℝ) : Integrable (fun x => sig' (b * x)) γ :=
  integrable_of_le _ (by fun_prop) _ fun x => abs_sig'_le _

theorem integrable_mom (b : ℝ) : Integrable (fun x => x ^ 2 * sig' (b * x)) γ :=
  integrable_sq_γ.mul_bdd (c := 1 / 4) (by fun_prop : Continuous fun x => sig' (b * x)).aestronglyMeasurable
    (ae_of_all _ fun x => abs_sig'_le _)

theorem phi_pos (b : ℝ) : 0 < phi b := by
  rw [phi, integral_γ]
  have hc : Continuous fun x => dens x * sig' (b * x) := by fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hc ((integrable_γ_iff _).1 (integrable_phi b))
    (fun x => (mul_pos (dens_pos x) (sig'_pos _)).le) (mul_pos (dens_pos _) (sig'_pos _)).ne'

theorem phi_le (b : ℝ) : phi b ≤ 1 / 4 := by
  refine (integral_mono (integrable_phi b) (integrable_const (1 / 4 : ℝ)) fun x => sig'_le _).trans_eq ?_
  simp

theorem phi_zero : phi 0 = 1 / 4 := by
  have : sig' 0 = 1 / 4 := by rw [sig'_eq, cosh_zero]; norm_num
  simp [phi, this]

@[fun_prop] theorem continuous_phi : Continuous phi := by
  refine continuous_of_dominated (F := fun b x => sig' (b * x)) (bound := fun _ => 1 / 4)
    (fun b => (integrable_phi b).aestronglyMeasurable) (fun b => ae_of_all _ fun x => abs_sig'_le _)
    (integrable_const _) (ae_of_all _ fun x => by fun_prop)

@[fun_prop] theorem continuous_psi : Continuous psi := by
  unfold psi; fun_prop

theorem psi_pos {b : ℝ} (hb : 0 < b) : 0 < psi b := mul_pos hb (phi_pos b)

theorem sig'_lt_of_abs_lt {x y : ℝ} (h : |x| < |y|) : sig' y < sig' x := by
  rw [sig'_eq, sig'_eq]
  have := cosh_lt_cosh.2 h
  have := cosh_pos x
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `φ` is strictly decreasing on `[0, ∞)`. -/
theorem phi_strictAntiOn : StrictAntiOn phi (Ici 0) := by
  intro a ha b hb hab
  have hle : ∀ x, sig' (b * x) ≤ sig' (a * x) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (sig'_lt_of_abs_lt ?_).le
    rw [abs_mul, abs_mul, abs_of_nonneg (mem_Ici.1 ha), abs_of_nonneg (mem_Ici.1 hb)]
    exact mul_lt_mul_of_pos_right hab (abs_pos.2 hx)
  have h1 : sig' (b * 1) < sig' (a * 1) := by
    refine sig'_lt_of_abs_lt ?_
    rw [mul_one, mul_one, abs_of_nonneg (mem_Ici.1 ha), abs_of_nonneg (mem_Ici.1 hb)]; exact hab
  rw [← sub_pos]
  unfold phi
  rw [← integral_sub (integrable_phi a) (integrable_phi b), integral_γ]
  have hc : Continuous fun x => dens x * (sig' (a * x) - sig' (b * x)) := by fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
    ((integrable_γ_iff _).1 ((integrable_phi a).sub (integrable_phi b)))
    (fun x => mul_nonneg (dens_pos x).le (sub_nonneg.2 (hle x)))
    (mul_pos (dens_pos _) (sub_pos.2 h1)).ne'

theorem hasDerivAt_phi (b : ℝ) : HasDerivAt phi (∫ x, x * sig'' (b * x) ∂γ) b := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun b x => sig' (b * x))
    (F' := fun b x => x * sig'' (b * x)) (bound := fun x => ‖x‖ * (1 / 4)) (s := univ) univ_mem
    (Eventually.of_forall fun b => (integrable_phi b).aestronglyMeasurable) (integrable_phi b)
    (by fun_prop : Continuous fun x => x * sig'' (b * x)).aestronglyMeasurable ?_
    (integrable_id_γ.norm.mul_const _) ?_).2
  · refine ae_of_all _ fun x c _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_sig''_le _) (norm_nonneg _)
  · refine ae_of_all _ fun x c _ => ?_
    have := (hasDerivAt_sig' (c * x)).comp c ((hasDerivAt_id c).mul_const x)
    refine this.congr_deriv ?_
    ring

/-- `ψ′(b) = E[G² σ′(bG)]`. -/
theorem hasDerivAt_psi (b : ℝ) : HasDerivAt psi (mom b) b := by
  have h := (hasDerivAt_id b).mul (hasDerivAt_phi b)
  refine h.congr_deriv ?_
  have hg : ∀ x : ℝ, HasDerivAt (fun x => x * sig' (b * x)) (sig' (b * x) + b * (x * sig'' (b * x))) x := by
    intro x
    have := (hasDerivAt_id x).mul ((hasDerivAt_sig' (b * x)).comp x ((hasDerivAt_id x).const_mul b))
    refine this.congr_deriv ?_
    simp only [id, Function.comp]; ring
  have i1 : Integrable (fun x => x * sig'' (b * x)) γ :=
    integrable_id_γ.mul_bdd (c := 1 / 4) (by fun_prop : Continuous fun x => sig'' (b * x)).aestronglyMeasurable
      (ae_of_all _ fun x => abs_sig''_le _)
  have i0 : Integrable (fun x => x * sig' (b * x)) γ :=
    integrable_id_γ.mul_bdd (c := 1 / 4) (by fun_prop : Continuous fun x => sig' (b * x)).aestronglyMeasurable
      (ae_of_all _ fun x => abs_sig'_le _)
  have e : (fun x => x * (x * sig' (b * x))) = fun x => x ^ 2 * sig' (b * x) := by funext x; ring
  have st := stein_std _ _ hg i0 ((integrable_phi b).add (i1.const_mul b)) (e ▸ integrable_mom b)
  rw [integral_add (integrable_phi b) (i1.const_mul b), integral_const_mul, e] at st
  simp only [one_mul, id]
  unfold mom phi
  linarith

theorem mom_pos (b : ℝ) : 0 < mom b := by
  rw [mom, integral_γ]
  have hc : Continuous fun x => dens x * (x ^ 2 * sig' (b * x)) := by fun_prop
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1) hc ((integrable_γ_iff _).1 (integrable_mom b))
    (fun x => mul_nonneg (dens_pos x).le (mul_nonneg (sq_nonneg _) (sig'_pos _).le)) ?_
  exact (mul_pos (dens_pos _) (mul_pos (by norm_num) (sig'_pos _))).ne'

/-- `ψ` is strictly increasing. -/
theorem psi_strictMono : StrictMono psi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_psi mom_pos

theorem psi_strictMonoOn : StrictMonoOn psi (Ici 0) := psi_strictMono.strictMonoOn _

theorem tendsto_psi_div : Tendsto (fun b => psi b / b) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
  have h : Tendsto phi (𝓝[≠] 0) (𝓝 (1 / 4)) :=
    phi_zero ▸ continuous_phi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [psi, mul_div_cancel_left₀ _ (by simpa using hb)]

theorem integrable_sig' : Integrable sig' := by
  refine integrable_inv_one_add_sq.mono' continuous_sig'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sig'_pos x).le, sig'_eq, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h1 := one_le_cosh x
  have h2 : 1 + x ^ 2 / 2 ≤ cosh x := by
    have hh : cosh x = 1 + 2 * sinh (|x| / 2) ^ 2 := by
      have := cosh_two_mul (|x| / 2)
      rw [show 2 * (|x| / 2) = |x| by ring, cosh_sq, cosh_abs] at this
      linarith
    have h4 : |x| / 2 ≤ sinh (|x| / 2) := self_le_sinh_iff.2 (by positivity)
    have h5 := mul_self_le_mul_self (by positivity) h4
    nlinarith [sq_abs x]
  nlinarith

theorem integral_sig' : ∫ x, sig' x = 1 := by
  have := integral_of_hasDerivAt_of_tendsto hasDerivAt_sig integrable_sig' tendsto_sigmoid_atBot
    tendsto_sigmoid_atTop
  simpa using this

theorem psi_eq {b : ℝ} (hb : 0 < b) : psi b = ∫ u, dens (b⁻¹ * u) * sig' u := by
  have h := Measure.integral_comp_mul_left (fun u => dens (b⁻¹ * u) * sig' u) b
  simp only [inv_mul_cancel_left₀ hb.ne'] at h
  rw [psi, phi, integral_γ, h, abs_of_pos (inv_pos.2 hb), smul_eq_mul, mul_inv_cancel_left₀ hb.ne']

/-- `ψ(b) → 1/√(2π)`. -/
theorem tendsto_psi_atTop : Tendsto psi atTop (𝓝 (1 / √(2 * π))) := by
  have h : Tendsto (fun b : ℝ => ∫ u, dens (b⁻¹ * u) * sig' u) atTop (𝓝 (∫ u, dens 0 * sig' u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => (√(2 * π))⁻¹ * sig' u)
      (Eventually.of_forall fun b => (by fun_prop : Continuous fun u => dens (b⁻¹ * u) * sig' u).aestronglyMeasurable)
      (Eventually.of_forall fun b => ae_of_all _ fun u => ?_) (integrable_sig'.const_mul _)
      (ae_of_all _ fun u => ?_)
    · rw [Real.norm_of_nonneg (mul_pos (dens_pos _) (sig'_pos _)).le]
      exact mul_le_mul_of_nonneg_right (dens_le _) (sig'_pos _).le
    · have : Tendsto (fun b : ℝ => b⁻¹ * u) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const u
      exact ((continuous_dens.tendsto 0).comp this).mul_const _
  have e : ∫ u, dens 0 * sig' u = 1 / √(2 * π) := by
    rw [integral_const_mul, integral_sig', dens_eq]; simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [psi_eq hb]

/-! ## The ratio `ψ(κb)/ψ(b)` -/

theorem cosh_mul_lt {a b x y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 ≤ y) (hxy : y < x) :
    cosh (a * x) * cosh (b * y) < cosh (b * x) * cosh (a * y) := by
  have prod : ∀ s t : ℝ, cosh s * cosh t = (cosh (s + t) + cosh (s - t)) / 2 := fun s t => by
    rw [cosh_add, cosh_sub]; ring
  rw [prod, prod]
  have hx : 0 < x := lt_of_le_of_lt hy hxy
  have h1 : cosh (a * x + b * y) < cosh (b * x + a * y) := by
    refine cosh_lt_cosh.2 ?_
    have p1 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx.le) (mul_nonneg (ha.trans hab).le hy)
    have p2 : 0 ≤ b * x + a * y := add_nonneg (mul_nonneg (ha.trans hab).le hx.le) (mul_nonneg ha.le hy)
    rw [abs_of_nonneg p1, abs_of_nonneg p2]
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hxy)]
  have h2 : cosh (a * x - b * y) ≤ cosh (b * x - a * y) := by
    refine cosh_le_cosh.2 ?_
    have p : 0 ≤ b * x - a * y := by
      nlinarith [mul_pos (sub_pos.2 hab) hx, mul_nonneg ha.le (sub_pos.2 hxy).le]
    rw [abs_of_nonneg p, abs_le]
    constructor
    · nlinarith [mul_pos (sub_pos.2 hab) (add_pos_of_pos_of_nonneg hx hy)]
    · nlinarith [mul_pos (add_pos ha (ha.trans hab)) (sub_pos.2 hxy)]
  linarith

theorem sig'_cross {a b x y : ℝ} (ha : 0 < a) (hab : a < b) (hxy : |y| < |x|) :
    sig' (b * x) * sig' (a * y) < sig' (a * x) * sig' (b * y) := by
  have half : ∀ c z : ℝ, 0 < c → sig' (c * z) = 1 / (4 * cosh (c / 2 * |z|) ^ 2) := by
    intro c z hc
    rw [sig'_eq]
    congr 1
    have h1 : cosh (c * z) = cosh (2 * (c / 2 * |z|)) := by
      rw [← cosh_abs (c * z), abs_mul, abs_of_pos hc]; congr 1; ring
    rw [h1, cosh_two_mul, sinh_sq]; ring
  have hb : 0 < b := ha.trans hab
  rw [half b x hb, half a y ha, half a x ha, half b y hb]
  have key := cosh_mul_lt (a := a / 2) (b := b / 2) (by linarith) (by linarith) (abs_nonneg y) hxy
  have p1 : 0 < cosh (a / 2 * |x|) * cosh (b / 2 * |y|) := mul_pos (cosh_pos _) (cosh_pos _)
  have sq := mul_self_lt_mul_self p1.le key
  have := cosh_pos (a / 2 * |x|)
  have := cosh_pos (b / 2 * |y|)
  rw [div_mul_div_comm, div_mul_div_comm, one_mul]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  nlinarith

theorem sq_lt_iff_abs {x y : ℝ} : y ^ 2 < x ^ 2 ↔ |y| < |x| := sq_lt_sq

/-- Correlation inequality: the weighted second moment of `G` under the weight `σ′(bG)` decreases in `b`. -/
theorem mom_mul_phi_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : mom b * phi a < mom a * phi b := by
  set F : ℝ × ℝ → ℝ := fun p =>
    (p.1 ^ 2 - p.2 ^ 2) * (sig' (a * p.1) * sig' (b * p.2) - sig' (b * p.1) * sig' (a * p.2)) with hF
  have hnn : ∀ p, 0 ≤ F p := by
    intro p
    rcases lt_trichotomy |p.2| |p.1| with h | h | h
    · refine mul_nonneg (sub_nonneg.2 (sq_lt_iff_abs.2 h).le) (sub_nonneg.2 (sig'_cross ha hab h).le)
    · have : p.1 ^ 2 = p.2 ^ 2 := by rw [← sq_abs p.1, ← sq_abs p.2, h]
      simp [hF, this]
    · have h2 := (sig'_cross ha hab h).le
      refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (sq_lt_iff_abs.2 h).le) (sub_nonpos.2 ?_)
      linarith [h2, mul_comm (sig' (a * p.1)) (sig' (b * p.2)), mul_comm (sig' (b * p.1)) (sig' (a * p.2))]
  have hFc : Continuous F := by rw [hF]; fun_prop
  have i1 := (integrable_mom a).mul_prod (integrable_phi b)
  have i2 := (integrable_mom b).mul_prod (integrable_phi a)
  have i3 := (integrable_phi b).mul_prod (integrable_mom a)
  have i4 := (integrable_phi a).mul_prod (integrable_mom b)
  have eF : F = fun p =>
      (p.1 ^ 2 * sig' (a * p.1) * sig' (b * p.2) - p.1 ^ 2 * sig' (b * p.1) * sig' (a * p.2))
      + (sig' (b * p.1) * (p.2 ^ 2 * sig' (a * p.2)) - sig' (a * p.1) * (p.2 ^ 2 * sig' (b * p.2))) := by
    funext p; simp only [hF]; ring
  have i12 := i1.sub i2
  have i34 := i3.sub i4
  have iF : Integrable F (γ.prod γ) := by rw [eF]; exact i12.add i34
  have val : ∫ p, F p ∂(γ.prod γ) = 2 * (mom a * phi b - mom b * phi a) := by
    have s1 := integral_add i12 i34
    have s2 := integral_sub i1 i2
    have s3 := integral_sub i3 i4
    simp only [Pi.sub_apply] at s1
    rw [eF, s1, s2, s3,
      integral_prod_mul (μ := γ) (ν := γ) (fun x => x ^ 2 * sig' (a * x)) (fun x => sig' (b * x)),
      integral_prod_mul (μ := γ) (ν := γ) (fun x => x ^ 2 * sig' (b * x)) (fun x => sig' (a * x)),
      integral_prod_mul (μ := γ) (ν := γ) (fun x => sig' (b * x)) (fun x => x ^ 2 * sig' (a * x)),
      integral_prod_mul (μ := γ) (ν := γ) (fun x => sig' (a * x)) (fun x => x ^ 2 * sig' (b * x))]
    unfold mom phi; ring
  have pos : 0 < ∫ p, F p ∂(γ.prod γ) := by
    rw [integral_pos_iff_support_of_nonneg hnn iF]
    have ho : IsOpen (Function.support F) := hFc.isOpen_support
    have hne : (Function.support F).Nonempty := by
      refine ⟨(1, 0), ?_⟩
      have h := sig'_cross (x := 1) (y := 0) ha hab (by simp)
      simp only [Function.mem_support, hF]
      refine mul_ne_zero (by norm_num) (sub_ne_zero.2 h.ne')
    have hγ : γ.IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    exact ho.measure_pos _ hne
  rw [val] at pos
  linarith

/-- For `κ > 1` the ratio `ψ(κb)/ψ(b)` is strictly decreasing on `(0, ∞)`. -/
theorem ratio_strictAnti {κ : ℝ} (hκ : 1 < κ) : StrictAntiOn (fun b => psi (κ * b) / psi b) (Ioi 0) := by
  have hk : 0 < κ := by linarith
  have hd : ∀ b ∈ Ioi (0 : ℝ), HasDerivAt (fun b => psi (κ * b) / psi b)
      ((mom (κ * b) * κ * psi b - psi (κ * b) * mom b) / psi b ^ 2) b := by
    intro b hb
    have h1 : HasDerivAt (fun b => psi (κ * b)) (mom (κ * b) * κ) b := by
      have := (hasDerivAt_psi (κ * b)).comp b ((hasDerivAt_id b).const_mul κ)
      simpa [Function.comp_def] using this
    exact h1.div (hasDerivAt_psi b) (psi_pos hb).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun b hb => (hd b hb).continuousAt.continuousWithinAt) fun b hb => ?_
  rw [interior_Ioi] at hb
  rw [(hd b hb).deriv]
  have hb' : 0 < b := hb
  refine div_neg_of_neg_of_pos ?_ (pow_pos (psi_pos hb') 2)
  have h := mom_mul_phi_lt (a := b) (b := κ * b) hb' (by nlinarith)
  have h2 := mul_lt_mul_of_pos_left h (mul_pos hk hb')
  simp only [psi]
  nlinarith

theorem psi_scale_lt {κ b : ℝ} (hκ : 1 < κ) (hb : 0 < b) : psi (κ * b) < κ * psi b := by
  have h : b < κ * b := by nlinarith
  have := phi_strictAntiOn (mem_Ici.2 hb.le) (mem_Ici.2 (by linarith : 0 ≤ κ * b)) h
  unfold psi
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- Uniform negativity of the radial drift on the collapse side. -/
theorem drift_collapse {ρ κ b0 : ℝ} (hρ : ρ < 1) (hκ : 0 < κ) (hρκ : ρ * κ ≤ 1) (hb0 : 0 < b0) :
    ∃ c > 0, ∀ b, b0 ≤ b → ρ * psi (κ * b) ≤ (1 - c) * psi b := by
  by_cases h0 : ρ ≤ 0
  · refine ⟨1, one_pos, fun b hb => ?_⟩
    have : 0 < psi (κ * b) := psi_pos (mul_pos hκ (hb0.trans_le hb))
    simpa using mul_nonpos_of_nonpos_of_nonneg h0 this.le
  push Not at h0
  by_cases h1 : κ ≤ 1
  · refine ⟨1 - ρ, by linarith, fun b hb => ?_⟩
    have hb' : 0 < b := hb0.trans_le hb
    have : psi (κ * b) ≤ psi b := psi_strictMono.monotone (by nlinarith)
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left this h0.le
  push Not at h1
  set q := psi (κ * b0) / psi b0 with hq
  have hqκ : q < κ := (div_lt_iff₀ (psi_pos hb0)).2 (psi_scale_lt h1 hb0)
  refine ⟨1 - ρ * q, by have := mul_lt_mul_of_pos_left hqκ h0; linarith, fun b hb => ?_⟩
  have hb' : 0 < b := hb0.trans_le hb
  have h := (ratio_strictAnti h1).antitoneOn (mem_Ioi.2 hb0) (mem_Ioi.2 hb') hb
  have h2 : psi (κ * b) ≤ q * psi b := (div_le_iff₀ (psi_pos hb')).1 h
  rw [sub_sub_cancel, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 h0.le

/-! ## The fixed radius -/

theorem exists_root {ρ κ : ℝ} (hρ : ρ < 1) (hκ : 1 < κ) (hρκ : 1 < ρ * κ) :
    ∃ b > 0, ρ * psi (κ * b) = psi b := by
  have hk : 0 < κ := by linarith
  have hρ0 : 0 < ρ := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hk.le; linarith
  set f := fun b => psi (κ * b) / psi b with hf
  have hc : ContinuousOn f (Ioi 0) := fun b hb =>
    ((continuous_psi.comp (continuous_const.mul continuous_id)).continuousAt.div
      continuous_psi.continuousAt (psi_pos hb).ne').continuousWithinAt
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 κ) := by
    have h : Tendsto (fun b => κ * phi (κ * b) / phi b) (𝓝[>] 0) (𝓝 κ) := by
      have : ContinuousAt (fun b => κ * phi (κ * b) / phi b) 0 :=
        (by fun_prop : Continuous fun b => κ * phi (κ * b)).continuousAt.div continuous_phi.continuousAt
          (phi_pos 0).ne'
      have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [(phi_pos 0).ne'] using this
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    simp only [hf, psi]
    have := (phi_pos b).ne'
    have := hb.ne'
    field_simp
  have h1 : Tendsto f atTop (𝓝 1) := by
    have hL : (1 / √(2 * π)) ≠ 0 := by positivity
    have := (tendsto_psi_atTop.comp (tendsto_id.const_mul_atTop hk)).div tendsto_psi_atTop hL
    rwa [div_self hL] at this
  have hinv : 1 / ρ < κ := by rw [div_lt_iff₀ hρ0]; linarith
  have hinv1 : 1 < 1 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  obtain ⟨x, hx1, hx0⟩ := ((h0.eventually (lt_mem_nhds hinv)).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy1, hy0⟩ := ((h1.eventually (gt_mem_nhds hinv1)).and (eventually_gt_atTop 0)).exists
  have hx0' : (0 : ℝ) < x := hx0
  have hsub : uIcc x y ⊆ Ioi 0 := fun z hz => lt_of_lt_of_le (lt_min hx0' hy0) hz.1
  obtain ⟨b, hb, e⟩ := intermediate_value_uIcc (hc.mono hsub) (mem_uIcc.2 (Or.inr ⟨hy1.le, hx1.le⟩))
  have hb0 : 0 < b := hsub hb
  refine ⟨b, hb0, ?_⟩
  simp only [hf] at e
  rw [div_eq_div_iff (psi_pos hb0).ne' hρ0.ne'] at e
  linarith

/-- For `0 < ρ < 1` and `τ_t < ρ τ_s` there is exactly one positive root of `ρ ψ(2r/τ_t) = ψ(2r/τ_s)`. -/
theorem fixed_point_unique {ρ tt ts : ℝ} (hρ : ρ < 1) (htt : 0 < tt) (hts : 0 < ts) (h : tt < ρ * ts) :
    ∃! r : ℝ, 0 < r ∧ ρ * psi (2 * r / tt) = psi (2 * r / ts) := by
  have hρ0 : 0 < ρ := by
    by_contra h'; push Not at h'
    have := mul_nonpos_of_nonpos_of_nonneg h' hts.le; linarith
  have hκ : 1 < ts / tt := by
    rw [lt_div_iff₀ htt]; nlinarith
  have hρκ : 1 < ρ * (ts / tt) := by rw [← mul_div_assoc, lt_div_iff₀ htt]; linarith
  have e : ∀ r, 2 * r / tt = ts / tt * (2 * r / ts) := fun r => by field_simp
  obtain ⟨b, hb, eb⟩ := exists_root hρ hκ hρκ
  have hr : 2 * (ts * b / 2) / ts = b := by field_simp
  refine ⟨ts * b / 2, ⟨by positivity, by rw [e, hr]; exact eb⟩, ?_⟩
  rintro r ⟨hr0, er⟩
  have hbr : 0 < 2 * r / ts := by positivity
  have ratio : ∀ c, 0 < c → ρ * psi (ts / tt * c) = psi c → psi (ts / tt * c) / psi c = 1 / ρ := by
    intro c hc hcc
    rw [div_eq_div_iff (psi_pos hc).ne' hρ0.ne']; linarith
  have := (ratio_strictAnti hκ).injOn (mem_Ioi.2 hbr) (mem_Ioi.2 hb)
    (show psi (ts / tt * (2 * r / ts)) / psi (2 * r / ts) = psi (ts / tt * b) / psi b by
      rw [ratio _ hbr (e r ▸ er), ratio _ hb eb])
  rw [← this]; field_simp

/-- For `ρ < 1` and `τ_t ≥ ρ τ_s` there is no positive root. -/
theorem no_fixed_point {ρ tt ts : ℝ} (hρ : ρ < 1) (htt : 0 < tt) (hts : 0 < ts) (h : ρ * ts ≤ tt) :
    ¬ ∃ r : ℝ, 0 < r ∧ ρ * psi (2 * r / tt) = psi (2 * r / ts) := by
  rintro ⟨r, hr, er⟩
  have hb : 0 < 2 * r / ts := by positivity
  have hρκ : ρ * (ts / tt) ≤ 1 := by rw [← mul_div_assoc, div_le_one htt]; exact h
  obtain ⟨c, hc, hd⟩ := drift_collapse hρ (div_pos hts htt) hρκ hb
  have := hd _ le_rfl
  rw [show ts / tt * (2 * r / ts) = 2 * r / tt by field_simp, er] at this
  nlinarith [mul_pos hc (psi_pos hb)]

/-- At `ρ = 1` and `τ_t < τ_s` there is no positive root either. -/
theorem no_root_at_one {tt ts : ℝ} (htt : 0 < tt) (h : tt < ts) :
    ¬ ∃ r : ℝ, 0 < r ∧ 1 * psi (2 * r / tt) = psi (2 * r / ts) := by
  rintro ⟨r, hr, er⟩
  rw [one_mul] at er
  have hts : 0 < ts := htt.trans h
  have := psi_strictMono.injective er
  rw [div_eq_div_iff htt.ne' hts.ne'] at this
  nlinarith [mul_pos hr (sub_pos.2 h)]

/-! ## Differential inequalities -/

/-- A function that does not increase while above `M` and starts below `M` stays below `M`. -/
theorem stays_below {f f' : ℝ → ℝ} {T M : ℝ} (hc : ContinuousOn f (Ici T))
    (hd : ∀ t, T < t → HasDerivAt f (f' t) t) (h0 : f T ≤ M) (h : ∀ t, T < t → M < f t → f' t ≤ 0) :
    ∀ t, T ≤ t → f t ≤ M := by
  intro t1 ht1
  by_contra hcon
  push Not at hcon
  set S := Icc T t1 ∩ f ⁻¹' Iic M with hS
  have hSc : IsClosed S := (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨T, ⟨le_rfl, ht1⟩, h0⟩
  have hbdd : BddAbove S := ⟨t1, fun x hx => hx.1.2⟩
  obtain ⟨hs, hsM⟩ := hSc.csSup_mem hne hbdd
  set s := sSup S with hsdef
  have hlt : s < t1 := lt_of_le_of_ne hs.2 fun e => by
    rw [e] at hsM; exact absurd (mem_Iic.1 hsM) (not_le.2 hcon)
  have habove : ∀ x, s < x → x ≤ t1 → M < f x := by
    intro x hx hx1
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hbdd ⟨⟨hs.1.trans hx.le, hx1⟩, hle⟩) (not_le.2 hx)
  have anti : AntitoneOn f (Icc s t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc _ _)
      (hc.mono fun x hx => hs.1.trans hx.1) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hd x (hs.1.trans_lt hx.1)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact h x (hs.1.trans_lt hx.1) (habove x hx.1 hx.2.le)
  have := anti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
  exact absurd (this.trans hsM) (not_le.2 hcon)

/-- A function that increases at a definite rate while below `l` is eventually at least `l`. -/
theorem eventually_above {f f' : ℝ → ℝ} {T l δ : ℝ} (hδ : 0 < δ) (hd : ∀ t, T ≤ t → HasDerivAt f (f' t) t)
    (h : ∀ t, T ≤ t → f t ≤ l → δ ≤ f' t) : ∀ᶠ t in atTop, l ≤ f t := by
  have hc : ContinuousOn f (Ici T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hex : ∃ t0, T ≤ t0 ∧ l < f t0 := by
    by_contra hcon
    push Not at hcon
    set t := T + (|l - f T| + 1) / δ with ht
    have hTt : T ≤ t := le_add_of_nonneg_right (by positivity)
    have mono : MonotoneOn (fun x => f x - δ * x) (Icc T t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => f' x - δ) (convex_Icc _ _)
        ((hc.mono Icc_subset_Ici_self).sub (by fun_prop)) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (((hd x hx.1.le).sub ((hasDerivAt_id x).const_mul δ)).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hx
        exact sub_nonneg.2 (h x hx.1.le (hcon x hx.1.le))
    have h1 := mono (left_mem_Icc.2 hTt) (right_mem_Icc.2 hTt) hTt
    have h2 : δ * t = δ * T + (|l - f T| + 1) := by rw [ht]; field_simp
    have h3 := hcon t hTt
    have := le_abs_self (l - f T)
    simp only at h1
    linarith
  obtain ⟨t0, ht0, hl⟩ := hex
  have hstay : ∀ t, t0 ≤ t → -f t ≤ -l := by
    refine stays_below (f := fun t => -f t) (f' := fun t => -f' t) (hc.neg.mono (Ici_subset_Ici.2 ht0))
      (fun t ht => (hd t (ht0.trans ht.le)).neg) (by linarith) fun t ht hlt => ?_
    have := h t (ht0.trans ht.le) (by linarith)
    linarith
  filter_upwards [eventually_ge_atTop t0] with t ht
  linarith [hstay t ht]

/-! ## The flow -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient `(1/τ) φ(2|w|/τ)`. -/
noncomputable def coef (τ r : ℝ) : ℝ := (1 / τ) * phi (2 * r / τ)

/-- The vector field of the head flow. -/
noncomputable def field (R : E →L[ℝ] E) (ts tt : ℝ) (w : E) : E :=
  (2 / ts) • (coef tt ‖w‖ • R w - coef ts ‖w‖ • w)

/-- A solution of the head flow on `[0, ∞)`. -/
def IsSol (R : E →L[ℝ] E) (ts tt : ℝ) (w : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt w (field R ts tt (w t)) (Ici 0) t

theorem coef_pos {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : 0 < coef τ r := mul_pos (by positivity) (phi_pos _)

theorem coef_le {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : coef τ r ≤ 1 / τ * (1 / 4) :=
  mul_le_mul_of_nonneg_left (phi_le _) (by positivity)

theorem IsSol.hasDerivAt {R : E →L[ℝ] E} {ts tt : ℝ} {w : ℝ → E} (h : IsSol R ts tt w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt w (field R ts tt (w t)) t :=
  (h t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsSol.continuousOn {R : E →L[ℝ] E} {ts tt : ℝ} {w : ℝ → E} (h : IsSol R ts tt w) :
    ContinuousOn w (Ici 0) := fun t ht => (h t ht).continuousWithinAt

/-- The derivative of `|w|²` along the flow. -/
noncomputable def sqDeriv (R : E →L[ℝ] E) (ts tt : ℝ) (w : E) : ℝ :=
  (4 / ts) * (coef tt ‖w‖ * ⟪w, R w⟫ - coef ts ‖w‖ * ‖w‖ ^ 2)

theorem hasDerivAt_normSq {R : E →L[ℝ] E} {ts tt : ℝ} {w : ℝ → E} (h : IsSol R ts tt w) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ‖w t‖ ^ 2) (sqDeriv R ts tt (w t)) t := by
  refine (h.hasDerivAt ht).norm_sq.congr_deriv ?_
  unfold field sqDeriv
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem sqDeriv_eq {R : E →L[ℝ] E} {ts tt : ℝ} (hts : 0 < ts) (htt : 0 < tt) {w : E} (hw : w ≠ 0) :
    sqDeriv R ts tt w = 2 * ‖w‖ / ts *
      (⟪w, R w⟫ / ‖w‖ ^ 2 * psi (ts / tt * (2 * ‖w‖ / ts)) - psi (2 * ‖w‖ / ts)) := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have e : ts / tt * (2 * ‖w‖ / ts) = 2 * ‖w‖ / tt := by field_simp
  rw [e]
  unfold sqDeriv coef psi
  field_simp
  ring

/-- For `τ_t ≥ ρ τ_s` and `ρ < 1`, where `ρ` bounds the Rayleigh quotient of `R`, every solution tends to `0`. -/
theorem collapse (R : E →L[ℝ] E) (ρ ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt) (hρ : ρ < 1) (hcol : ρ * ts ≤ tt)
    (hray : ∀ v : E, ⟪v, R v⟫ ≤ ρ * ‖v‖ ^ 2) (w : ℝ → E) (hsol : IsSol R ts tt w) :
    Tendsto w atTop (𝓝 0) := by
  have hρκ : ρ * (ts / tt) ≤ 1 := by rw [← mul_div_assoc, div_le_one htt]; exact hcol
  have hκ : 0 < ts / tt := div_pos hts htt
  -- drift bound
  have drift : ∀ b0 > 0, ∃ c > 0, ∀ v : E, v ≠ 0 → b0 ≤ 2 * ‖v‖ / ts →
      sqDeriv R ts tt v ≤ -(2 * ‖v‖ / ts * (c * psi (2 * ‖v‖ / ts))) := by
    intro b0 hb0
    obtain ⟨c, hc, hd⟩ := drift_collapse hρ hκ hρκ hb0
    refine ⟨c, hc, fun v hv hb => ?_⟩
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [sqDeriv_eq hts htt hv, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq : ⟪v, R v⟫ / ‖v‖ ^ 2 ≤ ρ := (div_le_iff₀ (by positivity)).2 (hray v)
    have hpos : 0 < psi (ts / tt * (2 * ‖v‖ / ts)) := psi_pos (mul_pos hκ (by positivity))
    have := mul_le_mul_of_nonneg_right hq hpos.le
    have := hd _ hb
    linarith
  have nonpos : ∀ v : E, sqDeriv R ts tt v ≤ 0 := by
    intro v
    by_cases hv : v = 0
    · simp [sqDeriv, hv]
    have hb : 0 < 2 * ‖v‖ / ts := by have := norm_pos_iff.2 hv; positivity
    obtain ⟨c, hc, hd⟩ := drift _ hb
    have := psi_pos hb
    exact (hd v hv le_rfl).trans (neg_nonpos.2 (by positivity))
  have key : ∀ ε > 0, ∀ᶠ t in atTop, ‖w t‖ ^ 2 ≤ ε := by
    intro ε hε
    have hb0 : 0 < 2 * √ε / ts := by have := sqrt_pos.2 hε; positivity
    obtain ⟨c, hc, hd⟩ := drift _ hb0
    set δ := 2 * √ε / ts * (c * psi (2 * √ε / ts)) with hδ
    have hδ0 : 0 < δ := mul_pos hb0 (mul_pos hc (psi_pos hb0))
    have := eventually_above (f := fun t => -‖w t‖ ^ 2) (f' := fun t => -sqDeriv R ts tt (w t))
      (T := 1) (l := -ε) hδ0 (fun t ht => (hasDerivAt_normSq hsol (by linarith)).neg) (fun t _ hle => by
        have hge : ε ≤ ‖w t‖ ^ 2 := by simpa using hle
        have hr : √ε ≤ ‖w t‖ := by
          rw [← sqrt_sq (norm_nonneg (w t))]; exact sqrt_le_sqrt hge
        have hv : w t ≠ 0 := norm_pos_iff.1 ((sqrt_pos.2 hε).trans_le hr)
        have hb : 2 * √ε / ts ≤ 2 * ‖w t‖ / ts := by
          exact div_le_div_of_nonneg_right (by linarith) hts.le
        have h1 := hd (w t) hv hb
        have h2 : δ ≤ 2 * ‖w t‖ / ts * (c * psi (2 * ‖w t‖ / ts)) :=
          mul_le_mul hb (mul_le_mul_of_nonneg_left (psi_strictMono.monotone hb) hc.le)
            (mul_pos hc (psi_pos hb0)).le (hb0.le.trans hb)
        linarith)
    filter_upwards [this] with t ht
    linarith
  have h2 : Tendsto (fun t => ‖w t‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (by positivity)] with t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := h2.sqrt
  simpa [sqrt_sq (norm_nonneg _)] using this

set_option maxHeartbeats 2000000 in
/-- For `τ_t < ρ₁ τ_s`, with `ρ₁ < 1` a simple top eigenvalue (eigenvector `e`, the Rayleigh quotient on `e^⊥`
at most `ρ₂ < ρ₁`) of the symmetric `R` of norm at most one, every solution with `⟨w(0), e⟩ ≠ 0` tends to
`±r* e`, the sign being that of `⟨w(0), e⟩`, where `r*` is the positive root of `ρ₁ ψ(2r/τ_t) = ψ(2r/τ_s)`. -/
theorem converge_nonzero (R : E →L[ℝ] E) (ρ1 ρ2 ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt) (hρ1 : ρ1 < 1)
    (hsub : tt < ρ1 * ts) (hsym : ∀ x y : E, ⟪R x, y⟫ = ⟪x, R y⟫) (hR : ‖R‖ ≤ 1) (e : E) (he : ‖e‖ = 1)
    (hRe : R e = ρ1 • e) (h21 : ρ2 < ρ1) (hgap : ∀ v : E, ⟪v, e⟫ = 0 → ⟪v, R v⟫ ≤ ρ2 * ‖v‖ ^ 2)
    (w : ℝ → E) (hsol : IsSol R ts tt w) (h0 : ⟪w 0, e⟫ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ρ1 * psi (2 * r / tt) = psi (2 * r / ts) ∧
      (0 < ⟪w 0, e⟫ → Tendsto w atTop (𝓝 (r • e))) ∧
      (⟪w 0, e⟫ < 0 → Tendsto w atTop (𝓝 (-(r • e)))) := by
  have hρ0 : 0 < ρ1 := by
    by_contra h'; push Not at h'
    have := mul_nonpos_of_nonpos_of_nonneg h' hts.le; linarith
  obtain ⟨rs, ⟨hrs, hroot⟩, -⟩ := fixed_point_unique hρ1 htt hts hsub
  refine ⟨rs, hrs, hroot, ?_⟩
  have hκ : 1 < ts / tt := by rw [lt_div_iff₀ htt]; nlinarith
  have hκ0 : 0 < ts / tt := by linarith
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  set a : ℝ → ℝ := fun t => ⟪w t, e⟫ with ha
  set p : ℝ → E := fun t => w t - a t • e with hp
  have hpe : ∀ t, ⟪p t, e⟫ = 0 := fun t => by
    simp only [hp, ha, inner_sub_left, real_inner_smul_left, hee]; ring
  have hwp : ∀ t, w t = a t • e + p t := fun t => by simp [hp]
  have hRpe : ∀ t, ⟪R (p t), e⟫ = 0 := fun t => by
    rw [hsym, hRe, real_inner_smul_right, hpe, mul_zero]
  have hRw : ∀ t, R (w t) = (a t * ρ1) • e + R (p t) := fun t => by
    conv_lhs => rw [hwp t]
    rw [map_add, map_smul, hRe, smul_smul]
  have hnorm : ∀ t, ‖w t‖ ^ 2 = a t ^ 2 + ‖p t‖ ^ 2 := fun t => by
    conv_lhs => rw [hwp t]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm, hpe, norm_smul, he]
    simp
  have hquad : ∀ t, ⟪w t, R (w t)⟫ = ρ1 * a t ^ 2 + ⟪p t, R (p t)⟫ := fun t => by
    rw [hRw t]
    conv_lhs => rw [hwp t]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hee, real_inner_comm (R (p t)) e, hRpe,
      hpe]
    ring
  -- derivatives of the components
  set A : ℝ → ℝ := fun t => coef tt ‖w t‖ with hA
  set B : ℝ → ℝ := fun t => coef ts ‖w t‖ with hB
  have hda : ∀ t, 0 < t → HasDerivAt a ((2 / ts) * (A t * ρ1 - B t) * a t) t := by
    intro t ht
    have h := (hsol.hasDerivAt ht).inner ℝ (hasDerivAt_const t e)
    refine h.congr_deriv ?_
    have : ⟪R (w t), e⟫ = ρ1 * a t := by rw [hsym, hRe, real_inner_smul_right]
    rw [inner_zero_right, zero_add]
    unfold field
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, this]
    simp only [hA, hB, ha]; ring
  have hdp : ∀ t, 0 < t → HasDerivAt p ((2 / ts) • (A t • R (p t) - B t • p t)) t := by
    intro t ht
    have h := (hsol.hasDerivAt ht).sub ((hda t ht).smul_const e)
    refine h.congr_deriv ?_
    unfold field
    rw [hRw t]
    simp only [hp, hA, hB]
    module
  have hdn : ∀ t, 0 < t → HasDerivAt (fun t => ‖p t‖ ^ 2)
      ((4 / ts) * (A t * ⟪p t, R (p t)⟫ - B t * ‖p t‖ ^ 2)) t := by
    intro t ht
    refine (hdp t ht).norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hda2 : ∀ t, 0 < t → HasDerivAt (fun t => a t ^ 2) ((4 / ts) * (A t * ρ1 - B t) * a t ^ 2) t := by
    intro t ht
    refine ((hda t ht).pow 2).congr_deriv ?_
    push_cast; ring
  have hac : ContinuousOn a (Ici 0) := hsol.continuousOn.inner continuousOn_const
  have hpc : ContinuousOn p (Ici 0) := hsol.continuousOn.sub (hac.smul continuousOn_const)
  -- the component along `e` never vanishes
  have ha0 : ∀ t, 0 ≤ t → a t ≠ 0 := by
    set K := (4 / ts) * (1 / ts * (1 / 4)) with hK
    have mono : MonotoneOn (fun t => a t ^ 2 * exp (K * t)) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ((hac.pow 2).mul (by fun_prop))
        (f' := fun t => (4 / ts) * (A t * ρ1 - B t) * a t ^ 2 * exp (K * t) + a t ^ 2 * (exp (K * t) * K))
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht
        have he' : HasDerivAt (fun t => exp (K * t)) (exp (K * t) * K) t := by
          simpa using ((hasDerivAt_id t).const_mul K).exp
        exact ((hda2 t ht).mul he').hasDerivWithinAt
      · have h1 : B t ≤ 1 / ts * (1 / 4) := coef_le hts _
        have h2 : 0 ≤ A t * ρ1 := mul_nonneg (coef_pos htt _).le hρ0.le
        have h3 : 0 ≤ (4 / ts) * (A t * ρ1 - B t) + K := by
          rw [hK, ← mul_add]
          exact mul_nonneg (by positivity) (by linarith)
        have : 0 ≤ ((4 / ts) * (A t * ρ1 - B t) + K) * (a t ^ 2 * exp (K * t)) :=
          mul_nonneg h3 (by positivity)
        linarith
    intro t ht hat
    have h1 := mono (self_mem_Ici) ht ht
    simp only [hat, mul_zero, exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at h1
    have h2 : 0 < a 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith
  -- bounded radius
  have hquad_le : ∀ t, ⟪w t, R (w t)⟫ ≤ ρ1 * ‖w t‖ ^ 2 := fun t => by
    rw [hquad, hnorm]
    have := hgap (p t) (hpe t)
    nlinarith [mul_le_mul_of_nonneg_right h21.le (sq_nonneg ‖p t‖)]
  have hw0 : ∀ t, 0 ≤ t → w t ≠ 0 := fun t ht h => ha0 t ht (by simp [ha, h])
  have hratio : ∀ b, 0 < b → ρ1 * psi (ts / tt * b) = psi b → psi (ts / tt * b) / psi b = 1 / ρ1 := by
    intro b hb h
    rw [div_eq_div_iff (psi_pos hb).ne' hρ0.ne']; linarith
  have hbs : 0 < 2 * rs / ts := by positivity
  have hrbs : psi (ts / tt * (2 * rs / ts)) / psi (2 * rs / ts) = 1 / ρ1 := by
    refine hratio _ hbs ?_
    rw [show ts / tt * (2 * rs / ts) = 2 * rs / tt by field_simp]; exact hroot
  -- upper drift
  have up : ∀ r2, rs < r2 → ∃ δ > 0, ∀ t, 0 ≤ t → r2 ≤ ‖w t‖ → sqDeriv R ts tt (w t) ≤ -δ := by
    intro r2 h2
    have hr2 : 0 < r2 := hrs.trans h2
    set b2 := 2 * r2 / ts with hb2
    have hb20 : 0 < b2 := by positivity
    set q := psi (ts / tt * b2) / psi b2 with hq
    have hqlt : q < 1 / ρ1 := by
      rw [← hrbs]
      refine ratio_strictAnti hκ (mem_Ioi.2 hbs) (mem_Ioi.2 hb20) ?_
      exact div_lt_div_of_pos_right (by linarith) hts
    have hc : 0 < 1 - ρ1 * q := by
      have := (lt_div_iff₀ hρ0).1 hqlt; linarith
    refine ⟨b2 * ((1 - ρ1 * q) * psi b2), mul_pos hb20 (mul_pos hc (psi_pos hb20)), fun t ht hr => ?_⟩
    set b := 2 * ‖w t‖ / ts with hb
    have hbb : b2 ≤ b := div_le_div_of_nonneg_right (by linarith) hts.le
    have hb0 : 0 < b := hb20.trans_le hbb
    have hr0 : 0 < ‖w t‖ := hr2.trans_le hr
    have h1 : psi (ts / tt * b) ≤ q * psi b :=
      (div_le_iff₀ (psi_pos hb0)).1 ((ratio_strictAnti hκ).antitoneOn (mem_Ioi.2 hb20) (mem_Ioi.2 hb0) hbb)
    have hQ : ⟪w t, R (w t)⟫ / ‖w t‖ ^ 2 ≤ ρ1 := (div_le_iff₀ (by positivity)).2 (hquad_le t)
    have h3 := mul_le_mul_of_nonneg_right hQ (psi_pos (mul_pos hκ0 hb0)).le
    have h4 := mul_le_mul_of_nonneg_left h1 hρ0.le
    have h5 : ⟪w t, R (w t)⟫ / ‖w t‖ ^ 2 * psi (ts / tt * b) - psi b ≤ -((1 - ρ1 * q) * psi b) := by
      linarith
    have h6 : b2 * ((1 - ρ1 * q) * psi b2) ≤ b * ((1 - ρ1 * q) * psi b) :=
      mul_le_mul hbb (mul_le_mul_of_nonneg_left (psi_strictMono.monotone hbb) hc.le)
        (mul_pos hc (psi_pos hb20)).le hb0.le
    rw [sqDeriv_eq hts htt (hw0 t ht)]
    calc _ ≤ b * -((1 - ρ1 * q) * psi b) := mul_le_mul_of_nonneg_left h5 hb0.le
      _ ≤ _ := by linarith
  set M := max (‖w 0‖ ^ 2) ((rs + 1) ^ 2) with hM
  have hbound : ∀ t, 0 ≤ t → ‖w t‖ ^ 2 ≤ M := by
    refine stays_below (f' := fun t => sqDeriv R ts tt (w t)) (hsol.continuousOn.norm.pow 2)
      (fun t ht => hasDerivAt_normSq hsol ht) (le_max_left _ _) fun t ht hlt => ?_
    have h1 : (rs + 1) ^ 2 < ‖w t‖ ^ 2 := (le_max_right _ _).trans_lt hlt
    have h2 : rs + 1 ≤ ‖w t‖ := by
      nlinarith [norm_nonneg (w t)]
    obtain ⟨δ, hδ, h⟩ := up (rs + 1) (by linarith)
    linarith [h t ht.le h2]
  -- alignment
  set q : ℝ → ℝ := fun t => ‖p t‖ ^ 2 / a t ^ 2 with hqdef
  have hq0 : ∀ t, 0 ≤ q t := fun t => by positivity
  set α := coef tt (√M) with hα
  have hα0 : 0 < α := coef_pos htt _
  have hAα : ∀ t, 0 ≤ t → α ≤ A t := by
    intro t ht
    have hle : ‖w t‖ ≤ √M := by
      rw [← sqrt_sq (norm_nonneg (w t))]; exact sqrt_le_sqrt (hbound t ht)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine phi_strictAntiOn.antitoneOn (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ?_
    exact div_le_div_of_nonneg_right (by linarith) htt.le
  set c := (4 / ts) * α * (ρ1 - ρ2) with hc
  have hc0 : 0 < c := mul_pos (mul_pos (by positivity) hα0) (sub_pos.2 h21)
  have hqanti : AntitoneOn (fun t => q t * exp (c * t)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (((hpc.norm.pow 2).div (hac.pow 2) fun t ht => pow_ne_zero 2 (ha0 t ht)).mul (by fun_prop))
      (f' := fun t => ((4 / ts) * (A t * ⟪p t, R (p t)⟫ - B t * ‖p t‖ ^ 2) * a t ^ 2
          - ‖p t‖ ^ 2 * ((4 / ts) * (A t * ρ1 - B t) * a t ^ 2)) / (a t ^ 2) ^ 2 * exp (c * t)
          + q t * (exp (c * t) * c))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have he' : HasDerivAt (fun t => exp (c * t)) (exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).exp
      exact (((hdn t ht).div (hda2 t ht) (pow_ne_zero 2 (ha0 t ht.le))).mul he').hasDerivWithinAt
    · rw [interior_Ici] at ht
      have hat := ha0 t (le_of_lt ht)
      have e1 : ((4 / ts) * (A t * ⟪p t, R (p t)⟫ - B t * ‖p t‖ ^ 2) * a t ^ 2
          - ‖p t‖ ^ 2 * ((4 / ts) * (A t * ρ1 - B t) * a t ^ 2)) / (a t ^ 2) ^ 2
          = (4 / ts) * A t * (⟪p t, R (p t)⟫ - ρ1 * ‖p t‖ ^ 2) / a t ^ 2 := by
        field_simp
        ring
      have h1 : ⟪p t, R (p t)⟫ - ρ1 * ‖p t‖ ^ 2 ≤ -((ρ1 - ρ2) * ‖p t‖ ^ 2) := by
        have := hgap (p t) (hpe t); linarith
      have h2 : (4 / ts) * A t * (⟪p t, R (p t)⟫ - ρ1 * ‖p t‖ ^ 2) ≤ -(c * ‖p t‖ ^ 2) := by
        have hA0 : 0 ≤ (4 / ts) * A t := mul_nonneg (by positivity) (coef_pos htt _).le
        have h3 := mul_le_mul_of_nonneg_left h1 hA0
        have h4 : (4 / ts) * α * ((ρ1 - ρ2) * ‖p t‖ ^ 2) ≤ (4 / ts) * A t * ((ρ1 - ρ2) * ‖p t‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAα t (le_of_lt ht)) (by positivity))
            (mul_nonneg (sub_pos.2 h21).le (sq_nonneg _))
        rw [hc]; linarith
      have h5 : (4 / ts) * A t * (⟪p t, R (p t)⟫ - ρ1 * ‖p t‖ ^ 2) / a t ^ 2 ≤ -(c * q t) := by
        refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
        simp only [hqdef]; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_right h5 (exp_pos (c * t)).le
      linarith
  have hqlim : Tendsto q atTop (𝓝 0) := by
    have hexp : Tendsto (fun t => q 0 * exp (-(c * t))) atTop (𝓝 0) := by
      have := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)
      simpa using this.const_mul (q 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall hq0) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hqanti self_mem_Ici ht ht
    simp only [mul_zero, exp_zero, mul_one] at this
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact this
  have hnq : ∀ t, 0 ≤ t → ‖w t‖ ^ 2 = a t ^ 2 * (1 + q t) := fun t ht => by
    have := ha0 t ht
    rw [hnorm]; simp only [hqdef]; field_simp
  -- the Rayleigh quotient tends to `ρ1`
  have hQ : ∀ η > 0, ∀ᶠ t in atTop, ρ1 - η ≤ ⟪w t, R (w t)⟫ / ‖w t‖ ^ 2 := by
    intro η hη
    have hl : Tendsto (fun t => (ρ1 - q t) / (1 + q t)) atTop (𝓝 ρ1) := by
      have := (hqlim.const_sub ρ1).div (hqlim.const_add 1) (by norm_num)
      rwa [sub_zero, add_zero, div_one] at this
    filter_upwards [hl.eventually (lt_mem_nhds (sub_lt_self ρ1 hη)), eventually_ge_atTop 0] with t h1 ht
    refine h1.le.trans ?_
    have hpos : 0 < a t ^ 2 := by have := ha0 t ht; positivity
    have hq1 : 0 < 1 + q t := by linarith [hq0 t]
    have hn : ‖p t‖ ^ 2 = q t * a t ^ 2 := by
      have := ha0 t ht
      simp only [hqdef]; field_simp
    have hlow : -‖p t‖ ^ 2 ≤ ⟪p t, R (p t)⟫ := by
      have h1 := abs_real_inner_le_norm (p t) (R (p t))
      have h2 : ‖R (p t)‖ ≤ ‖p t‖ := by
        refine (R.le_opNorm _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) hR
      have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (p t))
      have := neg_abs_le ⟪p t, R (p t)⟫
      nlinarith
    rw [hnq t ht, hquad, div_le_div_iff₀ hq1 (mul_pos hpos hq1)]
    have h4 : (ρ1 - q t) * a t ^ 2 ≤ ρ1 * a t ^ 2 + ⟪p t, R (p t)⟫ := by
      rw [sub_mul, ← hn]; linarith
    have := mul_le_mul_of_nonneg_right h4 hq1.le
    linarith
  -- the radius tends to `rs`
  have habove : ∀ r1, 0 < r1 → r1 < rs → ∀ᶠ t in atTop, r1 ^ 2 ≤ ‖w t‖ ^ 2 := by
    intro r1 hr1 h1
    set b1 := 2 * r1 / ts with hb1
    have hb10 : 0 < b1 := by positivity
    set q1 := psi (ts / tt * b1) / psi b1 with hq1
    have hq1gt : 1 / ρ1 < q1 := by
      rw [← hrbs]
      refine ratio_strictAnti hκ (mem_Ioi.2 hb10) (mem_Ioi.2 hbs) ?_
      exact div_lt_div_of_pos_right (by linarith) hts
    have hq10 : 0 < q1 := lt_trans (by positivity) hq1gt
    have hρq : 1 < ρ1 * q1 := by
      have := (div_lt_iff₀ hρ0).1 hq1gt; linarith
    set η := (ρ1 * q1 - 1) / (2 * q1) with hη
    have hη0 : 0 < η := div_pos (by linarith) (by positivity)
    set m := (ρ1 - η) * q1 - 1 with hm
    have hm0 : 0 < m := by
      have : η * q1 = (ρ1 * q1 - 1) / 2 := by rw [hη]; field_simp
      rw [hm, sub_mul, this]; linarith
    have hρη : 0 < ρ1 - η := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hcon hq10.le
      linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hQ η hη0).and (eventually_ge_atTop 1))
    have hpos : ∀ t, T ≤ t → 0 < ‖w t‖ ^ 2 := fun t ht => by
      have := norm_pos_iff.2 (hw0 t (zero_le_one.trans (hT t ht).2)); positivity
    set δ := (4 / ts ^ 2) * phi b1 * m with hδ
    have hδ0 : 0 < δ := mul_pos (mul_pos (by positivity) (phi_pos _)) hm0
    have key := eventually_above (f := fun t => log (‖w t‖ ^ 2))
      (f' := fun t => sqDeriv R ts tt (w t) / ‖w t‖ ^ 2) (T := T) (l := log (r1 ^ 2)) hδ0
      (fun t ht => (hasDerivAt_normSq hsol (zero_lt_one.trans_le (hT t ht).2)).log (hpos t ht).ne')
      (fun t ht hle => by
        have ht0 : 0 ≤ t := zero_le_one.trans (hT t ht).2
        have hr0 : 0 < ‖w t‖ := norm_pos_iff.2 (hw0 t ht0)
        have hsq : ‖w t‖ ^ 2 ≤ r1 ^ 2 := (log_le_log_iff (hpos t ht) (by positivity)).1 hle
        have hr : ‖w t‖ ≤ r1 := by nlinarith
        set b := 2 * ‖w t‖ / ts with hb
        have hb0 : 0 < b := by positivity
        have hbb : b ≤ b1 := div_le_div_of_nonneg_right (by linarith) hts.le
        have h1 : q1 * psi b ≤ psi (ts / tt * b) :=
          (le_div_iff₀ (psi_pos hb0)).1
            ((ratio_strictAnti hκ).antitoneOn (mem_Ioi.2 hb0) (mem_Ioi.2 hb10) hbb)
        have h2 := mul_le_mul (hT t ht).1 h1 (mul_pos hq10 (psi_pos hb0)).le (hρη.le.trans (hT t ht).1)
        have h3 : m * psi b ≤ ⟪w t, R (w t)⟫ / ‖w t‖ ^ 2 * psi (ts / tt * b) - psi b := by
          rw [hm]; linarith
        have h4 : b * phi b1 ≤ psi b :=
          mul_le_mul_of_nonneg_left
            (phi_strictAntiOn.antitoneOn (mem_Ici.2 hb0.le) (mem_Ici.2 hb10.le) hbb) hb0.le
        have h5 : b * (m * (b * phi b1)) ≤ sqDeriv R ts tt (w t) := by
          rw [sqDeriv_eq hts htt (hw0 t ht0)]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 hm0.le).trans h3) hb0.le
        have h6 : b * (m * (b * phi b1)) = δ * ‖w t‖ ^ 2 := by rw [hb, hδ]; ring
        rw [le_div_iff₀ (hpos t ht), ← h6]; exact h5)
    filter_upwards [key, eventually_ge_atTop T] with t h ht
    exact (log_le_log_iff (by positivity) (hpos t ht)).1 h
  have hbelow : ∀ r2, rs < r2 → ∀ᶠ t in atTop, ‖w t‖ ^ 2 ≤ r2 ^ 2 := by
    intro r2 h2
    obtain ⟨δ, hδ, h⟩ := up r2 h2
    have hr2 : 0 < r2 := hrs.trans h2
    have key := eventually_above (f := fun t => -‖w t‖ ^ 2) (f' := fun t => -sqDeriv R ts tt (w t))
      (T := 1) (l := -r2 ^ 2) hδ (fun t ht => (hasDerivAt_normSq hsol (by linarith)).neg) (fun t ht hle => by
        have hsq : r2 ^ 2 ≤ ‖w t‖ ^ 2 := by simpa using hle
        have hr : r2 ≤ ‖w t‖ := by nlinarith [norm_nonneg (w t)]
        linarith [h t (by linarith) hr])
    filter_upwards [key] with t ht
    linarith
  have hsqlim : Tendsto (fun t => ‖w t‖ ^ 2) atTop (𝓝 (rs ^ 2)) := by
    rw [tendsto_order]
    have hsq : Continuous fun r : ℝ => r ^ 2 := by fun_prop
    constructor
    · intro x hx
      have h1 : ∀ᶠ r in 𝓝[<] rs, x < r ^ 2 :=
        (hsq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hx)
      have h2 : ∀ᶠ r in 𝓝[<] rs, 0 < r := nhdsWithin_le_nhds (lt_mem_nhds hrs)
      obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      filter_upwards [habove r hr2 hr3] with t ht
      exact hr1.trans_le ht
    · intro x hx
      have h1 : ∀ᶠ r in 𝓝[>] rs, r ^ 2 < x :=
        (hsq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hx)
      obtain ⟨r, hr1, hr3⟩ := (h1.and self_mem_nhdsWithin).exists
      filter_upwards [hbelow r hr3] with t ht
      exact ht.trans_lt hr1
  have ha2 : Tendsto (fun t => a t ^ 2) atTop (𝓝 (rs ^ 2)) := by
    have := hsqlim.div (hqlim.const_add 1) (by norm_num)
    rw [add_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have : (1 + q t) ≠ 0 := by linarith [hq0 t]
    simp only [Pi.div_apply]
    rw [hnq t ht, mul_div_cancel_right₀ _ this]
  have habs : Tendsto (fun t => |a t|) atTop (𝓝 rs) := by
    have := ha2.sqrt
    rw [sqrt_sq hrs.le] at this
    simpa only [sqrt_sq_eq_abs] using this
  have hp0 : Tendsto p atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t => ‖p t‖ ^ 2) atTop (𝓝 0) := by
      have := hqlim.mul ha2
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := ha0 t ht
      simp only [hqdef]; field_simp
    have := h1.sqrt
    simpa [sqrt_sq (norm_nonneg _)] using this
  have finish : ∀ x : ℝ, Tendsto a atTop (𝓝 x) → Tendsto w atTop (𝓝 (x • e)) := by
    intro x hx
    have := (hx.smul_const e).add hp0
    rw [add_zero] at this
    exact this.congr fun t => (hwp t).symm
  have hsign : ∀ t, 0 ≤ t → 0 < a 0 * a t := by
    intro t ht
    rcases lt_or_gt_of_ne (mul_ne_zero (ha0 0 le_rfl) (ha0 t ht)) with h | h
    swap
    · exact h
    exfalso
    have hc' : ContinuousOn (fun s => a 0 * a s) (Icc 0 t) :=
      continuousOn_const.mul (hac.mono Icc_subset_Ici_self)
    have h00 : 0 < a 0 * a 0 := mul_self_pos.2 (ha0 0 le_rfl)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc' ⟨h.le, h00.le⟩
    exact mul_ne_zero (ha0 0 le_rfl) (ha0 s hs.1) hs0
  constructor
  · intro hpos
    have hpos' : 0 < a 0 := hpos
    refine finish rs (habs.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact abs_of_pos (pos_of_mul_pos_right (hsign t ht) hpos'.le)
  · intro hneg
    have hneg' : a 0 < 0 := hneg
    rw [← neg_smul]
    refine finish (-rs) (habs.neg.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [abs_of_neg (neg_of_mul_pos_right (hsign t ht) hneg'.le), neg_neg]

/-! ## Gaussian integration by parts for two views -/

section Views

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `E[X g(X)] = v E[g′(X)]` for `X ∼ N(0, v)`. -/
theorem stein_var (s : ℝ) (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (C C' : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (hC' : ∀ x, ‖g' x‖ ≤ C') :
    ∫ x, (s * x) * g (s * x) ∂γ = s ^ 2 * ∫ x, g' (s * x) ∂γ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have i0 : Integrable (fun x => g (s * x)) γ := integrable_of_le _ (by fun_prop) C fun x => hC _
  have i1 : Integrable (fun x => s * g' (s * x)) γ :=
    (integrable_of_le (fun x => g' (s * x)) (by fun_prop) C' fun x => hC' _).const_mul s
  have i2 : Integrable (fun x => x * g (s * x)) γ :=
    integrable_id_γ.mul_bdd (c := C) (by fun_prop : Continuous fun x => g (s * x)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  have h := stein_std (fun x => g (s * x)) (fun x => s * g' (s * x)) (fun x => by
    have := (hg (s * x)).comp x ((hasDerivAt_id x).const_mul s)
    refine this.congr_deriv ?_
    ring) i0 i1 i2
  have e : (fun x => (s * x) * g (s * x)) = fun x => s * (x * g (s * x)) := by funext x; ring
  rw [e, integral_const_mul, h, integral_const_mul]; ring

theorem integral_law_scaled {Y : Ω → ℝ} {s : ℝ} (hY : Measurable Y ∨ AEMeasurable Y P)
    (h : P.map Y = γ.map (s * ·)) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ ω, f (Y ω) ∂P = ∫ x, f (s * x) ∂γ := by
  have hY' : AEMeasurable Y P := hY.elim Measurable.aemeasurable id
  rw [← integral_map hY' hf.aestronglyMeasurable, h,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- Integration by parts: for jointly Gaussian `(z, y)` with `E⟨a,z⟩ = 0`, `⟨w,y⟩ ∼ N(0, |w|²)` and
`E⟨a,z⟩⟨w,y⟩ = ⟨a, S w⟩`, one has `E[z g(⟨w,y⟩)] = S w E[g′(|w| G)]`. -/
theorem stein_joint (z y : Ω → E) (hG : HasGaussianLaw (fun ω => (z ω, y ω)) P) (S : E →L[ℝ] E) (w : E)
    (hz : ∀ a : E, ∫ ω, ⟪a, z ω⟫ ∂P = 0) (hy : ∫ ω, ⟪w, y ω⟫ ∂P = 0)
    (hyy : ∫ ω, ⟪w, y ω⟫ * ⟪w, y ω⟫ ∂P = ‖w‖ ^ 2)
    (hzy : ∀ a : E, ∫ ω, ⟪a, z ω⟫ * ⟪w, y ω⟫ ∂P = ⟪a, S w⟫)
    (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (C C' : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (hC' : ∀ x, ‖g' x‖ ≤ C') :
    ∫ ω, g ⟪w, y ω⟫ • z ω ∂P = (∫ x, g' (‖w‖ * x) ∂γ) • S w := by
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hzG : HasGaussianLaw z P := hG.fst
  have hzi : Integrable z P := hzG.integrable
  set Y : Ω → ℝ := fun ω => ⟪w, y ω⟫ with hY
  have hYG : HasGaussianLaw Y P := hG.snd.map_fun (innerSL ℝ w)
  have hYm : AEMeasurable Y P := hYG.aemeasurable
  have hgY : AEStronglyMeasurable (fun ω => g (Y ω)) P := (hgc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
  have hgzi : Integrable (fun ω => g (Y ω) • z ω) P := hzi.bdd_smul C hgY (ae_of_all _ fun ω => hC _)
  have hYv : Var[Y; P] = ‖w‖ ^ 2 := by
    rw [variance_of_integral_eq_zero hYm hy, ← hyy]
    simp only [hY, sq]
  have hlaw : P.map Y = γ.map (‖w‖ * ·) := by
    rw [hYG.map_eq_gaussianReal, hy, hYv, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  refine ext_inner_left ℝ fun a => ?_
  rw [← integral_inner hgzi a, real_inner_smul_right]
  set X : Ω → ℝ := fun ω => ⟪a, z ω⟫ with hX
  have hXG : HasGaussianLaw X P := hzG.map_fun (innerSL ℝ a)
  have e0 : (fun ω => ⟪a, g ⟪w, y ω⟫ • z ω⟫) = fun ω => X ω * g (Y ω) := by
    funext ω; rw [real_inner_smul_right, mul_comm]
  rw [e0]
  by_cases hw : w = 0
  · have hY0 : ∀ ω, Y ω = 0 := fun ω => by simp [hY, hw]
    simp only [hY0, integral_mul_const]
    rw [hz a]
    simp [hw]
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  set k := ⟪a, S w⟫ / ‖w‖ ^ 2 with hk
  set Z : Ω → ℝ := fun ω => X ω - k * Y ω with hZ
  have hZY : HasGaussianLaw (fun ω => (Z ω, Y ω)) P := by
    have := hG.map_fun (((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E E)
      - k • (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ E E)).prod
      ((innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ E E)))
    exact this
  have hXm : MemLp X 2 P := hXG.memLp_two
  have hYm2 : MemLp Y 2 P := hYG.memLp_two
  have hXi : Integrable X P := hXm.integrable one_le_two
  have hYi : Integrable Y P := hYm2.integrable one_le_two
  have hXY : Integrable (fun ω => X ω * Y ω) P := hXm.integrable_mul hYm2
  have hYY : Integrable (fun ω => Y ω * Y ω) P := hYm2.integrable_mul hYm2
  have hZ0 : ∫ ω, Z ω ∂P = 0 := by
    simp only [hZ]
    rw [integral_sub hXi (hYi.const_mul k), integral_const_mul]
    simp only [hX, hY] at hz hy ⊢
    rw [hz a, hy]; ring
  have hZm : MemLp Z 2 P := hXm.sub (hYm2.const_mul k)
  have hcov : cov[Z, Y; P] = 0 := by
    rw [covariance_eq_sub hZm hYm2, hZ0, zero_mul, sub_zero]
    have e1 : (fun ω => (Z * Y) ω) = fun ω => X ω * Y ω - k * (Y ω * Y ω) := by
      funext ω; simp only [Pi.mul_apply, hZ]; ring
    rw [e1, integral_sub hXY (hYY.const_mul k), integral_const_mul]
    simp only [hX, hY]
    rw [hzy a, hyy, hk, div_mul_cancel₀ _ hn, sub_self]
  have hind : Z ⟂ᵢ[P] Y := hZY.indepFun_of_covariance_eq_zero hcov
  have hind' : Z ⟂ᵢ[P] (fun ω => g (Y ω)) := hind.comp measurable_id hgc.measurable
  have hZi : Integrable Z P := hZm.integrable one_le_two
  have hZg : Integrable (fun ω => Z ω * g (Y ω)) P :=
    hZi.mul_bdd (c := C) hgY (ae_of_all _ fun ω => hC _)
  have hYg : Integrable (fun ω => Y ω * g (Y ω)) P :=
    hYi.mul_bdd (c := C) hgY (ae_of_all _ fun ω => hC _)
  have e2 : (fun ω => X ω * g (Y ω)) = fun ω => Z ω * g (Y ω) + k * (Y ω * g (Y ω)) := by
    funext ω; simp only [hZ]; ring
  rw [e2, integral_add hZg (hYg.const_mul k), integral_const_mul,
    hind'.integral_fun_mul_eq_mul_integral hZi.aestronglyMeasurable hgY, hZ0, zero_mul, zero_add]
  rw [integral_law_scaled (Or.inr hYm) hlaw (fun x => x * g x) (by fun_prop),
    stein_var ‖w‖ g g' hg hg' C C' hC hC', hk]
  field_simp

/-- Jointly Gaussian centred whitened views `z, z′` with cross moment `R`. -/
structure Views (P : Measure Ω) (R : E →L[ℝ] E) (z z' : Ω → E) : Prop where
  gauss : HasGaussianLaw (fun ω => (z ω, z' ω)) P
  mean : ∀ a : E, ∫ ω, ⟪a, z ω⟫ ∂P = 0
  mean' : ∀ a : E, ∫ ω, ⟪a, z' ω⟫ ∂P = 0
  white : ∀ a b : E, ∫ ω, ⟪a, z ω⟫ * ⟪b, z ω⟫ ∂P = ⟪a, b⟫
  white' : ∀ a b : E, ∫ ω, ⟪a, z' ω⟫ * ⟪b, z' ω⟫ ∂P = ⟪a, b⟫
  cross : ∀ a b : E, ∫ ω, ⟪a, z ω⟫ * ⟪b, z' ω⟫ ∂P = ⟪a, R b⟫

/-- `E[z g(w·z)] = w E[g′(w·z)]` and `E[z g(w·z′)] = R w E[g′(w·z′)]`. -/
theorem stein_views {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (w : E)
    (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (C C' : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (hC' : ∀ x, ‖g' x‖ ≤ C') :
    (∫ ω, g ⟪w, z ω⟫ • z ω ∂P = (∫ ω, g' ⟪w, z ω⟫ ∂P) • w) ∧
    (∫ ω, g ⟪w, z' ω⟫ • z ω ∂P = (∫ ω, g' ⟪w, z' ω⟫ ∂P) • R w) := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  have hzz : HasGaussianLaw (fun ω => (z ω, z ω)) P := by
    have := h.gauss.map_fun ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.fst ℝ E E))
    exact this
  -- the law of a projection of a whitened view
  have law : ∀ y : Ω → E, HasGaussianLaw y P → (∀ a : E, ∫ ω, ⟪a, y ω⟫ ∂P = 0) →
      (∀ a b : E, ∫ ω, ⟪a, y ω⟫ * ⟪b, y ω⟫ ∂P = ⟪a, b⟫) →
      ∫ ω, g' ⟪w, y ω⟫ ∂P = ∫ x, g' (‖w‖ * x) ∂γ := by
    intro y hy hm hw
    have hYG : HasGaussianLaw (fun ω => ⟪w, y ω⟫) P := hy.map_fun (innerSL ℝ w)
    have hYv : Var[fun ω => ⟪w, y ω⟫; P] = ‖w‖ ^ 2 := by
      rw [variance_of_integral_eq_zero hYG.aemeasurable (hm w), ← real_inner_self_eq_norm_sq, ← hw w w]
      simp only [sq]
    have hlaw : P.map (fun ω => ⟪w, y ω⟫) = γ.map (‖w‖ * ·) := by
      rw [hYG.map_eq_gaussianReal, hm w, hYv, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    exact integral_law_scaled (Or.inr hYG.aemeasurable) hlaw g' hg'
  constructor
  · rw [law z h.gauss.fst h.mean h.white]
    have := stein_joint z z hzz (ContinuousLinearMap.id ℝ E) w h.mean (h.mean w)
      (by rw [h.white, real_inner_self_eq_norm_sq]) (fun a => h.white a w) g g' hg hg' C C' hC hC'
    simpa using this
  · rw [law z' h.gauss.snd h.mean' h.white']
    exact stein_joint z z' h.gauss R w h.mean (h.mean' w)
      (by rw [h.white', real_inner_self_eq_norm_sq]) (fun a => h.cross a w) g g' hg hg' C C' hC hC'

/-- The head flow `(1/τ_s) E[(σ(2w·z′/τ_t) − σ(2w·z/τ_s)) z]` has the closed form `field`. -/
theorem flow_closed_form {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ts tt : ℝ) (w : E) :
    (1 / ts) • ∫ ω, (sigmoid (2 * ⟪w, z' ω⟫ / tt) - sigmoid (2 * ⟪w, z ω⟫ / ts)) • z ω ∂P
      = field R ts tt w := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  have hsig : ∀ x, ‖sigmoid x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (sigmoid_pos x).le]; exact (sigmoid_lt_one x).le
  have hd : ∀ τ x : ℝ, HasDerivAt (fun x => sigmoid (2 * x / τ)) ((2 / τ) * sig' (2 * x / τ)) x := by
    intro τ x
    have := (hasDerivAt_sig (2 * x / τ)).comp x (((hasDerivAt_id x).const_mul 2).div_const τ)
    refine this.congr_deriv ?_
    ring
  have hb : ∀ τ x : ℝ, ‖(2 / τ) * sig' (2 * x / τ)‖ ≤ ‖2 / τ‖ * (1 / 4) := fun τ x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (abs_sig'_le _) (norm_nonneg _)
  have st : ∀ τ : ℝ, _ := fun τ => stein_views h w (fun x => sigmoid (2 * x / τ))
    (fun x => (2 / τ) * sig' (2 * x / τ)) (hd τ) (by fun_prop) 1 _ (fun x => hsig _) (hb τ)
  -- the Gaussian averages
  have val : ∀ τ : ℝ, ∀ y : Ω → E, HasGaussianLaw y P → (∀ a : E, ∫ ω, ⟪a, y ω⟫ ∂P = 0) →
      (∀ a b : E, ∫ ω, ⟪a, y ω⟫ * ⟪b, y ω⟫ ∂P = ⟪a, b⟫) →
      ∫ ω, (2 / τ) * sig' (2 * ⟪w, y ω⟫ / τ) ∂P = (2 / τ) * phi (2 * ‖w‖ / τ) := by
    intro τ y hy hm hw
    have hYG : HasGaussianLaw (fun ω => ⟪w, y ω⟫) P := hy.map_fun (innerSL ℝ w)
    have hYv : Var[fun ω => ⟪w, y ω⟫; P] = ‖w‖ ^ 2 := by
      rw [variance_of_integral_eq_zero hYG.aemeasurable (hm w), ← real_inner_self_eq_norm_sq, ← hw w w]
      simp only [sq]
    have hlaw : P.map (fun ω => ⟪w, y ω⟫) = γ.map (‖w‖ * ·) := by
      rw [hYG.map_eq_gaussianReal, hm w, hYv, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    rw [integral_law_scaled (Or.inr hYG.aemeasurable) hlaw (fun x => (2 / τ) * sig' (2 * x / τ)) (by fun_prop),
      integral_const_mul, phi]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    congr 1; ring
  have hzi : Integrable z P := h.gauss.fst.integrable
  have int : ∀ τ : ℝ, ∀ y : Ω → E, AEMeasurable y P → Integrable (fun ω => sigmoid (2 * ⟪w, y ω⟫ / τ) • z ω) P := by
    intro τ y hy
    refine hzi.bdd_smul 1 ?_ (ae_of_all _ fun ω => hsig _)
    exact ((by fun_prop : Continuous fun v : E => sigmoid (2 * ⟪w, v⟫ / τ)).measurable.comp_aemeasurable
      hy).aestronglyMeasurable
  simp only [sub_smul]
  rw [integral_sub (int tt z' h.gauss.snd.aemeasurable) (int ts z h.gauss.fst.aemeasurable),
    (st tt).2, (st ts).1, val tt z' h.gauss.snd h.mean' h.white', val ts z h.gauss.fst h.mean h.white]
  unfold field coef
  module

end Views

/-! ## Instances -/

section Instances

/-- Two dimensional features. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The diagonal map `diag(x, y)`. -/
noncomputable def diag2 (x y : ℝ) : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![x, y])

theorem diag2_apply (x y : ℝ) (v : E2) (i : Fin 2) : diag2 x y v i = ![x, y] i * v i := by
  simp [diag2, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

theorem inner_E2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem normSq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]; ring

theorem diag2_sym (x y : ℝ) (u v : E2) : ⟪diag2 x y u, v⟫ = ⟪u, diag2 x y v⟫ := by
  simp [inner_E2, diag2_apply]; ring

/-- The first basis vector. -/
noncomputable def e0 : E2 := EuclideanSpace.single 0 1

theorem diag2_norm_le : ‖diag2 (7 / 10) (1 / 2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [normSq_E2, normSq_E2, diag2_apply, diag2_apply]
  simp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Values of `φ` and `ψ`. -/
theorem psi_values : phi 0 = 1 / 4 ∧ psi 0 = 0 ∧ 0 < psi 1 ∧ psi 1 < 1 / 4 := by
  refine ⟨phi_zero, by simp [psi], psi_pos one_pos, ?_⟩
  have := phi_strictAntiOn (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  rw [phi_zero] at this
  simpa [psi] using this

/-- For `R = diag(0.7, 0.5)`, `τ_s = 0.1`, `τ_t = 0.05` all hypotheses of `converge_nonzero` hold for a constant
solution; the zero solution satisfies all of them except `⟨w(0), e⟩ ≠ 0` and does not tend to `± r* e`; and the
conclusion of `collapse` fails for the constant solution, where `τ_t ≥ ρ τ_s` does not hold. -/
theorem flow_nonvacuous :
    ∃ r : ℝ, 0 < r ∧ IsSol (diag2 (7 / 10) (1 / 2)) (1 / 10) (1 / 20) (fun _ => r • e0) ∧
      (‖e0‖ = 1 ∧ diag2 (7 / 10) (1 / 2) e0 = (7 / 10 : ℝ) • e0 ∧
        (∀ v : E2, ⟪v, e0⟫ = 0 → ⟪v, diag2 (7 / 10) (1 / 2) v⟫ ≤ (1 / 2) * ‖v‖ ^ 2) ∧
        ⟪r • e0, e0⟫ ≠ 0) ∧
      IsSol (diag2 (7 / 10) (1 / 2)) (1 / 10) (1 / 20) (fun _ => (0 : E2)) ∧
      ¬ Tendsto (fun _ : ℝ => (0 : E2)) atTop (𝓝 (r • e0)) ∧
      ¬ Tendsto (fun _ : ℝ => r • e0) atTop (𝓝 0) := by
  obtain ⟨r, ⟨hr, hroot⟩, -⟩ := fixed_point_unique (ρ := 7 / 10) (tt := 1 / 20) (ts := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : ‖e0‖ = 1 := by simp [e0]
  have hRe : diag2 (7 / 10) (1 / 2) e0 = (7 / 10 : ℝ) • e0 := by
    ext i; rw [diag2_apply]; fin_cases i <;> simp [e0]
  have hre : r • e0 ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hne]; norm_num))
  have hfield : field (diag2 (7 / 10) (1 / 2)) (1 / 10) (1 / 20) (r • e0) = 0 := by
    have hn : ‖r • e0‖ = r := by rw [norm_smul, hne, Real.norm_of_nonneg hr.le, mul_one]
    have hco : coef (1 / 20) r * (7 / 10) = coef (1 / 10) r := by
      unfold coef
      unfold psi at hroot
      have e1 : 2 * r / (1 / 20) = 40 * r := by ring
      have e2 : 2 * r / (1 / 10) = 20 * r := by ring
      rw [e1, e2] at hroot ⊢
      have : r * (20 * (7 / 10 * phi (40 * r) * 2 - phi (20 * r))) = 0 := by linear_combination hroot
      have h2 := (mul_eq_zero.1 this).resolve_left hr.ne'
      linarith
    unfold field
    rw [hn, map_smul, hRe, smul_smul, smul_smul, smul_smul, ← hco]
    have : coef (1 / 20) r * r * (7 / 10) = coef (1 / 20) r * (7 / 10) * r := by ring
    rw [this, sub_self, smul_zero]
  refine ⟨r, hr, fun t _ => ?_, ⟨hne, hRe, fun v hv => ?_, ?_⟩, fun t _ => ?_, ?_, ?_⟩
  · rw [hfield]; exact hasDerivWithinAt_const _ _ _
  · have h0 : v 0 = 0 := by simpa [inner_E2, e0] using hv
    rw [inner_E2, normSq_E2, diag2_apply, diag2_apply, h0]
    simp; nlinarith
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hne]; simpa using hr.ne'
  · have : field (diag2 (7 / 10) (1 / 2)) (1 / 10) (1 / 20) (0 : E2) = 0 := by simp [field]
    rw [this]; exact hasDerivWithinAt_const _ _ _
  · intro h
    exact hre (tendsto_nhds_unique h tendsto_const_nhds)
  · intro h
    exact hre (tendsto_nhds_unique tendsto_const_nhds h)

/-- For `R = diag(0.7, 0.5)`, `τ_s = 0.1`, `τ_t = 0.08` the hypotheses of `collapse` hold, with the zero solution.
That the conclusion depends on `τ_t ≥ ρ τ_s` is part of `flow_nonvacuous`. -/
theorem collapse_nonvacuous :
    (7 / 10 : ℝ) < 1 ∧ (7 / 10 : ℝ) * (1 / 10) ≤ 8 / 100 ∧
      (∀ v : E2, ⟪v, diag2 (7 / 10) (1 / 2) v⟫ ≤ (7 / 10) * ‖v‖ ^ 2) ∧
      IsSol (diag2 (7 / 10) (1 / 2)) (1 / 10) (8 / 100) (fun _ => (0 : E2)) := by
  refine ⟨by norm_num, by norm_num, fun v => ?_, fun t _ => ?_⟩
  · rw [inner_E2, normSq_E2, diag2_apply, diag2_apply]
    simp; nlinarith [sq_nonneg (v 1)]
  · have : field (diag2 (7 / 10) (1 / 2)) (1 / 10) (8 / 100) (0 : E2) = 0 := by simp [field]
    rw [this]; exact hasDerivWithinAt_const _ _ _

/-- A concrete pair of views in dimension two with cross moment `R`, for symmetric `R, S` with `R² + S² = 1`:
`z = x`, `z′ = R x + S y` with `x, y` independent standard Gaussian vectors. -/
theorem views_instance (R S : E2 →L[ℝ] E2) (hR : ∀ u v : E2, ⟪R u, v⟫ = ⟪u, R v⟫)
    (hS : ∀ u v : E2, ⟪S u, v⟫ = ⟪u, S v⟫) (hRS : ∀ u : E2, R (R u) + S (S u) = u) :
    Views ((stdGaussian E2).prod (stdGaussian E2)) R (fun p => p.1) (fun p => R p.1 + S p.2) := by
  set μ := stdGaussian E2 with hμ
  have m2 : ∀ a : E2, MemLp (fun x => ⟪a, x⟫) 2 μ := fun a =>
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (innerSL ℝ a) |>.memLp_two
  have mi : ∀ a : E2, Integrable (fun x => ⟪a, x⟫) μ := fun a => (m2 a).integrable one_le_two
  have m0 : ∀ a : E2, ∫ x, ⟪a, x⟫ ∂μ = 0 := fun a => by
    have := integral_strongDual_stdGaussian (E := E2) (innerSL ℝ a)
    simpa [hμ] using this
  have cov2 : ∀ a b : E2, ∫ x, ⟪a, x⟫ * ⟪b, x⟫ ∂μ = ⟪a, b⟫ := by
    intro a b
    have h := covarianceBilin_apply (μ := μ) (IsGaussian.memLp_two_id) a b
    rw [hμ, covarianceBilin_stdGaussian] at h
    simp only [← hμ, id] at h
    rw [integral_id_stdGaussian] at h
    simp only [sub_zero] at h
    exact h.symm.trans (by rfl)
  have i2 : ∀ a b : E2, Integrable (fun x => ⟪a, x⟫ * ⟪b, x⟫) μ := fun a b => (m2 a).integrable_mul (m2 b)
  have dec : ∀ (b : E2) (p : E2 × E2), ⟪b, R p.1 + S p.2⟫ = ⟪R b, p.1⟫ + ⟪S b, p.2⟫ := fun b p => by
    rw [inner_add_right, hR, hS]
  have f1 : ∀ a b : E2, Integrable (fun p : E2 × E2 => ⟪a, p.1⟫ * ⟪b, p.1⟫) (μ.prod μ) := fun a b =>
    (i2 a b).comp_fst μ
  have f2 : ∀ a b : E2, Integrable (fun p : E2 × E2 => ⟪a, p.2⟫ * ⟪b, p.2⟫) (μ.prod μ) := fun a b =>
    (i2 a b).comp_snd μ
  have f12 : ∀ a b : E2, Integrable (fun p : E2 × E2 => ⟪a, p.1⟫ * ⟪b, p.2⟫) (μ.prod μ) := fun a b =>
    (mi a).mul_prod (mi b)
  have v1 : ∀ a b : E2, ∫ p : E2 × E2, ⟪a, p.1⟫ * ⟪b, p.1⟫ ∂(μ.prod μ) = ⟪a, b⟫ := fun a b => by
    rw [integral_fun_fst (fun x => ⟪a, x⟫ * ⟪b, x⟫), cov2]; simp
  have v2 : ∀ a b : E2, ∫ p : E2 × E2, ⟪a, p.2⟫ * ⟪b, p.2⟫ ∂(μ.prod μ) = ⟪a, b⟫ := fun a b => by
    rw [integral_fun_snd (fun x => ⟪a, x⟫ * ⟪b, x⟫), cov2]; simp
  have v12 : ∀ a b : E2, ∫ p : E2 × E2, ⟪a, p.1⟫ * ⟪b, p.2⟫ ∂(μ.prod μ) = 0 := fun a b => by
    rw [integral_prod_mul (fun x => ⟪a, x⟫) (fun x => ⟪b, x⟫), m0, zero_mul]
  have g0 : HasGaussianLaw (fun p : E2 × E2 => p) (μ.prod μ) := IsGaussian.hasGaussianLaw_id
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => v1 a b, fun a b => ?_, fun a b => ?_⟩
  · exact g0.map_fun ((ContinuousLinearMap.fst ℝ E2 E2).prod
      (R.comp (ContinuousLinearMap.fst ℝ E2 E2) + S.comp (ContinuousLinearMap.snd ℝ E2 E2)))
  · rw [integral_fun_fst (fun x => ⟪a, x⟫), m0]; simp
  · simp only [dec]
    rw [integral_add ((mi _).comp_fst μ) ((mi _).comp_snd μ), integral_fun_fst (fun x => ⟪R a, x⟫),
      integral_fun_snd (fun x => ⟪S a, x⟫), m0, m0]
    simp
  · have e : (fun p : E2 × E2 => ⟪a, R p.1 + S p.2⟫ * ⟪b, R p.1 + S p.2⟫) = fun p =>
        (⟪R a, p.1⟫ * ⟪R b, p.1⟫ + ⟪R a, p.1⟫ * ⟪S b, p.2⟫)
        + (⟪R b, p.1⟫ * ⟪S a, p.2⟫ + ⟪S a, p.2⟫ * ⟪S b, p.2⟫) := by
      funext p; rw [dec, dec]; ring
    have s1 := (f1 (R a) (R b)).add (f12 (R a) (S b))
    have s2 := (f12 (R b) (S a)).add (f2 (S a) (S b))
    have t := integral_add s1 s2
    simp only [Pi.add_apply] at t
    rw [e, t, integral_add (f1 _ _) (f12 _ _), integral_add (f12 _ _) (f2 _ _), v1, v2, v12, v12,
      add_zero, zero_add, hR, hS, ← inner_add_right, hRS]
  · have e : (fun p : E2 × E2 => ⟪a, p.1⟫ * ⟪b, R p.1 + S p.2⟫) = fun p =>
        ⟪a, p.1⟫ * ⟪R b, p.1⟫ + ⟪a, p.1⟫ * ⟪S b, p.2⟫ := by
      funext p; rw [dec]; ring
    rw [e, integral_add (f1 _ _) (f12 _ _), v1, v12, add_zero]

/-- The hypotheses of `flow_closed_form` hold in dimension two with `R = diag(0.6, 0.8)`. -/
theorem views_nonvacuous :
    Views ((stdGaussian E2).prod (stdGaussian E2)) (diag2 (3 / 5) (4 / 5)) (fun p => p.1)
      (fun p => diag2 (3 / 5) (4 / 5) p.1 + diag2 (4 / 5) (3 / 5) p.2) := by
  refine views_instance _ _ (diag2_sym _ _) (diag2_sym _ _) fun u => ?_
  ext i
  rw [PiLp.add_apply, diag2_apply, diag2_apply, diag2_apply, diag2_apply]
  fin_cases i <;> simp <;> ring

end Instances

end TwoProto
end DinoTemp
