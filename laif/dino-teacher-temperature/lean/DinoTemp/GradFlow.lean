import Mathlib

/-!
# The head flow as a gradient flow, and the hysteresis for five or more prototypes

For a `K × d` head `W` and a standard Gaussian vector `g` let `F_τ(W) = τ E log Σ_k exp(w_k·g/τ)` and
`Φ = ρ F_{τt} - F_{τs}`.

* `F_grad`: `F_τ` is `C¹` with gradient rows `E[softmax(W g/τ)_k g]`.
* `flow_is_gradient`: for Gaussian views with cross-view moment `ρ I` the head field equals `(1/τs) ∇Φ`.
* `Phi_mono`: `Φ` does not decrease along solutions of `W' = (1/τs) ∇Φ(W)`.
* `spike_fourth`: the expansion of `F_τ` along the spike to order four with an `O(s⁶)` remainder.
* `hysteresis`: for `K ≥ 5` and `τt` slightly above `ρ τs` there are starts that never approach the uniform set.
* `Phi_coercive`: for `ρ < 1`, `Φ → -∞` as `|P W| → ∞`.
-/

namespace DinoTemp.GradFlow

open MeasureTheory ProbabilityTheory Finset Real Filter Topology

/-- A head with `K` prototypes on `d` features. -/
abbrev Head (K d : ℕ) := Fin K → Fin d → ℝ

/-- The standard Gaussian measure on `ℝ^d`. -/
noncomputable def γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (γ d) := by unfold γ; infer_instance

variable {K d : ℕ}

/-- The logits `W g`. -/
def logits (W : Head K d) (g : Fin d → ℝ) : Fin K → ℝ := fun k => ∑ j, W k j * g j

theorem continuous_logits (W : Head K d) : Continuous (logits W) :=
  continuous_pi fun k => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- `log Σ_k exp x_k`. -/
noncomputable def lse (x : Fin K → ℝ) : ℝ := Real.log (∑ k, Real.exp (x k))

/-- The softmax of `x`. -/
noncomputable def softmax (x : Fin K → ℝ) (k : Fin K) : ℝ := Real.exp (x k) / ∑ i, Real.exp (x i)

/-- `F_τ(W) = τ E log Σ_k exp(w_k·g/τ)`. -/
noncomputable def F (τ : ℝ) (W : Head K d) : ℝ := τ * ∫ g, lse (fun k => logits W g k / τ) ∂γ d

/-- The potential `ρ F_{τt} - F_{τs}`. -/
noncomputable def Phi (ρ tt ts : ℝ) (W : Head K d) : ℝ := ρ * F tt W - F ts W

/-- The matrix with rows `E[softmax(W g/τ)_k g]`. -/
noncomputable def gradF (τ : ℝ) (W : Head K d) : Head K d :=
  fun k j => ∫ g, softmax (fun i => logits W g i / τ) k * g j ∂γ d

/-- The gradient of `Φ`. -/
noncomputable def gradPhi (ρ tt ts : ℝ) (W : Head K d) : Head K d := ρ • gradF tt W - gradF ts W

/-- The linear form `V ↦ Σ_{k,j} G_{kj} V_{kj}`. -/
noncomputable def pairing (G : Head K d) : Head K d →L[ℝ] ℝ :=
  ∑ k, ∑ j, G k j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin d → ℝ) k))

theorem pairing_apply (G V : Head K d) : pairing G V = ∑ k, ∑ j, G k j * V k j := by
  simp [pairing]

/-! ## Gaussian facts -/

theorem integrable_coord (j : Fin d) : Integrable (fun g : Fin d → ℝ => g j) (γ d) :=
  integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := j)
    ((memLp_id_gaussianReal 1).integrable le_rfl)

/-- `Σ_j |g_j|`. -/
def l1 (g : Fin d → ℝ) : ℝ := ∑ j, |g j|

theorem integrable_l1 : Integrable (l1 (d := d)) (γ d) :=
  integrable_finsetSum _ fun j _ => (integrable_coord j).abs

theorem l1_nonneg (g : Fin d → ℝ) : 0 ≤ l1 g := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coord_le_l1 (g : Fin d → ℝ) (j : Fin d) : |g j| ≤ l1 g :=
  single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) (mem_univ j)

theorem abs_logits_le (W : Head K d) (g : Fin d → ℝ) (k : Fin K) : |logits W g k| ≤ ‖W‖ * l1 g := by
  unfold logits l1
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (W k) j).trans (norm_le_pi_norm W k)

/-- A linear form of a standard Gaussian vector is a centred Gaussian with variance `Σ a_j²`. -/
theorem map_linear (a : Fin d → ℝ) :
    (γ d).map (fun g => ∑ j, a j * g j) = gaussianReal 0 (∑ j, a j ^ 2).toNNReal := by
  have hm : Measurable fun g : Fin d → ℝ => ∑ j, a j * g j := by fun_prop
  have : IsProbabilityMeasure ((γ d).map fun g => ∑ j, a j * g j) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 : ∀ g : Fin d → ℝ, Complex.exp (t * ((∑ j, a j * g j : ℝ) : ℂ) * Complex.I)
      = ∏ j, Complex.exp (((t * a j : ℝ) : ℂ) * (g j : ℂ) * Complex.I) := fun g => by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  unfold γ
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun j (x : ℝ) => Complex.exp (((t * a j : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ (sum_nonneg fun j _ => sq_nonneg _)]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, one_mul]
  rw [sum_neg_distrib, sum_mul, sum_div]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem integral_linear (a : Fin d → ℝ) : ∫ g, ∑ j, a j * g j ∂γ d = 0 := by
  have hm : Measurable fun g : Fin d → ℝ => ∑ j, a j * g j := by fun_prop
  rw [← integral_map (μ := γ d) (f := fun x : ℝ => x) hm.aemeasurable (by fun_prop), map_linear,
    integral_id_gaussianReal]

/-! ## Log-sum-exp and softmax -/

theorem sum_exp_pos [NeZero K] (x : Fin K → ℝ) : 0 < ∑ k, Real.exp (x k) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem softmax_nonneg (x : Fin K → ℝ) (k : Fin K) : 0 ≤ softmax x k :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_le_one (x : Fin K → ℝ) (k : Fin K) : softmax x k ≤ 1 :=
  div_le_one_of_le₀ (single_le_sum (f := fun i => Real.exp (x i)) (fun _ _ => (Real.exp_pos _).le) (mem_univ k))
    (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_softmax [NeZero K] (x : Fin K → ℝ) : ∑ k, softmax x k = 1 := by
  unfold softmax
  rw [← sum_div, div_self (sum_exp_pos x).ne']

theorem continuous_softmax (k : Fin K) : Continuous fun x : Fin K → ℝ => softmax x k := by
  have : NeZero K := ⟨k.pos.ne'⟩
  unfold softmax
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (sum_exp_pos x).ne'

theorem continuous_lse : Continuous (lse (K := K)) := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h
    have : lse (K := 0) = fun _ => 0 := by funext x; simp [lse]
    rw [this]; exact continuous_const
  · have : NeZero K := ⟨h.ne'⟩
    unfold lse
    exact Continuous.log (by fun_prop) fun x => (sum_exp_pos x).ne'

theorem lse_add_const [NeZero K] (x : Fin K → ℝ) (c : ℝ) : lse (fun k => x k + c) = lse x + c := by
  unfold lse
  simp_rw [Real.exp_add]
  rw [← sum_mul, Real.log_mul (sum_exp_pos x).ne' (Real.exp_pos c).ne', Real.log_exp]

theorem lse_le_add (x y : Fin K → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k, x k ≤ y k + c) : lse x ≤ lse y + c := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; simpa [lse] using hc
  · have : NeZero K := ⟨h0.ne'⟩
    rw [← lse_add_const y c]
    exact Real.log_le_log (sum_exp_pos x) (sum_le_sum fun k _ => Real.exp_le_exp.mpr (h k))

theorem abs_lse_sub_le (x y : Fin K → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k, |x k - y k| ≤ c) :
    |lse x - lse y| ≤ c := by
  have h1 := lse_le_add x y c hc fun k => by have := (abs_le.mp (h k)).2; linarith
  have h2 := lse_le_add y x c hc fun k => by have := (abs_le.mp (h k)).1; linarith
  rw [abs_le]; constructor <;> linarith

theorem abs_lse_le (x : Fin K → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k, |x k| ≤ c) : |lse x| ≤ c + |lse (0 : Fin K → ℝ)| := by
  have h1 := abs_lse_sub_le x 0 c hc (by simpa using h)
  have h2 := abs_sub_abs_le_abs_sub (lse x) (lse (0 : Fin K → ℝ))
  linarith

theorem abs_lse_logits_sub_le (τ : ℝ) (hτ : 0 < τ) (V W : Head K d) (g : Fin d → ℝ) :
    |lse (fun k => logits V g k / τ) - lse (fun k => logits W g k / τ)| ≤ ‖V - W‖ * l1 g / τ := by
  refine abs_lse_sub_le _ _ _ (div_nonneg (mul_nonneg (norm_nonneg _) (l1_nonneg g)) hτ.le) fun k => ?_
  rw [← sub_div, abs_div, abs_of_pos hτ]
  refine div_le_div_of_nonneg_right ?_ hτ.le
  have : logits V g k - logits W g k = logits (V - W) g k := by
    simp [logits, sub_mul]
  rw [this]; exact abs_logits_le _ _ _

theorem integrable_lse (τ : ℝ) (hτ : 0 < τ) (W : Head K d) :
    Integrable (fun g => lse (fun k => logits W g k / τ)) (γ d) := by
  refine Integrable.mono' (((integrable_l1.const_mul (‖W‖ / τ))).add
    (integrable_const |lse (0 : Fin K → ℝ)|)) ?_ (ae_of_all _ fun g => ?_)
  · exact (continuous_lse.comp (continuous_pi fun k => ((continuous_apply k).comp (continuous_logits W)).div_const τ)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Pi.add_apply]
    refine abs_lse_le _ _ (mul_nonneg (div_nonneg (norm_nonneg _) hτ.le) (l1_nonneg g)) fun k => ?_
    rw [abs_div, abs_of_pos hτ, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_logits_le _ _ _) hτ.le

theorem hasFDerivAt_lse (x : Fin K → ℝ) :
    HasFDerivAt lse (∑ k, softmax x k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k) x := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0
    have : lse (K := 0) = fun _ => 0 := by funext x; simp [lse]
    rw [this]; simpa using hasFDerivAt_const (0 : ℝ) x
  · have : NeZero K := ⟨h0.ne'⟩
    have h1 : HasFDerivAt (fun y : Fin K → ℝ => ∑ k, Real.exp (y k))
        (∑ k, Real.exp (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k) x :=
      HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k x).exp
    have h2 := h1.log (sum_exp_pos x).ne'
    unfold lse
    refine h2.congr_fderiv ?_
    rw [smul_sum]
    exact sum_congr rfl fun k _ => by rw [smul_smul, softmax, div_eq_inv_mul]

/-- The logits divided by `τ` as a linear map of the head. -/
noncomputable def logitsL (τ : ℝ) (g : Fin d → ℝ) : Head K d →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun k => τ⁻¹ • ∑ j, g j •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin d → ℝ) k))

theorem logitsL_apply (τ : ℝ) (g : Fin d → ℝ) (W : Head K d) :
    logitsL τ g W = fun k => logits W g k / τ := by
  funext k
  simp [logitsL, logits, div_eq_inv_mul, mul_comm (g _)]

theorem hasFDerivAt_lse_logits (τ : ℝ) (g : Fin d → ℝ) (W : Head K d) :
    HasFDerivAt (fun V : Head K d => lse (fun k => logits V g k / τ))
      (τ⁻¹ • pairing (fun k j => softmax (fun i => logits W g i / τ) k * g j)) W := by
  have h := (hasFDerivAt_lse (logitsL τ g W)).comp W (logitsL τ g).hasFDerivAt
  have e : (lse ∘ fun V : Head K d => logitsL τ g V) = fun V => lse (fun k => logits V g k / τ) := by
    funext V; simp [logitsL_apply]
  rw [e] at h
  refine h.congr_fderiv ?_
  ext V
  simp only [logitsL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, pairing_apply, smul_eq_mul, logits]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_div, mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem integrable_softmax_mul (τ : ℝ) (W : Head K d) (k : Fin K) (j : Fin d) :
    Integrable (fun g => softmax (fun i => logits W g i / τ) k * g j) (γ d) := by
  refine (integrable_coord j).bdd_mul (c := 1) ?_ (ae_of_all _ fun g => ?_)
  · exact ((continuous_softmax k).comp (continuous_pi fun i => ((continuous_apply i).comp (continuous_logits W)).div_const τ)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _)]; exact softmax_le_one _ _

theorem integral_pairing (G : (Fin d → ℝ) → Head K d) (hG : ∀ k j, Integrable (fun g => G g k j) (γ d)) :
    Integrable (fun g => pairing (G g)) (γ d) ∧
      ∫ g, pairing (G g) ∂γ d = pairing (fun k j => ∫ g, G g k j ∂γ d) := by
  have hi : Integrable (fun g => pairing (G g)) (γ d) := by
    unfold pairing
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => (hG k j).smul_const _
  refine ⟨hi, ?_⟩
  ext V
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [pairing_apply]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => (hG k j).mul_const _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => (hG k j).mul_const _]
  exact sum_congr rfl fun j _ => integral_mul_const _ _

/-- The derivative of `F_τ`. -/
theorem hasFDerivAt_F (τ : ℝ) (hτ : 0 < τ) (W : Head K d) : HasFDerivAt (F τ) (pairing (gradF τ W)) W := by
  have hI := integral_pairing (fun g k j => softmax (fun i => logits W g i / τ) k * g j)
    (integrable_softmax_mul τ W)
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := γ d) (x₀ := W) (s := Set.univ)
    (F := fun (V : Head K d) g => lse (fun k => logits V g k / τ))
    (F' := fun g => τ⁻¹ • pairing (fun k j => softmax (fun i => logits W g i / τ) k * g j))
    (bound := fun g => l1 g / τ) univ_mem
    (Eventually.of_forall fun V => (integrable_lse τ hτ V).aestronglyMeasurable)
    (integrable_lse τ hτ W) (hI.1.smul τ⁻¹).aestronglyMeasurable
    (ae_of_all _ fun g => by
      refine (LipschitzWith.of_dist_le_mul fun V V' => ?_).lipschitzOnWith
      rw [Real.coe_nnabs, abs_of_nonneg (div_nonneg (l1_nonneg g) hτ.le), Real.dist_eq, dist_eq_norm]
      exact (abs_lse_logits_sub_le τ hτ V V' g).trans_eq (by ring))
    (integrable_l1.div_const τ) (ae_of_all _ fun g => hasFDerivAt_lse_logits τ g W)
  have h2 := h.2.const_mul τ
  refine h2.congr_fderiv ?_
  rw [integral_smul, hI.2, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  rfl

theorem continuous_gradF (τ : ℝ) : Continuous (gradF (K := K) (d := d) τ) := by
  refine continuous_pi fun k => continuous_pi fun j => ?_
  refine continuous_of_dominated (bound := fun g => |g j|)
    (fun W => (integrable_softmax_mul τ W k j).aestronglyMeasurable)
    (fun W => ae_of_all _ fun g => ?_) (integrable_coord j).abs (ae_of_all _ fun g => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmax_le_one _ _)
  · have h : Continuous fun W : Head K d => fun i => logits W g i / τ := by
      unfold logits; fun_prop
    exact ((continuous_softmax k).comp h).mul continuous_const

theorem continuous_pairing : Continuous (pairing (K := K) (d := d)) := by
  unfold pairing
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply k) : Continuous fun G : Head K d => G k j).smul continuous_const

/-- **Target 1.** `F_τ` is `C¹` and its gradient rows are `E[softmax(W g/τ)_k g]`. -/
theorem F_grad (τ : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ 1 (F (K := K) (d := d) τ) ∧ ∀ W : Head K d, HasFDerivAt (F τ) (pairing (gradF τ W)) W :=
  ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨fun W => pairing (gradF τ W),
    continuous_pairing.comp (continuous_gradF τ), hasFDerivAt_F τ hτ⟩, hasFDerivAt_F τ hτ⟩

theorem continuous_F (τ : ℝ) (hτ : 0 < τ) : Continuous (F (K := K) (d := d) τ) :=
  (F_grad τ hτ).1.continuous

theorem hasFDerivAt_Phi (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (W : Head K d) :
    HasFDerivAt (Phi ρ tt ts) (pairing (gradPhi ρ tt ts W)) W := by
  have h := ((hasFDerivAt_F tt htt W).const_mul ρ).sub (hasFDerivAt_F ts hts W)
  refine h.congr_fderiv ?_
  ext V
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, pairing_apply, gradPhi, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

theorem continuous_Phi (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) :
    Continuous (Phi (K := K) (d := d) ρ tt ts) :=
  (continuous_const.mul (continuous_F tt htt)).sub (continuous_F ts hts)

/-! ## Gaussian views -/

/-- The joint law of the two views `(z, z')`: standard Gaussian views with cross-view moment `ρ I`. -/
noncomputable def views (ρ : ℝ) (d : ℕ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((γ d).prod (γ d)).map fun p => (fun j => ρ * p.1 j + Real.sqrt (1 - ρ ^ 2) * p.2 j, p.1)

theorem measurable_viewMap (ρ : ℝ) : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
    ((fun j => ρ * p.1 j + Real.sqrt (1 - ρ ^ 2) * p.2 j : Fin d → ℝ), p.1) := by fun_prop

theorem views_snd (ρ : ℝ) : (views ρ d).map Prod.snd = γ d := by
  unfold views
  rw [Measure.map_map measurable_snd (measurable_viewMap ρ)]
  change ((γ d).prod (γ d)).map Prod.fst = γ d
  rw [Measure.map_fst_prod]; simp

theorem map_rotation (ρ σ : ℝ) (h : ρ ^ 2 + σ ^ 2 = 1) :
    ((γ d).prod (γ d)).map (fun p j => ρ * p.1 j + σ * p.2 j) = γ d := by
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2)
      = gaussianReal 0 1 := by
    have e : (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2)
        = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (fun x => ρ * x) (fun x => σ * x) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_mul, ← Measure.conv, gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · apply NNReal.coe_injective
      push_cast
      simpa using h
  have e1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have e2 : MeasurePreserving (fun (q : Fin d → ℝ × ℝ) j => ρ * (q j).1 + σ * (q j).2)
      (Measure.pi fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1)) (γ d) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, h1⟩
  exact (e2.comp (e1.symm _)).map_eq

theorem views_fst (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) : (views ρ d).map Prod.fst = γ d := by
  unfold views
  rw [Measure.map_map measurable_fst (measurable_viewMap ρ)]
  exact map_rotation ρ _ (by rw [Real.sq_sqrt (by linarith)]; ring)

theorem integral_views_fst (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) (f : (Fin d → ℝ) → ℝ) (hf : AEStronglyMeasurable f (γ d)) :
    ∫ p, f p.1 ∂views ρ d = ∫ g, f g ∂γ d := by
  conv_rhs => rw [← views_fst ρ hρ]
  rw [integral_map measurable_fst.aemeasurable (by rwa [views_fst ρ hρ])]

theorem integrable_views_fst (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) (f : (Fin d → ℝ) → ℝ) (hf : Integrable f (γ d)) :
    Integrable (fun p => f p.1) (views ρ d) := by
  rw [← views_fst ρ hρ] at hf
  exact hf.comp_measurable measurable_fst

theorem integral_views_snd (ρ : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : AEStronglyMeasurable f (γ d)) :
    ∫ p, f p.2 ∂views ρ d = ∫ g, f g ∂γ d := by
  conv_rhs => rw [← views_snd (d := d) ρ]
  rw [integral_map measurable_snd.aemeasurable (by rwa [views_snd])]

/-- Conditional mean: `E[h(z') z_j] = ρ E[h(g) g_j]` for bounded `h`. -/
theorem integral_views_cross (ρ : ℝ) (h : (Fin d → ℝ) → ℝ) (hh : Continuous h) (hb : ∀ g, ‖h g‖ ≤ 1)
    (j : Fin d) :
    Integrable (fun p => h p.2 * p.1 j) (views ρ d) ∧
      ∫ p, h p.2 * p.1 j ∂views ρ d = ρ * ∫ g, h g * g j ∂γ d := by
  have hm := measurable_viewMap (d := d) ρ
  have hc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => h p.2 * p.1 j :=
    (hh.comp continuous_snd).mul ((continuous_apply j).comp continuous_fst)
  have i1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => h p.1 * p.1 j) ((γ d).prod (γ d)) :=
    ((integrable_coord j).bdd_mul hh.aestronglyMeasurable (ae_of_all _ hb)).comp_fst _
  have i2 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => h p.1 * p.2 j) ((γ d).prod (γ d)) :=
    ((integrable_coord j).comp_snd (γ d)).bdd_mul (hh.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1)
  have e : (fun p : (Fin d → ℝ) × (Fin d → ℝ) => h p.1 * (ρ * p.1 j + Real.sqrt (1 - ρ ^ 2) * p.2 j))
      = fun p => ρ * (h p.1 * p.1 j) + Real.sqrt (1 - ρ ^ 2) * (h p.1 * p.2 j) := by
    funext p; ring
  have i3 := (i1.const_mul ρ).add (i2.const_mul (Real.sqrt (1 - ρ ^ 2)))
  refine ⟨?_, ?_⟩
  · unfold views
    rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
    change Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      h p.1 * (ρ * p.1 j + Real.sqrt (1 - ρ ^ 2) * p.2 j)) _
    rw [e]; exact i3
  · unfold views
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    change ∫ p, h p.1 * (ρ * p.1 j + Real.sqrt (1 - ρ ^ 2) * p.2 j) ∂((γ d).prod (γ d)) = _
    have z : ∫ p, h p.1 * p.2 j ∂((γ d).prod (γ d)) = 0 := by
      rw [integral_prod_mul h (fun g : Fin d → ℝ => g j)]
      have : ∫ g : Fin d → ℝ, g j ∂γ d = 0 := by
        have := integral_linear (d := d) (Pi.single j 1)
        simpa [Pi.single_apply] using this
      rw [this, mul_zero]
    rw [e, integral_add (i1.const_mul ρ) (i2.const_mul _), integral_const_mul, integral_const_mul, z, mul_zero,
      add_zero, integral_fun_fst (fun g : Fin d → ℝ => h g * g j)]
    simp

/-- The mean teacher logit. -/
noncomputable def centre_logit (ρ : ℝ) (W : Head K d) (k : Fin K) : ℝ := ∫ p, logits W p.2 k ∂views ρ d

theorem centre_logit_eq_zero (ρ : ℝ) (W : Head K d) (k : Fin K) : centre_logit ρ W k = 0 := by
  unfold centre_logit
  rw [integral_views_snd ρ (fun g => logits W g k)
    ((continuous_apply k).comp (continuous_logits W)).aestronglyMeasurable]
  exact integral_linear _

/-- The teacher output on the second view. -/
noncomputable def teacher (ρ tt : ℝ) (W : Head K d) (z' : Fin d → ℝ) : Fin K → ℝ :=
  softmax (fun i => (logits W z' i - centre_logit ρ W i) / tt)

/-- The head field `(1/τs) E[(p_t(z') - p_s(z)) zᵀ]` with an instantaneous teacher. -/
noncomputable def headField (ρ tt ts : ℝ) (W : Head K d) : Head K d :=
  fun k j => ts⁻¹ * ∫ p, (teacher ρ tt W p.2 k - softmax (fun i => logits W p.1 i / ts) k) * p.1 j ∂views ρ d

/-- The cross-entropy loss with student head `V` and teacher head `W`. -/
noncomputable def loss (ρ tt ts : ℝ) (V W : Head K d) : ℝ :=
  ∫ p, ∑ k, teacher ρ tt W p.2 k * -Real.log (softmax (fun i => logits V p.1 i / ts) k) ∂views ρ d

theorem teacher_eq (ρ tt : ℝ) (W : Head K d) (z' : Fin d → ℝ) :
    teacher ρ tt W z' = softmax (fun i => logits W z' i / tt) := by
  unfold teacher; simp [centre_logit_eq_zero]

theorem integrable_student (ρ ts : ℝ) (hρ : ρ ^ 2 ≤ 1) (W : Head K d) (k : Fin K) (j : Fin d) :
    Integrable (fun p => softmax (fun i => logits W p.1 i / ts) k * p.1 j) (views ρ d) :=
  integrable_views_fst ρ hρ (fun g => softmax (fun i => logits W g i / ts) k * g j)
    (integrable_softmax_mul ts W k j)

theorem teacher_cross (ρ tt : ℝ) (W : Head K d) (k : Fin K) (j : Fin d) :
    Integrable (fun p => teacher ρ tt W p.2 k * p.1 j) (views ρ d) ∧
      ∫ p, teacher ρ tt W p.2 k * p.1 j ∂views ρ d = ρ * gradF tt W k j := by
  simp only [teacher_eq]
  refine integral_views_cross ρ (fun g => softmax (fun i => logits W g i / tt) k)
    ((continuous_softmax k).comp (continuous_pi fun i => ((continuous_apply i).comp (continuous_logits W)).div_const tt)) (fun g => ?_) j
  rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _)]; exact softmax_le_one _ _

/-- **Target 2.** For Gaussian views with cross-view moment `ρ I` the head field is `(1/τs) ∇Φ`. -/
theorem flow_is_gradient (ρ tt ts : ℝ) (hρ : ρ ^ 2 ≤ 1) (W : Head K d) :
    headField ρ tt ts W = ts⁻¹ • gradPhi ρ tt ts W := by
  funext k j
  simp only [headField, gradPhi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul]
  rw [integral_sub (teacher_cross ρ tt W k j).1 (integrable_student ρ ts hρ W k j), (teacher_cross ρ tt W k j).2,
    integral_views_fst ρ hρ (fun g => softmax (fun i => logits W g i / ts) k * g j)
      (integrable_softmax_mul ts W k j).aestronglyMeasurable]
  rfl

theorem neg_log_softmax [NeZero K] (x : Fin K → ℝ) (k : Fin K) : -Real.log (softmax x k) = lse x - x k := by
  rw [softmax, Real.log_div (Real.exp_pos _).ne' (sum_exp_pos x).ne', Real.log_exp, lse]; ring

/-- The head field is minus the gradient of the loss in the student head, the teacher held fixed. -/
theorem headField_is_neg_loss_grad [NeZero K] (ρ tt ts : ℝ) (hρ : ρ ^ 2 ≤ 1) (hts : 0 < ts) (W : Head K d) :
    HasFDerivAt (fun V => loss ρ tt ts V W) (-pairing (headField ρ tt ts W)) W := by
  set T : Head K d := fun k j => ρ * gradF tt W k j with hT
  have e : (fun V => loss ρ tt ts V W) = fun V => ts⁻¹ * F ts V - ts⁻¹ * pairing T V := by
    funext V
    have i1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => lse (fun i => logits V p.1 i / ts)) (views ρ d) :=
      integrable_views_fst ρ hρ _ (integrable_lse ts hts V)
    have i2 : ∀ k j, Integrable (fun p => V k j * (teacher ρ tt W p.2 k * p.1 j)) (views ρ d) :=
      fun k j => (teacher_cross ρ tt W k j).1.const_mul _
    have i3 : Integrable (fun p => ∑ k, ∑ j, V k j * (teacher ρ tt W p.2 k * p.1 j)) (views ρ d) :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => i2 k j
    have pt : (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ∑ k, teacher ρ tt W p.2 k * -Real.log (softmax (fun i => logits V p.1 i / ts) k))
        = fun p => lse (fun i => logits V p.1 i / ts)
            - ts⁻¹ * ∑ k, ∑ j, V k j * (teacher ρ tt W p.2 k * p.1 j) := by
      funext p
      simp only [neg_log_softmax, mul_sub, sum_sub_distrib, ← sum_mul]
      congr 1
      · rw [teacher_eq, sum_softmax, one_mul]
      · rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [logits, sum_div, mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    unfold loss
    rw [pt, integral_sub i1 (i3.const_mul _), integral_const_mul,
      integral_views_fst ρ hρ (fun g => lse (fun i => logits V g i / ts))
        (integrable_lse ts hts V).aestronglyMeasurable]
    congr 1
    · unfold F; rw [← mul_assoc, inv_mul_cancel₀ hts.ne', one_mul]
    · congr 1
      rw [pairing_apply, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => i2 k j]
      refine sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun j _ => i2 k j]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (teacher_cross ρ tt W k j).2, mul_comm]
  rw [e]
  have h := ((hasFDerivAt_F ts hts W).const_mul ts⁻¹).sub ((pairing T).hasFDerivAt.const_mul ts⁻¹ (x := W))
  refine h.congr_fderiv ?_
  rw [flow_is_gradient ρ tt ts hρ]
  ext V
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    pairing_apply, gradPhi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hT, mul_sum, ← sum_sub_distrib,
    ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-! ## Monotonicity along the flow -/

/-- `W` solves `W' = (1/τs) ∇Φ(W)` on `[0, ∞)`. -/
def IsSolution (ρ tt ts : ℝ) (W : ℝ → Head K d) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt W (ts⁻¹ • gradPhi ρ tt ts (W t)) (Set.Ici 0) t

/-- **Target 3.** `Φ` is nondecreasing along every solution. -/
theorem Phi_mono (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (W : ℝ → Head K d) (hW : IsSolution ρ tt ts W) :
    MonotoneOn (fun t => Phi ρ tt ts (W t)) (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t => Phi ρ tt ts (W t))
      (pairing (gradPhi ρ tt ts (W t)) (ts⁻¹ • gradPhi ρ tt ts (W t))) (Set.Ici 0) t := fun t ht =>
    (hasFDerivAt_Phi ρ tt ts htt hts (W t)).comp_hasDerivWithinAt t (hW t ht)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t _ => ?_
  rw [map_smul, pairing_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hts.le)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)

/-! ## The spike -/

/-- The head `s v uᵀ` with `v = e₁ - 1/K`. -/
noncomputable def spike [NeZero K] (s : ℝ) (u : Fin d → ℝ) : Head K d :=
  fun k j => s * ((if k = 0 then 1 else 0) - 1 / (K : ℝ)) * u j

/-- The logistic weight of the leaving prototype. -/
noncomputable def pw (K : ℕ) (a : ℝ) : ℝ := Real.exp a / (Real.exp a + ((K : ℝ) - 1))

/-- `log (e^a + K - 1) - a/K`. -/
noncomputable def ψ (K : ℕ) (a : ℝ) : ℝ := Real.log (Real.exp a + ((K : ℝ) - 1)) - a / K

open Polynomial in
/-- The derivatives of `ψ` as polynomials in the logistic weight. -/
noncomputable def Q (K : ℕ) : ℕ → Polynomial ℝ
  | 0 => X - C (1 / (K : ℝ))
  | n + 1 => derivative (Q K n) * (X * (1 - X))

theorem den_pos [NeZero K] (a : ℝ) : 0 < Real.exp a + ((K : ℝ) - 1) := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  linarith [Real.exp_pos a]

theorem pw_mem [NeZero K] (a : ℝ) : pw K a ∈ Set.Icc (0 : ℝ) 1 := by
  have h := den_pos (K := K) a
  have : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  refine ⟨div_nonneg (Real.exp_pos _).le h.le, div_le_one_of_le₀ (by linarith) h.le⟩

theorem hasDerivAt_pw [NeZero K] (a : ℝ) : HasDerivAt (pw K) (pw K a * (1 - pw K a)) a := by
  have h := (den_pos (K := K) a).ne'
  have := (Real.hasDerivAt_exp a).div ((Real.hasDerivAt_exp a).add_const ((K : ℝ) - 1)) h
  refine this.congr_deriv ?_
  unfold pw
  field_simp

theorem hasDerivAt_Q [NeZero K] (n : ℕ) (a : ℝ) :
    HasDerivAt (fun a => (Q K n).eval (pw K a)) ((Q K (n + 1)).eval (pw K a)) a := by
  have := ((Q K n).hasDerivAt (pw K a)).comp a (hasDerivAt_pw a)
  refine this.congr_deriv ?_
  simp [Q]

theorem hasDerivAt_ψ [NeZero K] (a : ℝ) : HasDerivAt (ψ K) ((Q K 0).eval (pw K a)) a := by
  have h := (den_pos (K := K) a).ne'
  have := (((Real.hasDerivAt_exp a).add_const ((K : ℝ) - 1)).log h).sub ((hasDerivAt_id a).div_const (K : ℝ))
  refine this.congr_deriv ?_
  simp [Q, pw]

theorem abs_le_pow_succ (f f' : ℝ → ℝ) (C : ℝ) (n : ℕ) (hC : 0 ≤ C) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C * |x| ^ n) (x : ℝ) : |f x| ≤ C * |x| ^ (n + 1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc 0 x) (f := f) (f' := f')
    (C := C * |x| ^ n) (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => ?_) (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  · simpa [h0, Real.norm_eq_abs, pow_succ, mul_assoc] using h
  · rw [Real.norm_eq_abs]
    refine (hb y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ n) hC)
    have := Set.abs_sub_left_of_mem_uIcc hy
    simpa using this

/-- The fourth-order coefficients of `ψ` at `0`. -/
theorem Q_values [NeZero K] :
    (Q K 0).eval (pw K 0) = 0 ∧ (Q K 1).eval (pw K 0) = ((K : ℝ) - 1) / (K : ℝ) ^ 2 ∧
      (Q K 3).eval (pw K 0) = ((K : ℝ) - 1) * ((K : ℝ) ^ 2 - 6 * K + 6) / (K : ℝ) ^ 4 := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hp : pw K 0 = 1 / (K : ℝ) := by
    unfold pw; rw [Real.exp_zero]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hp] <;>
    simp [Q, Polynomial.derivative_mul, Polynomial.derivative_sub] <;> field_simp <;> ring

/-- Taylor's formula for `ψ` to order five with a sixth-order remainder. -/
theorem ψ_taylor [NeZero K] : ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ,
    |ψ K a - (Real.log K + (Q K 1).eval (pw K 0) * a ^ 2 / 2 + (Q K 2).eval (pw K 0) * a ^ 3 / 6
      + (Q K 3).eval (pw K 0) * a ^ 4 / 24 + (Q K 4).eval (pw K 0) * a ^ 5 / 120)| ≤ M * |a| ^ 6 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Q K 5).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, ?_⟩
  set c1 := (Q K 1).eval (pw K 0) with hc1
  set c2 := (Q K 2).eval (pw K 0) with hc2
  set c3 := (Q K 3).eval (pw K 0) with hc3
  set c4 := (Q K 4).eval (pw K 0) with hc4
  have h5 : ∀ a, |(Q K 4).eval (pw K a) - c4| ≤ M * |a| ^ 1 := by
    refine abs_le_pow_succ _ (fun a => (Q K 5).eval (pw K a)) M 0 hM0 (by rw [hc4]; ring)
      (fun a => (hasDerivAt_Q 4 a).sub_const _) fun a => ?_
    simpa using hM _ (pw_mem a)
  have h4 : ∀ a, |(Q K 3).eval (pw K a) - (c3 + c4 * a)| ≤ M * |a| ^ 2 := by
    refine abs_le_pow_succ _ (fun a => (Q K 4).eval (pw K a) - c4) M 1 hM0 (by rw [hc3]; ring)
      (fun a => ?_) h5
    exact (hasDerivAt_Q 3 a).sub (((hasDerivAt_id a).const_mul c4 |>.const_add c3).congr_deriv (mul_one _))
  have h3 : ∀ a, |(Q K 2).eval (pw K a) - (c2 + c3 * a + c4 * a ^ 2 / 2)| ≤ M * |a| ^ 3 := by
    refine abs_le_pow_succ _ (fun a => (Q K 3).eval (pw K a) - (c3 + c4 * a)) M 2 hM0 (by rw [hc2]; ring)
      (fun a => ?_) h4
    have d := (((hasDerivAt_id a).const_mul c3).const_add c2).add (((hasDerivAt_pow 2 a).const_mul c4).div_const 2)
    exact (hasDerivAt_Q 2 a).sub (d.congr_deriv (by push_cast; ring))
  have h2 : ∀ a, |(Q K 1).eval (pw K a) - (c1 + c2 * a + c3 * a ^ 2 / 2 + c4 * a ^ 3 / 6)| ≤ M * |a| ^ 4 := by
    refine abs_le_pow_succ _ (fun a => (Q K 2).eval (pw K a) - (c2 + c3 * a + c4 * a ^ 2 / 2)) M 3 hM0
      (by rw [hc1]; ring) (fun a => ?_) h3
    have d := ((((hasDerivAt_id a).const_mul c2).const_add c1).add (((hasDerivAt_pow 2 a).const_mul c3).div_const 2)).add
      (((hasDerivAt_pow 3 a).const_mul c4).div_const 6)
    exact (hasDerivAt_Q 1 a).sub (d.congr_deriv (by push_cast; ring))
  have h1 : ∀ a, |(Q K 0).eval (pw K a) - (c1 * a + c2 * a ^ 2 / 2 + c3 * a ^ 3 / 6 + c4 * a ^ 4 / 24)|
      ≤ M * |a| ^ 5 := by
    refine abs_le_pow_succ _ (fun a => (Q K 1).eval (pw K a) - (c1 + c2 * a + c3 * a ^ 2 / 2 + c4 * a ^ 3 / 6))
      M 4 hM0 (by rw [(Q_values (K := K)).1]; ring) (fun a => ?_) h2
    have d := ((((hasDerivAt_id a).const_mul c1).add (((hasDerivAt_pow 2 a).const_mul c2).div_const 2)).add
      (((hasDerivAt_pow 3 a).const_mul c3).div_const 6)).add (((hasDerivAt_pow 4 a).const_mul c4).div_const 24)
    exact (hasDerivAt_Q 0 a).sub (d.congr_deriv (by push_cast; ring))
  refine abs_le_pow_succ _ (fun a => (Q K 0).eval (pw K a)
    - (c1 * a + c2 * a ^ 2 / 2 + c3 * a ^ 3 / 6 + c4 * a ^ 4 / 24)) M 5 hM0 ?_ (fun a => ?_) h1
  · have : ψ K 0 = Real.log K := by
      unfold ψ; rw [Real.exp_zero, zero_div, sub_zero]; congr 1; ring
    rw [this]; ring
  · have d := ((((((hasDerivAt_pow 2 a).const_mul c1).div_const 2).const_add (Real.log K)).add
      (((hasDerivAt_pow 3 a).const_mul c2).div_const 6)).add (((hasDerivAt_pow 4 a).const_mul c3).div_const 24)).add
      (((hasDerivAt_pow 5 a).const_mul c4).div_const 120)
    exact (hasDerivAt_ψ a).sub (d.congr_deriv (by push_cast; ring))

/-! ### Moments of the scalar Gaussian -/

theorem integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

theorem integral_odd_gauss (n : ℕ) (hn : Odd n) : ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 = 0 := by
  have h : ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 = ∫ x : ℝ, (-x) ^ n ∂gaussianReal 0 1 := by
    conv_lhs => rw [show gaussianReal 0 1 = (gaussianReal 0 1).map (fun x => -x) by
      rw [gaussianReal_map_neg, neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [hn.neg_pow, integral_neg] at h
  linarith

theorem integral_even_gauss :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 ∧ ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    have : integrableExpSet id (gaussianReal 0 1) = Set.univ :=
      Set.eq_univ_of_forall fun t => integrable_exp_mul_gaussianReal t
    simp [this]
  have hm : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
    rw [mgf_id_gaussianReal]; funext t; simp
  have d0 : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := fun t =>
    (((hasDerivAt_pow 2 t).div_const 2).exp).congr_deriv (by norm_num)
  have e1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => Real.exp (t ^ 2 / 2) * t :=
    funext fun t => (d0 t).deriv
  have e2 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2) * t) = fun t => Real.exp (t ^ 2 / 2) * (t ^ 2 + 1) :=
    funext fun t => (((d0 t).mul (hasDerivAt_id t)).congr_deriv (by simp only [id]; ring)).deriv
  have e3 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2) * (t ^ 2 + 1))
      = fun t => Real.exp (t ^ 2 / 2) * (t ^ 3 + 3 * t) :=
    funext fun t => (((d0 t).mul ((hasDerivAt_pow 2 t).add_const 1)).congr_deriv (by norm_num; ring)).deriv
  have e4 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2) * (t ^ 3 + 3 * t))
      = fun t => Real.exp (t ^ 2 / 2) * (t ^ 4 + 6 * t ^ 2 + 3) :=
    funext fun t => (((d0 t).mul ((hasDerivAt_pow 3 t).add ((hasDerivAt_id t).const_mul 3))).congr_deriv
      (by simp only [id, Pi.add_apply]; norm_num; ring)).deriv
  constructor
  · have := iteratedDeriv_mgf_zero h0 2
    simp only [hm, iteratedDeriv_succ, iteratedDeriv_zero, e1, e2] at this
    simpa using this.symm
  · have := iteratedDeriv_mgf_zero h0 4
    simp only [hm, iteratedDeriv_succ, iteratedDeriv_zero, e1, e2, e3, e4] at this
    simpa using this.symm

theorem lse_spike [NeZero K] (a : ℝ) :
    lse (fun k : Fin K => a * ((if k = 0 then 1 else 0) - 1 / (K : ℝ))) = ψ K a := by
  have h1 : ∑ k : Fin K, Real.exp (a * ((if k = 0 then 1 else 0) - 1 / (K : ℝ)))
      = Real.exp (-(a / K)) * (Real.exp a + ((K : ℝ) - 1)) := by
    have : ∀ k : Fin K, Real.exp (a * ((if k = 0 then 1 else 0) - 1 / (K : ℝ)))
        = Real.exp (-(a / K)) * (1 + if k = 0 then Real.exp a - 1 else 0) := by
      intro k
      split_ifs
      · rw [add_sub_cancel, ← Real.exp_add]; congr 1; ring
      · rw [add_zero, mul_one]; congr 1; ring
    simp_rw [this]
    rw [← mul_sum, sum_add_distrib, sum_ite_eq' univ (0 : Fin K)]
    simp
    ring
  unfold lse ψ
  rw [h1, Real.log_mul (Real.exp_pos _).ne' (den_pos a).ne', Real.log_exp]; ring

/-- On the spike `F_τ` is a one-dimensional Gaussian integral. -/
theorem F_spike [NeZero K] (τ s : ℝ) (u : Fin d → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    F τ (spike (K := K) s u) = τ * ∫ x, ψ K (s / τ * x) ∂gaussianReal 0 1 := by
  have hm : Measurable fun g : Fin d → ℝ => ∑ j, u j * g j := by fun_prop
  have hψ : Continuous (ψ K) := by
    unfold ψ
    exact ((Real.continuous_exp.add continuous_const).log fun a => (den_pos a).ne').sub
      (continuous_id.div_const _)
  have e : ∀ g : Fin d → ℝ, lse (fun k => logits (spike (K := K) s u) g k / τ)
      = ψ K (s / τ * ∑ j, u j * g j) := fun g => by
    rw [← lse_spike]
    congr 1
    funext k
    simp only [logits, spike]
    rw [mul_sum, sum_mul, sum_div]
    exact sum_congr rfl fun j _ => by ring
  unfold F
  simp_rw [e]
  rw [← integral_map (μ := γ d) (f := fun x : ℝ => ψ K (s / τ * x)) hm.aemeasurable
    (by fun_prop), map_linear, hu, Real.toNNReal_one]

/-- **Target 4.** The expansion of `F_τ` along the spike to order four, with a sixth-order remainder. -/
theorem spike_fourth [NeZero K] (τ : ℝ) (hτ : 0 < τ) (u : Fin d → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    ∃ C : ℝ, ∀ s : ℝ, |F τ (spike (K := K) s u)
      - (τ * Real.log K + ((K : ℝ) - 1) / (K : ℝ) ^ 2 * s ^ 2 / (2 * τ)
        + ((K : ℝ) - 1) * ((K : ℝ) ^ 2 - 6 * K + 6) / (K : ℝ) ^ 4 * s ^ 4 / (8 * τ ^ 3))| ≤ C * s ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := ψ_taylor (K := K)
  obtain ⟨-, q1, q3⟩ := Q_values (K := K)
  set c1 := (Q K 1).eval (pw K 0)
  set c2 := (Q K 2).eval (pw K 0)
  set c3 := (Q K 3).eval (pw K 0)
  set c4 := (Q K 4).eval (pw K 0)
  rw [← q1, ← q3]
  set m6 := ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1
  refine ⟨τ * (M * m6 / τ ^ 6), fun s => ?_⟩
  set b := s / τ with hb
  set T : ℝ → ℝ := fun x => Real.log K + c1 * b ^ 2 / 2 * x ^ 2 + c2 * b ^ 3 / 6 * x ^ 3
    + c3 * b ^ 4 / 24 * x ^ 4 + c4 * b ^ 5 / 120 * x ^ 5 with hT
  have i2 := (integrable_pow_gauss 2).const_mul (c1 * b ^ 2 / 2)
  have i3 := (integrable_pow_gauss 3).const_mul (c2 * b ^ 3 / 6)
  have i4 := (integrable_pow_gauss 4).const_mul (c3 * b ^ 4 / 24)
  have i5 := (integrable_pow_gauss 5).const_mul (c4 * b ^ 5 / 120)
  have i0 : Integrable (fun _ : ℝ => Real.log K) (gaussianReal 0 1) := integrable_const _
  have iT : Integrable T (gaussianReal 0 1) := (((i0.add i2).add i3).add i4).add i5
  have vT : ∫ x, T x ∂gaussianReal 0 1 = Real.log K + c1 * b ^ 2 / 2 + c3 * b ^ 4 / 8 := by
    have a1 := i0.add i2
    have a2 := a1.add i3
    have a3 := a2.add i4
    have s1 := integral_add a3 i5
    have s2 := integral_add a2 i4
    have s3 := integral_add a1 i3
    have s4 := integral_add i0 i2
    simp only [Pi.add_apply] at s1 s2 s3 s4
    simp only [hT]
    rw [s1, s2, s3, s4]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [integral_even_gauss.1, integral_even_gauss.2, integral_odd_gauss 3 (by decide),
      integral_odd_gauss 5 (by decide)]
    ring
  have hpt : ∀ x, |ψ K (b * x) - T x| ≤ M * b ^ 6 * x ^ 6 := fun x => by
    have h := hM (b * x)
    have e1 : |b * x| ^ 6 = b ^ 6 * x ^ 6 := by
      rw [Even.pow_abs (by decide), mul_pow]
    rw [e1, ← mul_assoc] at h
    refine le_of_eq_of_le ?_ h
    congr 2
    simp only [hT]; ring
  have iD : Integrable (fun x => ψ K (b * x) - T x) (gaussianReal 0 1) := by
    refine ((integrable_pow_gauss 6).const_mul (M * b ^ 6)).mono' ?_ (ae_of_all _ fun x => ?_)
    · have hψ : Continuous (ψ K) := by
        unfold ψ
        exact ((Real.continuous_exp.add continuous_const).log fun a => (den_pos a).ne').sub
          (continuous_id.div_const _)
      exact ((hψ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).sub iT.aestronglyMeasurable
    · simpa using hpt x
  have iψ : Integrable (fun x => ψ K (b * x)) (gaussianReal 0 1) :=
    (iD.add iT).congr (ae_of_all _ fun x => by simp)
  have hbound : |∫ x, ψ K (b * x) ∂gaussianReal 0 1 - ∫ x, T x ∂gaussianReal 0 1| ≤ M * b ^ 6 * m6 := by
    rw [← integral_sub iψ iT, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_pow_gauss 6).const_mul (M * b ^ 6))
      (ae_of_all _ fun x => by simpa using hpt x)).trans_eq ?_
    rw [integral_const_mul]
  have main : F τ (spike (K := K) s u) - (τ * Real.log K + c1 * s ^ 2 / (2 * τ) + c3 * s ^ 4 / (8 * τ ^ 3))
      = τ * (∫ x, ψ K (b * x) ∂gaussianReal 0 1 - ∫ x, T x ∂gaussianReal 0 1) := by
    rw [F_spike τ s u hu, vT, ← hb]
    simp only [hb]
    field_simp
  rw [main, abs_mul, abs_of_pos hτ]
  refine (mul_le_mul_of_nonneg_left hbound hτ.le).trans_eq ?_
  rw [hb, div_pow]; ring

/-! ## Translation invariance and Lipschitz bound -/

/-- The centred head `P W`. -/
noncomputable def centre (W : Head K d) : Head K d := fun k j => W k j - (1 / (K : ℝ)) * ∑ i, W i j

theorem F_add_rows [NeZero K] (τ : ℝ) (hτ : 0 < τ) (W : Head K d) (c : Fin d → ℝ) :
    F τ (fun k j => W k j + c j) = F τ W := by
  have e : ∀ g : Fin d → ℝ, lse (fun k => logits (fun k j => W k j + c j : Head K d) g k / τ)
      = lse (fun k => logits W g k / τ) + (∑ j, c j * g j) / τ := fun g => by
    rw [← lse_add_const]
    congr 1; funext k
    simp only [logits, add_mul, sum_add_distrib, add_div]
  have ic : Integrable (fun g : Fin d → ℝ => ∑ j, c j * g j) (γ d) :=
    integrable_finsetSum _ fun j _ => (integrable_coord j).const_mul _
  unfold F
  simp_rw [e]
  rw [integral_add (integrable_lse τ hτ W) (ic.div_const τ), integral_div, integral_linear, zero_div, add_zero]

theorem Phi_add_rows [NeZero K] (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (W : Head K d) (c : Fin d → ℝ) :
    Phi ρ tt ts (fun k j => W k j + c j) = Phi ρ tt ts W := by
  unfold Phi; rw [F_add_rows tt htt, F_add_rows ts hts]

theorem Phi_centre [NeZero K] (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (W : Head K d) :
    Phi ρ tt ts (centre W) = Phi ρ tt ts W := by
  have := Phi_add_rows ρ tt ts htt hts W (fun j => -((1 / (K : ℝ)) * ∑ i, W i j))
  have e : centre W = fun k j => W k j + -((1 / (K : ℝ)) * ∑ i, W i j) := by
    funext k j; rw [centre, sub_eq_add_neg]
  rw [e]; exact this

/-- `Φ` is constant on the uniform set `{P W = 0}`. -/
theorem Phi_uniform [NeZero K] (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (U : Head K d) (hU : centre U = 0) :
    Phi ρ tt ts U = Phi ρ tt ts (0 : Head K d) := by
  rw [← Phi_centre ρ tt ts htt hts U, hU]

theorem abs_F_sub_le (τ : ℝ) (hτ : 0 < τ) (V W : Head K d) :
    |F τ V - F τ W| ≤ (∫ g, l1 g ∂γ d) * ‖V - W‖ := by
  unfold F
  rw [← mul_sub, ← integral_sub (integrable_lse τ hτ V) (integrable_lse τ hτ W), abs_mul, abs_of_pos hτ]
  have h := norm_integral_le_of_norm_le (μ := γ d)
    (f := fun g => lse (fun k => logits V g k / τ) - lse (fun k => logits W g k / τ))
    (integrable_l1.const_mul (‖V - W‖ / τ))
    (ae_of_all _ fun g => (abs_lse_logits_sub_le τ hτ V W g).trans_eq (by ring))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left h hτ.le).trans_eq ?_
  field_simp

/-! ## Coercivity -/

/-- `E |X|` for a standard Gaussian `X`. -/
noncomputable def m1 : ℝ := ∫ x, |x| ∂gaussianReal 0 1

theorem m1_pos : 0 < m1 := by
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  refine lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg x) fun h => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).mp h.symm
  have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 0 := by
    refine integral_eq_zero_of_ae (h0.mono fun x hx => ?_)
    simp only [Pi.zero_apply, abs_eq_zero] at hx
    simp [hx]
  rw [integral_even_gauss.1] at h2
  exact one_ne_zero h2

theorem integral_abs_linear (a : Fin d → ℝ) : ∫ g, |∑ j, a j * g j| ∂γ d = Real.sqrt (∑ j, a j ^ 2) * m1 := by
  have hm : Measurable fun g : Fin d → ℝ => ∑ j, a j * g j := by fun_prop
  set S := ∑ j, a j ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (gaussianReal 0 1).map (fun x => Real.sqrt S * x) = gaussianReal 0 S.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hS0, Real.sq_sqrt hS0, mul_one]
  rw [← integral_map (μ := γ d) (f := fun x : ℝ => |x|) hm.aemeasurable (by fun_prop), map_linear, ← h2,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg S)]
  rw [integral_const_mul]; rfl

/-- `E max_k (W g)_k` bounds `F_τ` from both sides, and dominates `|W|` for centred `W`. -/
theorem F_bounds [NeZero K] (τ : ℝ) (hτ : 0 < τ) (W : Head K d) :
    let Emax := ∫ g, univ.sup' univ_nonempty (logits W g) ∂γ d
    Integrable (fun g => univ.sup' univ_nonempty (logits W g)) (γ d) ∧
      Emax ≤ F τ W ∧ F τ W ≤ Emax + τ * Real.log K := by
  intro Emax
  have hc : Continuous fun g : Fin d → ℝ => univ.sup' univ_nonempty (logits W g) := by
    have := Continuous.finset_sup'_apply (s := univ) (f := fun k (g : Fin d → ℝ) => logits W g k) univ_nonempty
      (fun k _ => by unfold logits; fun_prop)
    exact this
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hi : Integrable (fun g => univ.sup' univ_nonempty (logits W g)) (γ d) := by
    refine (integrable_l1.const_mul ‖W‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · refine le_trans ?_ (le_sup' (logits W g) (mem_univ 0))
      exact (abs_le.mp (abs_logits_le W g 0)).1
    · exact sup'_le _ _ fun k _ => (abs_le.mp (abs_logits_le W g k)).2
  have low : ∀ g : Fin d → ℝ, univ.sup' univ_nonempty (logits W g) ≤ τ * lse (fun k => logits W g k / τ) := by
    intro g
    refine sup'_le _ _ fun k _ => ?_
    have : logits W g k / τ ≤ lse (fun k => logits W g k / τ) := by
      have h := Real.log_le_log (Real.exp_pos (logits W g k / τ))
        (single_le_sum (f := fun i => Real.exp (logits W g i / τ)) (fun _ _ => (Real.exp_pos _).le) (mem_univ k))
      rwa [Real.log_exp] at h
    rw [div_le_iff₀ hτ] at this
    linarith
  have up : ∀ g : Fin d → ℝ, τ * lse (fun k => logits W g k / τ)
      ≤ univ.sup' univ_nonempty (logits W g) + τ * Real.log K := by
    intro g
    set m := univ.sup' univ_nonempty (logits W g) with hm
    have h1 : ∑ k, Real.exp (logits W g k / τ) ≤ K * Real.exp (m / τ) := by
      have := sum_le_card_nsmul univ (fun k => Real.exp (logits W g k / τ)) (Real.exp (m / τ)) fun k _ =>
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_sup' (logits W g) (mem_univ k)) hτ.le)
      simpa using this
    have h2 := Real.log_le_log (sum_exp_pos _) h1
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    refine (mul_le_mul_of_nonneg_left h2 hτ.le).trans_eq ?_
    field_simp
    ring
  have iF : Integrable (fun g => τ * lse (fun k => logits W g k / τ)) (γ d) := (integrable_lse τ hτ W).const_mul τ
  have eF : F τ W = ∫ g, τ * lse (fun k => logits W g k / τ) ∂γ d := by rw [integral_const_mul]; rfl
  refine ⟨hi, eF ▸ integral_mono hi iF low, ?_⟩
  have := integral_mono iF (hi.add (integrable_const (τ * Real.log K))) up
  simp only [Pi.add_apply] at this
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at this
  rw [eF]; exact this

theorem norm_le_Emax [NeZero K] (V : Head K d) (hV : ∀ j, ∑ k, V k j = 0) :
    m1 / (2 * K) * ‖V‖ ≤ ∫ g, univ.sup' univ_nonempty (logits V g) ∂γ d := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hi := (F_bounds 1 one_pos V).1
  set E := ∫ g, univ.sup' univ_nonempty (logits V g) ∂γ d with hE
  have pt : ∀ (g : Fin d → ℝ) (k : Fin K), |logits V g k| ≤ 2 * K * univ.sup' univ_nonempty (logits V g) := by
    intro g k
    set m := univ.sup' univ_nonempty (logits V g) with hm
    have le : ∀ i, logits V g i ≤ m := fun i => le_sup' (logits V g) (mem_univ i)
    have s0 : ∑ i, logits V g i = 0 := by
      unfold logits
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul, hV, zero_mul]
    have m0 : 0 ≤ m := by
      have h : ∑ i, logits V g i ≤ ∑ _i : Fin K, m := sum_le_sum fun i _ => le i
      rw [s0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact nonneg_of_mul_nonneg_right h hK
    have h1 : ∑ i, (logits V g i + |logits V g i|) ≤ ∑ _i : Fin K, 2 * m := by
      refine sum_le_sum fun i _ => ?_
      rcases le_total 0 (logits V g i) with h | h
      · rw [abs_of_nonneg h]; linarith [le i]
      · rw [abs_of_nonpos h]; linarith
    rw [sum_add_distrib, s0, zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := single_le_sum (f := fun i => |logits V g i|) (fun _ _ => abs_nonneg _) (mem_univ k)
    linarith
  have key : ∀ k, Real.sqrt (∑ j, V k j ^ 2) * m1 ≤ 2 * K * E := by
    intro k
    rw [← integral_abs_linear, hE, ← integral_const_mul]
    refine integral_mono ?_ (hi.const_mul _) fun g => pt g k
    exact (integrable_finsetSum _ fun j _ => (integrable_coord j).const_mul _).abs
  have hE0 : 0 ≤ E := by
    have := (mul_nonneg (Real.sqrt_nonneg _) m1_pos.le).trans (key 0)
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hn : ‖V‖ ≤ 2 * K * E / m1 := by
    have h0 : (0 : ℝ) ≤ 2 * K * E / m1 := div_nonneg (by positivity) m1_pos.le
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun k => (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
    rw [le_div_iff₀ m1_pos]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ m1_pos.le) (key k)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => V k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  rw [le_div_iff₀ m1_pos] at hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem sum_centre [NeZero K] (W : Head K d) (j : Fin d) : ∑ k, centre W k j = 0 := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  simp only [centre, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem Phi_le [NeZero K] (ρ tt ts : ℝ) (hρ : ρ < 1) (htt : 0 < tt) (hts : 0 < ts) (W : Head K d) :
    Phi ρ tt ts W ≤ (ρ - 1) * (m1 / (2 * K) * ‖centre W‖) + |ρ| * (tt * Real.log K) := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  have hL : 0 ≤ tt * Real.log K := mul_nonneg htt.le (Real.log_nonneg hK)
  rw [← Phi_centre ρ tt ts htt hts W]
  set V := centre W with hV
  have hn := norm_le_Emax V (sum_centre W)
  obtain ⟨-, l1', u1⟩ := F_bounds tt htt V
  obtain ⟨-, l2, -⟩ := F_bounds ts hts V
  set E := ∫ g, univ.sup' univ_nonempty (logits V g) ∂γ d
  have h1 : ρ * F tt V ≤ ρ * E + |ρ| * (tt * Real.log K) := by
    rcases le_total 0 ρ with h | h
    · rw [abs_of_nonneg h, ← mul_add]; exact mul_le_mul_of_nonneg_left u1 h
    · have := mul_le_mul_of_nonpos_left l1' h
      have := mul_nonneg (abs_nonneg ρ) hL
      linarith
  have h2 := mul_le_mul_of_nonpos_left hn (show ρ - 1 ≤ 0 by linarith)
  unfold Phi
  linarith

/-- **Target 6.** For `ρ < 1`, `Φ → -∞` as `|P W| → ∞`. -/
theorem Phi_coercive (ρ tt ts : ℝ) (hρ : ρ < 1) (htt : 0 < tt) (hts : 0 < ts) :
    Tendsto (Phi (K := K) (d := d) ρ tt ts) (comap (fun W => ‖centre W‖) atTop) atBot := by
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0
    have : comap (fun W : Head 0 d => ‖centre W‖) atTop = ⊥ := by
      refine comap_eq_bot_iff_compl_range.mpr (mem_of_superset (Ioi_mem_atTop (0 : ℝ)) ?_)
      rintro x hx ⟨W, rfl⟩
      have : centre W = 0 := Subsingleton.elim _ _
      simp [this] at hx
    rw [this]; exact tendsto_bot
  · have : NeZero K := ⟨h0.ne'⟩
    have hc : (ρ - 1) * (m1 / (2 * K)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (div_pos m1_pos (by positivity))
    have h1 : Tendsto (fun x : ℝ => (ρ - 1) * (m1 / (2 * K)) * x + |ρ| * (tt * Real.log K)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ ((tendsto_const_mul_atBot_of_neg hc).mpr tendsto_id)
    refine tendsto_atBot_mono (fun W => ?_) (h1.comp (tendsto_comap (f := fun W : Head K d => ‖centre W‖)))
    simpa only [Function.comp_apply, mul_assoc] using Phi_le ρ tt ts hρ htt hts W

/-! ## Hysteresis -/

/-- A start above the uniform value keeps every solution at a positive distance from the uniform set. -/
theorem no_collapse [NeZero K] (ρ tt ts : ℝ) (htt : 0 < tt) (hts : 0 < ts) (W0 : Head K d)
    (h0 : Phi ρ tt ts (0 : Head K d) < Phi ρ tt ts W0) (W : ℝ → Head K d) (hW : IsSolution ρ tt ts W)
    (hW0 : W 0 = W0) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ U : Head K d, centre U = 0 → δ ≤ ‖W t - U‖ := by
  set M := ∫ g, l1 g ∂γ d
  have hM : 0 ≤ M := integral_nonneg l1_nonneg
  set L := |ρ| * M + M + 1 with hL
  have hL0 : 0 < L := by have := mul_nonneg (abs_nonneg ρ) hM; positivity
  refine ⟨(Phi ρ tt ts W0 - Phi ρ tt ts (0 : Head K d)) / L, div_pos (by linarith) hL0, fun t ht U hU => ?_⟩
  have mono := Phi_mono ρ tt ts htt hts W hW (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hW0] at mono
  have e := Phi_uniform ρ tt ts htt hts U hU
  have h1 : |ρ * F tt (W t) - ρ * F tt U| ≤ |ρ| * M * ‖W t - U‖ := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_F_sub_le tt htt _ _) (abs_nonneg _)
  have h2 := abs_F_sub_le ts hts (W t) U
  have h3 : Phi ρ tt ts (W t) - Phi ρ tt ts U ≤ L * ‖W t - U‖ := by
    have a := (abs_le.mp h1).2
    have b := (abs_le.mp h2).1
    have c := norm_nonneg (W t - U)
    unfold Phi
    rw [hL]
    linarith
  rw [div_le_iff₀ hL0, mul_comm]
  linarith

/-- At `τt = ρ τs` some spike lies strictly above the uniform state. -/
theorem exists_above_critical (hK : 5 ≤ K) [NeZero K] (hd : 0 < d) (ρ ts : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hts : 0 < ts) : ∃ W0 : Head K d, Phi ρ (ρ * ts) ts (0 : Head K d) < Phi ρ (ρ * ts) ts W0 := by
  set u : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1 with hu'
  have hu : ∑ j, u j ^ 2 = 1 := by
    simp [hu', Pi.single_apply]
  have htt : 0 < ρ * ts := mul_pos hρ0 hts
  obtain ⟨C1, h1⟩ := spike_fourth (K := K) (ρ * ts) htt u hu
  obtain ⟨C2, h2⟩ := spike_fourth (K := K) ts hts u hu
  set c2 := ((K : ℝ) - 1) / (K : ℝ) ^ 2 with hc2
  set c4 := ((K : ℝ) - 1) * ((K : ℝ) ^ 2 - 6 * K + 6) / (K : ℝ) ^ 4 with hc4
  have hc4' : 0 < c4 := by
    have h5 : (5 : ℝ) ≤ K := by exact_mod_cast hK
    refine div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  set B := c4 / (8 * ts ^ 3) * (1 / ρ ^ 2 - 1) with hB
  have hB0 : 0 < B := by
    have : 1 < 1 / ρ ^ 2 := by
      rw [lt_div_iff₀ (by positivity), one_mul]; exact pow_lt_one₀ hρ0.le hρ1 two_ne_zero
    exact mul_pos (div_pos hc4' (by positivity)) (by linarith)
  set C := ρ * |C1| + |C2| with hC
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg hρ0.le (abs_nonneg _)) (abs_nonneg _)
  set s := Real.sqrt (min 1 (B / (C + 1))) with hs
  have hm : 0 < min 1 (B / (C + 1)) := lt_min one_pos (div_pos hB0 (by linarith))
  have hs2 : s ^ 2 = min 1 (B / (C + 1)) := Real.sq_sqrt hm.le
  refine ⟨spike s u, ?_⟩
  have F0 : ∀ τ : ℝ, 0 < τ → F τ (0 : Head K d) = τ * Real.log K := by
    intro τ _
    unfold F lse logits
    simp
  have a := (abs_le.mp (h1 s)).1
  have b := (abs_le.mp (h2 s)).2
  have a' := mul_le_mul_of_nonneg_left a hρ0.le
  have a'' : ρ * C1 * s ^ 6 ≤ ρ * |C1| * s ^ 6 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le) (by positivity)
  have b'' : C2 * s ^ 6 ≤ |C2| * s ^ 6 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have main : C * s ^ 6 < B * s ^ 4 := by
    have h3 : C * s ^ 2 < B := by
      rw [hs2]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0) ?_
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      linarith [mul_comm C B]
    have h4 : 0 < s ^ 4 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; positivity
    calc C * s ^ 6 = (C * s ^ 2) * s ^ 4 := by ring
      _ < B * s ^ 4 := mul_lt_mul_of_pos_right h3 h4
  have lead : ρ * ((ρ * ts) * Real.log K + c2 * s ^ 2 / (2 * (ρ * ts)) + c4 * s ^ 4 / (8 * (ρ * ts) ^ 3))
      - (ts * Real.log K + c2 * s ^ 2 / (2 * ts) + c4 * s ^ 4 / (8 * ts ^ 3))
      = (ρ * (ρ * ts) - ts) * Real.log K + B * s ^ 4 := by
    rw [hB]; field_simp; ring
  unfold Phi
  rw [F0 _ htt, F0 _ hts]
  rw [hC] at main
  linarith

/-- The same spike stays above the uniform state for `τt` slightly above `ρ τs`. -/
theorem exists_above_window (hK : 5 ≤ K) [NeZero K] (hd : 0 < d) (ρ ts : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hts : 0 < ts) : ∃ ε > 0, ∀ tt ∈ Set.Ioo (ρ * ts) (ρ * ts + ε),
      ∃ W0 : Head K d, Phi ρ tt ts (0 : Head K d) < Phi ρ tt ts W0 := by
  obtain ⟨W0, h⟩ := exists_above_critical (K := K) hK hd ρ ts hρ0 hρ1 hts
  have htt : 0 < ρ * ts := mul_pos hρ0 hts
  have cont : ∀ W : Head K d, ContinuousAt (fun τ => F τ W) (ρ * ts) := by
    intro W
    have e : (fun τ => F τ W) =ᶠ[𝓝 (ρ * ts)] fun τ => τ * F 1 (τ⁻¹ • W) := by
      refine Eventually.of_forall fun τ => ?_
      change τ * _ = τ * F 1 (τ⁻¹ • W)
      unfold F
      rw [one_mul]
      congr 2; funext g; congr 1; funext k
      simp only [logits, Pi.smul_apply, smul_eq_mul, div_one]
      rw [div_eq_inv_mul, mul_sum]
      simp_rw [mul_assoc]
    refine ContinuousAt.congr ?_ e.symm
    exact continuousAt_id.mul ((continuous_F 1 one_pos).continuousAt.comp
      ((continuousAt_inv₀ htt.ne').smul continuousAt_const))
  have c : ContinuousAt (fun τ => Phi ρ τ ts W0 - Phi ρ τ ts (0 : Head K d)) (ρ * ts) := by
    unfold Phi
    exact ((continuousAt_const.mul (cont W0)).sub continuousAt_const).sub
      ((continuousAt_const.mul (cont 0)).sub continuousAt_const)
  have ev := c.eventually (lt_mem_nhds (show (0 : ℝ) < _ from sub_pos.mpr h))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε, ε0, fun tt ht => ⟨W0, sub_pos.mp (hε ?_)⟩⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **Target 5.** For `K ≥ 5`, `ρ ∈ (0,1)` and `τs > 0` there is a window of teacher temperatures above `ρ τs` in
which some starts lie above the uniform state, and no solution from any such start approaches the uniform set. -/
theorem hysteresis (hK : 5 ≤ K) (hd : 0 < d) (ρ ts : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hts : 0 < ts) :
    ∃ ε > 0, ∀ tt ∈ Set.Ioo (ρ * ts) (ρ * ts + ε),
      ∃ W0 : Head K d, Phi ρ tt ts (0 : Head K d) < Phi ρ tt ts W0 ∧
        ∀ W : ℝ → Head K d, IsSolution ρ tt ts W → W 0 = W0 →
          ∃ δ > 0, ∀ t, 0 ≤ t → ∀ U : Head K d, centre U = 0 → δ ≤ ‖W t - U‖ := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨ε, ε0, h⟩ := exists_above_window (K := K) hK hd ρ ts hρ0 hρ1 hts
  refine ⟨ε, ε0, fun tt ht => ?_⟩
  obtain ⟨W0, h0⟩ := h tt ht
  have htt : 0 < tt := lt_trans (mul_pos hρ0 hts) ht.1
  exact ⟨W0, h0, fun W hW hW0 => no_collapse ρ tt ts htt hts W0 h0 W hW hW0⟩

/-! ## Non-vacuity -/

/-- A head above the uniform value has a critical point above it, which is a constant solution. -/
theorem exists_stationary_above [NeZero K] (ρ tt ts : ℝ) (hρ : ρ < 1) (htt : 0 < tt) (hts : 0 < ts)
    (W0 : Head K d) : ∃ V : Head K d, Phi ρ tt ts W0 ≤ Phi ρ tt ts V ∧ IsSolution ρ tt ts (fun _ => V) := by
  have hcont := continuous_Phi (K := K) (d := d) ρ tt ts htt hts
  have hcc : Continuous (centre (K := K) (d := d)) := by unfold centre; fun_prop
  set S : Set (Head K d) := {V | centre V = V ∧ Phi ρ tt ts W0 ≤ Phi ρ tt ts V} with hS
  have idem : ∀ W : Head K d, centre (centre W) = centre W := fun W => by
    funext k j
    change centre W k j - (1 / (K : ℝ)) * ∑ i, centre W i j = centre W k j
    rw [sum_centre, mul_zero, sub_zero]
  have mem : centre W0 ∈ S := ⟨idem W0, (Phi_centre ρ tt ts htt hts W0).ge⟩
  have hclosed : IsClosed S := (isClosed_eq hcc continuous_id).inter (isClosed_le continuous_const hcont)
  have hc : 0 < (1 - ρ) * (m1 / (2 * K)) := by
    have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
    exact mul_pos (by linarith) (div_pos m1_pos (by positivity))
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Head K d))
      (r := (|ρ| * (tt * Real.log K) - Phi ρ tt ts W0) / ((1 - ρ) * (m1 / (2 * K))))).subset fun V hV => ?_
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    have h := Phi_le ρ tt ts hρ htt hts V
    rw [hV.1] at h
    have := hV.2
    linarith
  obtain ⟨V, hV, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMaxOn ⟨_, mem⟩
    hcont.continuousOn
  have glob : ∀ W : Head K d, Phi ρ tt ts W ≤ Phi ρ tt ts V := by
    intro W
    rcases le_total (Phi ρ tt ts W0) (Phi ρ tt ts W) with h | h
    · have : centre W ∈ S := ⟨idem W, h.trans (Phi_centre ρ tt ts htt hts W).ge⟩
      exact (Phi_centre ρ tt ts htt hts W).ge.trans (hmax this)
    · exact h.trans hV.2
  have h0 : pairing (gradPhi ρ tt ts V) = 0 :=
    IsLocalMax.hasFDerivAt_eq_zero (Eventually.of_forall glob) (hasFDerivAt_Phi ρ tt ts htt hts V)
  have g0 : gradPhi ρ tt ts V = 0 := by
    funext k j
    have := DFunLike.congr_fun h0 (Pi.single k (Pi.single j 1))
    rw [pairing_apply, sum_eq_single k, sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨V, hV.2, fun t _ => ?_⟩
  simp only [g0, smul_zero]
  exact hasDerivWithinAt_const _ _ _

/-- Non-vacuity of the hysteresis at `K = 5`, `ρ = 4/5`: the window is nonempty, and in it there are a start above
the uniform value and a solution from it. -/
theorem hysteresis_nonvacuous (ts : ℝ) (hts : 0 < ts) :
    ∃ ε > 0, ∀ tt ∈ Set.Ioo (4 / 5 * ts) (4 / 5 * ts + ε),
      ∃ W : ℝ → Head 5 1, IsSolution (4 / 5) tt ts W ∧
        Phi (4 / 5) tt ts (0 : Head 5 1) < Phi (4 / 5) tt ts (W 0) := by
  obtain ⟨ε, ε0, h⟩ := exists_above_window (K := 5) (d := 1) le_rfl one_pos (4 / 5) ts (by norm_num)
    (by norm_num) hts
  refine ⟨ε, ε0, fun tt ht => ?_⟩
  obtain ⟨W0, h0⟩ := h tt ht
  have htt : 0 < tt := lt_trans (by positivity) ht.1
  obtain ⟨V, hV, hsol⟩ := exists_stationary_above (4 / 5) tt ts (by norm_num) htt hts W0
  exact ⟨fun _ => V, hsol, h0.trans_le hV⟩

/-- Without features (`d = 0`) the potential is constant, so the hysteresis needs `d ≥ 1`. -/
theorem hysteresis_needs_features (ρ tt ts : ℝ) (W : Head K 0) :
    Phi ρ tt ts W = Phi ρ tt ts (0 : Head K 0) := by
  rw [Subsingleton.elim W 0]

/-- The coefficient of `spike_fourth` is positive at `K = 5` and negative at `K = 4`. -/
theorem spike_fourth_nonvacuous :
    0 < ((5 : ℝ) - 1) * ((5 : ℝ) ^ 2 - 6 * 5 + 6) / (5 : ℝ) ^ 4 ∧
      ((4 : ℝ) - 1) * ((4 : ℝ) ^ 2 - 6 * 4 + 6) / (4 : ℝ) ^ 4 < 0 := by
  constructor <;> norm_num

/-- The gradient of `F_τ` does not vanish identically: along the spike `F_τ` is not constant. -/
theorem F_nonvacuous (τ : ℝ) (hτ : 0 < τ) : ∃ W : Head 5 1, gradF τ W ≠ 0 := by
  by_contra h
  push Not at h
  have d0 : ∀ W : Head 5 1, HasFDerivAt (F τ) (0 : Head 5 1 →L[ℝ] ℝ) W := fun W => by
    refine (hasFDerivAt_F τ hτ W).congr_fderiv ?_
    ext V; simp [h W, pairing_apply]
  have const : ∀ W : Head 5 1, F τ W = F τ (0 : Head 5 1) := fun W =>
    is_const_of_fderiv_eq_zero (fun x => (d0 x).differentiableAt) (fun x => (d0 x).fderiv) W 0
  have hu : ∑ j : Fin 1, (fun _ => (1 : ℝ)) j ^ 2 = 1 := by simp
  obtain ⟨C, hC⟩ := spike_fourth (K := 5) τ hτ (fun _ : Fin 1 => (1 : ℝ)) hu
  have F0 : F τ (0 : Head 5 1) = τ * Real.log (5 : ℕ) := by unfold F lse logits; simp
  set a : ℝ := 4 / 25 / (2 * τ) with ha
  set b : ℝ := 4 / 625 / (8 * τ ^ 3) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  set s := Real.sqrt (min 1 (a / (|C| + 1))) with hs
  have hm : 0 < min 1 (a / (|C| + 1)) := lt_min one_pos (div_pos ha0 (by positivity))
  have hs2 : s ^ 2 = min 1 (a / (|C| + 1)) := Real.sq_sqrt hm.le
  have h1 := (abs_le.mp (hC s)).1
  rw [const, F0] at h1
  have e : ((5 : ℕ) - 1 : ℝ) / ((5 : ℕ) : ℝ) ^ 2 * s ^ 2 / (2 * τ)
      + (((5 : ℕ) : ℝ) - 1) * (((5 : ℕ) : ℝ) ^ 2 - 6 * ((5 : ℕ) : ℝ) + 6) / ((5 : ℕ) : ℝ) ^ 4 * s ^ 4 / (8 * τ ^ 3)
      = a * s ^ 2 + b * s ^ 4 := by
    rw [ha, hb]; push_cast; ring
  have h2 : |C| * s ^ 2 * s ^ 2 ≤ |C| * s ^ 2 := by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [hs2]; exact min_le_left _ _
  have h3 : |C| * s ^ 4 < a := by
    have : |C| * s ^ 2 < a := by
      rw [hs2]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)) ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_comm (|C|) a]
    have e4 : |C| * s ^ 4 = |C| * s ^ 2 * s ^ 2 := by ring
    linarith
  have hsp : 0 < s ^ 2 := by rw [hs2]; exact hm
  have h4 : C * s ^ 6 ≤ |C| * s ^ 6 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h5 : |C| * s ^ 6 < a * s ^ 2 := by
    have := mul_lt_mul_of_pos_right h3 hsp
    calc |C| * s ^ 6 = |C| * s ^ 4 * s ^ 2 := by ring
      _ < a * s ^ 2 := this
  have h6 : 0 ≤ b * s ^ 4 := by positivity
  linarith

/-- The coercivity fails without `ρ < 1`: at `ρ = 1`, `τt = τs` the potential vanishes, although `|P W|` is
unbounded. -/
theorem Phi_coercive_needs_rho (ts : ℝ) :
    (comap (fun W : Head 5 1 => ‖centre W‖) atTop).NeBot ∧
      ¬ Tendsto (Phi (K := 5) (d := 1) 1 ts ts) (comap (fun W => ‖centre W‖) atTop) atBot := by
  have ne : (comap (fun W : Head 5 1 => ‖centre W‖) atTop).NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
    refine ⟨spike (|a| * 2) (fun _ => 1), ha _ ?_⟩
    have h := (norm_le_pi_norm (centre (spike (K := 5) (|a| * 2) (fun _ : Fin 1 => (1 : ℝ))) 0) 0).trans
      (norm_le_pi_norm (centre (spike (K := 5) (|a| * 2) (fun _ : Fin 1 => (1 : ℝ)))) 0)
    have e : centre (spike (K := 5) (|a| * 2) (fun _ : Fin 1 => (1 : ℝ))) 0 0 = |a| * 2 * (4 / 5) := by
      simp [centre, spike, Fin.sum_univ_five]; ring
    rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    linarith [le_abs_self a, abs_nonneg a]
  refine ⟨ne, fun h => ?_⟩
  have e : Phi (K := 5) (d := 1) 1 ts ts = fun _ => 0 := by funext W; simp [Phi]
  rw [e] at h
  obtain ⟨_, hx⟩ := (h.eventually (eventually_lt_atBot (0 : ℝ))).exists
  exact lt_irrefl _ hx

end DinoTemp.GradFlow
