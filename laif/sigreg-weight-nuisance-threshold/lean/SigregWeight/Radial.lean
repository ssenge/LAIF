import SigregWeight.Atomless
import SigregWeight.Finite4

/-!
# The characteristic function of the uniform law on the sphere

`Jd e x` is the mean of `cos (x θ·e)` over uniform unit vectors `θ`, `e` a fixed unit vector.

* `exists_turn`: a rotation in the plane of two orthonormal vectors.
* `Jd_inner`: the mean of `cos (s θ·y)` depends on `s |y|` only.
* `Jd_le`, `Jd_ge`: the behaviour at `0`.
* `Jd_tendsto`: `Jd e x → 0` for `x → ∞` in dimension at least two. The mean over the rotations of a plane turns the
  claim into the Riemann-Lebesgue lemma for the arcsine density.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace SigregWeight

theorem cos_quartic (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 2 ≤ 1 - Real.cos x := by
  by_cases h : |x| ≤ 1
  · have h1 := (abs_le.1 (Real.cos_bound h)).2
    have h2 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h2] at h1
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h1 : 1 ≤ x ^ 2 := by
      have := not_le.1 h
      rw [← sq_abs]; nlinarith
    have h2 := Real.cos_le_one x
    have h3 := mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)
    nlinarith

section Turn

variable {d : ℕ} {e f : E d}

theorem plane_norm (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) (u v a b : ℝ) :
    ‖u • (a • e + b • f) + v • (a • f - b • e)‖ ^ 2 = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2) := by
  have he' : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hf' : inner ℝ f f = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hfe : inner ℝ f e = (0 : ℝ) := by rw [real_inner_comm, hef]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, he', hf', hef, hfe]
  ring

theorem plane_le (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) (y : E d) :
    (inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by
  have he' : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hf' : inner ℝ f f = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hfe : inner ℝ f e = (0 : ℝ) := by rw [real_inner_comm, hef]
  have h : 0 ≤ ‖y - (inner ℝ e y : ℝ) • e - (inner ℝ f y : ℝ) • f‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he', hf', hef, hfe,
    real_inner_comm e y, real_inner_comm f y] at h
  rw [← real_inner_self_eq_norm_sq]
  nlinarith

/-- The rotation with cosine `c` and sine `s` in the plane of the orthonormal vectors `e`, `f`. -/
theorem exists_turn (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ T : E d ≃ₗᵢ[ℝ] E d, ∀ y, T y = y + ((c - 1) • ((inner ℝ e y : ℝ) • e + (inner ℝ f y : ℝ) • f)
      + s • ((inner ℝ e y : ℝ) • f - (inner ℝ f y : ℝ) • e)) := by
  let L : E d →ₗ[ℝ] E d :=
    { toFun := fun y => y + ((c - 1) • ((inner ℝ e y : ℝ) • e + (inner ℝ f y : ℝ) • f)
        + s • ((inner ℝ e y : ℝ) • f - (inner ℝ f y : ℝ) • e))
      map_add' := fun x y => by simp only [inner_add_right]; module
      map_smul' := fun r y => by simp only [real_inner_smul_right, RingHom.id_apply]; module }
  have hn : ∀ y, ‖L y‖ = ‖y‖ := fun y => by
    have h : ‖L y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖y + ((c - 1) • ((inner ℝ e y : ℝ) • e + (inner ℝ f y : ℝ) • f)
        + s • ((inner ℝ e y : ℝ) • f - (inner ℝ f y : ℝ) • e))‖ ^ 2 = _
      rw [norm_add_sq_real, plane_norm he hf hef]
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm e y, real_inner_comm f y]
      linear_combination ((inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2) * hcs
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  exact ⟨(LinearIsometry.mk L hn).toLinearIsometryEquiv rfl, fun y => rfl⟩

theorem exists_plane (hd : 2 ≤ d) : ∃ e f : E d, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℝ e f = (0 : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b.norm_eq_one _, b.norm_eq_one _, b.orthonormal.2 fun h => ?_⟩
  have := congrArg Fin.val h
  simp at this

end Turn

/-! ## The characteristic function -/

section Char

variable {d : ℕ} {e : E d}

/-- The mean of `cos (x θ·e)` over uniform unit vectors. -/
noncomputable def Jd (e : E d) (x : ℝ) : ℝ := ∫ θ, Real.cos (x * inner ℝ θ e) ∂sphereLaw d

theorem sphere_invariant (f : E d ≃ₗᵢ[ℝ] E d) {φ : E d → ℝ} (hφ : Continuous φ) :
    ∫ θ, φ (f θ) ∂sphereLaw d = ∫ θ, φ θ ∂sphereLaw d :=
  mp_int ⟨f.continuous.measurable, sphereLaw_map f⟩ hφ.aestronglyMeasurable

theorem Jd_inner (he : ‖e‖ = 1) (s : ℝ) (y : E d) :
    ∫ θ, Real.cos (s * inner ℝ θ y) ∂sphereLaw d = Jd e (s * ‖y‖) := by
  obtain ⟨f, hf⟩ : ∃ f : E d ≃ₗᵢ[ℝ] E d, f (‖y‖ • e) = y :=
    ⟨_, Submodule.reflection_sub (by rw [norm_smul, he, mul_one, norm_norm])⟩
  rw [← sphere_invariant f (φ := fun θ => Real.cos (s * inner ℝ θ y)) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have : inner ℝ (f θ) y = ‖y‖ * inner ℝ θ e := by
    conv_lhs => rw [← hf]
    rw [f.inner_map_map, real_inner_smul_right]
  beta_reduce
  rw [this, mul_assoc]

theorem sin_mean (s : ℝ) (y : E d) : ∫ θ, Real.sin (s * inner ℝ θ y) ∂sphereLaw d = 0 := by
  have h := sphere_invariant (LinearIsometryEquiv.neg ℝ) (φ := fun θ : E d => Real.sin (s * inner ℝ θ y)) (by fun_prop)
  simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, mul_neg, Real.sin_neg, integral_neg] at h
  linarith

theorem Jd_neg (e : E d) (x : ℝ) : Jd e (-x) = Jd e x := by
  unfold Jd
  simp_rw [neg_mul, Real.cos_neg]

theorem Jd_abs_arg (e : E d) (t r : ℝ) : Jd e (t * |r|) = Jd e (t * r) := by
  rcases abs_choice r with h | h <;> rw [h]
  rw [mul_neg, Jd_neg]

variable (hd : 0 < d)

include hd

theorem Jd_cos_int (e : E d) (x : ℝ) : Integrable (fun θ => Real.cos (x * inner ℝ θ e)) (sphereLaw d) :=
  have := sphereLaw_prob hd
  cos_int _ x e

theorem Jd_zero (e : E d) : Jd e 0 = 1 := by
  have := sphereLaw_prob hd
  simp [Jd]

theorem Jd_bdd (e : E d) (x : ℝ) : |Jd e x| ≤ 1 := by
  have := sphereLaw_prob hd
  have h := norm_integral_le_of_norm_le_const (μ := sphereLaw d) (C := 1)
    (f := fun θ => Real.cos (x * inner ℝ θ e)) (ae_of_all _ fun θ => Real.abs_cos_le_one _)
  simpa [Jd] using h

theorem Jd_cont (e : E d) : Continuous (Jd e) := by
  have := sphereLaw_prob hd
  exact continuous_of_dominated (bound := fun _ => 1) (fun x => (Jd_cos_int hd e x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun θ => Real.abs_cos_le_one _) (integrable_const _) (ae_of_all _ fun θ => by fun_prop)

theorem Jd_sub (e : E d) (x : ℝ) : 1 - Jd e x = ∫ θ, (1 - Real.cos (x * inner ℝ θ e)) ∂sphereLaw d := by
  have := sphereLaw_prob hd
  rw [integral_sub (integrable_const _) (Jd_cos_int hd e x)]
  simp [Jd]

theorem Jd_le (he : ‖e‖ = 1) (x : ℝ) : 1 - Jd e x ≤ x ^ 2 / (2 * d) := by
  have hs := sphereLaw_isDirectionLaw hd
  have := hs.prob
  have h2 : ∫ θ, x ^ 2 / 2 * (inner ℝ θ e) ^ 2 ∂sphereLaw d = x ^ 2 / (2 * d) := by
    rw [integral_const_mul, hs.sq, he]; field_simp <;> ring
  rw [Jd_sub hd, ← h2]
  refine integral_mono ((integrable_const _).sub (Jd_cos_int hd e x)) ((dir_int hs hd e).const_mul _) fun θ => ?_
  have := Real.one_sub_sq_div_two_le_cos (x := x * inner ℝ θ e)
  beta_reduce
  nlinarith

theorem Jd_ge (he : ‖e‖ = 1) (x : ℝ) : x ^ 2 / (2 * d) - x ^ 4 / 2 ≤ 1 - Jd e x := by
  have hs := sphereLaw_isDirectionLaw hd
  have := hs.prob
  have h2 : ∫ θ, (x ^ 2 / 2 * (inner ℝ θ e) ^ 2 - x ^ 4 / 2) ∂sphereLaw d = x ^ 2 / (2 * d) - x ^ 4 / 2 := by
    rw [integral_sub ((dir_int hs hd e).const_mul _) (integrable_const _), integral_const_mul, hs.sq, he]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp <;> ring
  rw [Jd_sub hd, ← h2]
  refine integral_mono_ae (((dir_int hs hd e).const_mul _).sub (integrable_const _))
    ((integrable_const _).sub (Jd_cos_int hd e x)) ?_
  filter_upwards [sphereLaw_norm d] with θ hθ
  have h1 := cos_quartic (x * inner ℝ θ e)
  have h3 := abs_real_inner_le_norm θ e
  rw [hθ, he, one_mul] at h3
  have h4 : (inner ℝ θ e : ℝ) ^ 4 ≤ 1 := by
    have h5 : (inner ℝ θ e : ℝ) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h3
    nlinarith [sq_nonneg (inner ℝ θ e : ℝ)]
  have h6 : x ^ 4 * (inner ℝ θ e : ℝ) ^ 4 ≤ x ^ 4 := mul_le_of_le_one_right (by positivity) h4
  have h7 : (x * (inner ℝ θ e : ℝ)) ^ 4 = x ^ 4 * (inner ℝ θ e : ℝ) ^ 4 := by ring
  have h8 : (x * (inner ℝ θ e : ℝ)) ^ 2 = x ^ 2 * (inner ℝ θ e : ℝ) ^ 2 := by ring
  rw [h7, h8] at h1
  linarith

variable {ι : Type*} [Fintype ι]

theorem kc_Jd (he : ‖e‖ = 1) (t w : ι → ℝ) (y : E d) :
    kc (sphereLaw d) t w y = ∑ j, w j * Jd e (t j * ‖y‖) := by
  have := sphereLaw_prob hd
  unfold kc
  rw [integral_finsetSum _ fun j _ => (cos_int (sphereLaw d) (t j) y).const_mul (w j)]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul, Jd_inner he]

/-- The lower bound of the kernel near `0`. -/
theorem kc_ge (he : ‖e‖ = 1) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (y : E d) :
    curv t w / (2 * d) * ‖y‖ ^ 2 - (∑ j, w j * t j ^ 4 / 2) * ‖y‖ ^ 4 ≤ kc (sphereLaw d) t w 0 - kc (sphereLaw d) t w y := by
  rw [kc_Jd hd he, kc_Jd hd he, ← sum_sub_distrib, curv, sum_div, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (Jd_ge hd he (t j * ‖y‖)) (hw j)
  rw [norm_zero, mul_zero, Jd_zero hd]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring

end Char

/-! ## Decay -/

section Decay

theorem tendsto_cos_integral {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun x : ℝ => ∫ y, Real.cos (x * y) * g y) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => x / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact fun y : ℝ => ((g y : ℝ) : ℂ)).comp hl
  have h2 := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at h2
  refine h2.congr fun x => ?_
  have e1 : ∀ y : ℝ, Real.fourierChar (-(y * (x / (2 * Real.pi)))) • ((g y : ℝ) : ℂ)
      = Complex.exp (((-(x * y) : ℝ) : ℂ) * Complex.I) * ((g y : ℝ) : ℂ) := fun y => by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 4
    field_simp
  have hi : Integrable fun y : ℝ => Complex.exp (((-(x * y) : ℝ) : ℂ) * Complex.I) * ((g y : ℝ) : ℂ) := by
    refine hg.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)) (ae_of_all _ fun y => le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have h3 := Complex.reCLM.integral_comp_comm hi
  have e2 : ∀ y : ℝ, Complex.reCLM (Complex.exp (((-(x * y) : ℝ) : ℂ) * Complex.I) * ((g y : ℝ) : ℂ))
      = Real.cos (x * y) * g y := fun y => by
    rw [Complex.reCLM_apply, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp_rw [e2] at h3
  rw [h3]
  change (∫ y : ℝ, Real.fourierChar (-(y * (x / (2 * Real.pi)))) • ((g y : ℝ) : ℂ)).re = _
  simp_rw [e1]
  rfl

/-- The mean over half a turn, up to the factor `π`. -/
noncomputable def Bf (x : ℝ) : ℝ := ∫ α in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos α)

theorem Bf_tendsto : Tendsto Bf atTop (𝓝 0) := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hg : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1) fun y => √(1 - y ^ 2)⁻¹) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
    rwa [intervalIntegrable_iff, Set.uIoc_of_le h11] at this
  refine (tendsto_cos_integral hg).congr fun x => ?_
  have h1 := Polynomial.Chebyshev.integral_measureT (fun y => Real.cos (x * y))
  rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos, intervalIntegral.integral_of_le h11,
    ← integral_indicator measurableSet_Ioc] at h1
  unfold Bf
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Set.Ioc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem hy, mul_zero]

theorem Bf_bdd (x : ℝ) : ‖Bf x‖ ≤ Real.pi := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := 1)
    (f := fun α => Real.cos (x * Real.cos α)) fun α _ => Real.abs_cos_le_one _
  rw [sub_zero, abs_of_pos Real.pi_pos, one_mul] at h
  exact h

theorem phase_int (x a b : ℝ) :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos (x * (Real.cos α * a - Real.sin α * b)) = Bf (x * ‖(⟨a, b⟩ : ℂ)‖) := by
  have h1 : ‖(⟨a, b⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨a, b⟩) = a := Complex.norm_mul_cos_arg _
  have h2 : ‖(⟨a, b⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨a, b⟩) = b := Complex.norm_mul_sin_arg _
  generalize ‖(⟨a, b⟩ : ℂ)‖ = r at h1 h2 ⊢
  generalize Complex.arg ⟨a, b⟩ = β at h1 h2
  have h3 : ∀ α, Real.cos (x * (Real.cos α * a - Real.sin α * b))
      = (fun γ => Real.cos (x * r * Real.cos γ)) (α + β) := fun α => by
    beta_reduce
    rw [Real.cos_add]
    congr 1
    linear_combination (-(x * Real.cos α)) * h1 + x * Real.sin α * h2
  have hp : Function.Periodic (fun γ => Real.cos (x * r * Real.cos γ)) Real.pi := fun γ => by
    beta_reduce
    rw [Real.cos_add_pi, mul_neg, Real.cos_neg]
  have h4 := hp.intervalIntegral_add_eq β 0
  have h5 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
    (fun γ => Real.cos (x * r * Real.cos γ)) β
  rw [zero_add, add_comm Real.pi β, h4, zero_add] at h5
  refine Eq.trans ?_ h5
  exact intervalIntegral.integral_congr fun α _ => h3 α

variable {d : ℕ} {e f : E d}

open scoped Pointwise in
theorem inner_ne_ae (hd : 0 < d) (he : ‖e‖ = 1) : ∀ᵐ θ ∂sphereLaw d, (inner ℝ e θ : ℝ) ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hm : MeasurableSet {θ : E d | (inner ℝ e θ : ℝ) = 0} :=
    measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const
  rw [sphereLaw_apply hm]
  have h0 : (volume : Measure (E d)) (Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E d) 1 ∩ {θ : E d | (inner ℝ e θ : ℝ) = 0})) = 0 := by
    refine measure_mono_null (t := (LinearMap.ker (innerSL ℝ e).toLinearMap : Set (E d))) ?_
      (Measure.addHaar_submodule _ _ fun h => ?_)
    · rintro _ ⟨r, _, y, ⟨_, hy⟩, rfl⟩
      have hy' : (inner ℝ e y : ℝ) = 0 := hy
      refine LinearMap.mem_ker.2 ?_
      change (inner ℝ e (r • y) : ℝ) = 0
      rw [real_inner_smul_right, hy', mul_zero]
    · have h1 : e ∈ LinearMap.ker (innerSL ℝ e).toLinearMap := h ▸ Submodule.mem_top
      have h2 : (inner ℝ e e : ℝ) = 0 := LinearMap.mem_ker.1 h1
      rw [real_inner_self_eq_norm_sq, he] at h2
      norm_num at h2
  rw [h0, mul_zero, mul_zero]

/-- The characteristic function of the uniform law on the sphere tends to `0` in dimension at least two. -/
theorem Jd_tendsto (hd : 0 < d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) :
    Tendsto (Jd e) atTop (𝓝 0) := by
  have := sphereLaw_prob hd
  let z : E d → ℂ := fun θ => ⟨(inner ℝ e θ : ℝ), (inner ℝ f θ : ℝ)⟩
  have hint : ∀ x : ℝ, Integrable (Function.uncurry fun (α : ℝ) (θ : E d) =>
      Real.cos (x * (Real.cos α * inner ℝ e θ - Real.sin α * inner ℝ f θ)))
      ((volume.restrict (Set.Ioc 0 Real.pi)).prod (sphereLaw d)) := fun x => by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1 (ae_of_all _ fun p => Real.abs_cos_le_one _)
    unfold Function.uncurry
    fun_prop
  have h1 : ∀ x α : ℝ, Jd e x = ∫ θ, Real.cos (x * (Real.cos α * inner ℝ e θ - Real.sin α * inner ℝ f θ)) ∂sphereLaw d := by
    intro x α
    obtain ⟨T, hT⟩ := exists_turn he hf hef (Real.cos_sq_add_sin_sq α)
    unfold Jd
    rw [← sphere_invariant T (φ := fun θ => Real.cos (x * inner ℝ θ e)) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have he' : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hfe : inner ℝ f e = (0 : ℝ) := by rw [real_inner_comm, hef]
    have : (inner ℝ (T θ) e : ℝ) = Real.cos α * inner ℝ e θ - Real.sin α * inner ℝ f θ := by
      rw [hT]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, he', hfe, real_inner_comm e θ]
      ring
    beta_reduce
    rw [this]
  have hFe : ∀ (x : ℝ) (θ : E d), ∫ α in Set.Ioc 0 Real.pi,
      Real.cos (x * (Real.cos α * inner ℝ e θ - Real.sin α * inner ℝ f θ)) = Bf (x * ‖z θ‖) := fun x θ => by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    exact phase_int x _ _
  have h2 : ∀ x : ℝ, Real.pi * Jd e x = ∫ θ, Bf (x * ‖z θ‖) ∂sphereLaw d := fun x => by
    have a1 : ∫ α in Set.Ioc 0 Real.pi, ∫ θ,
        Real.cos (x * (Real.cos α * inner ℝ e θ - Real.sin α * inner ℝ f θ)) ∂sphereLaw d = Real.pi * Jd e x := by
      simp_rw [← h1 x]
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← a1, integral_integral_swap (hint x)]
    exact integral_congr_ae (ae_of_all _ fun θ => hFe x θ)
  have h3 : Tendsto (fun x : ℝ => ∫ θ, Bf (x * ‖z θ‖) ∂sphereLaw d) atTop (𝓝 (∫ _θ : E d, (0 : ℝ) ∂sphereLaw d)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi) (Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ae_of_all _ fun θ => Bf_bdd _) (integrable_const _) ?_
    · refine (hint x).integral_prod_right.aestronglyMeasurable.congr (ae_of_all _ fun θ => ?_)
      exact hFe x θ
    · filter_upwards [inner_ne_ae hd he] with θ hθ
      have hz : 0 < ‖z θ‖ := norm_pos_iff.2 fun h => hθ (congrArg Complex.re h)
      exact Bf_tendsto.comp (tendsto_id.atTop_mul_const hz)
  rw [integral_zero] at h3
  have h4 := h3.const_mul Real.pi⁻¹
  rw [mul_zero] at h4
  refine h4.congr fun x => ?_
  rw [← h2, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

end Decay

end SigregWeight
