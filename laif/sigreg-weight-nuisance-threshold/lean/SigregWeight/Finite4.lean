import SigregWeight.Main

/-!
# Theorem 4: finite data, a weight above the threshold

For every scene draw a standard normal vector `y i`. The encoder sends a global view of scene `i` to `y i` and a local
view to `(1 - a) y i + √(2a - a²) ψ(u)`, where `ψ` turns the nuisance into a standard normal vector. Its mean loss over
the draws is compared with a lower bound for the loss of every invariant encoder, and some draw is at most the mean.

* `lin_law`: the law of a linear combination of independent standard normal vectors.
* `noisy_test`, `noisy_inv`: the mean of the two terms of the loss of the noisy encoder.
* `pair_avg`: the mean over all batches of a function of two scenes.
* `const_loss_ge`, `invariant_loss_ge`: the lower bound for invariant encoders.
* `noisy_beats_invariant_sphere`: Theorem 4.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

/-! ## Independent standard normal vectors -/

section Normal

variable {κ : Type*} [Fintype κ] {d : ℕ}

theorem normal_sq_int : Integrable (fun y : E d => ‖y‖ ^ 2) (stdGaussian (E d)) := by
  have h : MemLp (id : E d → E d) 2 (stdGaussian (E d)) := IsGaussian.memLp_id _ 2 (by simp)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

theorem normal_sq : ∫ y, ‖y‖ ^ 2 ∂stdGaussian (E d) = d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h1 : ∀ i, Integrable (fun y : E d => (inner ℝ (b i) y) ^ 2) (stdGaussian (E d)) := fun i => by
    refine (normal_sq_int (d := d)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
    have h := abs_real_inner_le_norm (b i) y
    rw [b.norm_eq_one, one_mul] at h
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : ∀ i, ∫ y, (inner ℝ (b i) y) ^ 2 ∂stdGaussian (E d) = 1 := fun i => by
    have v := variance_dual_stdGaussian (E := E d) (innerSL ℝ (b i))
    rw [variance_of_integral_eq_zero (innerSL ℝ (b i)).continuous.measurable.aemeasurable
      (integral_strongDual_stdGaussian _), innerSL_apply_norm, b.norm_eq_one, one_pow] at v
    exact v
  have h3 : ∀ y : E d, ‖y‖ ^ 2 = ∑ i, (inner ℝ (b i) y) ^ 2 := fun y => (b.sum_sq_inner_right y).symm
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp [h2]

theorem normal_cos {θ : E d} (hθ : ‖θ‖ = 1) (s r : ℝ) :
    ∫ y, Real.cos (s * inner ℝ θ (r • y)) ∂stdGaussian (E d) = Real.exp (-(s ^ 2 * r ^ 2) / 2) := by
  have h1 := charFun_stdGaussian (E := E d) ((s * r) • θ)
  rw [charFun_apply] at h1
  have hi : Integrable (fun y : E d => Complex.exp (((inner ℝ y ((s * r) • θ) : ℝ) : ℂ) * Complex.I))
      (stdGaussian (E d)) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have h2 := Complex.reCLM.integral_comp_comm hi
  rw [h1] at h2
  have h3 : ∀ y : E d, Complex.reCLM (Complex.exp (((inner ℝ y ((s * r) • θ) : ℝ) : ℂ) * Complex.I))
      = Real.cos (s * inner ℝ θ (r • y)) := fun y => by
    rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm θ y, mul_assoc]
  simp_rw [h3] at h2
  have h4 : Complex.exp (-((‖(s * r) • θ‖ : ℝ) : ℂ) ^ 2 / 2) = ((Real.exp (-(s ^ 2 * r ^ 2) / 2) : ℝ) : ℂ) := by
    rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, mul_pow, Complex.ofReal_exp]
    congr 1
    push_cast <;> ring
  rw [h2, h4, Complex.reCLM_apply, Complex.ofReal_re]

/-- A linear combination of vectors. -/
noncomputable def lin (c : κ → ℝ) (x : κ → E d) : E d := ∑ i, c i • x i

theorem lin_cont (c : κ → ℝ) : Continuous (lin (d := d) c) := by
  unfold lin
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (c i)

theorem lin_sub (c c' : κ → ℝ) (x : κ → E d) : lin (fun i => c i - c' i) x = lin c x - lin c' x := by
  simp only [lin, sub_smul, sum_sub_distrib]

/-- A linear combination of independent standard normal vectors is a multiple of a standard normal vector. -/
theorem lin_law (c : κ → ℝ) {r : ℝ} (hr : r ^ 2 = ∑ i, c i ^ 2) :
    (Measure.pi fun _ : κ => stdGaussian (E d)).map (lin c) = (stdGaussian (E d)).map (r • ·) := by
  have ml := (lin_cont (d := d) c).measurable.aemeasurable (μ := Measure.pi fun _ : κ => stdGaussian (E d))
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply, integral_map ml (Continuous.aestronglyMeasurable (by fun_prop))]
  have e : ∀ x : κ → E d, Complex.exp (((inner ℝ (lin c x) t : ℝ) : ℂ) * Complex.I)
      = ∏ i, Complex.exp (((inner ℝ (x i) (c i • t) : ℝ) : ℂ) * Complex.I) := fun x => by
    have : inner ℝ (lin c x) t = ∑ i, inner ℝ (x i) (c i • t) := by
      rw [lin, sum_inner]
      exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]
    rw [this, ← Complex.exp_sum, ← sum_mul, Complex.ofReal_sum]
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_fintype_prod_eq_prod (μ := fun _ : κ => stdGaussian (E d))
    (f := fun i (y : E d) => Complex.exp (((inner ℝ y (c i • t) : ℝ) : ℂ) * Complex.I))]
  have e3 : ∀ a : ℝ, -((‖a • t‖ : ℝ) : ℂ) ^ 2 / 2 = ((-(a ^ 2 * ‖t‖ ^ 2) / 2 : ℝ) : ℂ) := fun a => by
    rw [norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
    push_cast <;> ring
  have e2 : ∀ i, ∫ y, Complex.exp (((inner ℝ y (c i • t) : ℝ) : ℂ) * Complex.I) ∂stdGaussian (E d)
      = Complex.exp ((-(c i ^ 2 * ‖t‖ ^ 2) / 2 : ℝ) : ℂ) := fun i => by
    rw [← e3]
    exact charFun_stdGaussian (E := E d) (c i • t)
  rw [prod_congr rfl fun i _ => e2 i, ← Complex.exp_sum, e3, ← Complex.ofReal_sum, hr]
  congr 2
  rw [← sum_div, sum_neg_distrib, ← sum_mul]

theorem lin_int (c : κ → ℝ) {r : ℝ} (hr : r ^ 2 = ∑ i, c i ^ 2) {φ : E d → ℝ} (hφ : Continuous φ) :
    ∫ x, φ (lin c x) ∂(Measure.pi fun _ : κ => stdGaussian (E d)) = ∫ y, φ (r • y) ∂stdGaussian (E d) := by
  have h1 := integral_map (μ := Measure.pi fun _ : κ => stdGaussian (E d)) (lin_cont (d := d) c).measurable.aemeasurable
    (f := φ) hφ.aestronglyMeasurable
  have h2 := integral_map (μ := stdGaussian (E d)) (φ := fun y : E d => r • y)
    (continuous_const_smul r).measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [← h1, lin_law c hr, h2]

theorem lin_sq (c : κ → ℝ) :
    Integrable (fun x => ‖lin c x‖ ^ 2) (Measure.pi fun _ : κ => stdGaussian (E d)) ∧
    ∫ x, ‖lin c x‖ ^ 2 ∂(Measure.pi fun _ : κ => stdGaussian (E d)) = (∑ i, c i ^ 2) * d := by
  have hr := Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (c i))
  have hc : Continuous fun y : E d => ‖y‖ ^ 2 := by fun_prop
  have e : ∀ y : E d, ‖√(∑ i, c i ^ 2) • y‖ ^ 2 = (∑ i, c i ^ 2) * ‖y‖ ^ 2 := fun y => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr]
  constructor
  · refine (integrable_map_measure hc.aestronglyMeasurable (lin_cont c).measurable.aemeasurable).1 ?_
    rw [lin_law c hr]
    refine (integrable_map_measure hc.aestronglyMeasurable (continuous_const_smul _).measurable.aemeasurable).2 ?_
    exact (normal_sq_int.const_mul (∑ i, c i ^ 2)).congr (ae_of_all _ fun y => (e y).symm)
  · rw [lin_int c hr hc]
    simp_rw [e]
    rw [integral_const_mul, normal_sq]

variable {ι : Type*} [Fintype ι] {ϑ : Measure (E d)} [IsProbabilityMeasure ϑ]

/-- The mean of the kernel `kc` at a linear combination of independent standard normal vectors. -/
theorem kc_lin (h1 : ∀ᵐ θ ∂ϑ, ‖θ‖ = 1) (t w : ι → ℝ) (c : κ → ℝ) :
    ∫ x, kc ϑ t w (lin c x) ∂(Measure.pi fun _ : κ => stdGaussian (E d))
      = ∑ j, w j * Real.exp (-(t j ^ 2 * ∑ i, c i ^ 2) / 2) := by
  have hr := Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (c i))
  rw [lin_int c hr (kc_cont ϑ t w)]
  generalize √(∑ i, c i ^ 2) = r at hr ⊢
  rw [← hr]
  unfold kc
  have hj : Integrable (Function.uncurry fun (y θ : E d) => ∑ j, w j * Real.cos (t j * inner ℝ θ (r • y)))
      ((stdGaussian (E d)).prod ϑ) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) (∑ j, |w j|)
      (ae_of_all _ fun p => sum_cos_le t w p.2 (r • p.1))
    unfold Function.uncurry
    fun_prop
  rw [integral_integral_swap hj]
  have e : (fun θ : E d => ∫ y, ∑ j, w j * Real.cos (t j * inner ℝ θ (r • y)) ∂stdGaussian (E d))
      =ᵐ[ϑ] fun _ => ∑ j, w j * Real.exp (-(t j ^ 2 * r ^ 2) / 2) := by
    filter_upwards [h1] with θ hθ
    have hi : ∀ j, Integrable (fun y : E d => w j * Real.cos (t j * inner ℝ θ (r • y))) (stdGaussian (E d)) := fun j =>
      (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun _ => Real.abs_cos_le_one _)).const_mul _
    rw [integral_finsetSum _ fun j _ => hi j]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul, normal_cos hθ]
  rw [integral_congr_ae e]
  simp

/-- Normal vectors for the scenes and nuisances that `ψ` turns into normal vectors, as one family. -/
theorem mp_join {𝓤 : Type*} [MeasurableSpace 𝓤] {ν : Measure 𝓤} [IsProbabilityMeasure ν] {A B : Type*} [Fintype A]
    [Fintype B] {ψ : 𝓤 → E d} (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d)) :
    MeasurePreserving (fun p : (A → E d) × (B → 𝓤) => (Sum.elim p.1 fun b => ψ (p.2 b) : A ⊕ B → E d))
      ((Measure.pi fun _ => stdGaussian (E d)).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => stdGaussian (E d)) := by
  have m1 : MeasurePreserving (fun (u : B → 𝓤) b => ψ (u b)) (Measure.pi fun _ => ν)
      (Measure.pi fun _ => stdGaussian (E d)) := by
    refine ⟨measurable_pi_iff.2 fun b => hψ.comp (measurable_pi_apply b), ?_⟩
    have : ∀ _ : B, SigmaFinite (ν.map ψ) := fun _ => by rw [hν]; infer_instance
    rw [Measure.pi_map_pi fun _ => hψ.aemeasurable, hν]
  have m2 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : A ⊕ B => E d) fun _ => stdGaussian (E d)
  have m3 := m2.comp ((MeasurePreserving.id (Measure.pi fun _ : A => stdGaussian (E d))).prod m1)
  convert m3 using 1
  funext p i
  cases i <;> rfl

end Normal

/-! ## The noisy encoder -/

theorem gauss_sq (s : ℝ) : gauss s ^ 2 = Real.exp (-(s ^ 2)) := by
  unfold gauss
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast <;> ring

/-- The factor of the vector of the scene, for a global and a local view. -/
def al (a : ℝ) (b : Bool) : ℝ := if b then 1 else 1 - a

/-- The factor of the vector made from the nuisance. -/
noncomputable def be (a : ℝ) (b : Bool) : ℝ := if b then 0 else √(2 * a - a ^ 2)

theorem al_be {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (b : Bool) : al a b * al a b + be a b * be a b = 1 := by
  cases b
  · simp only [al, be, Bool.false_eq_true, if_false]
    rw [Real.mul_self_sqrt (by nlinarith)]; ring
  · simp [al, be]

/-- Half the mean squared distance, per coordinate, of two views of one scene. -/
def cv (a : ℝ) (b b' : Bool) : ℝ := 1 - al a b * al a b'

/-- The mean of the kernel for two views of one scene. -/
noncomputable def kv {ι : Type*} [Fintype ι] (a : ℝ) (t w : ι → ℝ) (b b' : Bool) : ℝ :=
  ∑ j, w j * Real.exp (-(t j ^ 2 * cv a b b'))

/-- The noisy encoder: `y i` for global views, `(1 - a) y i + √(2a - a²) ψ(u)` for local views. -/
noncomputable def noisy {𝓤 : Type*} {n d : ℕ} (a : ℝ) (ψ : 𝓤 → E d) (y : Fin n → E d) : Bool → Fin n → 𝓤 → E d :=
  fun b i u => al a b • y i + be a b • ψ u

section Noisy

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {G V N n d : ℕ} {ν : Measure 𝓤} [IsProbabilityMeasure ν] {ψ : 𝓤 → E d}
  {a : ℝ}

theorem noisy_admissible (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d)) (y : Fin n → E d) :
    Admissible ν (noisy a ψ y) := by
  refine ⟨fun b i => (hψ.const_smul (be a b)).const_add _, fun b i => ?_⟩
  have h : MemLp ψ 2 ν := by
    have h1 : MemLp (id : E d → E d) 2 (ν.map ψ) := by rw [hν]; exact IsGaussian.memLp_id _ 2 (by simp)
    exact (memLp_map_measure_iff aestronglyMeasurable_id hψ.aemeasurable).1 h1
  exact (memLp_const (al a b • y i)).add (h.const_smul (be a b))

/-- The coefficients of the embedding of the view `m` of a batch. -/
noncomputable def co (a : ℝ) (G : ℕ) (σ : Fin N ↪ Fin n) (m : Fin N × Fin V) : Fin n ⊕ (Fin N × Fin V) → ℝ :=
  Sum.elim (fun i => if i = σ m.1 then al a (ty G m.2) else 0) fun q => if q = m then be a (ty G m.2) else 0

omit [MeasurableSpace 𝓤] in
theorem views_noisy (y : Fin n → E d) (σ : Fin N ↪ Fin n) (u : Fin N × Fin V → 𝓤) (m : Fin N × Fin V) :
    views G (noisy a ψ y) σ u m = lin (co a G σ m) (Sum.elim y fun q => ψ (u q)) := by
  simp [views, noisy, lin, co, Fintype.sum_sum_type, ite_smul]

theorem co_mul (σ : Fin N ↪ Fin n) (m m' : Fin N × Fin V) :
    ∑ i, co a G σ m i * co a G σ m' i = (if m.1 = m'.1 then al a (ty G m.2) * al a (ty G m'.2) else 0)
      + if m = m' then be a (ty G m.2) * be a (ty G m'.2) else 0 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [co, Sum.elim_inl]
    by_cases h : m.1 = m'.1
    · rw [if_pos h, h]
      refine (sum_eq_single (σ m'.1) (fun i _ hi => by rw [if_neg hi, zero_mul]) fun hi => absurd (mem_univ _) hi).trans ?_
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h]
      refine sum_eq_zero fun i _ => ?_
      by_cases h1 : i = σ m.1
      · rw [if_neg (show ¬ i = σ m'.1 from fun e => h (σ.injective (h1.symm.trans e))), mul_zero]
      · rw [if_neg h1, zero_mul]
  · simp only [co, Sum.elim_inr]
    by_cases h : m = m'
    · subst h
      rw [if_pos rfl]
      refine (sum_eq_single m (fun i _ hi => by rw [if_neg hi, zero_mul]) fun hi => absurd (mem_univ _) hi).trans ?_
      rw [if_pos rfl]
    · rw [if_neg h]
      refine sum_eq_zero fun i _ => ?_
      by_cases h1 : i = m
      · rw [if_neg (show ¬ i = m' from fun e => h (h1.symm.trans e)), mul_zero]
      · rw [if_neg h1, zero_mul]

theorem co_sq (h0 : 0 ≤ a) (h1 : a ≤ 1) (σ : Fin N ↪ Fin n) (m : Fin N × Fin V) : ∑ i, co a G σ m i ^ 2 = 1 := by
  simp_rw [sq]
  rw [co_mul, if_pos rfl, if_pos rfl, al_be h0 h1]

theorem co_diff (h0 : 0 ≤ a) (h1 : a ≤ 1) (σ : Fin N ↪ Fin n) {m m' : Fin N × Fin V} (hm : m ≠ m') :
    ∑ i, (co a G σ m i - co a G σ m' i) ^ 2
      = 2 * if m.1 = m'.1 then cv a (ty G m.2) (ty G m'.2) else 1 := by
  have e : ∑ i, (co a G σ m i - co a G σ m' i) ^ 2 = ∑ i, co a G σ m i ^ 2 + ∑ i, co a G σ m' i ^ 2
      - 2 * ∑ i, co a G σ m i * co a G σ m' i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, co_sq h0 h1, co_sq h0 h1, co_mul, if_neg hm]
  split_ifs
  · unfold cv; ring
  · ring

/-- The law of the scene vectors and the nuisances of a batch. -/
noncomputable abbrev draw (ν : Measure 𝓤) (n N V d : ℕ) : Measure ((Fin n → E d) × (Fin N × Fin V → 𝓤)) :=
  (Measure.pi fun _ => stdGaussian (E d)).prod (Measure.pi fun _ => ν)

theorem noisy_meas (hψ : Measurable ψ) (σ : Fin N ↪ Fin n) (m : Fin N × Fin V) :
    Measurable fun p : (Fin n → E d) × (Fin N × Fin V → 𝓤) => views G (noisy a ψ p.1) σ p.2 m := by
  unfold views noisy
  exact (((measurable_pi_apply (σ m.1)).comp measurable_fst).const_smul (al a (ty G m.2))).add
    ((hψ.comp ((measurable_pi_apply m).comp measurable_snd)).const_smul (be a (ty G m.2)))

theorem noisy_one (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d)) (σ : Fin N ↪ Fin n) (m : Fin N × Fin V)
    {φ : E d → ℝ} (hφ : Continuous φ) :
    ∫ p, φ (views G (noisy a ψ p.1) σ p.2 m) ∂(draw ν n N V d)
      = ∫ x, φ (lin (co a G σ m) x) ∂(Measure.pi fun _ => stdGaussian (E d)) := by
  simp_rw [views_noisy]
  exact mp_int (mp_join hψ hν) (φ := fun x => φ (lin (co a G σ m) x)) (hφ.comp (lin_cont _)).aestronglyMeasurable

theorem noisy_two (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d)) (σ : Fin N ↪ Fin n) (m m' : Fin N × Fin V)
    {φ : E d → ℝ} (hφ : Continuous φ) :
    ∫ p, φ (views G (noisy a ψ p.1) σ p.2 m - views G (noisy a ψ p.1) σ p.2 m') ∂(draw ν n N V d)
      = ∫ x, φ (lin (fun i => co a G σ m i - co a G σ m' i) x) ∂(Measure.pi fun _ => stdGaussian (E d)) := by
  simp_rw [views_noisy, ← lin_sub]
  exact mp_int (mp_join hψ hν) (φ := fun x => φ (lin (fun i => co a G σ m i - co a G σ m' i) x))
    (hφ.comp (lin_cont _)).aestronglyMeasurable

theorem noisy_dist (h0 : 0 ≤ a) (h1 : a ≤ 1) (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d))
    (σ : Fin N ↪ Fin n) (k : Fin N) (v v' : Fin V) :
    Integrable (fun p : (Fin n → E d) × (Fin N × Fin V → 𝓤) =>
      ‖views G (noisy a ψ p.1) σ p.2 (k, v) - views G (noisy a ψ p.1) σ p.2 (k, v')‖ ^ 2) (draw ν n N V d) ∧
    ∫ p, ‖views G (noisy a ψ p.1) σ p.2 (k, v) - views G (noisy a ψ p.1) σ p.2 (k, v')‖ ^ 2 ∂(draw ν n N V d)
      = if v = v' then 0 else 2 * cv a (ty G v) (ty G v') * d := by
  by_cases hv : v = v'
  · subst hv; simp
  · have hne : ((k, v) : Fin N × Fin V) ≠ (k, v') := fun e => hv (Prod.mk.inj e).2
    have h2 := lin_sq (d := d) fun i => co a G σ (k, v) i - co a G σ (k, v') i
    constructor
    · simp_rw [views_noisy, ← lin_sub]
      exact (mp_join hψ hν).integrable_comp_of_integrable h2.1
    · rw [noisy_two hψ hν σ (k, v) (k, v') (φ := fun y => ‖y‖ ^ 2) (by fun_prop), h2.2, co_diff h0 h1 σ hne,
        if_neg hv, if_pos rfl]

theorem noisy_inv (h0 : 0 ≤ a) (h1 : a ≤ 1) (hψ : Measurable ψ) (hν : ν.map ψ = stdGaussian (E d)) (hN0 : 0 < N)
    (hG0 : 0 < G) (hG : G ≤ V) (hd : 0 < d) (σ : Fin N ↪ Fin n) :
    Integrable (fun p : (Fin n → E d) × (Fin N × Fin V → 𝓤) => inv G (views G (noisy a ψ p.1) σ p.2)) (draw ν n N V d) ∧
    ∫ p, inv G (views G (noisy a ψ p.1) σ p.2) ∂(draw ν n N V d) = 2 * ((V : ℝ) - G) * a / V := by
  have hs := fun k : Fin N => int_scene_gen (P := draw ν n N V d) hG0 hG
    (x := fun p v => views G (noisy a ψ p.1) σ p.2 (k, v)) (Φ := fun b b' => 2 * cv a b b' * d)
    (fun v v' => (noisy_dist h0 h1 hψ hν σ k v v').1) fun v v' => (noisy_dist h0 h1 hψ hν σ k v v').2
  have e : ∀ p : (Fin n → E d) × (Fin N × Fin V → 𝓤), inv G (views G (noisy a ψ p.1) σ p.2)
      = (∑ k, ∑ v, ‖views G (noisy a ψ p.1) σ p.2 (k, v)
          - center G (fun v => views G (noisy a ψ p.1) σ p.2 (k, v))‖ ^ 2) / (N * V * d) :=
    fun p => by unfold inv; rw [Fintype.sum_prod_type]
  simp_rw [e]
  refine ⟨(integrable_finsetSum _ fun k _ => (hs k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (hs k).1, sum_congr rfl fun k _ => (hs k).2]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have hV' : (V : ℝ) ≠ 0 := by have : 0 < V := by omega
                               positivity
  simp only [Ival, cv, al, if_true, Bool.false_eq_true, if_false, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp <;> ring

theorem block_sum (hG : G ≤ V) (A D : ℝ) (F : Bool → Bool → ℝ) :
    ∑ m : Fin N × Fin V, ∑ m' : Fin N × Fin V,
        (if m = m' then A else if m.1 = m'.1 then F (ty G m.2) (ty G m'.2) else D)
      = N * (V * A + (G * (G - 1) * F true true + G * (V - G) * (F true false + F false true)
          + (V - G) * (V - G - 1) * F false false)) + N * (N - 1) * V ^ 2 * D := by
  rw [sum_blocks, ← off_sum hG F]
  have h : ∀ k k' : Fin N, ∑ v : Fin V, ∑ v' : Fin V, (if ((k, v) : Fin N × Fin V) = (k', v') then A else
        if k = k' then F (ty G v) (ty G v') else D)
      = V ^ 2 * D + if k = k' then (V * A + ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else F (ty G v) (ty G v'))
          - V ^ 2 * D else 0 := by
    intro k k'
    by_cases hk : k = k'
    · subst hk
      have h1 : ∀ v v' : Fin V, (if ((k, v) : Fin N × Fin V) = (k, v') then A else
          if k = k then F (ty G v) (ty G v') else D)
          = (if v = v' then A else 0) + if v = v' then 0 else F (ty G v) (ty G v') := fun v v' => by
        by_cases hv : v = v' <;> simp [hv]
      have h2 : ∑ v : Fin V, ∑ v' : Fin V, (if v = v' then A else 0) = V * A := by simp
      rw [sum_congr rfl fun v _ => sum_congr rfl fun v' _ => h1 v v']
      simp_rw [sum_add_distrib]
      rw [h2, if_pos trivial]; ring
    · have h1 : ∀ v v' : Fin V, (if ((k, v) : Fin N × Fin V) = (k', v') then A else
          if k = k' then F (ty G v) (ty G v') else D) = D := fun v v' => by
        rw [if_neg (fun e => hk (Prod.mk.inj e).1), if_neg hk]
      rw [sum_congr rfl fun v _ => sum_congr rfl fun v' _ => h1 v v', if_neg hk]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
      ring
  refine (sum_congr rfl fun k _ => sum_congr rfl fun k' _ => h k k').trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true]
  ring

variable {ι : Type*} [Fintype ι] {ϑ : Measure (E d)} [IsProbabilityMeasure ϑ]

/-- The mean of the test for the noisy encoder. -/
theorem noisy_test (hϑ : ∀ᵐ θ ∂ϑ, ‖θ‖ = 1) (t w : ι → ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (hψ : Measurable ψ)
    (hν : ν.map ψ = stdGaussian (E d)) (hN0 : 0 < N) (hV : 0 < V) (hG : G ≤ V) (σ : Fin N ↪ Fin n) :
    Integrable (fun p : (Fin n → E d) × (Fin N × Fin V → 𝓤) => test ϑ t w (views G (noisy a ψ p.1) σ p.2))
      (draw ν n N V d) ∧
    ∫ p, test ϑ t w (views G (noisy a ψ p.1) σ p.2) ∂(draw ν n N V d)
      = ∑ j, w j + (G * (G - 1) * kv a t w true true + G * (V - G) * (kv a t w true false + kv a t w false true)
          + (V - G) * (V - G - 1) * kv a t w false false) / V - V * ∑ j, w j * gauss (t j) ^ 2 := by
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hV⟩)⟩
  have hq := int_quad (P := draw ν n N V d) (kc_cont ϑ t w) (kc_cont ϑ t fun j => w j * gauss (t j)) (kc_bdd ϑ t w)
    (kc_bdd ϑ t fun j => w j * gauss (t j)) (Fintype.card (Fin N × Fin V))
    (Fintype.card (Fin N × Fin V) * ∑ j, w j * gauss (t j) ^ 2)
    (z := fun p => views G (noisy a ψ p.1) σ p.2) fun m => noisy_meas hψ σ m
  simp_rw [test_eq]
  refine ⟨hq.1, ?_⟩
  rw [hq.2]
  have e1 : ∀ m m' : Fin N × Fin V,
      ∫ p, kc ϑ t w (views G (noisy a ψ p.1) σ p.2 m - views G (noisy a ψ p.1) σ p.2 m') ∂(draw ν n N V d)
      = if m = m' then ∑ j, w j else if m.1 = m'.1 then kv a t w (ty G m.2) (ty G m'.2)
          else ∑ j, w j * gauss (t j) ^ 2 := by
    intro m m'
    by_cases hm : m = m'
    · subst hm; simp [kc]
    · rw [noisy_two hψ hν σ m m' (kc_cont ϑ t w), kc_lin hϑ, co_diff h0 h1 σ hm, if_neg hm]
      split_ifs
      · exact sum_congr rfl fun j _ => by congr 2; ring
      · refine sum_congr rfl fun j _ => ?_
        rw [gauss_sq]
        congr 2; ring
  have e2 : ∀ m : Fin N × Fin V, ∫ p, kc ϑ t (fun j => w j * gauss (t j)) (views G (noisy a ψ p.1) σ p.2 m)
      ∂(draw ν n N V d) = ∑ j, w j * gauss (t j) ^ 2 := fun m => by
    rw [noisy_one hψ hν σ m (kc_cont ϑ t _), kc_lin hϑ, co_sq h0 h1]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_one]
    unfold gauss
    ring
  simp only [e1, e2]
  rw [block_sum hG (∑ j, w j) (∑ j, w j * gauss (t j) ^ 2) (kv a t w)]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hV' : (V : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp <;> ring

end Noisy

/-! ## The lower bound for invariant encoders -/

section Batches

variable {N n : ℕ}

theorem pair_count {k k' : Fin N} {i i' j j' : Fin n} (hi : i ≠ i') (hj : j ≠ j') :
    (∑ σ : Fin N ↪ Fin n, if σ k = i ∧ σ k' = i' then (1 : ℝ) else 0)
      = ∑ σ : Fin N ↪ Fin n, if σ k = j ∧ σ k' = j' then (1 : ℝ) else 0 := by
  obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin n), π i = j ∧ π i' = j' := by
    have hb : Equiv.swap i j i' ≠ j := fun e => hi ((Equiv.swap i j).injective ((Equiv.swap_apply_left i j).trans e.symm))
    refine ⟨(Equiv.swap i j).trans (Equiv.swap (Equiv.swap i j i') j'), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb.symm hj]
    · rw [Equiv.trans_apply]; exact Equiv.swap_apply_left _ j'
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl (Fin N)) π)
    fun σ : Fin N ↪ Fin n => if σ k = j ∧ σ k' = j' then (1 : ℝ) else 0)
  refine sum_congr rfl fun σ _ => ?_
  have e1 : ∀ q, (Equiv.embeddingCongr (Equiv.refl (Fin N)) π σ) q = π (σ q) := fun q => rfl
  have e2 : π (σ k) = j ↔ σ k = i := by rw [← h1, π.injective.eq_iff]
  have e3 : π (σ k') = j' ↔ σ k' = i' := by rw [← h2, π.injective.eq_iff]
  simp only [e1, e2, e3]

/-- The mean over all batches of a function of two different positions is the mean over the pairs of different
scenes. -/
theorem pair_avg (hN : N ≤ n) (f : Fin n → Fin n → ℝ) {k k' : Fin N} (hk : k ≠ k') :
    (∑ σ : Fin N ↪ Fin n, f (σ k) (σ k')) * (n * (n - 1))
      = Fintype.card (Fin N ↪ Fin n) * ∑ i, ∑ i', if i = i' then 0 else f i i' := by
  let i0 := Fin.castLE hN k
  let i1 := Fin.castLE hN k'
  have h01 : i0 ≠ i1 := fun e => hk ((Fin.castLE_injective hN) e)
  let c : ℝ := ∑ σ : Fin N ↪ Fin n, if σ k = i0 ∧ σ k' = i1 then (1 : ℝ) else 0
  have main : ∀ f : Fin n → Fin n → ℝ, ∑ σ : Fin N ↪ Fin n, f (σ k) (σ k')
      = c * ∑ i, ∑ i', if i = i' then 0 else f i i' := fun f => by
    have e1 : ∀ σ : Fin N ↪ Fin n, f (σ k) (σ k')
        = ∑ i, ∑ i', (if σ k = i ∧ σ k' = i' then (1 : ℝ) else 0) * f i i' := fun σ => by
      simp [ite_and, ite_mul]
    simp_rw [e1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [← sum_mul]
    by_cases h : i = i'
    · rw [if_pos h, mul_zero]
      refine mul_eq_zero_of_left (sum_eq_zero fun σ _ => if_neg ?_) _
      rintro ⟨h1, h2⟩
      exact hk (σ.injective (h1.trans (h.trans h2.symm)))
    · rw [if_neg h, pair_count h h01]
  have h1 := main fun _ _ => 1
  have h2 : ∑ i : Fin n, ∑ i' : Fin n, (if i = i' then (0 : ℝ) else 1) = n * (n - 1) := by
    have : ∀ i i' : Fin n, (if i = i' then (0 : ℝ) else 1) = 1 - if i = i' then 1 else 0 := fun i i' => by
      split_ifs <;> simp
    simp_rw [this, sum_sub_distrib]
    simp
    ring
  rw [h2] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  rw [main f, h1]; ring

theorem single_avg (hN2 : 2 ≤ N) (hN : N ≤ n) (f : Fin n → ℝ) (k : Fin N) :
    (∑ σ : Fin N ↪ Fin n, f (σ k)) * n = Fintype.card (Fin N ↪ Fin n) * ∑ i, f i := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN2
  obtain ⟨k', hk⟩ := exists_ne k
  have h := pair_avg hN (fun i _ => f i) hk.symm
  have h2 : ∑ i : Fin n, ∑ i' : Fin n, (if i = i' then (0 : ℝ) else f i) = (n - 1) * ∑ i, f i := by
    have : ∀ i i' : Fin n, (if i = i' then (0 : ℝ) else f i) = f i - if i = i' then f i else 0 := fun i i' => by
      split_ifs <;> simp
    simp_rw [this, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    ring
  rw [h2] at h
  have hn : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN2.trans hN
    linarith
  refine mul_right_cancel₀ hn ?_
  linarith

/-- The lower bound for one node and one direction: `a i` is the phase of scene `i`. -/
theorem node_ge {V : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ n) (hV : 0 < V) (a : Fin n → ℝ) (g : ℝ) :
    (Fintype.card (Fin N ↪ Fin n) : ℝ) * (V - (N * V - V) / (n - 1) - (N * V) ^ 2 * g ^ 2 / (N * V - V) + N * V * g ^ 2)
      ≤ ∑ σ : Fin N ↪ Fin n, (N * V : ℝ) * ‖(((N * V : ℝ)⁻¹ : ℝ) : ℂ)
          * ∑ m : Fin N × Fin V, Complex.exp (((a (σ m.1) : ℝ) : ℂ) * Complex.I) - ((g : ℝ) : ℂ)‖ ^ 2 := by
  set Q : ℝ := ((Fintype.card (Fin N ↪ Fin n) : ℕ) : ℝ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C : ℝ := ∑ i, Real.cos (a i) with hC
  set S : ℝ := ∑ i, Real.sin (a i) with hS
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hN2.trans hN
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hT : ∑ i : Fin n, ∑ i' : Fin n, (if i = i' then 0 else Real.cos (a i - a i')) = C ^ 2 + S ^ 2 - n := by
    have : ∀ i i' : Fin n, (if i = i' then 0 else Real.cos (a i - a i'))
        = Real.cos (a i - a i') - if i = i' then 1 else 0 := fun i i' => by
      split_ifs with h
      · simp [h]
      · simp
    simp_rw [this, sum_sub_distrib, Real.cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hC, ← hS]; ring
  have e2 : ∀ k k' : Fin N, ∑ σ : Fin N ↪ Fin n, Real.cos (a (σ k) - a (σ k'))
      = Q * ((C ^ 2 + S ^ 2 - n) / (n * (n - 1))) + if k = k' then Q * (1 - (C ^ 2 + S ^ 2 - n) / (n * (n - 1))) else 0 := by
    intro k k'
    by_cases h : k = k'
    · subst h
      rw [if_pos rfl]
      simp only [sub_self, Real.cos_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [← hQ]; ring
    · have h1 := pair_avg hN (fun i i' => Real.cos (a i - a i')) h
      rw [hT] at h1
      have : (n : ℝ) * (n - 1) ≠ 0 := by have : (n : ℝ) - 1 > 0 := by linarith
                                         positivity
      rw [if_neg h, add_zero, ← mul_div_assoc, eq_div_iff this]
      exact h1
  have e1 : ∀ k : Fin N, ∑ σ : Fin N ↪ Fin n, Real.cos (a (σ k)) = Q * (C / n) := fun k => by
    have h1 := single_avg hN2 hN (fun i => Real.cos (a i)) k
    have : (n : ℝ) ≠ 0 := by linarith
    rw [← mul_div_assoc, eq_div_iff this]
    exact h1
  have e3 : ∀ σ : Fin N ↪ Fin n, (N * V : ℝ) * ‖(((N * V : ℝ)⁻¹ : ℝ) : ℂ)
          * ∑ m : Fin N × Fin V, Complex.exp (((a (σ m.1) : ℝ) : ℂ) * Complex.I) - ((g : ℝ) : ℂ)‖ ^ 2
      = V / N * (∑ k, ∑ k', Real.cos (a (σ k) - a (σ k'))) - 2 * g * V * (∑ k, Real.cos (a (σ k))) + N * V * g ^ 2 := by
    intro σ
    rw [norm_sq_exp]
    have h1 : ∑ m : Fin N × Fin V, Real.cos (a (σ m.1)) = V * ∑ k, Real.cos (a (σ k)) := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have h2 : ∑ m : Fin N × Fin V, ∑ m' : Fin N × Fin V, Real.cos (a (σ m.1) - a (σ m'.1))
        = V ^ 2 * ∑ k, ∑ k', Real.cos (a (σ k) - a (σ k')) := by
      simp_rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      ring
    rw [h1, h2]
    have : (N : ℝ) ≠ 0 := by linarith
    field_simp
  rw [sum_congr rfl fun σ _ => e3 σ, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin N ↪ Fin n))) (t := (univ : Finset (Fin N))) (f := fun σ k => Real.cos (a (σ k))),
    sum_congr rfl fun k _ => e1 k]
  have e4 : ∑ σ : Fin N ↪ Fin n, ∑ k, ∑ k', Real.cos (a (σ k) - a (σ k'))
      = N * N * (Q * ((C ^ 2 + S ^ 2 - n) / (n * (n - 1)))) + N * (Q * (1 - (C ^ 2 + S ^ 2 - n) / (n * (n - 1)))) := by
    rw [sum_comm]
    have : ∀ k : Fin N, ∑ σ : Fin N ↪ Fin n, ∑ k', Real.cos (a (σ k) - a (σ k'))
        = ∑ k', ∑ σ : Fin N ↪ Fin n, Real.cos (a (σ k) - a (σ k')) := fun k => sum_comm
    simp_rw [this, e2, sum_add_distrib]
    simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e4]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hQ]
  set p : ℝ := C / n with hp
  set T : ℝ := (C ^ 2 + S ^ 2 - n) / (n * (n - 1)) with hTd
  have hTp : p ^ 2 - 1 / (n - 1) ≤ T := by
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have h2 : T - (p ^ 2 - 1 / (n - 1)) = (C ^ 2 / n ^ 2 + S ^ 2 / n) / (n - 1) := by
      rw [hTd, hp]
      field_simp <;> ring
    have : 0 ≤ (C ^ 2 / (n : ℝ) ^ 2 + S ^ 2 / n) / (n - 1) := by positivity
    linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have key : V - (N * V - V) / ((n : ℝ) - 1) - (N * V) ^ 2 * g ^ 2 / (N * V - V) + N * V * g ^ 2
      ≤ V + V * (N - 1) * T - 2 * g * V * N * p + N * V * g ^ 2 := by
    have h1 : (V : ℝ) * (N - 1) * (p ^ 2 - 1 / (n - 1)) ≤ V * (N - 1) * T :=
      mul_le_mul_of_nonneg_left hTp (by positivity)
    have h2 : 0 ≤ V / (N - 1) * ((N - 1) * p - N * g) ^ 2 := by positivity
    have h3 : V / (N - 1) * ((N - 1) * p - N * g) ^ 2
        = V * (N - 1) * p ^ 2 - 2 * g * V * N * p + (N * V) ^ 2 * g ^ 2 / (N * V - V) := by
      have : (N : ℝ) * V - V = V * (N - 1) := by ring
      rw [this]
      field_simp <;> ring
    have h4 : (N * V - V) / ((n : ℝ) - 1) = V * (N - 1) * (1 / (n - 1)) := by ring
    rw [h4]
    nlinarith
  refine (mul_le_mul_of_nonneg_left key hQ0).trans (le_of_eq ?_)
  have : (N : ℝ) ≠ 0 := by linarith
  field_simp <;> ring

end Batches

/-- The lower bound for the test of invariant encoders, `R ≥ lowB`: nodes `t j = 0` do not contribute. -/
noncomputable def lowB {ι : Type*} [Fintype ι] (t w : ι → ℝ) (N V n : ℝ) : ℝ :=
  ∑ j, w j * if t j = 0 then 0 else
    V - (N * V - V) / (n - 1) - (N * V) ^ 2 * gauss (t j) ^ 2 / (N * V - V) + N * V * gauss (t j) ^ 2

section Lower

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {G V N n d : ℕ} {ν : Measure 𝓤} [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] {ϑ : Measure (E d)} [IsProbabilityMeasure ϑ]

theorem const_loss_ge (hN2 : 2 ≤ N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin n → E d) :
    lam * lowB t w N V n ≤ loss ν G lam (test (M := Fin N × Fin V) ϑ t w) (fun _ i _ => x i) := by
  have hV : 0 < V := by omega
  have : Nonempty (Fin N ↪ Fin n) := ⟨Fin.castLEEmb hN⟩
  have hQ : (0 : ℝ) < Fintype.card (Fin N ↪ Fin n) := by exact_mod_cast Fintype.card_pos
  rw [loss_const hG0 hG, le_div_iff₀ hQ, ← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  unfold test
  have hcard : ((Fintype.card (Fin N × Fin V) : ℕ) : ℝ) = N * V := by simp
  simp_rw [hcard]
  have hi : ∀ σ : Fin N ↪ Fin n, Integrable (fun θ : E d => (N * V : ℝ) * ∑ j, w j *
      ‖(((N * V : ℝ)⁻¹ : ℝ) : ℂ) * ∑ m : Fin N × Fin V, Complex.exp (((t j * inner ℝ θ (x (σ m.1)) : ℝ) : ℂ) * Complex.I)
        - ((gauss (t j) : ℝ) : ℂ)‖ ^ 2) ϑ := fun σ => by
    refine (integrable_finsetSum _ fun j _ => Integrable.const_mul ?_ _).const_mul _
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((‖(((N * V : ℝ)⁻¹ : ℝ) : ℂ)‖ * (N * V) + ‖((gauss (t j) : ℝ) : ℂ)‖) ^ 2) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left ?_ _)) 2
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    simp_rw [Complex.norm_exp_ofReal_mul_I]
    simp
  rw [← integral_finsetSum _ fun σ _ => hi σ]
  have hc : lowB t w N V n * Fintype.card (Fin N ↪ Fin n)
      = ∫ _θ : E d, lowB t w N V n * Fintype.card (Fin N ↪ Fin n) ∂ϑ := by simp
  rw [hc]
  refine integral_mono (integrable_const _) (integrable_finsetSum _ fun σ _ => hi σ) fun θ => ?_
  beta_reduce
  rw [← mul_sum, sum_comm, lowB, sum_mul, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum, mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw j)
  rw [mul_sum]
  split_ifs
  · rw [zero_mul]
    exact sum_nonneg fun σ _ => by positivity
  · rw [mul_comm]
    exact node_ge hN2 hN hV (fun i => t j * inner ℝ θ (x i)) (gauss (t j))

/-- An invariant encoder with global and local views is almost surely a function of the scene. -/
theorem invariant_const {h : Bool → Fin n → 𝓤 → E d} (hm : Admissible ν h) (hinv : Invariant ν G V h) (hG0 : 0 < G)
    (hG : G < V) : ∃ x : Fin n → E d, ∀ b i, ∀ᵐ u ∂ν, h b i u = x i := by
  suffices H : ∀ i, ∃ x : E d, ∀ b, ∀ᵐ u ∂ν, h b i u = x by
    choose x hx using H
    exact ⟨x, fun b i => hx i b⟩
  intro i
  let v : Fin V := ⟨0, by omega⟩
  let v' : Fin V := ⟨G, hG⟩
  have hv : v ≠ v' := fun e => hG0.ne (Fin.mk.inj_iff.1 e)
  have tv : ty G v = true := by simp [ty, v, hG0]
  have tv' : ty G v' = false := by simp [ty, v']
  have h1 : ∀ᵐ p ∂(ν.prod ν), h true i p.1 = h false i p.2 := by
    have hs : MeasurableSet {p : 𝓤 × 𝓤 | h true i p.1 = h false i p.2} :=
      measurableSet_eq_fun ((hm.meas true i).comp measurable_fst) ((hm.meas false i).comp measurable_snd)
    rw [← (mp_pair ν hv).map_eq, ae_map_iff (mp_pair ν hv).measurable.aemeasurable hs]
    filter_upwards [hinv i] with u hu
    have := hu v v'
    rwa [tv, tv'] at this
  have h2 := Measure.ae_ae_of_ae_prod h1
  obtain ⟨p, hp⟩ := h2.exists
  refine ⟨h true i p, fun b => ?_⟩
  cases b
  · filter_upwards [hp] with q hq using hq.symm
  · filter_upwards [h2] with p' hp'
    obtain ⟨q, hq1, hq2⟩ := (hp.and hp').exists
    exact hq2.trans hq1.symm

theorem loss_congr {h h' : Bool → Fin n → 𝓤 → E d} (he : ∀ b i, h b i =ᵐ[ν] h' b i) (lam : ℝ)
    (pen : (Fin N × Fin V → E d) → ℝ) : loss ν G lam pen h = loss ν G lam pen h' := by
  unfold loss
  congr 1
  refine sum_congr rfl fun σ _ => integral_congr_ae ?_
  have : ∀ᵐ u ∂(Measure.pi fun _ : Fin N × Fin V => ν), ∀ m : Fin N × Fin V,
      h (ty G m.2) (σ m.1) (u m) = h' (ty G m.2) (σ m.1) (u m) :=
    ae_all_iff.2 fun m => (measurePreserving_eval (fun _ : Fin N × Fin V => ν) m).quasiMeasurePreserving.ae (he _ _)
  filter_upwards [this] with u hu
  have : views G h σ u = views G h' σ u := funext hu
  rw [this]

/-- The lower bound for every invariant encoder. -/
theorem invariant_loss_ge (hN2 : 2 ≤ N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G < V) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) {h : Bool → Fin n → 𝓤 → E d} (hm : Admissible ν h)
    (hinv : Invariant ν G V h) :
    lam * lowB t w N V n ≤ loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  obtain ⟨x, hx⟩ := invariant_const hm hinv hG0 hG
  rw [loss_congr (h' := fun _ i _ => x i) hx]
  exact const_loss_ge hN2 hN hG0 hG.le t hw hlam x

/-- **Theorem 4** for directions of length one with any law. -/
theorem noisy_beats_invariant (hϑ : ∀ᵐ θ ∂ϑ, ‖θ‖ = 1) (hN2 : 2 ≤ N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G < V)
    (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrich : ∃ ψ : 𝓤 → E d, Measurable ψ ∧ ν.map ψ = stdGaussian (E d))
    (hcond : ∃ a ∈ Set.Icc (0 : ℝ) 1,
      lam * ((N * V - V) * (∑ j with t j ≠ 0, w j) / (n - 1)
          + V ^ 2 * (∑ j with t j ≠ 0, w j * gauss (t j) ^ 2) / (N * V - V))
        < ((V : ℝ) - G) / V * (lam * ∑ j, w j * ((V - G - 1) * (1 - Real.exp (-(t j ^ 2 * (2 * a - a ^ 2))))
            + 2 * G * (1 - Real.exp (-(t j ^ 2 * a)))) - 2 * a)) :
    ∃ h : Bool → Fin n → 𝓤 → E d, Admissible ν h ∧ ¬ Invariant ν G V h ∧
      ∀ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' → Invariant ν G V h' →
        loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h < loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h' := by
  obtain ⟨ψ, hψ, hν⟩ := hrich
  obtain ⟨a, ⟨h0, h1⟩, hc⟩ := hcond
  have hV : 0 < V := by omega
  have hN0 : 0 < N := by omega
  suffices H : ∃ y : Fin n → E d, loss ν G lam (test (M := Fin N × Fin V) ϑ t w) (noisy a ψ y) < lam * lowB t w N V n by
    obtain ⟨y, hy⟩ := H
    refine ⟨noisy a ψ y, noisy_admissible hψ hν y, fun hi => ?_, fun h' hm hi =>
      hy.trans_le (invariant_loss_ge hN2 hN hG0 hG t hw hlam hm hi)⟩
    exact absurd (invariant_loss_ge (ϑ := ϑ) hN2 hN hG0 hG t hw hlam (noisy_admissible hψ hν y) hi) (not_le.2 hy)
  have hI := fun σ : Fin N ↪ Fin n => noisy_inv (ν := ν) h0 h1 hψ hν hN0 hG0 hG.le hd σ
  have hT := fun σ : Fin N ↪ Fin n => noisy_test (ν := ν) (ϑ := ϑ) hϑ t w h0 h1 hψ hν hN0 hV hG.le σ
  have hF : ∀ σ : Fin N ↪ Fin n, Integrable (fun p : (Fin n → E d) × (Fin N × Fin V → 𝓤) =>
      inv G (views G (noisy a ψ p.1) σ p.2) + lam * test ϑ t w (views G (noisy a ψ p.1) σ p.2)) (draw ν n N V d) :=
    fun σ => (hI σ).1.add ((hT σ).1.const_mul lam)
  have : Nonempty (Fin N ↪ Fin n) := ⟨Fin.castLEEmb hN⟩
  have hQ : (0 : ℝ) < Fintype.card (Fin N ↪ Fin n) := by exact_mod_cast Fintype.card_pos
  have hL : Integrable (fun y : Fin n → E d => loss ν G lam (test (M := Fin N × Fin V) ϑ t w) (noisy a ψ y))
      (Measure.pi fun _ => stdGaussian (E d)) := by
    unfold loss
    exact (integrable_finsetSum _ fun σ _ => (hF σ).integral_prod_left).div_const _
  obtain ⟨y, hy⟩ := exists_le_integral hL
  refine ⟨y, hy.trans_lt ?_⟩
  unfold loss
  rw [integral_div, integral_finsetSum _ fun σ _ => (hF σ).integral_prod_left]
  have hm : ∀ σ : Fin N ↪ Fin n, ∫ y : Fin n → E d, ∫ u : Fin N × Fin V → 𝓤,
      (inv G (views G (noisy a ψ y) σ u) + lam * test ϑ t w (views G (noisy a ψ y) σ u)) ∂(Measure.pi fun _ => ν)
        ∂(Measure.pi fun _ => stdGaussian (E d))
      = 2 * ((V : ℝ) - G) * a / V + lam * (∑ j, w j + (G * (G - 1) * kv a t w true true
          + G * (V - G) * (kv a t w true false + kv a t w false true)
          + (V - G) * (V - G - 1) * kv a t w false false) / V - V * ∑ j, w j * gauss (t j) ^ 2) := fun σ => by
    refine (integral_prod _ (hF σ)).symm.trans ?_
    rw [integral_add (hI σ).1 ((hT σ).1.const_mul lam), integral_const_mul, (hI σ).2, (hT σ).2]
  rw [sum_congr rfl fun σ _ => hm σ]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hQ.ne']
  -- the algebra
  have k1 : kv a t w true true = ∑ j, w j := by simp [kv, cv, al]
  have k2 : kv a t w true false = kv a t w false true := by simp [kv, cv, al]
  have k3 : kv a t w false true = ∑ j, w j * Real.exp (-(t j ^ 2 * a)) := by
    simp [kv, cv, al]
  have k4 : kv a t w false false = ∑ j, w j * Real.exp (-(t j ^ 2 * (2 * a - a ^ 2))) := by
    simp only [kv, cv, al, Bool.false_eq_true, if_false]
    exact sum_congr rfl fun j _ => by congr 3; ring
  have hD : ∑ j, w j * (((V : ℝ) - G - 1) * (1 - Real.exp (-(t j ^ 2 * (2 * a - a ^ 2))))
        + 2 * G * (1 - Real.exp (-(t j ^ 2 * a))))
      = (V - G - 1) * (∑ j, w j - kv a t w false false) + 2 * G * (∑ j, w j - kv a t w false true) := by
    rw [k3, k4, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hW : ∑ j, w j - ∑ j, w j * gauss (t j) ^ 2
      = (∑ j with t j ≠ 0, w j) - ∑ j with t j ≠ 0, w j * gauss (t j) ^ 2 := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : t j = 0
    · simp [ht, gauss]
    · rw [if_pos ht]
  have hB : lowB t w N V n = V * (∑ j with t j ≠ 0, w j) - (N * V - V) * (∑ j with t j ≠ 0, w j) / (n - 1)
      - (N * V) ^ 2 * (∑ j with t j ≠ 0, w j * gauss (t j) ^ 2) / (N * V - V)
      + N * V * ∑ j with t j ≠ 0, w j * gauss (t j) ^ 2 := by
    simp only [lowB, sum_filter, mul_sum, sum_div]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : t j = 0
    · simp [ht]
    · rw [if_neg ht, if_pos ht, if_pos ht]; ring
  rw [hD] at hc
  rw [k1, k2, hB]
  generalize kv a t w false true = A at hc ⊢
  generalize kv a t w false false = B at hc ⊢
  generalize (∑ j with t j ≠ 0, w j * gauss (t j) ^ 2) = W2 at hc hW ⊢
  generalize (∑ j with t j ≠ 0, w j) = W at hc hW ⊢
  generalize ∑ j, w j * gauss (t j) ^ 2 = W2' at hW ⊢
  generalize ∑ j, w j = W' at hc hW ⊢
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hN1 : (0 : ℝ) < N * V - V := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    nlinarith
  have s1 : (N * V : ℝ) ^ 2 * W2 / (N * V - V) = V ^ 2 * W2 / (N * V - V) + (N * V + V) * W2 := by
    rw [div_add' _ _ _ hN1.ne', div_left_inj' hN1.ne']; ring
  have s2 : W' + (G * (G - 1) * W' + G * (V - G) * (A + A) + (V - G) * (V - G - 1) * B) / V
      = V * W' - (V - G) / V * ((V - G - 1) * (W' - B) + 2 * G * (W' - A)) := by
    field_simp <;> ring
  have s3 : 2 * ((V : ℝ) - G) * a / V = (V - G) / V * (2 * a) := by ring
  rw [s1, s2, s3]
  generalize ((V : ℝ) - G) / V = r at hc ⊢
  generalize (V : ℝ) ^ 2 * W2 / (N * V - V) = X at hc ⊢
  generalize (N * V - V : ℝ) * W / (n - 1) = Y at hc ⊢
  have hW' : W' = W - W2 + W2' := by linarith
  have e : lam * (V * W - Y - (X + (N * V + V) * W2) + N * V * W2)
      - (r * (2 * a) + lam * (V * W' - r * ((V - G - 1) * (W' - B) + 2 * G * (W' - A)) - V * W2'))
      = r * (lam * ((V - G - 1) * (W' - B) + 2 * G * (W' - A)) - 2 * a) - lam * (Y + X) := by
    linear_combination (-(lam * V)) * hW'
  linarith

end Lower

section Sphere

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {G V N n d : ℕ} {ν : Measure 𝓤} [IsProbabilityMeasure ν]

/-- **Theorem 4, finite data.** `n` equally likely scenes drawn without repetition in batches of `N ≥ 2`, `G ≥ 1` global
and `V - G ≥ 1` local views, one normality test on all views, directions uniform on the unit sphere, nodes `t` with
weights `w ≥ 0`. If some measurable function turns the nuisance into a standard normal vector and the condition holds
for some `a` in `[0, 1]`, one encoder that is not invariant has a smaller loss than every invariant encoder. -/
theorem noisy_beats_invariant_sphere {ι : Type*} [Fintype ι] (hN2 : 2 ≤ N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G < V)
    (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrich : ∃ ψ : 𝓤 → E d, Measurable ψ ∧ ν.map ψ = stdGaussian (E d))
    (hcond : ∃ a ∈ Set.Icc (0 : ℝ) 1,
      lam * ((N * V - V) * (∑ j with t j ≠ 0, w j) / (n - 1)
          + V ^ 2 * (∑ j with t j ≠ 0, w j * gauss (t j) ^ 2) / (N * V - V))
        < ((V : ℝ) - G) / V * (lam * ∑ j, w j * ((V - G - 1) * (1 - Real.exp (-(t j ^ 2 * (2 * a - a ^ 2))))
            + 2 * G * (1 - Real.exp (-(t j ^ 2 * a)))) - 2 * a)) :
    ∃ h : Bool → Fin n → 𝓤 → E d, Admissible ν h ∧ ¬ Invariant ν G V h ∧
      ∀ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' → Invariant ν G V h' →
        loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h
          < loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h' :=
  have := sphereLaw_prob hd
  noisy_beats_invariant (sphereLaw_norm d) hN2 hN hG0 hG hd t hw hlam hrich hcond

/-- An instance: the nuisance is a standard normal vector of the plane, `100` scenes, batches of `5`, `2 + 6` views, one
node `t = 1` of weight `1`, `lam = 1`. -/
theorem instance_finite_data :
    ∃ h : Bool → Fin 100 → E 2 → E 2, Admissible (stdGaussian (E 2)) h ∧ ¬ Invariant (stdGaussian (E 2)) 2 8 h ∧
      ∀ h' : Bool → Fin 100 → E 2 → E 2, Admissible (stdGaussian (E 2)) h' → Invariant (stdGaussian (E 2)) 2 8 h' →
        loss (stdGaussian (E 2)) 2 1 (test (M := Fin 5 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h
          < loss (stdGaussian (E 2)) 2 1 (test (M := Fin 5 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h' := by
  refine noisy_beats_invariant_sphere (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
    (fun _ => zero_le_one) zero_le_one ⟨id, measurable_id, Measure.map_id⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  simp only [gauss_sq]
  norm_num
  linarith

end Sphere

end SigregWeight
