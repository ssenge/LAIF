import SigregWeight.Defs

/-!
# Theorems 1 and 2 for finite data

For every scene draw one nuisance (Theorem 1) or one view and one nuisance (Theorem 2) and give all views of the scene
the embedding obtained with this draw. The mean loss over the draws is compared with the loss of the given encoder, and
some draw is at most the mean.

* `quad`: the test as a sum of a function `K` of differences and a function `ℓ` of single points (`test_eq`).
* `Psi φ f g`: the mean of `φ (f u - g u')` over independent nuisances.
* `gap_blocks`: the frozen draw changes only the pairs of views of one scene.
* `one_test_per_view`, `one_test_per_view_sigreg`: Theorem 1.
* `one_test_all_views`, `one_test_all_views_half`, `one_test_all_views_global`: Theorem 2.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

/-! ## Independent coordinates -/

section Prob

variable {X : Type*} [MeasurableSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem indep_coord (μ : Measure X) [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ι) (ω : ι → X) => ω i) (Measure.pi fun _ => μ) :=
  iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ x => x) fun _ => aemeasurable_id

theorem mp_precomp (μ : Measure X) [IsProbabilityMeasure μ] {g : κ → ι} (hg : g.Injective) :
    MeasurePreserving (fun (ω : ι → X) (k : κ) => ω (g k)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨measurable_pi_iff.2 fun k => measurable_pi_apply (g k), ?_⟩
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (μ := Measure.pi fun _ : ι => μ)
    (f := fun (k : κ) (ω : ι → X) => ω (g k)) fun k => (measurable_pi_apply (g k)).aemeasurable).1
      ((indep_coord μ).precomp hg)
  exact h2.trans (congrArg Measure.pi (funext fun k => (measurePreserving_eval (fun _ : ι => μ) (g k)).map_eq))

theorem mp_pair (μ : Measure X) [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun ω : ι → X => (ω i, ω j)) (Measure.pi fun _ => μ) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (μ := Measure.pi fun _ : ι => μ)
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 ((indep_coord μ).indepFun hij)
  exact h2.trans (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : ι => μ) i).map_eq
    (measurePreserving_eval (fun _ : ι => μ) j).map_eq)

theorem mp_int {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {μ' : Measure B} {f : A → B}
    (hf : MeasurePreserving f μ μ') {φ : B → ℝ} (hφ : AEStronglyMeasurable φ μ') :
    ∫ a, φ (f a) ∂μ = ∫ b, φ b ∂μ' := by
  have h := integral_map (μ := μ) hf.measurable.aemeasurable (f := φ) (by rwa [hf.map_eq])
  rw [hf.map_eq] at h
  exact h.symm

variable {d : ℕ}

theorem bdd_int {μ : Measure X} [IsFiniteMeasure μ] {K : E d → ℝ} (hK : Continuous K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) {g : X → E d} (hg : Measurable g) : Integrable (fun a => K (g a)) μ :=
  Integrable.of_bound (hK.measurable.comp hg).aestronglyMeasurable B (ae_of_all _ fun _ => hB _)

/-- The mean of `φ (f u - g u')` over two independent nuisances. -/
noncomputable def Psi (ν : Measure X) (φ : E d → ℝ) (f g : X → E d) : ℝ := ∫ p, φ (f p.1 - g p.2) ∂(ν.prod ν)

theorem int_pair (ν : Measure X) [IsProbabilityMeasure ν] {φ : E d → ℝ} (hφ : Continuous φ) {f g : X → E d}
    (hf : Measurable f) (hg : Measurable g) {a b : ι} (hab : a ≠ b) :
    ∫ u, φ (f (u a) - g (u b)) ∂(Measure.pi fun _ : ι => ν) = Psi ν φ f g :=
  mp_int (mp_pair ν hab) (φ := fun p : X × X => φ (f p.1 - g p.2))
    (hφ.measurable.comp ((hf.comp measurable_fst).sub (hg.comp measurable_snd))).aestronglyMeasurable

theorem int_one (ν : Measure X) [IsProbabilityMeasure ν] {φ : E d → ℝ} (hφ : Continuous φ) {f : X → E d}
    (hf : Measurable f) (a : ι) :
    ∫ u, φ (f (u a)) ∂(Measure.pi fun _ : ι => ν) = ∫ x, φ (f x) ∂ν :=
  mp_int (measurePreserving_eval (fun _ : ι => ν) a) (φ := fun x => φ (f x))
    (hφ.measurable.comp hf).aestronglyMeasurable

/-! ## Second moments -/

theorem sq_int (ν : Measure X) [IsProbabilityMeasure ν] {f g : X → E d} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun p : X × X => ‖f p.1 - g p.2‖ ^ 2) (ν.prod ν) := by
  have h : MemLp (fun p : X × X => f p.1 - g p.2) 2 (ν.prod ν) := (hf.comp_fst ν).sub (hg.comp_snd ν)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

theorem Phi_eq (ν : Measure X) [IsProbabilityMeasure ν] {f g : X → E d} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Psi ν (fun y => ‖y‖ ^ 2) f g
      = ∫ x, ‖f x‖ ^ 2 ∂ν + ∫ x, ‖g x‖ ^ 2 ∂ν - 2 * inner ℝ (∫ x, f x ∂ν) (∫ x, g x ∂ν) := by
  have f1 : Integrable f ν := hf.integrable one_le_two
  have g1 : Integrable g ν := hg.integrable one_le_two
  have f2 : Integrable (fun x => ‖f x‖ ^ 2) ν := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have g2 : Integrable (fun x => ‖g x‖ ^ 2) ν := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hi : Integrable (fun p : X × X => (inner ℝ (f p.1) (g p.2) : ℝ)) (ν.prod ν) :=
    f1.op_fst_snd (op := fun x y => (inner ℝ x y : ℝ)) continuous_inner
      ⟨1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩ g1
  have a1 : Integrable (fun p : X × X => ‖f p.1‖ ^ 2) (ν.prod ν) := measurePreserving_fst.integrable_comp_of_integrable f2
  have a2 : Integrable (fun p : X × X => ‖g p.2‖ ^ 2) (ν.prod ν) := measurePreserving_snd.integrable_comp_of_integrable g2
  have e1 : ∫ p : X × X, ‖f p.1‖ ^ 2 ∂(ν.prod ν) = ∫ x, ‖f x‖ ^ 2 ∂ν :=
    mp_int measurePreserving_fst (φ := fun x => ‖f x‖ ^ 2) f2.aestronglyMeasurable
  have e2 : ∫ p : X × X, ‖g p.2‖ ^ 2 ∂(ν.prod ν) = ∫ x, ‖g x‖ ^ 2 ∂ν :=
    mp_int measurePreserving_snd (φ := fun x => ‖g x‖ ^ 2) g2.aestronglyMeasurable
  have e3 : ∫ p : X × X, (inner ℝ (f p.1) (g p.2) : ℝ) ∂(ν.prod ν) = inner ℝ (∫ x, f x ∂ν) (∫ x, g x ∂ν) := by
    rw [integral_prod _ hi]
    have : ∀ x, ∫ y, (inner ℝ (f x) (g y) : ℝ) ∂ν = inner ℝ (∫ y, g y ∂ν) (f x) := fun x => by
      rw [integral_inner g1, real_inner_comm]
    simp_rw [this]
    rw [integral_inner f1, real_inner_comm]
  have hp : ∀ p : X × X, ‖f p.1 - g p.2‖ ^ 2 = ‖f p.1‖ ^ 2 + ‖g p.2‖ ^ 2 - 2 * inner ℝ (f p.1) (g p.2) :=
    fun p => by rw [norm_sub_sq_real]; ring
  have a12 : Integrable (fun p : X × X => ‖f p.1‖ ^ 2 + ‖g p.2‖ ^ 2) (ν.prod ν) := a1.add a2
  unfold Psi
  simp_rw [hp]
  rw [integral_sub a12 (hi.const_mul 2), integral_add a1 a2, integral_const_mul, e1, e2, e3]

theorem Phi_nonneg (ν : Measure X) (f g : X → E d) : 0 ≤ Psi ν (fun y => ‖y‖ ^ 2) f g :=
  integral_nonneg fun _ => sq_nonneg _

theorem Phi_symm (ν : Measure X) [IsProbabilityMeasure ν] {f g : X → E d} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Psi ν (fun y => ‖y‖ ^ 2) f g = Psi ν (fun y => ‖y‖ ^ 2) g f := by
  rw [Phi_eq ν hf hg, Phi_eq ν hg hf, real_inner_comm]; ring

/-- `E|f u - f u'|² + E|g u - g u'|² ≤ 2 E|f u - g u'|²`. -/
theorem Phi_two (ν : Measure X) [IsProbabilityMeasure ν] {f g : X → E d} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Psi ν (fun y => ‖y‖ ^ 2) f f + Psi ν (fun y => ‖y‖ ^ 2) g g ≤ 2 * Psi ν (fun y => ‖y‖ ^ 2) f g := by
  rw [Phi_eq ν hf hg, Phi_eq ν hf hf, Phi_eq ν hg hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := norm_sub_sq_real (∫ x, f x ∂ν) (∫ x, g x ∂ν)
  nlinarith [sq_nonneg ‖∫ x, f x ∂ν - ∫ x, g x ∂ν‖]

theorem gap_le_gen {Q : Measure X} [IsProbabilityMeasure Q] {K : E d → ℝ} (hK : Continuous K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) {c : ℝ} (hle : ∀ y, K 0 - K y ≤ c * ‖y‖ ^ 2) {y : X → E d} (my : Measurable y)
    (iy : Integrable (fun q => ‖y q‖ ^ 2) Q) :
    K 0 - ∫ q, K (y q) ∂Q ≤ c * ∫ q, ‖y q‖ ^ 2 ∂Q := by
  have i1 : Integrable (fun q => K (y q)) Q := bdd_int hK hB my
  have e : K 0 - ∫ q, K (y q) ∂Q = ∫ q, (K 0 - K (y q)) ∂Q := by
    rw [integral_sub (integrable_const _) i1]; simp
  rw [e, ← integral_const_mul]
  exact integral_mono ((integrable_const _).sub i1) (iy.const_mul c) fun p => hle _

theorem gap_lt_gen {Q : Measure X} [IsProbabilityMeasure Q] {K : E d → ℝ} (hK : Continuous K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) {c : ℝ} (hle : ∀ y, K 0 - K y ≤ c * ‖y‖ ^ 2)
    (hlt : ∀ y, y ≠ 0 → K 0 - K y < c * ‖y‖ ^ 2) {y : X → E d} (my : Measurable y)
    (iy : Integrable (fun q => ‖y q‖ ^ 2) Q) (hpos : 0 < ∫ q, ‖y q‖ ^ 2 ∂Q) :
    K 0 - ∫ q, K (y q) ∂Q < c * ∫ q, ‖y q‖ ^ 2 ∂Q := by
  refine lt_of_le_of_ne (gap_le_gen hK hB hle my iy) fun heq => hpos.ne' ?_
  have i1 : Integrable (fun q => K (y q)) Q := bdd_int hK hB my
  have i2 : Integrable (fun q => c * ‖y q‖ ^ 2) Q := iy.const_mul c
  have i3 : Integrable (fun q => K 0 - K (y q)) Q := (integrable_const _).sub i1
  have i4 : Integrable (fun q => c * ‖y q‖ ^ 2 - (K 0 - K (y q))) Q := i2.sub i3
  have e : ∫ q, (c * ‖y q‖ ^ 2 - (K 0 - K (y q))) ∂Q = 0 := by
    rw [integral_sub i2 i3, integral_sub (integrable_const _) i1, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have h0 := (integral_eq_zero_iff_of_nonneg (fun q => sub_nonneg.2 (hle _)) i4).1 e
  have h1 : (fun q => ‖y q‖ ^ 2) =ᵐ[Q] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with q hq
    by_contra hne
    have hy : y q ≠ 0 := fun h => hne (by simp [h])
    have := hlt _ hy
    simp only [Pi.zero_apply] at hq
    linarith
  rw [integral_congr_ae h1]; simp

theorem gap_le (ν : Measure X) [IsProbabilityMeasure ν] {K : E d → ℝ} (hK : Continuous K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) {c : ℝ} (hle : ∀ y, K 0 - K y ≤ c * ‖y‖ ^ 2) {f g : X → E d} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) (mf : Measurable f) (mg : Measurable g) :
    K 0 - Psi ν K f g ≤ c * Psi ν (fun y => ‖y‖ ^ 2) f g :=
  gap_le_gen (y := fun p : X × X => f p.1 - g p.2) hK hB hle
    ((mf.comp measurable_fst).sub (mg.comp measurable_snd)) (sq_int ν hf hg)

theorem gap_lt (ν : Measure X) [IsProbabilityMeasure ν] {K : E d → ℝ} (hK : Continuous K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) {c : ℝ} (hle : ∀ y, K 0 - K y ≤ c * ‖y‖ ^ 2)
    (hlt : ∀ y, y ≠ 0 → K 0 - K y < c * ‖y‖ ^ 2) {f g : X → E d} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) (mf : Measurable f) (mg : Measurable g) (hpos : 0 < Psi ν (fun y => ‖y‖ ^ 2) f g) :
    K 0 - Psi ν K f g < c * Psi ν (fun y => ‖y‖ ^ 2) f g :=
  gap_lt_gen (y := fun p : X × X => f p.1 - g p.2) hK hB hle hlt
    ((mf.comp measurable_fst).sub (mg.comp measurable_snd)) (sq_int ν hf hg) hpos

end Prob

/-! ## The test as a function of differences -/

section Test

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- `kc w y = Σ_j w_j E_θ cos (t_j θ·y)`. -/
noncomputable def kc (ϑ : Measure (E d)) (t w : ι → ℝ) (y : E d) : ℝ :=
  ∫ θ, ∑ j, w j * Real.cos (t j * inner ℝ θ y) ∂ϑ

theorem cos_int (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (s : ℝ) (y : E d) :
    Integrable (fun θ => Real.cos (s * inner ℝ θ y)) ϑ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun _ => Real.abs_cos_le_one _)

theorem kc_int (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) (y : E d) :
    Integrable (fun θ => ∑ j, w j * Real.cos (t j * inner ℝ θ y)) ϑ :=
  integrable_finsetSum _ fun j _ => (cos_int ϑ (t j) y).const_mul (w j)

theorem sum_cos_le (t w : ι → ℝ) (θ y : E d) :
    |∑ j, w j * Real.cos (t j * inner ℝ θ y)| ≤ ∑ j, |w j| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem kc_cont (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) : Continuous (kc ϑ t w) :=
  continuous_of_dominated (bound := fun _ => ∑ j, |w j|) (fun y => (kc_int ϑ t w y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun θ => sum_cos_le t w θ y) (integrable_const _)
    (ae_of_all _ fun θ => by fun_prop)

theorem kc_bdd (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) (y : E d) :
    |kc ϑ t w y| ≤ ∑ j, |w j| := by
  have h := norm_integral_le_of_norm_le_const (μ := ϑ) (C := ∑ j, |w j|)
    (f := fun θ => ∑ j, w j * Real.cos (t j * inner ℝ θ y)) (ae_of_all _ fun θ => sum_cos_le t w θ y)
  simpa [kc] using h

theorem dir_int {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (hd : 0 < d) (y : E d) :
    Integrable (fun θ => (inner ℝ θ y) ^ 2) ϑ := by
  by_cases hy : y = 0
  · subst hy; simp
  · by_contra h
    have h1 := hϑ.sq y
    rw [integral_undef h] at h1
    have : 0 < ‖y‖ ^ 2 / d := by have := norm_pos_iff.2 hy; positivity
    linarith

theorem kc_zero_sub (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) (y : E d) :
    kc ϑ t w 0 - kc ϑ t w y = ∫ θ, ∑ j, w j * (1 - Real.cos (t j * inner ℝ θ y)) ∂ϑ := by
  rw [kc, kc, ← integral_sub (kc_int ϑ t w 0) (kc_int ϑ t w y)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp [mul_sub, sum_sub_distrib]

theorem quad_int {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (t w : ι → ℝ) (y : E d) :
    ∫ θ, curv t w / 2 * (inner ℝ θ y) ^ 2 ∂ϑ = curv t w / (2 * d) * ‖y‖ ^ 2 := by
  rw [integral_const_mul, hϑ.sq, div_mul_div_comm, div_mul_eq_mul_div]

theorem cos_sum_le (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (a : ℝ) :
    ∑ j, w j * (1 - Real.cos (t j * a)) ≤ curv t w / 2 * a ^ 2 := by
  rw [curv, sum_div, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have := Real.one_sub_sq_div_two_le_cos (x := t j * a)
  have := mul_le_mul_of_nonneg_left (show 1 - Real.cos (t j * a) ≤ (t j * a) ^ 2 / 2 by linarith) (hw j)
  calc _ ≤ _ := this
    _ = _ := by ring

theorem cos_sum_lt {t w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hC : 0 < curv t w) {a : ℝ} (ha : a ≠ 0) :
    ∑ j, w j * (1 - Real.cos (t j * a)) < curv t w / 2 * a ^ 2 := by
  obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, 0 < w j * t j ^ 2 := by
    by_contra h
    push_neg at h
    exact absurd (sum_nonpos h) (not_le.2 hC)
  have hwj : 0 < w j := (hw j).lt_of_ne fun h => by simp [← h] at hj
  have htj : t j ≠ 0 := fun h => by simp [h] at hj
  rw [curv, sum_div, sum_mul]
  refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
  · have := Real.one_sub_sq_div_two_le_cos (x := t i * a)
    have := mul_le_mul_of_nonneg_left (show 1 - Real.cos (t i * a) ≤ (t i * a) ^ 2 / 2 by linarith) (hw i)
    calc _ ≤ _ := this
      _ = _ := by ring
  · have := Real.one_sub_sq_div_two_lt_cos (mul_ne_zero htj ha)
    have := mul_lt_mul_of_pos_left (show 1 - Real.cos (t j * a) < (t j * a) ^ 2 / 2 by linarith) hwj
    calc _ < _ := this
      _ = _ := by ring

theorem gap_integrable (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) (y : E d) :
    Integrable (fun θ => ∑ j, w j * (1 - Real.cos (t j * inner ℝ θ y))) ϑ :=
  integrable_finsetSum _ fun j _ => ((integrable_const _).sub (cos_int ϑ (t j) y)).const_mul (w j)

theorem kc_le {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (y : E d) : kc ϑ t w 0 - kc ϑ t w y ≤ curv t w / (2 * d) * ‖y‖ ^ 2 := by
  have := hϑ.prob
  rw [kc_zero_sub, ← quad_int hϑ]
  exact integral_mono (gap_integrable ϑ t w y) ((dir_int hϑ hd y).const_mul _) fun θ => cos_sum_le t hw _

theorem kc_lt {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (hd : 0 < d) {t w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hC : 0 < curv t w) (y : E d) (hy : y ≠ 0) :
    kc ϑ t w 0 - kc ϑ t w y < curv t w / (2 * d) * ‖y‖ ^ 2 := by
  have := hϑ.prob
  refine lt_of_le_of_ne (kc_le hϑ hd t hw y) fun heq => ?_
  rw [kc_zero_sub, ← quad_int hϑ] at heq
  have i1 := gap_integrable ϑ t w y
  have i2 : Integrable (fun θ => curv t w / 2 * (inner ℝ θ y) ^ 2) ϑ := (dir_int hϑ hd y).const_mul _
  have i3 : Integrable (fun θ => curv t w / 2 * (inner ℝ θ y) ^ 2
      - ∑ j, w j * (1 - Real.cos (t j * inner ℝ θ y))) ϑ := i2.sub i1
  have e : ∫ θ, (curv t w / 2 * (inner ℝ θ y) ^ 2 - ∑ j, w j * (1 - Real.cos (t j * inner ℝ θ y))) ∂ϑ = 0 := by
    rw [integral_sub i2 i1, heq, sub_self]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun θ => sub_nonneg.2 (cos_sum_le t hw _)) i3).1 e
  have h1 : (fun θ : E d => (inner ℝ θ y) ^ 2) =ᵐ[ϑ] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with θ hθ
    by_contra hne
    have := cos_sum_lt hw hC (a := inner ℝ θ y) fun h => hne (by simp [h])
    simp only [Pi.zero_apply] at hθ
    linarith
  have h2 := hϑ.sq y
  rw [integral_congr_ae h1, integral_zero] at h2
  have : 0 < ‖y‖ ^ 2 / d := by have := norm_pos_iff.2 hy; positivity
  linarith

/-- A function of `M` points: `(1/m) Σ K (z_a - z_b) - 2 Σ ℓ (z_a) + c`. -/
noncomputable def quad (K ℓ : E d → ℝ) (m c : ℝ) {M : Type*} [Fintype M] (z : M → E d) : ℝ :=
  (∑ a, ∑ b, K (z a - z b)) / m - 2 * ∑ a, ℓ (z a) + c

theorem norm_sq_exp {M : Type*} [Fintype M] (a : M → ℝ) (c g : ℝ) :
    ‖(c : ℂ) * ∑ m, Complex.exp ((a m : ℂ) * Complex.I) - (g : ℂ)‖ ^ 2
      = c ^ 2 * ∑ m, ∑ m', Real.cos (a m - a m') - 2 * g * c * ∑ m, Real.cos (a m) + g ^ 2 := by
  have h1 : (c : ℂ) * ∑ m, Complex.exp ((a m : ℂ) * Complex.I) - (g : ℂ)
      = ((c * ∑ m, Real.cos (a m) - g : ℝ) : ℂ) + ((c * ∑ m, Real.sin (a m) : ℝ) : ℂ) * Complex.I := by
    push_cast
    simp_rw [Complex.exp_mul_I]
    rw [sum_add_distrib, ← sum_mul]; ring
  have h2 : ∑ m, ∑ m', Real.cos (a m - a m') = (∑ m, Real.cos (a m)) ^ 2 + (∑ m, Real.sin (a m)) ^ 2 := by
    simp_rw [Real.cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul]; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I, h2]; ring

theorem sum_alg {c : ℝ} (hc : c ≠ 0) (w g A B : ι → ℝ) :
    c * ∑ j, w j * (c⁻¹ ^ 2 * A j - 2 * g j * c⁻¹ * B j + g j ^ 2)
      = (∑ j, w j * A j) / c - 2 * ∑ j, w j * g j * B j + c * ∑ j, w j * g j ^ 2 := by
  rw [mul_sum, sum_div, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  field_simp <;> ring

/-- The test in terms of `kc`. -/
theorem test_eq (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) {M : Type*} [Fintype M] [Nonempty M]
    (z : M → E d) :
    test ϑ t w z = quad (kc ϑ t w) (kc ϑ t fun j => w j * gauss (t j)) (Fintype.card M)
      (Fintype.card M * ∑ j, w j * gauss (t j) ^ 2) z := by
  have hc : (Fintype.card M : ℝ) ≠ 0 := by have := Fintype.card_pos (α := M); positivity
  unfold test quad
  generalize (Fintype.card M : ℝ) = c at hc ⊢
  have hpt : ∀ θ : E d, c * ∑ j, w j *
      ‖((c⁻¹ : ℝ) : ℂ) * ∑ m, Complex.exp (((t j * inner ℝ θ (z m) : ℝ) : ℂ) * Complex.I)
        - ((gauss (t j) : ℝ) : ℂ)‖ ^ 2
      = (∑ a, ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))) / c
        - 2 * ∑ a, ∑ j, (w j * gauss (t j)) * Real.cos (t j * inner ℝ θ (z a))
        + c * ∑ j, w j * gauss (t j) ^ 2 := by
    intro θ
    simp_rw [norm_sq_exp]
    rw [sum_alg hc]
    have e1 : ∑ a, ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))
        = ∑ j, w j * ∑ a, ∑ b, Real.cos (t j * inner ℝ θ (z a) - t j * inner ℝ θ (z b)) := by
      simp_rw [mul_sum, inner_sub_right, mul_sub]
      symm
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    have e2 : ∑ a, ∑ j, (w j * gauss (t j)) * Real.cos (t j * inner ℝ θ (z a))
        = ∑ j, w j * gauss (t j) * ∑ a, Real.cos (t j * inner ℝ θ (z a)) := by
      simp_rw [mul_sum]
      exact sum_comm
    rw [e1, e2]
  have i1 : ∀ a b, Integrable (fun θ => ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))) ϑ :=
    fun a b => kc_int ϑ t w _
  have i1' : ∀ a, Integrable (fun θ => ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))) ϑ :=
    fun a => integrable_finsetSum _ fun b _ => i1 a b
  have i1'' : Integrable (fun θ => (∑ a, ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))) / c) ϑ :=
    (integrable_finsetSum _ fun a _ => i1' a).div_const c
  have i2 : ∀ a, Integrable (fun θ => ∑ j, (w j * gauss (t j)) * Real.cos (t j * inner ℝ θ (z a))) ϑ :=
    fun a => kc_int ϑ t (fun j => w j * gauss (t j)) _
  have i2' : Integrable (fun θ => 2 * ∑ a, ∑ j, (w j * gauss (t j)) * Real.cos (t j * inner ℝ θ (z a))) ϑ :=
    (integrable_finsetSum _ fun a _ => i2 a).const_mul 2
  have i3 : Integrable (fun θ => (∑ a, ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b))) / c
      - 2 * ∑ a, ∑ j, (w j * gauss (t j)) * Real.cos (t j * inner ℝ θ (z a))) ϑ := i1''.sub i2'
  have h3 : ∀ a, ∫ θ, ∑ b, ∑ j, w j * Real.cos (t j * inner ℝ θ (z a - z b)) ∂ϑ = ∑ b, kc ϑ t w (z a - z b) :=
    fun a => integral_finsetSum _ fun b _ => i1 a b
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  rw [integral_add i3 (integrable_const _), integral_sub i1'' i2',
    integral_div, integral_const_mul, integral_finsetSum _ fun a _ => i1' a, integral_finsetSum _ fun a _ => i2 a]
  simp only [h3, integral_const, probReal_univ, one_smul]
  rfl

theorem int_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Type*} [Fintype M]
    {K ℓ : E d → ℝ} (hK : Continuous K) (hℓ : Continuous ℓ) {B B' : ℝ} (hB : ∀ y, |K y| ≤ B)
    (hB' : ∀ y, |ℓ y| ≤ B') (m c : ℝ) {z : Ω → M → E d} (hz : ∀ a, Measurable fun ω => z ω a) :
    Integrable (fun ω => quad K ℓ m c (z ω)) P ∧ ∫ ω, quad K ℓ m c (z ω) ∂P
      = (∑ a, ∑ b, ∫ ω, K (z ω a - z ω b) ∂P) / m - 2 * ∑ a, ∫ ω, ℓ (z ω a) ∂P + c := by
  have i1 : ∀ a b, Integrable (fun ω => K (z ω a - z ω b)) P := fun a b => bdd_int hK hB ((hz a).sub (hz b))
  have i1' : ∀ a, Integrable (fun ω => ∑ b, K (z ω a - z ω b)) P :=
    fun a => integrable_finsetSum _ fun b _ => i1 a b
  have i1'' : Integrable (fun ω => (∑ a, ∑ b, K (z ω a - z ω b)) / m) P :=
    (integrable_finsetSum _ fun a _ => i1' a).div_const m
  have i2 : ∀ a, Integrable (fun ω => ℓ (z ω a)) P := fun a => bdd_int hℓ hB' (hz a)
  have i2' : Integrable (fun ω => 2 * ∑ a, ℓ (z ω a)) P := (integrable_finsetSum _ fun a _ => i2 a).const_mul 2
  have i3 : Integrable (fun ω => (∑ a, ∑ b, K (z ω a - z ω b)) / m - 2 * ∑ a, ℓ (z ω a)) P := i1''.sub i2'
  have h3 : ∀ a, ∫ ω, ∑ b, K (z ω a - z ω b) ∂P = ∑ b, ∫ ω, K (z ω a - z ω b) ∂P :=
    fun a => integral_finsetSum _ fun b _ => i1 a b
  refine ⟨i3.add (integrable_const c), ?_⟩
  unfold quad
  rw [integral_add i3 (integrable_const _), integral_sub i1'' i2',
    integral_div, integral_const_mul, integral_finsetSum _ fun a _ => i1' a, integral_finsetSum _ fun a _ => i2 a]
  simp only [h3, integral_const, probReal_univ, one_smul]

end Test

/-! ## Sums over views -/

section Sums

variable {G V : ℕ}

theorem sum_ty (hG : G ≤ V) (F : Bool → ℝ) :
    ∑ v : Fin V, F (ty G v) = G * F true + ((V : ℝ) - G) * F false := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hG
  rw [Fin.sum_univ_add]
  simp [ty]

theorem off_sum (hG : G ≤ V) (F : Bool → Bool → ℝ) :
    ∑ v : Fin V, ∑ v' : Fin V, (if v = v' then 0 else F (ty G v) (ty G v'))
      = G * (G - 1) * F true true + G * (V - G) * (F true false + F false true)
        + (V - G) * (V - G - 1) * F false false := by
  have h : ∀ v v' : Fin V, (if v = v' then 0 else F (ty G v) (ty G v'))
      = F (ty G v) (ty G v') - if v = v' then F (ty G v) (ty G v) else 0 := by
    intro v v'
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_ty hG (F _)]
  rw [sum_ty hG fun b => F b b, sum_ty hG fun b => (G : ℝ) * F b true + ((V : ℝ) - G) * F b false]
  ring

theorem card_glob (hG : G ≤ V) : ((univ.filter fun v : Fin V => v.val < G).card : ℝ) = G := by
  have h := sum_ty hG fun b => if b = true then (1 : ℝ) else 0
  rw [card_filter]
  push_cast
  simpa [ty] using h

theorem centroid {F α : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : Finset α) (x : α → F) (y : F)
    (hs : (s.card : ℝ) ≠ 0) :
    ‖y - (s.card : ℝ)⁻¹ • ∑ a ∈ s, x a‖ ^ 2
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖y - x a‖ ^ 2
        - (2 * (s.card : ℝ) ^ 2)⁻¹ * ∑ a ∈ s, ∑ b ∈ s, ‖x a - x b‖ ^ 2 := by
  have h1 : ∀ y : F, ∑ a ∈ s, ‖y - x a‖ ^ 2
      = s.card * ‖y‖ ^ 2 - 2 * inner ℝ y (∑ a ∈ s, x a) + ∑ a ∈ s, ‖x a‖ ^ 2 := fun y => by
    simp_rw [norm_sub_sq_real]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ s, ∑ b ∈ s, ‖x a - x b‖ ^ 2
      = 2 * s.card * ∑ a ∈ s, ‖x a‖ ^ 2 - 2 * ‖∑ a ∈ s, x a‖ ^ 2 := by
    simp_rw [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_inner, sum_const, nsmul_eq_mul,
      real_inner_self_eq_norm_sq]
    ring
  rw [h2, h1, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp <;> ring

/-- The sum over the views of `E|h_v - c|²` for one scene, in terms of the mean squared distance `a` of two different
global views and `c` of a local and a global view. -/
noncomputable def Ival (G V : ℕ) (a c : ℝ) : ℝ :=
  (G : ℝ)⁻¹ * (G * (G - 1) * a + G * (V - G) * c) - V * ((2 * (G : ℝ) ^ 2)⁻¹ * (G * (G - 1) * a))

theorem inv_scene {d : ℕ} (hG0 : 0 < G) (hG : G ≤ V) (x : Fin V → E d) :
    ∑ v, ‖x v - center G x‖ ^ 2
      = (G : ℝ)⁻¹ * ∑ v, ∑ v', (if v'.val < G then ‖x v - x v'‖ ^ 2 else 0)
        - V * ((2 * (G : ℝ) ^ 2)⁻¹ * ∑ v, ∑ v', (if v.val < G ∧ v'.val < G then ‖x v - x v'‖ ^ 2 else 0)) := by
  have hc := card_glob hG
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have h : ∀ v, ‖x v - center G x‖ ^ 2 = (G : ℝ)⁻¹ * ∑ v', (if v'.val < G then ‖x v - x v'‖ ^ 2 else 0)
      - (2 * (G : ℝ) ^ 2)⁻¹ * ∑ v, ∑ v', (if v.val < G ∧ v'.val < G then ‖x v - x v'‖ ^ 2 else 0) := fun v => by
    have h := centroid (univ.filter fun v : Fin V => v.val < G) x (x v) (by rw [hc]; exact hG')
    rw [hc] at h
    have e : ∑ v, ∑ v', (if v.val < G ∧ v'.val < G then ‖x v - x v'‖ ^ 2 else 0)
        = ∑ a with a.val < G, ∑ b with b.val < G, ‖x a - x b‖ ^ 2 := by
      simp_rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a.val < G <;> simp [ha]
    rw [e, ← sum_filter]
    exact h
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_blocks {N : ℕ} (T : Fin N × Fin V → Fin N × Fin V → ℝ) :
    ∑ m, ∑ m', T m m' = ∑ k, ∑ k', ∑ v, ∑ v', T (k, v) (k', v') := by
  simp_rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_comm

/-- The frozen draw changes only the pairs of views of one scene. -/
theorem gap_blocks {N n : ℕ} (hV : 0 < V) (σ : Fin N ↪ Fin n) (K0 : ℝ) (P : Fin V → Fin n → Fin V → Fin n → ℝ) :
    ∑ m : Fin N × Fin V, ∑ m' : Fin N × Fin V,
        (if m.1 = m'.1 then K0 else (∑ a, (∑ a', P a (σ m.1) a' (σ m'.1)) / V) / V)
      = ∑ m : Fin N × Fin V, ∑ m' : Fin N × Fin V, (if m = m' then K0 else P m.2 (σ m.1) m'.2 (σ m'.1))
        + ∑ k, ∑ v, ∑ v', (if v = v' then 0 else K0 - P v (σ k) v' (σ k)) := by
  have hV' : (V : ℝ) ≠ 0 := by positivity
  rw [sum_blocks, sum_blocks]
  have h : ∑ k, ∑ v, ∑ v', (if v = v' then 0 else K0 - P v (σ k) v' (σ k))
      = ∑ k : Fin N, ∑ k' : Fin N, if k = k' then
          ∑ v, ∑ v', (if v = v' then 0 else K0 - P v (σ k) v' (σ k)) else 0 := by
    simp
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k' _ => ?_
  by_cases hk : k = k'
  · subst hk
    simp only [if_true, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    by_cases hv : v = v'
    · simp [hv]
    · simp [hv]
  · simp only [hk, if_false, Prod.mk.injEq, false_and, add_zero, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_div]
    field_simp <;> ring

end Sums

/-- The mean over a probability space of the sum over the views of `|x_v - c|²`, from the mean squared distances of
two different views, which depend only on the types of the views. -/
theorem int_scene_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G V d : ℕ}
    (hG0 : 0 < G) (hG : G ≤ V) {x : Ω → Fin V → E d} {Φ : Bool → Bool → ℝ}
    (i0 : ∀ v v', Integrable (fun u => ‖x u v - x u v'‖ ^ 2) P)
    (e0 : ∀ v v', ∫ u, ‖x u v - x u v'‖ ^ 2 ∂P = if v = v' then 0 else Φ (ty G v) (ty G v')) :
    Integrable (fun u => ∑ v, ‖x u v - center G (x u)‖ ^ 2) P ∧
    ∫ u, ∑ v, ‖x u v - center G (x u)‖ ^ 2 ∂P = Ival G V (Φ true true) (Φ false true) := by
  have i1 : ∀ v v' : Fin V, Integrable (fun u =>
      if v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0) P := by
    intro v v'
    by_cases h' : v'.val < G
    · simp only [h', if_true]; exact i0 v v'
    · simp only [h', if_false]; exact integrable_const _
  have i2 : ∀ v v' : Fin V, Integrable (fun u =>
      if v.val < G ∧ v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0)
        P := by
    intro v v'
    by_cases h' : v.val < G ∧ v'.val < G
    · simp only [h', and_self, if_true]; exact i0 v v'
    · simp only [h', if_false]; exact integrable_const _
  obtain ⟨F1, hF1⟩ : ∃ F : Bool → Bool → ℝ, F = fun b b' => if b' = true then Φ b true else 0 := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Bool → Bool → ℝ,
      F = fun b b' => if b = true ∧ b' = true then Φ true true else 0 := ⟨_, rfl⟩
  have e1 : ∀ v v' : Fin V, ∫ u, (if v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0)
      ∂P = if v = v' then 0 else F1 (ty G v) (ty G v') := by
    intro v v'
    by_cases h' : v'.val < G
    · have t : ty G v' = true := by simp [ty, h']
      simp only [h', if_true]
      rw [e0 v v', hF1, t]
      simp
    · have t : ty G v' = false := by simp [ty, h']
      simp only [h', if_false, integral_zero]
      rw [hF1, t]
      simp
  have e2 : ∀ v v' : Fin V, ∫ u, (if v.val < G ∧ v'.val < G then
      ‖x u v - x u v'‖ ^ 2 else 0) ∂P
      = if v = v' then 0 else F2 (ty G v) (ty G v') := by
    intro v v'
    by_cases h' : v.val < G ∧ v'.val < G
    · have t : ty G v = true := by simp [ty, h'.1]
      have t' : ty G v' = true := by simp [ty, h'.2]
      simp only [h', and_self, if_true]
      rw [e0 v v', hF2, t, t']
      simp
    · have t : ¬ (ty G v = true ∧ ty G v' = true) := by simpa [ty] using h'
      simp only [h', if_false, integral_zero]
      rw [hF2]
      simp only [t, if_false, ite_self]
  have s1 : ∀ v, Integrable (fun u => ∑ v' : Fin V,
      if v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0) P :=
    fun v => integrable_finsetSum _ fun v' _ => i1 v v'
  have s2 : ∀ v : Fin V, Integrable (fun u => ∑ v' : Fin V,
      if v.val < G ∧ v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0)
        P :=
    fun v => integrable_finsetSum _ fun v' _ => i2 v v'
  have t1 : Integrable (fun u => (G : ℝ)⁻¹ * ∑ v, ∑ v' : Fin V,
      if v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0) P :=
    (integrable_finsetSum _ fun v _ => s1 v).const_mul _
  have t2 : Integrable (fun u => (V : ℝ) * ((2 * (G : ℝ) ^ 2)⁻¹ * ∑ v : Fin V, ∑ v' : Fin V,
      if v.val < G ∧ v'.val < G then ‖x u v - x u v'‖ ^ 2 else 0))
        P :=
    ((integrable_finsetSum _ fun v _ => s2 v).const_mul _).const_mul _
  have hpt := fun u : Ω => inv_scene hG0 hG (x u)
  refine ⟨(t1.sub t2).congr (ae_of_all _ fun u => (hpt u).symm), ?_⟩
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  rw [integral_sub t1 t2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun v _ => s1 v, integral_finsetSum _ fun v _ => s2 v]
  have r1 : ∀ v : Fin V, ∫ u, ∑ v' : Fin V, (if v'.val < G then
      ‖x u v - x u v'‖ ^ 2 else 0) ∂P
      = ∑ v', if v = v' then 0 else
          F1 (ty G v) (ty G v') := fun v => by
    rw [integral_finsetSum _ fun v' _ => i1 v v']
    exact sum_congr rfl fun v' _ => e1 v v'
  have r2 : ∀ v : Fin V, ∫ u, ∑ v' : Fin V, (if v.val < G ∧ v'.val < G then
      ‖x u v - x u v'‖ ^ 2 else 0) ∂P
      = ∑ v', if v = v' then 0 else
          F2 (ty G v) (ty G v') := fun v => by
    rw [integral_finsetSum _ fun v' _ => i2 v v']
    exact sum_congr rfl fun v' _ => e2 v v'
  rw [sum_congr rfl fun v _ => r1 v, sum_congr rfl fun v _ => r2 v, off_sum hG F1,
    off_sum hG F2, hF1, hF2]
  simp [Ival] <;> ring

/-! ## The comparison for one scene -/

section Algebra

theorem core_le {g L a b c x : ℝ} (hg : 1 ≤ g) (hL : L = 0 ∨ 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a + b ≤ 2 * c) (hx : 0 ≤ x) (h1 : x * (g * (g + L - 1)) ≤ g - 2 + (g + L) / g)
    (h2 : L = 0 ∨ x * (g + L - 1) ≤ 1) :
    x / 2 * (g * (g - 1) * a + g * L * (c + c) + L * (L - 1) * b)
      ≤ g⁻¹ * (g * (g - 1) * a + g * L * c) - (g + L) * ((2 * g ^ 2)⁻¹ * (g * (g - 1) * a)) := by
  have hg0 : g ≠ 0 := (lt_of_lt_of_le one_pos hg).ne'
  have id : g⁻¹ * (g * (g - 1) * a + g * L * c) - (g + L) * ((2 * g ^ 2)⁻¹ * (g * (g - 1) * a))
      - x / 2 * (g * (g - 1) * a + g * L * (c + c) + L * (L - 1) * b)
      = a / 2 * ((g - 2 + (g + L) / g) - x * (g * (g + L - 1))) + L * (b / 2 * (1 - x * (g + L - 1)))
        + L * ((c - (a + b) / 2) * (1 - x * g)) := by
    field_simp <;> ring
  have t1 : 0 ≤ a / 2 * ((g - 2 + (g + L) / g) - x * (g * (g + L - 1))) :=
    mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ L * (b / 2 * (1 - x * (g + L - 1))) := by
    rcases hL with h | h
    · simp [h]
    · rcases h2 with h' | h'
      · simp [h']
      · exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have t3 : 0 ≤ L * ((c - (a + b) / 2) * (1 - x * g)) := by
    rcases hL with h | h
    · simp [h]
    · rcases h2 with h' | h'
      · simp [h']
      · have : x * g ≤ x * (g + L - 1) := mul_le_mul_of_nonneg_left (by linarith) hx
        exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

theorem core_pos {g L a b c : ℝ} (hg : 1 ≤ g) (hL : L = 0 ∨ 1 ≤ L) (hV : 2 ≤ g + L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a + b ≤ 2 * c) (hS : 0 < g * (g - 1) * a + g * L * (c + c) + L * (L - 1) * b) :
    0 < g⁻¹ * (g * (g - 1) * a + g * L * c) - (g + L) * ((2 * g ^ 2)⁻¹ * (g * (g - 1) * a)) := by
  have hg0 : 0 < g := by linarith
  have hA : 0 < g - 2 + (g + L) / g := by
    have : g - 2 + (g + L) / g = (g * (g - 1) + L) / g := by field_simp <;> ring
    rw [this]
    refine div_pos ?_ hg0
    rcases hL with h | h
    · nlinarith
    · nlinarith
  have hB : 0 < g + L - 1 := by linarith
  have hx0 : 0 < min ((g - 2 + (g + L) / g) / (g * (g + L - 1))) (1 / (g + L - 1)) :=
    lt_min (div_pos hA (mul_pos hg0 hB)) (div_pos one_pos hB)
  have := core_le hg hL ha hb hc hx0.le ((le_div_iff₀ (mul_pos hg0 hB)).1 (min_le_left _ _))
    (Or.inr ((le_div_iff₀ hB).1 (min_le_right _ _)))
  exact lt_of_lt_of_le (mul_pos (half_pos hx0) hS) this

end Algebra

/-! ## Expectations over a batch -/

section Batch

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {G V N n d : ℕ} {ν : Measure 𝓤} [IsProbabilityMeasure ν]
  {h : Bool → Fin n → 𝓤 → E d}

/-- The mean squared distance of two embeddings of scene `i`, of types `b` and `b'`, with independent nuisances. -/
noncomputable def Phi (ν : Measure 𝓤) (h : Bool → Fin n → 𝓤 → E d) (i : Fin n) (b b' : Bool) : ℝ :=
  Psi ν (fun y => ‖y‖ ^ 2) (h b i) (h b' i)

/-- The invariance term of scene `i`, summed over the views. -/
noncomputable def Iscene (ν : Measure 𝓤) (G V : ℕ) (h : Bool → Fin n → 𝓤 → E d) (i : Fin n) : ℝ :=
  Ival G V (Phi ν h i true true) (Phi ν h i false true)

theorem views_meas (hm : Admissible ν h) (σ : Fin N ↪ Fin n) (m : Fin N × Fin V) :
    Measurable fun u => views G h σ u m :=
  (hm.meas _ _).comp (measurable_pi_apply m)

theorem dist_int (hm : Admissible ν h) (σ : Fin N ↪ Fin n) (k : Fin N) (v v' : Fin V) :
    Integrable (fun u => ‖views G h σ u (k, v) - views G h σ u (k, v')‖ ^ 2) (Measure.pi fun _ => ν) ∧
    ∫ u, ‖views G h σ u (k, v) - views G h σ u (k, v')‖ ^ 2 ∂(Measure.pi fun _ => ν)
      = if v = v' then 0 else Phi ν h (σ k) (ty G v) (ty G v') := by
  by_cases hv : v = v'
  · subst hv; simp
  · have hne : ((k, v) : Fin N × Fin V) ≠ (k, v') := fun e => hv (Prod.mk.inj e).2
    rw [if_neg hv]
    refine ⟨(mp_pair ν hne).integrable_comp_of_integrable (sq_int ν (hm.sq (ty G v) (σ k)) (hm.sq (ty G v') (σ k))), ?_⟩
    exact int_pair ν (φ := fun y : E d => ‖y‖ ^ 2) (by fun_prop) (hm.meas (ty G v) (σ k)) (hm.meas (ty G v') (σ k)) hne

theorem int_scene (hm : Admissible ν h) (hG0 : 0 < G) (hG : G ≤ V) (σ : Fin N ↪ Fin n) (k : Fin N) :
    Integrable (fun u => ∑ v : Fin V, ‖views G h σ u (k, v) - center G (fun v : Fin V => views G h σ u (k, v))‖ ^ 2)
      (Measure.pi fun _ => ν) ∧
    ∫ u, ∑ v : Fin V, ‖views G h σ u (k, v) - center G (fun v : Fin V => views G h σ u (k, v))‖ ^ 2 ∂(Measure.pi fun _ => ν)
      = Iscene ν G V h (σ k) :=
  int_scene_gen (P := Measure.pi fun _ : Fin N × Fin V => ν) hG0 hG (x := fun u v => views G h σ u (k, v))
    (Φ := Phi ν h (σ k)) (fun v v' => (dist_int hm σ k v v').1) fun v v' => (dist_int hm σ k v v').2

theorem int_inv (hm : Admissible ν h) (hG0 : 0 < G) (hG : G ≤ V) (σ : Fin N ↪ Fin n) :
    Integrable (fun u => inv G (views G h σ u)) (Measure.pi fun _ : Fin N × Fin V => ν) ∧
    ∫ u, inv G (views G h σ u) ∂(Measure.pi fun _ : Fin N × Fin V => ν)
      = (∑ k, Iscene ν G V h (σ k)) / (N * V * d) := by
  have e : ∀ u : Fin N × Fin V → 𝓤, inv G (views G h σ u)
      = (∑ k, ∑ v, ‖views G h σ u (k, v) - center G (fun v => views G h σ u (k, v))‖ ^ 2) / (N * V * d) :=
    fun u => by unfold inv; rw [Fintype.sum_prod_type]
  simp_rw [e]
  refine ⟨(integrable_finsetSum _ fun k _ => (int_scene hm hG0 hG σ k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (int_scene hm hG0 hG σ k).1]
  rw [sum_congr rfl fun k _ => (int_scene hm hG0 hG σ k).2]

/-- If two views of scene `i` differ with positive probability, the sum of squared distances is positive. -/
theorem exists_of_not_invariant (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ i, ∃ v v' : Fin V, v ≠ v' ∧ 0 < Phi ν h i (ty G v) (ty G v') := by
  by_contra hcon
  push_neg at hcon
  refine hni fun i => ?_
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro v'
  by_cases hv : v = v'
  · subst hv; exact ae_of_all _ fun _ => rfl
  · have h0 : Phi ν h i (ty G v) (ty G v') = 0 := le_antisymm (hcon i v v' hv) (Phi_nonneg ν _ _)
    have h1 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
      (sq_int ν (hm.sq (ty G v) i) (hm.sq (ty G v') i))).1 h0
    have h2 : ∀ᵐ p ∂(ν.prod ν), h (ty G v) i p.1 = h (ty G v') i p.2 := by
      filter_upwards [h1] with p hp
      have hp' : ‖h (ty G v) i p.1 - h (ty G v') i p.2‖ ^ 2 = 0 := hp
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hp'))
    exact (mp_pair ν hv).quasiMeasurePreserving.ae h2

/-- The sum over pairs of different views of the mean squared distance. -/
noncomputable def Sscene (ν : Measure 𝓤) (G V : ℕ) (h : Bool → Fin n → 𝓤 → E d) (i : Fin n) : ℝ :=
  ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else Phi ν h i (ty G v) (ty G v')

theorem Sscene_eq (hm : Admissible ν h) (hG : G ≤ V) (i : Fin n) :
    Sscene ν G V h i = G * (G - 1) * Phi ν h i true true
      + G * (V - G) * (Phi ν h i false true + Phi ν h i false true)
      + (V - G) * (V - G - 1) * Phi ν h i false false := by
  rw [Sscene, off_sum hG]
  have : Phi ν h i true false = Phi ν h i false true := Phi_symm ν (hm.sq _ _) (hm.sq _ _)
  rw [this]

theorem Sscene_pos {i : Fin n} {v v' : Fin V} (hv : v ≠ v') (hp : 0 < Phi ν h i (ty G v) (ty G v')) :
    0 < Sscene ν G V h i := by
  have h0 : ∀ a a' : Fin V, 0 ≤ if a = a' then 0 else Phi ν h i (ty G a) (ty G a') := fun a a' => by
    split_ifs
    · exact le_rfl
    · exact Phi_nonneg ν _ _
  refine sum_pos' (fun a _ => sum_nonneg fun a' _ => h0 a a') ⟨v, mem_univ _, ?_⟩
  exact sum_pos' (fun a' _ => h0 v a') ⟨v', mem_univ _, by rw [if_neg hv]; exact hp⟩

theorem local_cases (hG : G ≤ V) : ((V : ℝ) - G = 0) ∨ (1 ≤ (V : ℝ) - G) := by
  rcases hG.eq_or_lt with e | e
  · left; rw [e]; ring
  · right
    have : (G : ℝ) + 1 ≤ V := by exact_mod_cast e
    linarith

theorem Iscene_ge (hm : Admissible ν h) (hG0 : 0 < G) (hG : G ≤ V) {x : ℝ} (hx : 0 ≤ x)
    (h1 : x * (G * (V - 1)) ≤ G - 2 + V / G) (h2 : G = V ∨ x * (V - 1) ≤ 1) (i : Fin n) :
    x / 2 * Sscene ν G V h i ≤ Iscene ν G V h i := by
  have hgv : (G : ℝ) + ((V : ℝ) - G) = V := by ring
  have hc := core_le (g := G) (L := V - G) (x := x) (by exact_mod_cast hG0) (local_cases hG)
    (Phi_nonneg ν (h true i) (h true i)) (Phi_nonneg ν (h false i) (h false i))
    (c := Phi ν h i false true)
    (by have := Phi_two ν (hm.sq false i) (hm.sq true i); unfold Phi; linarith) hx
    (by rw [hgv]; exact h1) (by
      rcases h2 with e | e
      · left; rw [e]; ring
      · right; rw [hgv]; exact e)
  rw [hgv] at hc
  rw [Sscene_eq hm hG, Iscene, Ival]
  exact hc

theorem Iscene_pos (hm : Admissible ν h) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) {i : Fin n}
    (hS : 0 < Sscene ν G V h i) : 0 < Iscene ν G V h i := by
  rw [Sscene_eq hm hG] at hS
  have hgv : (G : ℝ) + ((V : ℝ) - G) = V := by ring
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hc := core_pos (g := G) (L := V - G) (by exact_mod_cast hG0) (local_cases hG) (by linarith)
    (Phi_nonneg ν (h true i) (h true i)) (Phi_nonneg ν (h false i) (h false i))
    (c := Phi ν h i false true)
    (by have := Phi_two ν (hm.sq false i) (hm.sq true i); unfold Phi; linarith)
    hS
  rw [hgv] at hc
  rw [Iscene, Ival]
  exact hc

theorem Iscene_nonneg (hm : Admissible ν h) (hG0 : 0 < G) (hG : G ≤ V) (i : Fin n) : 0 ≤ Iscene ν G V h i := by
  have hg : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hgv : (G : ℝ) ≤ V := by exact_mod_cast hG
  have := Iscene_ge hm hG0 hG le_rfl (x := 0) (by
    have : (G : ℝ) - 2 + V / G = (G * (G - 1) + (V - G)) / G := by field_simp <;> ring
    rw [this, zero_mul]
    exact div_nonneg (by nlinarith) (by linarith)) (Or.inr (by simp)) i
  simpa using this

/-! ## The frozen draw -/

theorem const_admissible (x : Fin n → E d) : Admissible ν fun _ i _ => x i :=
  ⟨fun _ _ => measurable_const, fun _ _ => memLp_const _⟩

omit [IsProbabilityMeasure ν] in
theorem const_invariant (x : Fin n → E d) : Invariant ν G V fun _ i _ => x i :=
  fun _ => ae_of_all _ fun _ _ _ => rfl

theorem loss_const (hG0 : 0 < G) (hG : G ≤ V) (lam : ℝ) (pen : (Fin N × Fin V → E d) → ℝ) (x : Fin n → E d) :
    loss ν G lam pen (fun _ i _ => x i)
      = (∑ σ : Fin N ↪ Fin n, lam * pen fun m => x (σ m.1)) / Fintype.card (Fin N ↪ Fin n) := by
  have hc : ∀ y : E d, center G (fun _ : Fin V => y) = y := fun y => by
    unfold center
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_glob hG, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hi : ∀ σ : Fin N ↪ Fin n, inv G (V := V) (fun m : Fin N × Fin V => x (σ m.1)) = 0 := fun σ => by
    unfold inv
    simp [hc]
  unfold loss
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  have : ∀ u : Fin N × Fin V → 𝓤, inv G (views G (fun _ i _ => x i) σ u)
      + lam * pen (views G (fun _ i _ => x i) σ u) = lam * pen fun m => x (σ m.1) := fun u => by
    change inv G (V := V) (fun m : Fin N × Fin V => x (σ m.1)) + _ = _
    rw [hi, zero_add]
    rfl
  simp_rw [this]
  simp

/-- Some draw is at most the mean. -/
theorem exists_draw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hG0 : 0 < G)
    (hG : G ≤ V) (hN : N ≤ n) {lam : ℝ} {pen : (Fin N × Fin V → E d) → ℝ} (X : Ω → Fin n → E d)
    (hint : ∀ σ : Fin N ↪ Fin n, Integrable (fun ω => pen fun m => X ω (σ m.1)) P)
    (hlt : ∑ σ : Fin N ↪ Fin n, lam * ∫ ω, pen (fun m => X ω (σ m.1)) ∂P
      < ∑ σ : Fin N ↪ Fin n, ∫ u, (inv G (views G h σ u) + lam * pen (views G h σ u)) ∂(Measure.pi fun _ => ν)) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧ loss ν G lam pen h' < loss ν G lam pen h := by
  have hi : Integrable (fun ω => ∑ σ : Fin N ↪ Fin n, lam * pen fun m => X ω (σ m.1)) P :=
    integrable_finsetSum _ fun σ _ => (hint σ).const_mul lam
  obtain ⟨ω, hω⟩ := exists_le_integral hi
  rw [integral_finsetSum _ fun σ _ => (hint σ).const_mul lam] at hω
  simp_rw [integral_const_mul] at hω
  refine ⟨fun _ i _ => X ω i, const_admissible _, const_invariant _, ?_⟩
  rw [loss_const hG0 hG]
  have : Nonempty (Fin N ↪ Fin n) := ⟨Fin.castLEEmb hN⟩
  have hcard : (0 : ℝ) < Fintype.card (Fin N ↪ Fin n) := by exact_mod_cast Fintype.card_pos
  exact div_lt_div_of_pos_right (hω.trans_lt hlt) hcard

theorem exists_batch (hN0 : 0 < N) (hN : N ≤ n) (i : Fin n) : ∃ σ : Fin N ↪ Fin n, ∃ k, σ k = i :=
  ⟨(Fin.castLEEmb hN).trans (Equiv.swap (Fin.castLEEmb hN ⟨0, hN0⟩) i).toEmbedding, ⟨0, hN0⟩, by simp⟩

/-- **Theorem 1, finite data, general penalty.** One function `F` of the `N` embeddings of a view, the same for all
views: every encoder that is not invariant has a larger loss than some invariant one, for every weight `lam > 0`. -/
theorem one_test_per_view (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d)
    {lam : ℝ} (hlam : 0 < lam) (F : (Fin N → E d) → ℝ) (hm : Admissible ν h)
    (hF : ∀ (v : Fin V) (σ : Fin N ↪ Fin n),
      Integrable (fun u : Fin N → 𝓤 => F fun k => h (ty G v) (σ k) (u k)) (Measure.pi fun _ => ν))
    (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (perView (V := V) F) h' < loss ν G lam (perView (V := V) F) h := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  let R : Fin V → (Fin N ↪ Fin n) → ℝ := fun v σ =>
    ∫ u : Fin N → 𝓤, F (fun k => h (ty G v) (σ k) (u k)) ∂(Measure.pi fun _ => ν)
  obtain ⟨w, -, hw⟩ := exists_min_image univ (fun v => ∑ σ, R v σ) univ_nonempty
  have hinj : ∀ v : Fin V, Function.Injective fun k : Fin N => (k, v) := fun v a b e => (Prod.mk.inj e).1
  have p1 : ∀ (σ : Fin N ↪ Fin n) (v : Fin V),
      Integrable (fun u : Fin N × Fin V → 𝓤 => F fun k => views G h σ u (k, v)) (Measure.pi fun _ => ν) :=
    fun σ v => (mp_precomp ν (hinj v)).integrable_comp_of_integrable (hF v σ)
  have p2 : ∀ (σ : Fin N ↪ Fin n) (v : Fin V),
      ∫ u : Fin N × Fin V → 𝓤, F (fun k => views G h σ u (k, v)) ∂(Measure.pi fun _ => ν) = R v σ :=
    fun σ v => mp_int (mp_precomp ν (hinj v)) (φ := fun u : Fin N → 𝓤 => F fun k => h (ty G v) (σ k) (u k))
      (hF v σ).aestronglyMeasurable
  have q1 : ∀ σ : Fin N ↪ Fin n, Integrable (fun u => perView F (views G h σ u)) (Measure.pi fun _ => ν) :=
    fun σ => (integrable_finsetSum _ fun v _ => p1 σ v).div_const _
  have q2 : ∀ σ : Fin N ↪ Fin n,
      ∫ u, perView F (views G h σ u) ∂(Measure.pi fun _ => ν) = (∑ v, R v σ) / V := fun σ => by
    unfold perView
    rw [integral_div, integral_finsetSum _ fun v _ => p1 σ v, sum_congr rfl fun v _ => p2 σ v]
  have c1 : ∀ x : Fin N → E d, perView F (fun m : Fin N × Fin V => x m.1) = F x := fun x => by
    change (∑ _v : Fin V, F x) / (V : ℝ) = F x
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hV0.ne']
  refine exists_draw (P := Measure.pi fun _ : Fin n => ν) hG0 hG hN (fun ω i => h (ty G w) i (ω i)) (fun σ => ?_) ?_
  · have e : (fun ω : Fin n → 𝓤 => perView F fun m : Fin N × Fin V => h (ty G w) (σ m.1) (ω (σ m.1)))
        = fun ω => F fun k => h (ty G w) (σ k) (ω (σ k)) := funext fun ω => c1 fun k => h (ty G w) (σ k) (ω (σ k))
    change Integrable (fun ω : Fin n → 𝓤 => perView F fun m : Fin N × Fin V => h (ty G w) (σ m.1) (ω (σ m.1))) _
    rw [e]
    exact (mp_precomp ν σ.injective).integrable_comp_of_integrable (hF w σ)
  · have d1 : ∀ σ : Fin N ↪ Fin n, ∫ ω : Fin n → 𝓤, perView F (fun m : Fin N × Fin V =>
        h (ty G w) (σ m.1) (ω (σ m.1))) ∂(Measure.pi fun _ => ν) = R w σ := fun σ => by
      refine (integral_congr_ae (ae_of_all _ fun ω : Fin n → 𝓤 => c1 fun k => h (ty G w) (σ k) (ω (σ k)))).trans ?_
      exact mp_int (mp_precomp ν σ.injective) (φ := fun u : Fin N → 𝓤 => F fun k => h (ty G w) (σ k) (u k))
        (hF w σ).aestronglyMeasurable
    have d2 : ∀ σ : Fin N ↪ Fin n, ∫ u, (inv G (views G h σ u) + lam * perView F (views G h σ u))
        ∂(Measure.pi fun _ => ν) = (∑ k, Iscene ν G V h (σ k)) / (N * V * d) + lam * ((∑ v, R v σ) / V) :=
      fun σ => by
        rw [integral_add (int_inv hm hG0 hG σ).1 ((q1 σ).const_mul lam), (int_inv hm hG0 hG σ).2,
          integral_const_mul, q2]
    have L1 : ∑ σ : Fin N ↪ Fin n, lam * ∫ ω : Fin n → 𝓤, perView F (fun m : Fin N × Fin V =>
        h (ty G w) (σ m.1) (ω (σ m.1))) ∂(Measure.pi fun _ => ν) = lam * ∑ σ, R w σ := by
      rw [mul_sum]
      exact sum_congr rfl fun σ _ => by rw [d1 σ]
    have L2 : ∑ σ, lam * ((∑ v, R v σ) / V) = lam * ((∑ v, ∑ σ, R v σ) / V) := by
      rw [← mul_sum, ← sum_div, sum_comm]
    refine lt_of_eq_of_lt L1 ?_
    rw [sum_congr rfl fun σ _ => d2 σ, sum_add_distrib, L2]
    have m1 : ∑ σ, R w σ ≤ (∑ v, ∑ σ, R v σ) / V := by
      rw [le_div_iff₀ hV0]
      calc (∑ σ, R w σ) * V = ∑ _v : Fin V, ∑ σ, R w σ := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => hw v (mem_univ v)
    have m2 : 0 < ∑ σ : Fin N ↪ Fin n, (∑ k, Iscene ν G V h (σ k)) / (N * V * d) := by
      obtain ⟨i, v, v', hv, hp⟩ := exists_of_not_invariant hm hni
      obtain ⟨σ, k, hk⟩ := exists_batch hN0 hN i
      have hden : (0 : ℝ) < N * V * d := by positivity
      refine sum_pos' (fun σ _ => div_nonneg (sum_nonneg fun k _ => Iscene_nonneg hm hG0 hG _) hden.le)
        ⟨σ, mem_univ _, div_pos ?_ hden⟩
      refine sum_pos' (fun k _ => Iscene_nonneg hm hG0 hG _) ⟨k, mem_univ _, ?_⟩
      rw [hk]
      exact Iscene_pos hm hG0 hG hV (Sscene_pos hv hp)
    have := mul_le_mul_of_nonneg_left m1 hlam.le
    linarith

/-- **Theorem 1, finite data.** One normality test per view: for every `lam > 0`, every encoder that is not invariant
has a larger loss than some invariant one. -/
theorem one_test_per_view_sigreg {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V)
    (hV : 2 ≤ V) (hd : 0 < d) (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h' < loss ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h := by
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  refine one_test_per_view hN0 hN hG0 hG hV hd hlam _ hm (fun v σ => ?_) hni
  simp_rw [test_eq]
  exact (int_quad (kc_cont ϑ t w) (kc_cont ϑ t _) (kc_bdd ϑ t w) (kc_bdd ϑ t _) _ _
    (z := fun (u : Fin N → 𝓤) k => h (ty G v) (σ k) (u k))
    fun k => (hm.meas _ _).comp (measurable_pi_apply k)).1

/-! ## One test on all views -/

/-- The law of a uniform view together with an independent nuisance. -/
noncomputable def mix (V : ℕ) (ν : Measure 𝓤) : Measure (Fin V × 𝓤) := (uniformOn (Set.univ : Set (Fin V))).prod ν

theorem unif_int (V : ℕ) (f : Fin V → ℝ) : ∫ a, f a ∂(uniformOn (Set.univ : Set (Fin V))) = (∑ a, f a) / V := by
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · rw [Measure.eq_zero_of_isEmpty (uniformOn (Set.univ : Set (Fin 0)))]; simp
  have : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  rw [integral_fintype .of_finite, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, smul_eq_mul]
  simp [div_eq_inv_mul]

theorem mix_prob (hV : 0 < V) : IsProbabilityMeasure (mix V ν) := by
  have : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  unfold mix
  infer_instance

theorem mix_int (hV : 0 < V) {φ : Fin V × 𝓤 → ℝ} (hφ : Integrable φ (mix V ν)) :
    ∫ p, φ p ∂(mix V ν) = (∑ a, ∫ u, φ (a, u) ∂ν) / V := by
  have : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  unfold mix at hφ ⊢
  rw [integral_prod _ hφ, unif_int]

theorem mix_pair (hV : 0 < V) {K : E d → ℝ} (hK : Continuous K) {B : ℝ} (hB : ∀ y, |K y| ≤ B)
    {f g : Fin V → 𝓤 → E d} (hf : ∀ a, Measurable (f a)) (hg : ∀ a, Measurable (g a)) :
    Psi (mix V ν) K (fun p => f p.1 p.2) (fun p => g p.1 p.2) = (∑ a, (∑ a', Psi ν K (f a) (g a')) / V) / V := by
  have := mix_prob (ν := ν) hV
  have mf : Measurable fun p : Fin V × 𝓤 => f p.1 p.2 := measurable_from_prod_countable_right hf
  have mg : Measurable fun p : Fin V × 𝓤 => g p.1 p.2 := measurable_from_prod_countable_right hg
  have hi : Integrable (fun q : (Fin V × 𝓤) × (Fin V × 𝓤) => K (f q.1.1 q.1.2 - g q.2.1 q.2.2))
      ((mix V ν).prod (mix V ν)) :=
    bdd_int hK hB ((mf.comp measurable_fst).sub (mg.comp measurable_snd))
  have hj : ∀ a a', Integrable (fun p : 𝓤 × 𝓤 => K (f a p.1 - g a' p.2)) (ν.prod ν) := fun a a' =>
    bdd_int hK hB (((hf a).comp measurable_fst).sub ((hg a').comp measurable_snd))
  have hj' : ∀ a a', Integrable (fun u => ∫ u', K (f a u - g a' u') ∂ν) ν := fun a a' => (hj a a').integral_prod_left
  unfold Psi
  rw [integral_prod _ hi, mix_int hV hi.integral_prod_left]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ u, ∫ q : Fin V × 𝓤, K (f a u - g q.1 q.2) ∂(mix V ν) = (∑ a', ∫ u', K (f a u - g a' u') ∂ν) / V :=
    fun u => mix_int hV (bdd_int hK hB (measurable_const.sub mg))
  simp only [e]
  rw [integral_div, integral_finsetSum _ fun a' _ => hj' a a']
  congr 1
  exact sum_congr rfl fun a' _ => (integral_prod _ (hj a a')).symm

/-- The mean penalty after the frozen draw exceeds the mean penalty of the encoder by the pairs of different views of
one scene only. -/
theorem frozen_quad (hV : 0 < V) (hm : Admissible ν h) {K ℓ : E d → ℝ} (hK : Continuous K) (hℓ : Continuous ℓ)
    {B B' : ℝ} (hB : ∀ y, |K y| ≤ B) (hB' : ∀ y, |ℓ y| ≤ B') (m c : ℝ) (σ : Fin N ↪ Fin n) :
    ∫ ω : Fin n → Fin V × 𝓤, quad K ℓ m c (fun a : Fin N × Fin V =>
        h (ty G (ω (σ a.1)).1) (σ a.1) (ω (σ a.1)).2) ∂(Measure.pi fun _ => mix V ν)
      = ∫ u, quad K ℓ m c (views G h σ u) ∂(Measure.pi fun _ : Fin N × Fin V => ν)
        + (∑ k, ∑ v : Fin V, ∑ v' : Fin V,
            if v = v' then 0 else K 0 - Psi ν K (h (ty G v) (σ k)) (h (ty G v') (σ k))) / m := by
  have := mix_prob (ν := ν) hV
  have hV' : (V : ℝ) ≠ 0 := by positivity
  have mf : ∀ i, Measurable fun p : Fin V × 𝓤 => h (ty G p.1) i p.2 := fun i =>
    measurable_from_prod_countable_right fun a => hm.meas (ty G a) i
  rw [(int_quad (P := Measure.pi fun _ : Fin n => mix V ν) hK hℓ hB hB' m c
      (z := fun (ω : Fin n → Fin V × 𝓤) (a : Fin N × Fin V) => h (ty G (ω (σ a.1)).1) (σ a.1) (ω (σ a.1)).2)
      fun a => (mf (σ a.1)).comp (measurable_pi_apply (σ a.1))).2,
    (int_quad (P := Measure.pi fun _ : Fin N × Fin V => ν) hK hℓ hB hB' m c (z := views G h σ)
      fun a => views_meas hm σ a).2]
  have e1 : ∀ a b : Fin N × Fin V, ∫ ω : Fin n → Fin V × 𝓤, K (h (ty G (ω (σ a.1)).1) (σ a.1) (ω (σ a.1)).2
      - h (ty G (ω (σ b.1)).1) (σ b.1) (ω (σ b.1)).2) ∂(Measure.pi fun _ => mix V ν)
      = if a.1 = b.1 then K 0 else
        (∑ v : Fin V, (∑ v' : Fin V, Psi ν K (h (ty G v) (σ a.1)) (h (ty G v') (σ b.1))) / V) / V := by
    intro a b
    by_cases hab : a.1 = b.1
    · rw [if_pos hab, hab]; simp
    · rw [if_neg hab, ← mix_pair hV hK hB (fun v => hm.meas (ty G v) (σ a.1)) fun v => hm.meas (ty G v) (σ b.1)]
      exact int_pair (mix V ν) (a := σ a.1) (b := σ b.1) hK (mf (σ a.1)) (mf (σ b.1)) fun e => hab (σ.injective e)
  have e2 : ∀ a b : Fin N × Fin V, ∫ u, K (views G h σ u a - views G h σ u b) ∂(Measure.pi fun _ => ν)
      = if a = b then K 0 else Psi ν K (h (ty G a.2) (σ a.1)) (h (ty G b.2) (σ b.1)) := by
    intro a b
    by_cases hab : a = b
    · rw [if_pos hab, hab]; simp
    · rw [if_neg hab]
      exact int_pair ν hK (hm.meas (ty G a.2) (σ a.1)) (hm.meas (ty G b.2) (σ b.1)) hab
  have l1 : ∀ a : Fin N × Fin V, ∫ ω : Fin n → Fin V × 𝓤, ℓ (h (ty G (ω (σ a.1)).1) (σ a.1) (ω (σ a.1)).2)
      ∂(Measure.pi fun _ => mix V ν) = (∑ v : Fin V, ∫ u, ℓ (h (ty G v) (σ a.1) u) ∂ν) / V := by
    intro a
    rw [← mix_int hV (bdd_int hℓ hB' (mf (σ a.1)))]
    exact int_one (mix V ν) hℓ (mf (σ a.1)) (σ a.1)
  have l2 : ∀ a : Fin N × Fin V, ∫ u, ℓ (views G h σ u a) ∂(Measure.pi fun _ => ν)
      = ∫ u, ℓ (h (ty G a.2) (σ a.1) u) ∂ν := fun a => int_one ν hℓ (hm.meas (ty G a.2) (σ a.1)) a
  have l3 : ∑ a : Fin N × Fin V, (∑ v : Fin V, ∫ u, ℓ (h (ty G v) (σ a.1) u) ∂ν) / V
      = ∑ a : Fin N × Fin V, ∫ u, ℓ (h (ty G a.2) (σ a.1) u) ∂ν := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hV'
  have g := gap_blocks hV σ (K 0) fun v i v' i' => Psi ν K (h (ty G v) i) (h (ty G v') i')
  simp only [e1, e2, l1, l2, l3]
  rw [g, add_div]
  ring

/-- **Theorem 2, finite data, both conditions separately.** -/
theorem one_test_all_views_aux {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V)
    (hV : 2 ≤ V) (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : lam * curv t w * (G * (V - 1)) ≤ G - 2 + V / G) (h2 : G = V ∨ lam * curv t w * (V - 1) ≤ 1)
    (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h' < loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  have := hϑ.prob
  have hVp : 0 < V := by omega
  have := mix_prob (ν := ν) hVp
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hVp⟩)⟩
  have hC : 0 ≤ curv t w := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hKc := kc_cont ϑ t w
  have hKb := kc_bdd ϑ t w
  have hLc := kc_cont ϑ t fun j => w j * gauss (t j)
  have hLb := kc_bdd ϑ t fun j => w j * gauss (t j)
  have mf : ∀ i, Measurable fun p : Fin V × 𝓤 => h (ty G p.1) i p.2 := fun i =>
    measurable_from_prod_countable_right fun a => hm.meas (ty G a) i
  have hcard : ((Fintype.card (Fin N × Fin V) : ℕ) : ℝ) = N * V := by simp
  have hNV : (0 : ℝ) < N * V := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  let J : Fin n → ℝ := fun i => ∑ v : Fin V, ∑ v' : Fin V,
    if v = v' then 0 else kc ϑ t w 0 - Psi ν (kc ϑ t w) (h (ty G v) i) (h (ty G v') i)
  have hJ : ∀ i, J i ≤ curv t w / (2 * d) * Sscene ν G V h i := fun i => by
    simp only [J, Sscene, mul_sum]
    refine sum_le_sum fun v _ => sum_le_sum fun v' _ => ?_
    split_ifs
    · simp
    · exact gap_le ν hKc hKb (kc_le hϑ hd t hw) (hm.sq _ _) (hm.sq _ _) (hm.meas _ _) (hm.meas _ _)
  have hJ' : 0 < curv t w → ∀ i, ∀ v v' : Fin V, v ≠ v' → 0 < Phi ν h i (ty G v) (ty G v') →
      J i < curv t w / (2 * d) * Sscene ν G V h i := fun hCp i v v' hv hp => by
    have hle : ∀ a a' : Fin V, (if a = a' then 0 else kc ϑ t w 0 - Psi ν (kc ϑ t w) (h (ty G a) i) (h (ty G a') i))
        ≤ curv t w / (2 * d) * if a = a' then 0 else Phi ν h i (ty G a) (ty G a') := fun a a' => by
      split_ifs
      · simp
      · exact gap_le ν hKc hKb (kc_le hϑ hd t hw) (hm.sq _ _) (hm.sq _ _) (hm.meas _ _) (hm.meas _ _)
    simp only [J, Sscene, mul_sum]
    refine sum_lt_sum (fun a _ => sum_le_sum fun a' _ => hle a a') ⟨v, mem_univ _, ?_⟩
    refine sum_lt_sum (fun a' _ => hle v a') ⟨v', mem_univ _, ?_⟩
    rw [if_neg hv, if_neg hv]
    exact gap_lt ν hKc hKb (kc_le hϑ hd t hw) (kc_lt hϑ hd hw hCp) (hm.sq _ _) (hm.sq _ _) (hm.meas _ _)
      (hm.meas _ _) hp
  have hx : 0 ≤ lam * curv t w := mul_nonneg hlam hC
  have hI := Iscene_ge hm hG0 hG hx h1 h2
  have key : ∀ S : ℝ, lam * (curv t w / (2 * d) * S) = lam * curv t w / 2 * S / d := fun S => by
    field_simp <;> ring
  -- the change of the loss for one scene
  have q0 : ∀ i, lam * J i ≤ Iscene ν G V h i / d := fun i => by
    refine (mul_le_mul_of_nonneg_left (hJ i) hlam).trans ?_
    rw [key]
    exact div_le_div_of_nonneg_right (hI i) hd'.le
  have q1 : ∀ i, ∀ v v' : Fin V, v ≠ v' → 0 < Phi ν h i (ty G v) (ty G v') →
      lam * J i < Iscene ν G V h i / d := fun i v v' hv hp => by
    rcases hx.eq_or_lt with h0 | h0
    · refine (mul_le_mul_of_nonneg_left (hJ i) hlam).trans_lt ?_
      rw [key, ← h0]
      simp only [zero_div, zero_mul]
      exact div_pos (Iscene_pos hm hG0 hG hV (Sscene_pos hv hp)) hd'
    · have hl : 0 < lam := hlam.lt_of_ne fun e => by simp [← e] at h0
      have hCp : 0 < curv t w := hC.lt_of_ne fun e => by simp [← e] at h0
      refine (mul_lt_mul_of_pos_left (hJ' hCp i v v' hv hp) hl).trans_le ?_
      rw [key]
      exact div_le_div_of_nonneg_right (hI i) hd'.le
  have hz : ∀ σ : Fin N ↪ Fin n, Integrable (fun ω : Fin n → Fin V × 𝓤 =>
      test (M := Fin N × Fin V) ϑ t w fun m => h (ty G (ω (σ m.1)).1) (σ m.1) (ω (σ m.1)).2)
        (Measure.pi fun _ => mix V ν) := fun σ => by
    simp_rw [test_eq]
    exact (int_quad hKc hLc hKb hLb _ _
      (z := fun (ω : Fin n → Fin V × 𝓤) (a : Fin N × Fin V) => h (ty G (ω (σ a.1)).1) (σ a.1) (ω (σ a.1)).2)
      fun a => (mf (σ a.1)).comp (measurable_pi_apply (σ a.1))).1
  refine exists_draw (P := Measure.pi fun _ : Fin n => mix V ν) hG0 hG hN
    (fun ω i => h (ty G (ω i).1) i (ω i).2) hz ?_
  have hu : ∀ σ : Fin N ↪ Fin n, Integrable (fun u => test ϑ t w (views G h σ u))
      (Measure.pi fun _ : Fin N × Fin V => ν) := fun σ => by
    simp_rw [test_eq]
    exact (int_quad hKc hLc hKb hLb _ _ (z := views G h σ) fun a => views_meas hm σ a).1
  have hσ : ∀ σ : Fin N ↪ Fin n,
      ∫ u, (inv G (views G h σ u) + lam * test ϑ t w (views G h σ u)) ∂(Measure.pi fun _ : Fin N × Fin V => ν)
        - lam * ∫ ω : Fin n → Fin V × 𝓤, test (M := Fin N × Fin V) ϑ t w
            (fun m => h (ty G (ω (σ m.1)).1) (σ m.1) (ω (σ m.1)).2) ∂(Measure.pi fun _ => mix V ν)
      = (∑ k, (Iscene ν G V h (σ k) / d - lam * J (σ k))) / (N * V) := fun σ => by
    rw [integral_add (int_inv hm hG0 hG σ).1 ((hu σ).const_mul lam), (int_inv hm hG0 hG σ).2, integral_const_mul]
    simp_rw [test_eq]
    rw [frozen_quad hVp hm hKc hLc hKb hLb _ _ σ, hcard, sum_sub_distrib, ← sum_div, ← mul_sum]
    have alg : ∀ A Q Jt : ℝ, A / (N * V * d) + lam * Q - lam * (Q + Jt / (N * V)) = (A / d - lam * Jt) / (N * V) := by
      intro A Q Jt
      field_simp <;> ring
    exact alg _ _ _
  beta_reduce
  refine sum_lt_sum (fun σ _ => ?_) ?_
  · have : 0 ≤ (∑ k, (Iscene ν G V h (σ k) / d - lam * J (σ k))) / (N * V) :=
      div_nonneg (sum_nonneg fun k _ => sub_nonneg.2 (q0 _)) hNV.le
    rw [← hσ σ] at this
    linarith
  · obtain ⟨i, v, v', hv, hp⟩ := exists_of_not_invariant hm hni
    obtain ⟨σ, k, hk⟩ := exists_batch hN0 hN i
    refine ⟨σ, mem_univ _, ?_⟩
    have : 0 < (∑ k, (Iscene ν G V h (σ k) / d - lam * J (σ k))) / (N * V) :=
      div_pos (sum_pos' (fun k _ => sub_nonneg.2 (q0 _))
        ⟨k, mem_univ _, by rw [hk]; exact sub_pos.2 (q1 i v v' hv hp)⟩) hNV
    rw [← hσ σ] at this
    linarith

/-- **Theorem 2, finite data, general condition.** One normality test on all views: if
`lam * C ≤ min ((G - 2 + V/G) / (G (V - 1))) (1 / (V - 1))`, every encoder that is not invariant has a larger loss than
some invariant one. -/
theorem one_test_all_views {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V)
    (hV : 2 ≤ V) (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)))
    (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h' < loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  have hg : (0 : ℝ) < G := by exact_mod_cast hG0
  exact one_test_all_views_aux hN0 hN hG0 hG hV hd hϑ t hw hlam
    ((le_div_iff₀ (mul_pos hg hV1)).1 (hcond.trans (min_le_left _ _)))
    (Or.inr ((le_div_iff₀ hV1).1 (hcond.trans (min_le_right _ _)))) hm hni

/-- **Theorem 2, at most half of the views global:** `lam * C ≤ 1 / (V - 1)` is enough. -/
theorem one_test_all_views_half {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : 2 * G ≤ V)
    (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / ((V : ℝ) - 1))
    (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h' < loss ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  have hg : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hgv : 2 * (G : ℝ) ≤ V := by exact_mod_cast hG
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  have h2 := (le_div_iff₀ hV1).1 hcond
  refine one_test_all_views_aux hN0 hN hG0 (by omega) (by omega) hd hϑ t hw hlam ?_ (Or.inr h2) hm hni
  have : 2 ≤ (V : ℝ) / G := (le_div_iff₀ (by linarith)).2 hgv
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ G by linarith)
  linarith

/-- **Theorem 2, only global views:** `lam * C ≤ 1 / G` is enough. -/
theorem one_test_all_views_global {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hV : 2 ≤ V)
    (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / (V : ℝ))
    (hm : Admissible ν h) (hni : ¬ Invariant ν V V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν V V h' ∧
      loss ν V lam (test (M := Fin N × Fin V) ϑ t w) h' < loss ν V lam (test (M := Fin N × Fin V) ϑ t w) h := by
  have hv : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV0 : (0 : ℝ) < V := by linarith
  refine one_test_all_views_aux hN0 hN (by omega) le_rfl hV hd hϑ t hw hlam ?_ (Or.inl rfl) hm hni
  have := (le_div_iff₀ hV0).1 hcond
  rw [div_self hV0.ne']
  have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ V - 1 by linarith)
  linarith

end Batch

end SigregWeight
