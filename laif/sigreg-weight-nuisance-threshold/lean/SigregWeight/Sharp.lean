import SigregWeight.Radial

/-!
# Theorem 3: the threshold is sharp for laws without atoms in dimension at least two

* `test_fun`, `Psi_dir`: the mean test of an encoder that depends on the scene only.
* `fun_ge`: it is at least `Fq A`, where `A j` is the mean of the characteristic function of the sphere at the length of
  the embedding; `radial_eq`: with equality for a law that is invariant under rotations.
* `exists_star`, `shell`: laws with an almost minimal value have mass at finite positive radii.
* `pert`: the views of one type are rotated by a small angle of random sign; `pert_loss` is the change of the loss.
* `sharpness`: Theorem 3.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace SigregWeight

/-! ## Encoders that depend on the scene only -/

section Fun

variable {𝓢 : Type*} [MeasurableSpace 𝓢] {ρ : Measure 𝓢} [IsProbabilityMeasure ρ] {N V d : ℕ} {ι : Type*} [Fintype ι]
  {e : E d}

theorem test_fun (hN0 : 0 < N) (hV : 0 < V) (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) {φ : 𝓢 → E d}
    (hφ : Measurable φ) :
    ∫ s : Fin N → 𝓢, test ϑ t w (fun m : Fin N × Fin V => φ (s m.1)) ∂(Measure.pi fun _ => ρ)
      = V * ∑ j, w j + (N * V - V) * Psi ρ (kc ϑ t w) φ φ
        - 2 * (N * V) * ∫ s, kc ϑ t (fun j => w j * gauss (t j)) (φ s) ∂ρ + N * V * ∑ j, w j * gauss (t j) ^ 2 := by
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hV⟩)⟩
  have hq := int_quad (P := Measure.pi fun _ : Fin N => ρ) (kc_cont ϑ t w) (kc_cont ϑ t fun j => w j * gauss (t j))
    (kc_bdd ϑ t w) (kc_bdd ϑ t fun j => w j * gauss (t j)) (Fintype.card (Fin N × Fin V))
    (Fintype.card (Fin N × Fin V) * ∑ j, w j * gauss (t j) ^ 2)
    (z := fun (s : Fin N → 𝓢) (m : Fin N × Fin V) => φ (s m.1)) fun m => hφ.comp (measurable_pi_apply m.1)
  simp_rw [test_eq]
  rw [hq.2]
  have e1 : ∀ m m' : Fin N × Fin V, ∫ s : Fin N → 𝓢, kc ϑ t w (φ (s m.1) - φ (s m'.1)) ∂(Measure.pi fun _ => ρ)
      = if m = m' then ∑ j, w j else if m.1 = m'.1 then (fun _ _ : Bool => ∑ j, w j) (ty 0 m.2) (ty 0 m'.2)
          else Psi ρ (kc ϑ t w) φ φ := by
    intro m m'
    by_cases h : m.1 = m'.1
    · rw [h, if_pos rfl, ite_self]; simp [kc]
    · rw [if_neg fun e => h (congrArg Prod.fst e), if_neg h]
      exact int_pair ρ (kc_cont ϑ t w) hφ hφ h
  have e2 : ∀ m : Fin N × Fin V, ∫ s : Fin N → 𝓢, kc ϑ t (fun j => w j * gauss (t j)) (φ (s m.1))
      ∂(Measure.pi fun _ => ρ) = ∫ s, kc ϑ t (fun j => w j * gauss (t j)) (φ s) ∂ρ := fun m =>
    int_one ρ (kc_cont ϑ t _) hφ m.1
  simp only [e1, e2]
  rw [block_sum (G := 0) (Nat.zero_le V) (∑ j, w j) (Psi ρ (kc ϑ t w) φ φ) fun _ _ => ∑ j, w j]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hV' : (V : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_zero]
  field_simp <;> ring

/-- The mean kernel of two independent scenes is a mean of squares over the directions. -/
theorem Psi_dir (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ] (t w : ι → ℝ) {φ : 𝓢 → E d} (hφ : Measurable φ) :
    Psi ρ (kc ϑ t w) φ φ = ∫ θ, ∑ j, w j * ((∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2
      + (∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2) ∂ϑ := by
  unfold Psi kc
  have hj : Integrable (Function.uncurry fun (p : 𝓢 × 𝓢) (θ : E d) =>
      ∑ j, w j * Real.cos (t j * inner ℝ θ (φ p.1 - φ p.2))) ((ρ.prod ρ).prod ϑ) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (∑ j, |w j|)
      (ae_of_all _ fun p => sum_cos_le t w p.2 (φ p.1.1 - φ p.1.2))
    unfold Function.uncurry
    fun_prop
  rw [integral_integral_swap hj]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have mc : ∀ j, Integrable (fun s => Real.cos (t j * inner ℝ θ (φ s))) ρ := fun j =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have ms : ∀ j, Integrable (fun s => Real.sin (t j * inner ℝ θ (φ s))) ρ := fun j =>
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun _ => Real.abs_sin_le_one _)
  have h1 : ∀ j, Integrable (fun p : 𝓢 × 𝓢 => Real.cos (t j * inner ℝ θ (φ p.1)) * Real.cos (t j * inner ℝ θ (φ p.2)))
      (ρ.prod ρ) := fun j => (mc j).mul_prod (mc j)
  have h2 : ∀ j, Integrable (fun p : 𝓢 × 𝓢 => Real.sin (t j * inner ℝ θ (φ p.1)) * Real.sin (t j * inner ℝ θ (φ p.2)))
      (ρ.prod ρ) := fun j => (ms j).mul_prod (ms j)
  have h3 : ∀ (p : 𝓢 × 𝓢) j, Real.cos (t j * inner ℝ θ (φ p.1 - φ p.2))
      = Real.cos (t j * inner ℝ θ (φ p.1)) * Real.cos (t j * inner ℝ θ (φ p.2))
        + Real.sin (t j * inner ℝ θ (φ p.1)) * Real.sin (t j * inner ℝ θ (φ p.2)) := fun p j => by
    rw [inner_sub_right, mul_sub, Real.cos_sub]
  beta_reduce
  simp_rw [h3]
  have h12 : ∀ j, Integrable (fun p : 𝓢 × 𝓢 => Real.cos (t j * inner ℝ θ (φ p.1)) * Real.cos (t j * inner ℝ θ (φ p.2))
      + Real.sin (t j * inner ℝ θ (φ p.1)) * Real.sin (t j * inner ℝ θ (φ p.2))) (ρ.prod ρ) := fun j => (h1 j).add (h2 j)
  rw [integral_finsetSum _ fun j _ => (h12 j).const_mul (w j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_add (h1 j) (h2 j),
    integral_prod_mul (fun s => Real.cos (t j * inner ℝ θ (φ s))) fun s => Real.cos (t j * inner ℝ θ (φ s)),
    integral_prod_mul (fun s => Real.sin (t j * inner ℝ θ (φ s))) fun s => Real.sin (t j * inner ℝ θ (φ s)), sq, sq]

/-- The value of the test for laws that are invariant under rotations, as a function of the characteristic function. -/
noncomputable def Fq (t w : ι → ℝ) (N V : ℝ) (a : ι → ℝ) : ℝ :=
  ∑ j, w j * (V + (N * V - V) * a j ^ 2 - 2 * (N * V) * gauss (t j) * a j + N * V * gauss (t j) ^ 2)

theorem Fq_eq (t w : ι → ℝ) (N V : ℝ) (a : ι → ℝ) :
    Fq t w N V a = V * ∑ j, w j + (N * V - V) * ∑ j, w j * a j ^ 2 - 2 * (N * V) * ∑ j, w j * gauss (t j) * a j
      + N * V * ∑ j, w j * gauss (t j) ^ 2 := by
  simp only [Fq, mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem lin_term (hd : 0 < d) (he : ‖e‖ = 1) (t w : ι → ℝ) {φ : 𝓢 → E d} (hφ : Measurable φ) :
    ∫ s, kc (sphereLaw d) t w (φ s) ∂ρ = ∑ j, w j * ∫ s, Jd e (t j * ‖φ s‖) ∂ρ := by
  simp_rw [kc_Jd hd he]
  have hi : ∀ j, Integrable (fun s => w j * Jd e (t j * ‖φ s‖)) ρ := fun j =>
    (Integrable.of_bound ((Jd_cont hd e).measurable.comp (hφ.norm.const_mul (t j))).aestronglyMeasurable 1
      (ae_of_all _ fun s => Jd_bdd hd e _)).const_mul _
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

theorem sq_mean_le {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {g : X → ℝ}
    (hg : Integrable g P) (hg2 : Integrable (fun x => g x ^ 2) P) : (∫ x, g x ∂P) ^ 2 ≤ ∫ x, g x ^ 2 ∂P := by
  have h : 0 ≤ ∫ x, (g x - ∫ y, g y ∂P) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have h2 : ∀ x, (g x - ∫ y, g y ∂P) ^ 2 = g x ^ 2 - 2 * (∫ y, g y ∂P) * g x + (∫ y, g y ∂P) ^ 2 := fun x => by ring
  simp_rw [h2] at h
  have i1 : Integrable (fun x => 2 * (∫ y, g y ∂P) * g x) P := hg.const_mul _
  have i2 : Integrable (fun x => g x ^ 2 - 2 * (∫ y, g y ∂P) * g x) P := hg2.sub i1
  rw [integral_add i2 (integrable_const _), integral_sub hg2 i1, integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  nlinarith

theorem fun_ge (hN0 : 0 < N) (hV : 0 < V) (hd : 0 < d) (he : ‖e‖ = 1) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {φ : 𝓢 → E d} (hφ : Measurable φ) :
    Fq t w N V (fun j => ∫ s, Jd e (t j * ‖φ s‖) ∂ρ)
      ≤ ∫ s : Fin N → 𝓢, test (sphereLaw d) t w (fun m : Fin N × Fin V => φ (s m.1)) ∂(Measure.pi fun _ => ρ) := by
  have := sphereLaw_prob hd
  rw [test_fun hN0 hV _ t w hφ, Fq_eq, lin_term hd he t _ hφ, Psi_dir _ t w hφ]
  have hc : ∀ j, Integrable (Function.uncurry fun (s : 𝓢) (θ : E d) => Real.cos (t j * inner ℝ θ (φ s)))
      (ρ.prod (sphereLaw d)) := fun j => by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun p => Real.abs_cos_le_one _)
    unfold Function.uncurry
    fun_prop
  have hs : ∀ j, Integrable (Function.uncurry fun (s : 𝓢) (θ : E d) => Real.sin (t j * inner ℝ θ (φ s)))
      (ρ.prod (sphereLaw d)) := fun j => by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun p => Real.abs_sin_le_one _)
    unfold Function.uncurry
    fun_prop
  have ic : ∀ j, Integrable (fun θ : E d => ∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ) (sphereLaw d) := fun j =>
    (hc j).integral_prod_right
  have is : ∀ j, Integrable (fun θ : E d => ∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) (sphereLaw d) := fun j =>
    (hs j).integral_prod_right
  have bd : ∀ g : 𝓢 → ℝ, (∀ s, |g s| ≤ 1) → |∫ s, g s ∂ρ| ≤ 1 := fun g hg => by
    have h := norm_integral_le_of_norm_le_const (μ := ρ) (C := 1) (f := g) (ae_of_all _ hg)
    simpa using h
  have ic2 : ∀ j, Integrable (fun θ : E d => (∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2) (sphereLaw d) := fun j =>
    Integrable.of_bound ((ic j).aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (bd _ fun s => Real.abs_cos_le_one _))
  have is2 : ∀ j, Integrable (fun θ : E d => (∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2) (sphereLaw d) := fun j =>
    Integrable.of_bound ((is j).aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (bd _ fun s => Real.abs_sin_le_one _))
  have hA : ∀ j, ∫ s, Jd e (t j * ‖φ s‖) ∂ρ = ∫ θ, ∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ ∂sphereLaw d := fun j => by
    rw [← integral_integral_swap (hc j)]
    exact integral_congr_ae (ae_of_all _ fun s => (Jd_inner he _ _).symm)
  have key : ∑ j, w j * (∫ s, Jd e (t j * ‖φ s‖) ∂ρ) ^ 2
      ≤ ∫ θ, ∑ j, w j * ((∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2
        + (∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2) ∂sphereLaw d := by
    have hcs : ∀ j, Integrable (fun θ : E d => (∫ s, Real.cos (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2
        + (∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2) (sphereLaw d) := fun j => (ic2 j).add (is2 j)
    rw [integral_finsetSum _ fun j _ => (hcs j).const_mul (w j)]
    refine sum_le_sum fun j _ => ?_
    rw [integral_const_mul, integral_add (ic2 j) (is2 j), hA]
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    have h1 := sq_mean_le (ic j) (ic2 j)
    have h2 : 0 ≤ ∫ θ, (∫ s, Real.sin (t j * inner ℝ θ (φ s)) ∂ρ) ^ 2 ∂sphereLaw d := integral_nonneg fun θ => sq_nonneg _
    linarith
  have hNV : (0 : ℝ) ≤ N * V - V := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have h2 : (0 : ℝ) ≤ V := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left key hNV
  linarith

/-- The value for an embedding `r • Θ` with a uniform direction `Θ` that is independent of `r`. -/
theorem radial_eq (hN0 : 0 < N) (hV : 0 < V) (hd : 0 < d) (he : ‖e‖ = 1) (t w : ι → ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p : 𝓢 → ℝ × E d} (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) :
    ∫ s : Fin N → 𝓢, test (sphereLaw d) t w (fun m : Fin N × Fin V => (p (s m.1)).1 • (p (s m.1)).2)
        ∂(Measure.pi fun _ => ρ)
      = Fq t w N V (fun j => ∫ r, Jd e (t j * r) ∂μ) := by
  have := sphereLaw_prob hd
  have mp : MeasurePreserving p ρ (μ.prod (sphereLaw d)) := ⟨hp, hpe⟩
  have hφ : Measurable fun s => (p s).1 • (p s).2 := (measurable_fst.comp hp).smul (measurable_snd.comp hp)
  rw [test_fun hN0 hV _ t w hφ, Fq_eq, lin_term hd he t _ hφ, Psi_dir _ t w hφ]
  have hae : ∀ᵐ s ∂ρ, ‖(p s).2‖ = 1 :=
    mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (sphereLaw_norm d))
  have hA : ∀ j, ∫ s, Jd e (t j * ‖(p s).1 • (p s).2‖) ∂ρ = ∫ r, Jd e (t j * r) ∂μ := fun j => by
    have h1 : (fun s => Jd e (t j * ‖(p s).1 • (p s).2‖)) =ᵐ[ρ] fun s => Jd e (t j * (p s).1) := by
      filter_upwards [hae] with s hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs, Jd_abs_arg]
    have hm : Measurable fun r : ℝ => Jd e (t j * r) := (Jd_cont hd e).measurable.comp (measurable_const_mul (t j))
    rw [integral_congr_ae h1, mp_int mp (φ := fun q => Jd e (t j * q.1)) (hm.comp measurable_fst).aestronglyMeasurable]
    exact mp_int measurePreserving_fst (φ := fun r => Jd e (t j * r)) hm.aestronglyMeasurable
  have hC : ∀ᵐ θ ∂sphereLaw d, ∑ j, w j * ((∫ s, Real.cos (t j * inner ℝ θ ((p s).1 • (p s).2)) ∂ρ) ^ 2
      + (∫ s, Real.sin (t j * inner ℝ θ ((p s).1 • (p s).2)) ∂ρ) ^ 2) = ∑ j, w j * (∫ r, Jd e (t j * r) ∂μ) ^ 2 := by
    filter_upwards [sphereLaw_norm d] with θ hθ
    refine sum_congr rfl fun j _ => ?_
    have e1 : ∀ (r : ℝ) (y : E d), t j * inner ℝ θ (r • y) = t j * r * inner ℝ y θ := fun r y => by
      rw [real_inner_smul_right, real_inner_comm, mul_assoc]
    have c1 : ∫ s, Real.cos (t j * inner ℝ θ ((p s).1 • (p s).2)) ∂ρ = ∫ r, Jd e (t j * r) ∂μ := by
      rw [mp_int mp (φ := fun q : ℝ × E d => Real.cos (t j * inner ℝ θ (q.1 • q.2)))
        (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_prod _ (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun _ => Real.abs_cos_le_one _))]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp_rw [e1]
      rw [Jd_inner he, hθ, mul_one]
    have s1 : ∫ s, Real.sin (t j * inner ℝ θ ((p s).1 • (p s).2)) ∂ρ = 0 := by
      rw [mp_int mp (φ := fun q : ℝ × E d => Real.sin (t j * inner ℝ θ (q.1 • q.2)))
        (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_prod _ (Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun _ => Real.abs_sin_le_one _))]
      simp_rw [e1, sin_mean]
      simp
    rw [c1, s1]; ring
  rw [integral_congr_ae hC]
  simp only [hA, integral_const, probReal_univ, one_smul]

/-- Every encoder that is almost surely invariant has the loss of a function of the scene. No moment is needed. -/
theorem invariantC_loss_ge {𝓤 : Type*} [MeasurableSpace 𝓤] {ν : Measure 𝓤} [IsProbabilityMeasure ν] {G : ℕ}
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hd : 0 < d) (he : ‖e‖ = 1) (t : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam) (hV : 2 ≤ V) {h : Bool → 𝓢 × 𝓤 → E d} (hm : ∀ b, Measurable (h b))
    (hinv : InvariantC ρ ν G V h) :
    ∃ φ : 𝓢 → E d, Measurable φ ∧ lam * Fq t w N V (fun j => ∫ s, Jd e (t j * ‖φ s‖) ∂ρ)
      ≤ lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have := sphereLaw_prob hd
  have hV0 : 0 < V := by omega
  let v : Fin V := ⟨0, hV0⟩
  let v' : Fin V := ⟨1, by omega⟩
  have hv : v ≠ v' := fun e => by simpa [v, v'] using congrArg Fin.val e
  -- a value of the nuisance of view `v'` that works for almost every scene
  have m1 : MeasurePreserving (fun q : 𝓢 × (Fin V → 𝓤) => (q.1, q.2 v, q.2 v')) (ρ.prod (Measure.pi fun _ => ν))
      (ρ.prod (ν.prod ν)) := (MeasurePreserving.id ρ).prod (mp_pair ν hv)
  have hs : MeasurableSet {q : 𝓢 × 𝓤 × 𝓤 | h (ty G v) (q.1, q.2.1) = h (ty G v') (q.1, q.2.2)} :=
    measurableSet_eq_fun ((hm _).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      ((hm _).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h1 : ∀ᵐ q ∂(ρ.prod (ν.prod ν)), h (ty G v) (q.1, q.2.1) = h (ty G v') (q.1, q.2.2) := by
    rw [← m1.map_eq, ae_map_iff m1.measurable.aemeasurable hs]
    filter_upwards [hinv] with q hq using hq v v'
  have m2 : MeasurePreserving (fun q : 𝓤 × (𝓢 × 𝓤) => (q.2.1, q.2.2, q.1)) (ν.prod (ρ.prod ν)) (ρ.prod (ν.prod ν)) := by
    have a1 : MeasurePreserving (Prod.swap : 𝓤 × (𝓢 × 𝓤) → (𝓢 × 𝓤) × 𝓤) (ν.prod (ρ.prod ν)) ((ρ.prod ν).prod ν) :=
      Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc ρ ν ν).comp a1
  obtain ⟨u0, hu0⟩ := (Measure.ae_ae_of_ae_prod (m2.quasiMeasurePreserving.ae h1)).exists
  let φ : 𝓢 → E d := fun s => h (ty G v') (s, u0)
  have hφ : Measurable φ := (hm _).comp (measurable_id.prodMk measurable_const)
  refine ⟨φ, hφ, ?_⟩
  -- all views agree with it
  have m3 : MeasurePreserving (fun q : 𝓢 × (Fin V → 𝓤) => (q.1, q.2 v)) (ρ.prod (Measure.pi fun _ => ν)) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).prod (measurePreserving_eval (fun _ : Fin V => ν) v)
  have h2 : ∀ᵐ q ∂(ρ.prod (Measure.pi fun _ : Fin V => ν)), ∀ a : Fin V, h (ty G a) (q.1, q.2 a) = φ q.1 := by
    filter_upwards [hinv, m3.quasiMeasurePreserving.ae hu0] with q hq hq' a
    exact (hq a v).trans hq'
  have m4 : ∀ k : Fin N, MeasurePreserving (fun q : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) =>
      (q.1 k, fun a : Fin V => q.2 (k, a))) ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
      (ρ.prod (Measure.pi fun _ : Fin V => ν)) := fun k =>
    (measurePreserving_eval (fun _ : Fin N => ρ) k).prod
      (mp_precomp ν (g := fun a : Fin V => (k, a)) fun a b e => (Prod.mk.inj e).2)
  have h3 : ∀ᵐ q ∂((Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν)),
      ∀ k : Fin N, ∀ a : Fin V, h (ty G a) (q.1 k, q.2 (k, a)) = φ (q.1 k) :=
    ae_all_iff.2 fun k => (m4 k).quasiMeasurePreserving.ae h2
  have h4 : lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h
      = lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) (fun _ p => φ p.1) := by
    unfold lossC
    refine integral_congr_ae ?_
    filter_upwards [h3] with q hq
    have : viewsC G h q.1 q.2 = viewsC G (fun _ p => φ p.1) q.1 q.2 := funext fun m => hq m.1 m.2
    rw [this]
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hV0⟩)⟩
  have hmeas : AEStronglyMeasurable (fun s : Fin N → 𝓢 => test (sphereLaw d) t w fun m : Fin N × Fin V => φ (s m.1))
      (Measure.pi fun _ => ρ) := by
    simp_rw [test_eq]
    exact (int_quad (kc_cont _ t w) (kc_cont _ t _) (kc_bdd _ t w) (kc_bdd _ t _) _ _
      (z := fun (s : Fin N → 𝓢) (m : Fin N × Fin V) => φ (s m.1)) fun m =>
        hφ.comp (measurable_pi_apply m.1)).1.aestronglyMeasurable
  rw [h4, lossC_fun hG0 hG lam hmeas]
  exact mul_le_mul_of_nonneg_left (fun_ge hN0 hV0 hd he t hw hφ) hlam

end Fun

/-! ## Laws with an almost minimal value -/

section Star

variable {ι : Type*} [Fintype ι] {t w : ι → ℝ} {N V : ℝ} {d : ℕ} {e : E d}

/-- The characteristic function at the nodes of a law of the radius. -/
noncomputable def Am (e : E d) (t : ι → ℝ) (μ : Measure ℝ) (j : ι) : ℝ := ∫ r, Jd e (t j * r) ∂μ

/-- The values of a law with mass `β` at `0` and the rest at infinity. -/
noncomputable def cst (t : ι → ℝ) (β : ℝ) (j : ι) : ℝ := if t j = 0 then 1 else β

theorem Am_bdd (hd : 0 < d) (e : E d) (t : ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ι) : |Am e t μ j| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := fun r => Jd e (t j * r))
    (ae_of_all _ fun r => Jd_bdd hd e _)
  simpa [Am] using h

theorem Am_int (hd : 0 < d) (e : E d) (t : ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ι) :
    Integrable (fun r => Jd e (t j * r)) μ :=
  Integrable.of_bound ((Jd_cont hd e).measurable.comp (measurable_const_mul (t j))).aestronglyMeasurable 1
    (ae_of_all _ fun r => Jd_bdd hd e _)

theorem gauss_pos (s : ℝ) : 0 < gauss s := Real.exp_pos _

theorem gauss_le_one (s : ℝ) : gauss s ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s])

theorem Fq_cont (t w : ι → ℝ) (N V : ℝ) : Continuous (Fq t w N V) := by
  unfold Fq
  fun_prop

theorem Fq_lower (hw : ∀ j, 0 ≤ w j) (hV : 0 < V) (hN : 1 < N) (a : ι → ℝ) :
    -(∑ j, w j * ((N * V) ^ 2 / (N * V - V))) ≤ Fq t w N V a := by
  have hD : 0 < N * V - V := by nlinarith
  unfold Fq
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (hw j)
  have h1 : 0 ≤ ((N * V - V) * a j - N * V * gauss (t j)) ^ 2 / (N * V - V) := div_nonneg (sq_nonneg _) hD.le
  have h2 : ((N * V - V) * a j - N * V * gauss (t j)) ^ 2 / (N * V - V)
      = (N * V - V) * a j ^ 2 - 2 * (N * V) * gauss (t j) * a j + gauss (t j) ^ 2 * ((N * V) ^ 2 / (N * V - V)) := by
    field_simp <;> ring
  have h3 : gauss (t j) ^ 2 * ((N * V) ^ 2 / (N * V - V)) ≤ (N * V) ^ 2 / (N * V - V) :=
    mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hD.le) (pow_le_one₀ (gauss_pos _).le (gauss_le_one _))
  have h4 : 0 ≤ N * V * gauss (t j) ^ 2 := by
    have : 0 < N := by linarith
    positivity
  linarith

/-- `Fq` is Lipschitz on the cube. -/
theorem Fq_lip (hw : ∀ j, 0 ≤ w j) (hV : 0 < V) (hN : 1 < N) {a b : ι → ℝ} (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    Fq t w N V b - Fq t w N V a ≤ 4 * (N * V) * ∑ j, w j * |a j - b j| := by
  unfold Fq
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hNV : 0 < N * V := by nlinarith
  have hD : 0 < N * V - V := by nlinarith
  have h1 : (V + (N * V - V) * b j ^ 2 - 2 * (N * V) * gauss (t j) * b j + N * V * gauss (t j) ^ 2)
      - (V + (N * V - V) * a j ^ 2 - 2 * (N * V) * gauss (t j) * a j + N * V * gauss (t j) ^ 2)
      = -((a j - b j) * ((N * V - V) * (a j + b j) - 2 * (N * V) * gauss (t j))) := by ring
  have h2 : |(N * V - V) * (a j + b j) - 2 * (N * V) * gauss (t j)| ≤ 4 * (N * V) := by
    have a1 := abs_le.1 (ha j)
    have b1 := abs_le.1 (hb j)
    have g1 := gauss_pos (t j)
    have g2 := gauss_le_one (t j)
    have p1 : 2 * (N * V) * gauss (t j) ≤ 2 * (N * V) := mul_le_of_le_one_right (by positivity) g2
    have p2 : 0 ≤ 2 * (N * V) * gauss (t j) := by positivity
    have p3 : (N * V - V) * (a j + b j) ≤ (N * V - V) * 2 := mul_le_mul_of_nonneg_left (by linarith) hD.le
    have p4 : (N * V - V) * (-2) ≤ (N * V - V) * (a j + b j) := mul_le_mul_of_nonneg_left (by linarith) hD.le
    rw [abs_le]
    constructor <;> linarith
  rw [← mul_sub, h1]
  have h3 : -((a j - b j) * ((N * V - V) * (a j + b j) - 2 * (N * V) * gauss (t j))) ≤ |a j - b j| * (4 * (N * V)) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h3 (hw j)).trans (le_of_eq ?_)
  ring

/-- The sum of `w t² g` against the sum of `w g`: the mean of a decreasing function against an increasing weight. -/
theorem chebyshev (hw : ∀ j, 0 ≤ w j) {i k : ι} (hi : t i ≠ 0) (hk : t k ≠ 0) (hik : t i ^ 2 ≠ t k ^ 2) (hwi : 0 < w i)
    (hwk : 0 < w k) :
    (∑ j, w j * t j ^ 2 * gauss (t j)) * (∑ j with t j ≠ 0, w j)
      < curv t w * ∑ j with t j ≠ 0, w j * gauss (t j) := by
  classical
  let w' : ι → ℝ := fun j => if t j ≠ 0 then w j else 0
  have hw' : ∀ j, 0 ≤ w' j := fun j => by simp only [w']; split_ifs <;> simp [hw j]
  have e1 : ∑ j, w j * t j ^ 2 * gauss (t j) = ∑ j, w' j * t j ^ 2 * gauss (t j) := sum_congr rfl fun j _ => by
    by_cases h : t j = 0 <;> simp [w', h]
  have e2 : curv t w = ∑ j, w' j * t j ^ 2 := sum_congr rfl fun j _ => by
    by_cases h : t j = 0 <;> simp [w', h]
  have e3 : ∑ j with t j ≠ 0, w j = ∑ j, w' j := sum_filter _ _
  have e4 : ∑ j with t j ≠ 0, w j * gauss (t j) = ∑ j, w' j * gauss (t j) := by
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : t j = 0 <;> simp [w', h]
  rw [e1, e2, e3, e4]
  have g1 : ∀ a b : ι, 0 ≤ (t a ^ 2 - t b ^ 2) * (gauss (t b) - gauss (t a)) := fun a b => by
    rcases le_total (t a ^ 2) (t b ^ 2) with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 ?_)
      exact Real.exp_le_exp.2 (by linarith)
    · refine mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ?_)
      exact Real.exp_le_exp.2 (by linarith)
  have g2 : 0 < (t i ^ 2 - t k ^ 2) * (gauss (t k) - gauss (t i)) := by
    rcases lt_or_gt_of_ne hik with h | h
    · refine mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 ?_)
      exact Real.exp_lt_exp.2 (by linarith)
    · refine mul_pos (sub_pos.2 h) (sub_pos.2 ?_)
      exact Real.exp_lt_exp.2 (by linarith)
  have g3 : 0 < ∑ a, ∑ b, w' a * w' b * ((t a ^ 2 - t b ^ 2) * (gauss (t b) - gauss (t a))) := by
    refine sum_pos' (fun a _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hw' a) (hw' b)) (g1 a b))
      ⟨i, mem_univ _, ?_⟩
    refine sum_pos' (fun b _ => mul_nonneg (mul_nonneg (hw' i) (hw' b)) (g1 i b)) ⟨k, mem_univ _, ?_⟩
    have a1 : w' i = w i := if_pos hi
    have a2 : w' k = w k := if_pos hk
    rw [a1, a2]
    exact mul_pos (mul_pos hwi hwk) g2
  have g4 : ∑ a, ∑ b, w' a * w' b * ((t a ^ 2 - t b ^ 2) * (gauss (t b) - gauss (t a)))
      = 2 * ((∑ j, w' j * t j ^ 2) * (∑ j, w' j * gauss (t j)) - (∑ j, w' j * t j ^ 2 * gauss (t j)) * ∑ j, w' j) := by
    have : ∀ a b, w' a * w' b * ((t a ^ 2 - t b ^ 2) * (gauss (t b) - gauss (t a)))
        = (w' a * t a ^ 2) * (w' b * gauss (t b)) + (w' a * gauss (t a)) * (w' b * t b ^ 2)
          - (w' a * t a ^ 2 * gauss (t a)) * w' b - w' a * (w' b * t b ^ 2 * gauss (t b)) := fun a b => by ring
    simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [g4] at g3
  linarith

theorem Fq_cst (t w : ι → ℝ) (N V β γ : ℝ) :
    Fq t w N V (cst t β) - Fq t w N V (cst t γ) = (β - γ) * ((N * V - V) * (∑ j with t j ≠ 0, w j) * (β + γ)
      - 2 * (N * V) * ∑ j with t j ≠ 0, w j * gauss (t j)) := by
  unfold Fq
  rw [← sum_sub_distrib, sum_filter, sum_filter]
  have : ∀ x y : ℝ, (β - γ) * ((N * V - V) * x * (β + γ) - 2 * (N * V) * y)
      = ((β - γ) * (N * V - V) * (β + γ)) * x - ((β - γ) * 2 * (N * V)) * y := fun x y => by ring
  rw [this, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : t j = 0
  · simp [cst, h]
  · simp only [cst, ne_eq, h, not_false_eq_true, if_true, if_false]; ring

/-- Data on the nodes that the proof needs: `2 Σ w t² g < Σ w t²`, and two nodes of positive weight with different
`t² ≠ 0`. -/
structure GoodNodes (t w : ι → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  half : 2 * ∑ j, w j * t j ^ 2 * gauss (t j) < curv t w
  two : ∃ i k, t i ≠ 0 ∧ t k ≠ 0 ∧ t i ^ 2 ≠ t k ^ 2 ∧ 0 < w i ∧ 0 < w k

theorem GoodNodes.curv_pos (h : GoodNodes t w) : 0 < curv t w := by
  refine lt_of_le_of_lt ?_ h.half
  exact mul_nonneg zero_le_two (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (h.nonneg j) (sq_nonneg _)) (gauss_pos _).le)

/-- The best mass at `0` for laws on `{0, ∞}`. -/
theorem exists_alpha (h : GoodNodes t w) (hV : 0 < V) (hN : 2 ≤ N) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ (∀ β, 0 ≤ β → β ≤ 1 → Fq t w N V (cst t α) ≤ Fq t w N V (cst t β)) ∧
      N * V * ∑ j, w j * t j ^ 2 * gauss (t j) < (N * V - V) * α * curv t w := by
  obtain ⟨i, k, hi, hk, hik, hwi, hwk⟩ := h.two
  have hch := chebyshev h.nonneg hi hk hik hwi hwk
  have hC := h.curv_pos
  have hD : 0 < N * V - V := by nlinarith
  have hNV : 0 < N * V := by nlinarith
  have hW : 0 < ∑ j with t j ≠ 0, w j :=
    sum_pos' (fun j _ => h.nonneg j) ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, hwi⟩
  have hGs : 0 < ∑ j with t j ≠ 0, w j * gauss (t j) :=
    sum_pos' (fun j _ => mul_nonneg (h.nonneg j) (gauss_pos _).le)
      ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, mul_pos hwi (gauss_pos _)⟩
  have hhalf := h.half
  have hdiff := fun β γ => Fq_cst t w N V β γ
  generalize (∑ j with t j ≠ 0, w j * gauss (t j)) = Gs at hch hGs hdiff
  generalize (∑ j with t j ≠ 0, w j) = W at hch hW hdiff
  generalize ∑ j, w j * t j ^ 2 * gauss (t j) = B at hch hhalf ⊢
  have hDW : 0 < (N * V - V) * W := mul_pos hD hW
  by_cases hc : N * V * Gs ≤ (N * V - V) * W
  · refine ⟨N * V * Gs / ((N * V - V) * W), by positivity, (div_le_one hDW).2 hc, fun β _ _ => ?_, ?_⟩
    · have h1 := hdiff β (N * V * Gs / ((N * V - V) * W))
      have h2 : (N * V - V) * W * (N * V * Gs / ((N * V - V) * W)) = N * V * Gs := mul_div_cancel₀ _ hDW.ne'
      generalize N * V * Gs / ((N * V - V) * W) = α at h1 h2 ⊢
      have h3 : (β - α) * ((N * V - V) * W * (β + α) - 2 * (N * V) * Gs) = (N * V - V) * W * (β - α) ^ 2 := by
        linear_combination (2 * (β - α)) * h2
      have h4 : 0 ≤ (N * V - V) * W * (β - α) ^ 2 := by positivity
      linarith
    · have h1 : (N * V - V) * (N * V * Gs / ((N * V - V) * W)) * curv t w = N * V * (curv t w * Gs / W) := by
        generalize N * V - V = D at hD
        field_simp
      rw [h1]
      refine mul_lt_mul_of_pos_left ?_ hNV
      rw [lt_div_iff₀ hW]
      exact hch
  · push_neg at hc
    refine ⟨1, one_pos, le_rfl, fun β h0 h1 => ?_, ?_⟩
    · have h2 := hdiff β 1
      have h3 : (N * V - V) * W * (β + 1) ≤ (N * V - V) * W * 2 := mul_le_mul_of_nonneg_left (by linarith) hDW.le
      have h4 : 0 ≤ (1 - β) * (2 * (N * V) * Gs - (N * V - V) * W * (β + 1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · have h1 : N * V ≤ 2 * (N * V - V) := by nlinarith
      have h2 : N * V * B < N * V * (curv t w / 2) := mul_lt_mul_of_pos_left (by linarith) hNV
      have h3 : N * V * (curv t w / 2) ≤ 2 * (N * V - V) * (curv t w / 2) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith

/-- A small radius in place of `0` lowers the value. -/
theorem exists_small (hd : 0 < d) (he : ‖e‖ = 1) (h : GoodNodes t w) (hV : 0 < V) (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α)
    (hs : N * V * ∑ j, w j * t j ^ 2 * gauss (t j) < (N * V - V) * α * curv t w) :
    ∃ r : ℝ, Fq t w N V (fun j => if t j = 0 then 1 else α * Jd e (t j * r)) < Fq t w N V (cst t α) := by
  have hD : 0 < N * V - V := by nlinarith
  have hNV : 0 < N * V := by nlinarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- the difference for a radius `r`
  have h1 : ∀ r : ℝ, Fq t w N V (fun j => if t j = 0 then 1 else α * Jd e (t j * r)) - Fq t w N V (cst t α)
      = α * ∑ j, w j * ((1 - Jd e (t j * r)) * (2 * (N * V) * gauss (t j) - (N * V - V) * α * (1 + Jd e (t j * r)))) := by
    intro r
    unfold Fq
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : t j = 0
    · simp [cst, ht, Jd_zero hd]
    · simp only [cst, if_neg ht]; ring
  -- an upper bound that is a polynomial in `r²`
  have h2 : ∀ r : ℝ, ∀ j, (1 - Jd e (t j * r)) * (2 * (N * V) * gauss (t j) - (N * V - V) * α * (1 + Jd e (t j * r)))
      ≤ r ^ 2 * ((N * V * (t j ^ 2 * gauss (t j)) - (N * V - V) * α * t j ^ 2) / d
        + (N * V - V) * α * t j ^ 4 * (1 + 1 / (d : ℝ) ^ 2) * r ^ 2) := by
    intro r j
    have a1 := Jd_le hd he (t j * r)
    have a2 := Jd_ge hd he (t j * r)
    have a0 : 0 ≤ 1 - Jd e (t j * r) := by have := (abs_le.1 (Jd_bdd hd e (t j * r))).2; linarith
    set y := 1 - Jd e (t j * r) with hy
    have a3 : 1 + Jd e (t j * r) = 2 - y := by rw [hy]; ring
    rw [a3]
    have hg := gauss_pos (t j)
    have p1 : 2 * (N * V) * gauss (t j) * y ≤ 2 * (N * V) * gauss (t j) * ((t j * r) ^ 2 / (2 * d)) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have p2 : (N * V - V) * α * 2 * ((t j * r) ^ 2 / (2 * d) - (t j * r) ^ 4 / 2) ≤ (N * V - V) * α * 2 * y :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have p3 : (N * V - V) * α * y ^ 2 ≤ (N * V - V) * α * ((t j * r) ^ 2 / (2 * d)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 a1 2) (by positivity)
    have p4 : (N * V - V) * α * ((t j * r) ^ 2 / (2 * d)) ^ 2 ≤ (N * V - V) * α * ((t j * r) ^ 4 * (1 / (d : ℝ) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ((t j * r) ^ 2 / (2 * d)) ^ 2 = (t j * r) ^ 4 * (1 / (d : ℝ) ^ 2) / 4 := by field_simp <;> ring
      rw [this]
      have : 0 ≤ (t j * r) ^ 4 * (1 / (d : ℝ) ^ 2) := by positivity
      linarith
    have e1 : r ^ 2 * ((N * V * (t j ^ 2 * gauss (t j)) - (N * V - V) * α * t j ^ 2) / d
        + (N * V - V) * α * t j ^ 4 * (1 + 1 / (d : ℝ) ^ 2) * r ^ 2)
        = 2 * (N * V) * gauss (t j) * ((t j * r) ^ 2 / (2 * d))
          - (N * V - V) * α * 2 * ((t j * r) ^ 2 / (2 * d) - (t j * r) ^ 4 / 2)
          + (N * V - V) * α * ((t j * r) ^ 4 * (1 / (d : ℝ) ^ 2)) := by
      field_simp <;> ring
    rw [e1]
    linarith
  set K : ℝ := ∑ j, w j * ((N * V - V) * α * t j ^ 4 * (1 + 1 / (d : ℝ) ^ 2)) with hK
  set S : ℝ := (N * V * ∑ j, w j * t j ^ 2 * gauss (t j) - (N * V - V) * α * curv t w) / d with hS
  have hS0 : S < 0 := div_neg_of_neg_of_pos (by linarith) hd'
  have hK0 : 0 ≤ K := sum_nonneg fun j _ => mul_nonneg (h.nonneg j) (by positivity)
  have h3 : ∀ r : ℝ, ∑ j, w j * ((1 - Jd e (t j * r)) * (2 * (N * V) * gauss (t j)
      - (N * V - V) * α * (1 + Jd e (t j * r)))) ≤ r ^ 2 * (S + K * r ^ 2) := by
    intro r
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 r j) (h.nonneg j)).trans (le_of_eq ?_)
    rw [hS, hK, curv, mul_sum, mul_sum, ← sum_sub_distrib, sum_div, sum_mul, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hr2 : (0 : ℝ) < -S / (2 * (K + 1)) := div_pos (by linarith) (by linarith)
  refine ⟨√(-S / (2 * (K + 1))), ?_⟩
  have hsq := Real.sq_sqrt hr2.le
  have h4 := h3 √(-S / (2 * (K + 1)))
  rw [hsq] at h4
  have h5 : K * (-S / (2 * (K + 1))) ≤ -S / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have h6 : -S / (2 * (K + 1)) * (S + K * (-S / (2 * (K + 1)))) < 0 := mul_neg_of_pos_of_neg hr2 (by linarith)
  have h7 := h1 √(-S / (2 * (K + 1)))
  have h8 := mul_neg_of_pos_of_neg hα (h4.trans_lt h6)
  linarith

theorem Jd_far (hdec : Tendsto (Jd e) atTop (𝓝 0)) (t : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, t j ≠ 0 → ∀ r : ℝ, R < |r| → |Jd e (t j * r)| ≤ ε := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (hdec.eventually (Metric.ball_mem_nhds 0 hε))
  let X' := max X 1
  have hX' : 0 < X' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : ∀ j, 0 ≤ X' / |t j| := fun j => div_nonneg hX'.le (abs_nonneg _)
  refine ⟨1 + ∑ j, X' / |t j|, by have := sum_nonneg fun j (_ : j ∈ univ) => hn j; linarith, fun j ht r hr => ?_⟩
  have h1 : X' / |t j| ≤ ∑ j, X' / |t j| := single_le_sum (f := fun j => X' / |t j|) (fun j _ => hn j) (mem_univ j)
  have ht' : 0 < |t j| := abs_pos.2 ht
  have h2 : X ≤ |t j * r| := by
    rw [abs_mul]
    have h3 : X' / |t j| < |r| := by linarith
    rw [div_lt_iff₀ ht'] at h3
    have := le_max_left X 1
    linarith
  have h4 : dist (Jd e |t j * r|) 0 < ε := hX _ h2
  rw [dist_zero_right, Real.norm_eq_abs] at h4
  have h5 : Jd e |t j * r| = Jd e (t j * r) := by
    have := Jd_abs_arg e 1 (t j * r)
    rwa [one_mul, one_mul] at this
  rw [h5] at h4
  exact h4.le

/-- A law of the radius with bounded support. -/
def Bdd (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ ∃ R : ℝ, ∀ᵐ r ∂μ, |r| ≤ R

/-- Some law with bounded support is better than all laws on `{0, ∞}`. -/
theorem exists_star (hd : 0 < d) (he : ‖e‖ = 1) (hdec : Tendsto (Jd e) atTop (𝓝 0)) (h : GoodNodes t w) (hV : 0 < V)
    (hN : 2 ≤ N) :
    ∃ D : ℝ, (∀ β, 0 ≤ β → β ≤ 1 → D ≤ Fq t w N V (cst t β)) ∧ ∃ μ, Bdd μ ∧ Fq t w N V (Am e t μ) < D := by
  obtain ⟨α, hα, hα1, hmin, hs⟩ := exists_alpha h hV hN
  obtain ⟨r, hr⟩ := exists_small hd he h hV hN hα hs
  refine ⟨_, hmin, ?_⟩
  have hlim : Tendsto (fun R : ℝ => fun j => α * Jd e (t j * r) + (1 - α) * Jd e (t j * R)) atTop
      (𝓝 fun j => if t j = 0 then 1 else α * Jd e (t j * r)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    by_cases ht : t j = 0
    · simp only [ht, if_true, zero_mul, Jd_zero hd]
      refine tendsto_const_nhds.congr fun R => ?_
      ring
    · simp only [if_neg ht]
      have h1 : Tendsto (fun R : ℝ => Jd e (t j * R)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun R : ℝ => |t j| * R) atTop atTop := tendsto_id.const_mul_atTop (abs_pos.2 ht)
        refine (hdec.comp h2).congr fun R => ?_
        rcases abs_choice (t j) with h3 | h3
        · simp only [Function.comp, h3]
        · simp only [Function.comp, h3, neg_mul, Jd_neg]
      have h2 := (h1.const_mul (1 - α)).const_add (α * Jd e (t j * r))
      rwa [mul_zero, add_zero] at h2
  have h1 := ((Fq_cont t w N V).tendsto _).comp hlim
  obtain ⟨R, hR⟩ := (h1.eventually (gt_mem_nhds hr)).exists
  let μ : Measure ℝ := ENNReal.ofReal α • Measure.dirac r + ENNReal.ofReal (1 - α) • Measure.dirac R
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]⟩
  refine ⟨μ, ⟨hμ, max |r| |R|, ?_⟩, ?_⟩
  · refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · exact (ae_dirac_iff (measurableSet_le (continuous_abs.measurable) measurable_const)).2 (le_max_left _ _)
    · exact (ae_dirac_iff (measurableSet_le (continuous_abs.measurable) measurable_const)).2 (le_max_right _ _)
  · have h2 : Am e t μ = fun j => α * Jd e (t j * r) + (1 - α) * Jd e (t j * R) := funext fun j => by
      have i1 : ∀ x : ℝ, Integrable (fun r => Jd e (t j * r)) (Measure.dirac x) := fun x => Am_int hd e t _ j
      unfold Am
      rw [integral_add_measure ((i1 r).smul_measure ENNReal.ofReal_ne_top) ((i1 R).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hα.le,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
    rw [h2]
    exact hR

/-- The second moment of the radius below `R0`. -/
noncomputable def m2 (R0 : ℝ) (μ : Measure ℝ) : ℝ := ∫ r, (if |r| ≤ R0 then r ^ 2 else 0) ∂μ

theorem m2_int (R0 : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun r : ℝ => if |r| ≤ R0 then r ^ 2 else 0) μ := by
  refine Integrable.of_bound (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_id.pow_const 2) measurable_const).aestronglyMeasurable (R0 ^ 2) (ae_of_all _ fun r => ?_)
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [norm_zero]; positivity

/-- A law whose value is below the values of the laws on `{0, ∞}` has mass at finite positive radii. -/
theorem shell (hd : 0 < d) (he : ‖e‖ = 1) (hdec : Tendsto (Jd e) atTop (𝓝 0)) (h : GoodNodes t w) (hV : 0 < V)
    (hN : 2 ≤ N) {D δ : ℝ} (hD : ∀ β, 0 ≤ β → β ≤ 1 → D ≤ Fq t w N V (cst t β)) (hδ : 0 < δ) :
    ∃ R0 κ : ℝ, 0 < R0 ∧ 0 < κ ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ → Fq t w N V (Am e t μ) < D - δ →
      κ ≤ m2 R0 μ := by
  have hNV : 0 < N * V := by nlinarith
  have hC := h.curv_pos
  have hW : 0 ≤ ∑ j, w j := sum_nonneg fun j _ => h.nonneg j
  set ε : ℝ := δ / (8 * (N * V) * (∑ j, w j + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨R0, hR0, hfar⟩ := Jd_far hdec t hε0
  refine ⟨R0, δ / (4 * (N * V) * curv t w), hR0, by positivity, fun μ hμ hlt => ?_⟩
  let A : Set ℝ := {r | |r| ≤ R0}
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  set β : ℝ := ∫ r, (if |r| ≤ R0 then (1 : ℝ) else 0) ∂μ with hβ
  have iβ : Integrable (fun r : ℝ => if |r| ≤ R0 then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite hA measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun r => by split_ifs <;> simp)
  have hβ0 : 0 ≤ β := integral_nonneg fun r => by beta_reduce; split_ifs <;> simp
  have hβ1 : β ≤ 1 := by
    have := integral_mono iβ (integrable_const (1 : ℝ)) fun r => by beta_reduce; split_ifs <;> simp
    simpa using this
  have hq0 : 0 ≤ m2 R0 μ := integral_nonneg fun r => by beta_reduce; split_ifs <;> positivity
  -- distance of the values to those of a law on `{0, ∞}`
  have hdist : ∀ j, |Am e t μ j - cst t β j| ≤ t j ^ 2 / 2 * m2 R0 μ + ε := fun j => by
    by_cases ht : t j = 0
    · have : Am e t μ j = 1 := by simp [Am, ht, Jd_zero hd]
      rw [this, cst, if_pos ht, sub_self, abs_zero]
      positivity
    · rw [cst, if_neg ht, hβ, Am, ← integral_sub (Am_int hd e t μ j) iβ]
      have hb : ∀ r : ℝ, ‖Jd e (t j * r) - if |r| ≤ R0 then (1 : ℝ) else 0‖
          ≤ t j ^ 2 / 2 * (if |r| ≤ R0 then r ^ 2 else 0) + ε := fun r => by
        rw [Real.norm_eq_abs]
        split_ifs with hr
        · have a1 := Jd_le hd he (t j * r)
          have a2 := (abs_le.1 (Jd_bdd hd e (t j * r))).2
          have a3 : (t j * r) ^ 2 / (2 * d) ≤ (t j * r) ^ 2 / 2 := by
            refine div_le_div_of_nonneg_left (sq_nonneg _) two_pos ?_
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          have : (t j * r) ^ 2 / 2 = t j ^ 2 / 2 * r ^ 2 := by ring
          linarith
        · rw [sub_zero, mul_zero, zero_add]
          exact hfar j ht r (not_le.1 hr)
      refine (norm_integral_le_of_norm_le (((m2_int R0 μ).const_mul (t j ^ 2 / 2)).add (integrable_const ε))
        (ae_of_all _ hb)).trans (le_of_eq ?_)
      have hi : Integrable (fun r : ℝ => t j ^ 2 / 2 * (if |r| ≤ R0 then r ^ 2 else 0)) μ := (m2_int R0 μ).const_mul _
      refine (integral_add hi (integrable_const ε)).trans ?_
      rw [integral_const_mul]
      simp [m2]
  have hcb : ∀ j, |cst t β j| ≤ 1 := fun j => by
    unfold cst
    split_ifs
    · simp
    · rw [abs_of_nonneg hβ0]; exact hβ1
  have h1 := Fq_lip (t := t) h.nonneg hV (show 1 < N by linarith) (Am_bdd hd e t μ) hcb
  have h2 : ∑ j, w j * |Am e t μ j - cst t β j| ≤ curv t w / 2 * m2 R0 μ + ε * ∑ j, w j := by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdist j) (h.nonneg j)).trans (le_of_eq ?_)
    rw [curv, sum_div, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (N * V) by positivity)
  have h4 : 4 * (N * V) * (ε * ∑ j, w j) ≤ δ / 2 := by
    have : 4 * (N * V) * (ε * (∑ j, w j + 1)) = δ / 2 := by rw [hε]; field_simp <;> ring
    have h5 : 4 * (N * V) * (ε * ∑ j, w j) ≤ 4 * (N * V) * (ε * (∑ j, w j + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε0.le) (by positivity)
    linarith
  have h5 := hD β hβ0 hβ1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Star

/-! ## The rotated encoder -/

section Pert

variable {𝓢 𝓤 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓤] {ρ : Measure 𝓢} {ν : Measure 𝓤}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {N V G d : ℕ} {e f : E d}

/-- The embedding is `r • Θ`. For views of type `rb` and `|r| ≤ R0` the direction is rotated by `T x`, where the bit
`x` is computed from the nuisance. -/
noncomputable def pert (rb : Bool) (R0 : ℝ) (T : Bool → E d ≃ₗᵢ[ℝ] E d) (p : 𝓢 → ℝ × E d) (sg : 𝓤 → Bool) :
    Bool → 𝓢 × 𝓤 → E d :=
  fun b q => (p q.1).1 • (if b = rb ∧ |(p q.1).1| ≤ R0 then T (sg q.2) (p q.1).2 else (p q.1).2)

variable {rb : Bool} {R0 : ℝ} {T : Bool → E d ≃ₗᵢ[ℝ] E d} {p : 𝓢 → ℝ × E d} {sg : 𝓤 → Bool} {μ : Measure ℝ}
  [IsProbabilityMeasure μ]

theorem pert_meas (hp : Measurable p) (hsg : Measurable sg) (b : Bool) : Measurable (pert rb R0 T p sg b) := by
  have hT : Measurable fun z : Bool × E d => T z.1 z.2 :=
    measurable_from_prod_countable_right fun x => (T x).continuous.measurable
  have h1 : Measurable fun q : 𝓢 × 𝓤 => (p q.1).1 := measurable_fst.comp (hp.comp measurable_fst)
  have h2 : Measurable fun q : 𝓢 × 𝓤 => (p q.1).2 := measurable_snd.comp (hp.comp measurable_fst)
  have hs : MeasurableSet {q : 𝓢 × 𝓤 | b = rb ∧ |(p q.1).1| ≤ R0} :=
    (MeasurableSet.const _).inter (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const)
  exact h1.smul (Measurable.ite hs (hT.comp ((hsg.comp measurable_snd).prodMk h2)) h2)

theorem ae_dir (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) : ∀ᵐ s ∂ρ, ‖(p s).2‖ = 1 := by
  by_cases hd : 0 < d
  · have := sphereLaw_prob hd
    exact (MeasurePreserving.quasiMeasurePreserving ⟨hp, hpe⟩).ae
      (Measure.quasiMeasurePreserving_snd.ae (sphereLaw_norm d))
  · exfalso
    have hd0 : d = 0 := by omega
    subst hd0
    have h1 : ∀ᵐ s ∂(sphereLaw 0), False := by
      filter_upwards [sphereLaw_norm 0] with θ hθ
      rw [Subsingleton.elim θ 0, norm_zero] at hθ
      exact zero_ne_one hθ
    have h2 : sphereLaw 0 = 0 := by simpa using h1
    rw [h2, Measure.prod_zero] at hpe
    have : IsProbabilityMeasure (ρ.map p) := inferInstance
    rw [hpe] at this
    exact IsProbabilityMeasure.ne_zero (0 : Measure (ℝ × E 0)) rfl

theorem pert_admissible (hd : 0 < d) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) (hsg : Measurable sg)
    {R : ℝ} (hR : ∀ᵐ r ∂μ, |r| ≤ R) : AdmissibleC ρ ν (pert rb R0 T p sg) := by
  have := sphereLaw_prob hd
  refine ⟨pert_meas hp hsg, fun b => ?_⟩
  refine MemLp.of_bound (pert_meas hp hsg b).aestronglyMeasurable R ?_
  have h1 : ∀ᵐ s ∂ρ, |(p s).1| ≤ R :=
    (MeasurePreserving.quasiMeasurePreserving ⟨hp, hpe⟩).ae (Measure.quasiMeasurePreserving_fst.ae hR)
  have h2 : ∀ᵐ s ∂ρ, |(p s).1| ≤ R ∧ ‖(p s).2‖ = 1 := h1.and (ae_dir hp hpe)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with q hq
  unfold pert
  rw [norm_smul, Real.norm_eq_abs]
  split_ifs
  · rw [LinearIsometryEquiv.norm_map, hq.2, mul_one]; exact hq.1
  · rw [hq.2, mul_one]; exact hq.1

/-- For a fixed nuisance the embedding of every view has the law of `r • Θ`. -/
theorem pert_law (hd : 0 < d) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) (hsg : Measurable sg) (b : Bool)
    (u : 𝓤) : ρ.map (fun s => pert rb R0 T p sg b (s, u)) = ρ.map fun s => (p s).1 • (p s).2 := by
  have := sphereLaw_prob hd
  let g : ℝ × E d → E d := fun q => q.1 • (if b = rb ∧ |q.1| ≤ R0 then T (sg u) q.2 else q.2)
  let g' : ℝ × E d → E d := fun q => q.1 • q.2
  have hg' : Measurable g' := measurable_fst.smul measurable_snd
  have hg : Measurable g := by
    have hs : MeasurableSet {q : ℝ × E d | b = rb ∧ |q.1| ≤ R0} :=
      (MeasurableSet.const _).inter (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
    exact measurable_fst.smul (Measurable.ite hs ((T (sg u)).continuous.measurable.comp measurable_snd) measurable_snd)
  have e1 : ρ.map (fun s => pert rb R0 T p sg b (s, u)) = (μ.prod (sphereLaw d)).map g := by
    rw [← hpe, Measure.map_map hg hp]; rfl
  have e2 : (ρ.map fun s => (p s).1 • (p s).2) = (μ.prod (sphereLaw d)).map g' := by
    rw [← hpe, Measure.map_map hg' hp]; rfl
  rw [e1, e2]
  ext B hB
  rw [Measure.map_apply hg hB, Measure.map_apply hg' hB, Measure.prod_apply (hg hB), Measure.prod_apply (hg' hB)]
  refine lintegral_congr fun r => ?_
  by_cases hr : b = rb ∧ |r| ≤ R0
  · have hm : MeasurableSet (Prod.mk r ⁻¹' (g' ⁻¹' B)) := measurable_prodMk_left (hg' hB)
    conv_rhs => rw [← sphereLaw_map (T (sg u)), Measure.map_apply (T (sg u)).continuous.measurable hm]
    congr 1
    ext θ
    simp only [Set.mem_preimage, g, g', if_pos hr]
  · congr 1
    ext θ
    simp only [Set.mem_preimage, g, g', if_neg hr]

theorem pert_mix (hd : 0 < d) (hV : 0 < V) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d))
    (hsg : Measurable sg) :
    (ρ.map fun s => (p s).1 • (p s).2) = (mix V (ρ.prod ν)).map (mixEnc G V (pert rb R0 T p sg)) := by
  have hF : Measurable (mixEnc G V (pert rb R0 T p sg)) :=
    measurable_from_prod_countable_right fun a => pert_meas hp hsg (ty G a)
  have hV' : Nonempty (Fin V) := ⟨⟨0, hV⟩⟩
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin V))) := inferInstance
  ext B hB
  rw [Measure.map_apply hF hB, mix, Measure.prod_apply (hF hB)]
  have h1 : ∀ a : Fin V, (ρ.prod ν) (Prod.mk a ⁻¹' (mixEnc G V (pert rb R0 T p sg) ⁻¹' B))
      = (ρ.map fun s => (p s).1 • (p s).2) B := fun a => by
    rw [Measure.prod_apply_symm (measurable_prodMk_left (hF hB))]
    have h2 : ∀ u : 𝓤, ρ ((fun s => (s, u)) ⁻¹' (Prod.mk a ⁻¹' (mixEnc G V (pert rb R0 T p sg) ⁻¹' B)))
        = (ρ.map fun s => (p s).1 • (p s).2) B := fun u => by
      have h3 : Measurable fun s => pert rb R0 T p sg (ty G a) (s, u) := (pert_meas hp hsg _).comp measurable_prodMk_right
      rw [← pert_law (rb := rb) (R0 := R0) (T := T) (sg := sg) hd hp hpe hsg (ty G a) u, Measure.map_apply h3 hB]
      rfl
    simp_rw [h2]
    simp
  simp_rw [h1]
  simp

/-- The factor of the squared distance of two views, by types and bits. -/
noncomputable def dd (rb : Bool) (c : ℝ) (b b' x x' : Bool) : ℝ :=
  if b = rb then (if b' = rb then (if x = x' then 0 else 4 * (2 * c - c ^ 2)) else 2 * c)
  else if b' = rb then 2 * c else 0

/-- The part of the squared distance that depends on the scene. -/
noncomputable def Zs (R0 : ℝ) (e f : E d) (q : ℝ × E d) : ℝ :=
  (if |q.1| ≤ R0 then q.1 ^ 2 else 0) * ((inner ℝ e q.2 : ℝ) ^ 2 + (inner ℝ f q.2 : ℝ) ^ 2)

/-- `T true` and `T false` are the rotations by `±ε`, with `c = 1 - cos ε`. -/
def IsTurn (e f : E d) (c s : ℝ) (T : Bool → E d ≃ₗᵢ[ℝ] E d) : Prop :=
  ∀ x y, T x y = y + ((-c) • ((inner ℝ e y : ℝ) • e + (inner ℝ f y : ℝ) • f)
    + (if x then s else -s) • ((inner ℝ e y : ℝ) • f - (inner ℝ f y : ℝ) • e))

theorem pert_dist (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) {c s : ℝ} (hs : s ^ 2 = 2 * c - c ^ 2)
    (hT : IsTurn e f c s T) (b b' : Bool) (x : 𝓢) (u u' : 𝓤) :
    ‖pert rb R0 T p sg b (x, u) - pert rb R0 T p sg b' (x, u')‖ ^ 2
      = Zs R0 e f (p x) * dd rb c b b' (sg u) (sg u') := by
  have h1 : ∀ (z : Bool) (y : E d), ‖T z y - y‖ ^ 2 = 2 * c * ((inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2) := fun z y => by
    rw [hT, add_sub_cancel_left, plane_norm he hf hef]
    cases z <;> simp only [if_true, if_false, Bool.false_eq_true] <;> linear_combination ((inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2) * hs
  have h2 : ∀ (z z' : Bool) (y : E d), ‖T z y - T z' y‖ ^ 2 = (if z = z' then 0 else 4 * (2 * c - c ^ 2))
      * ((inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2) := fun z z' y => by
    by_cases hz : z = z'
    · simp [hz]
    · rw [if_neg hz]
      have : T z y - T z' y = (0 : ℝ) • ((inner ℝ e y : ℝ) • e + (inner ℝ f y : ℝ) • f)
          + (if z then 2 * s else -(2 * s)) • ((inner ℝ e y : ℝ) • f - (inner ℝ f y : ℝ) • e) := by
        rw [hT, hT]
        cases z <;> cases z' <;> simp at hz ⊢ <;> module
      rw [this, plane_norm he hf hef]
      cases z <;> simp only [if_true, if_false, Bool.false_eq_true] <;> linear_combination (4 * ((inner ℝ e y : ℝ) ^ 2 + (inner ℝ f y : ℝ) ^ 2)) * hs
  unfold pert Zs dd
  beta_reduce
  simp only
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases hr : |(p x).1| ≤ R0
  · by_cases hb : b = rb <;> by_cases hb' : b' = rb
    · simp only [hb, hb', hr, and_self, if_true, h2]; ring
    · simp only [hb, hb', hr, and_self, false_and, if_true, if_false, h1]; ring
    · simp only [hb, hb', hr, and_self, false_and, if_true, if_false]
      rw [norm_sub_rev, h1]; ring
    · simp [hb, hb']
  · simp [hr]

theorem coin_int (g : Bool → ℝ) : ∫ x, g x ∂coin = (g true + g false) / 2 := by
  have h : ∀ x : Bool, coin.real {x} = 1 / 2 := fun x => by
    rw [Measure.real, coin, uniformOn_univ, Measure.count_singleton]
    simp
  rw [integral_fintype .of_finite]
  simp only [h, Fintype.sum_bool, smul_eq_mul]
  ring

/-- The mean of `dd` over the two bits. -/
noncomputable def md (rb : Bool) (c : ℝ) (b b' : Bool) : ℝ :=
  if b = rb then (if b' = rb then 2 * (2 * c - c ^ 2) else 2 * c) else if b' = rb then 2 * c else 0

theorem dd_mean (hsg : Measurable sg) (hsge : ν.map sg = coin) (c : ℝ) (b b' : Bool) :
    ∫ q : 𝓤 × 𝓤, dd rb c b b' (sg q.1) (sg q.2) ∂(ν.prod ν) = md rb c b b' := by
  have m : MeasurePreserving sg ν coin := ⟨hsg, hsge⟩
  have h := mp_int (m.prod m) (φ := fun q : Bool × Bool => dd rb c b b' q.1 q.2)
    (measurable_of_finite _).aestronglyMeasurable
  refine h.trans ?_
  rw [integral_prod _ .of_finite]
  simp_rw [coin_int]
  unfold dd md
  cases b <;> cases b' <;> cases rb <;> simp <;> ring

theorem Zs_meas : Measurable (Zs R0 e f) := by
  unfold Zs
  refine (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
    (measurable_fst.pow_const 2) measurable_const).mul ?_
  exact Continuous.measurable (by fun_prop)

theorem Zs_mean (hd : 0 < d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) :
    ∫ s, Zs R0 e f (p s) ∂ρ = m2 R0 μ * (2 / d) := by
  have hs := sphereLaw_isDirectionLaw hd
  have := hs.prob
  rw [mp_int (⟨hp, hpe⟩ : MeasurePreserving p ρ (μ.prod (sphereLaw d))) Zs_meas.aestronglyMeasurable]
  unfold Zs
  rw [integral_prod_mul (fun r : ℝ => if |r| ≤ R0 then r ^ 2 else 0)
    fun θ : E d => (inner ℝ e θ : ℝ) ^ 2 + (inner ℝ f θ : ℝ) ^ 2]
  have h1 : ∀ y : E d, Integrable (fun θ => (inner ℝ y θ : ℝ) ^ 2) (sphereLaw d) := fun y =>
    (dir_int hs hd y).congr (ae_of_all _ fun θ => by beta_reduce; rw [real_inner_comm])
  have h2 : ∀ y : E d, ‖y‖ = 1 → ∫ θ, (inner ℝ y θ : ℝ) ^ 2 ∂sphereLaw d = 1 / d := fun y hy => by
    have := hs.sq y
    rw [hy, one_pow] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun θ => by beta_reduce; rw [real_inner_comm])
  rw [integral_add (h1 e) (h1 f), h2 e he, h2 f hf, m2]
  ring

theorem pert_Sm (hd : 0 < d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) {c s : ℝ}
    (hs : s ^ 2 = 2 * c - c ^ 2) (hT : IsTurn e f c s T) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d))
    (hsg : Measurable sg) (hsge : ν.map sg = coin) (b b' : Bool) :
    Sm ρ ν (pert rb R0 T p sg) (fun y => ‖y‖ ^ 2) b b' = m2 R0 μ * (2 / d) * md rb c b b' := by
  unfold Sm
  simp_rw [pert_dist he hf hef hs hT]
  rw [integral_prod_mul (fun s => Zs R0 e f (p s)) fun q : 𝓤 × 𝓤 => dd rb c b b' (sg q.1) (sg q.2),
    Zs_mean hd he hf hp hpe, dd_mean hsg hsge]

variable {ι : Type*} [Fintype ι]

/-- The kernel loses at least the quadratic term, up to a relative error of order `c`. -/
theorem pert_gap (hd : 0 < d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = (0 : ℝ)) {c s : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hs : s ^ 2 = 2 * c - c ^ 2) (hT : IsTurn e f c s T) (hp : Measurable p)
    (hpe : ρ.map p = μ.prod (sphereLaw d)) (hsg : Measurable sg) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hm : AdmissibleC ρ ν (pert rb R0 T p sg)) (b b' : Bool) :
    (curv t w / (2 * d) - (∑ j, w j * t j ^ 4 / 2) * (8 * c * R0 ^ 2))
        * Sm ρ ν (pert rb R0 T p sg) (fun y => ‖y‖ ^ 2) b b'
      ≤ kc (sphereLaw d) t w 0 - Sm ρ ν (pert rb R0 T p sg) (kc (sphereLaw d) t w) b b' := by
  have := sphereLaw_prob hd
  have hKi : Integrable (fun q : 𝓢 × 𝓤 × 𝓤 => kc (sphereLaw d) t w
      (pert rb R0 T p sg b (q.1, q.2.1) - pert rb R0 T p sg b' (q.1, q.2.2))) (ρ.prod (ν.prod ν)) :=
    bdd_int (kc_cont _ t w) (kc_bdd _ t w) (Sm_meas hm.meas b b')
  have h0 : kc (sphereLaw d) t w 0 - Sm ρ ν (pert rb R0 T p sg) (kc (sphereLaw d) t w) b b'
      = ∫ q : 𝓢 × 𝓤 × 𝓤, (kc (sphereLaw d) t w 0 - kc (sphereLaw d) t w
        (pert rb R0 T p sg b (q.1, q.2.1) - pert rb R0 T p sg b' (q.1, q.2.2))) ∂(ρ.prod (ν.prod ν)) := by
    rw [integral_sub (integrable_const _) hKi]
    simp [Sm]
  rw [h0]
  unfold Sm
  rw [← integral_const_mul]
  refine integral_mono_ae ((Sm_sq_int hm b b').const_mul _) ((integrable_const _).sub hKi) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_dir hp hpe)] with q hq
  have h1 := kc_ge hd he t hw (pert rb R0 T p sg b (q.1, q.2.1) - pert rb R0 T p sg b' (q.1, q.2.2))
  have h2 : ‖pert rb R0 T p sg b (q.1, q.2.1) - pert rb R0 T p sg b' (q.1, q.2.2)‖ ^ 2 ≤ 8 * c * R0 ^ 2 := by
    rw [pert_dist he hf hef hs hT]
    have z1 := plane_le he hf hef (p q.1).2
    rw [hq, one_pow] at z1
    have z0 : 0 ≤ (inner ℝ e (p q.1).2 : ℝ) ^ 2 + (inner ℝ f (p q.1).2 : ℝ) ^ 2 := by positivity
    have z2 : (if |(p q.1).1| ≤ R0 then (p q.1).1 ^ 2 else 0) ≤ R0 ^ 2 := by
      split_ifs with h
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      · positivity
    have z3 : Zs R0 e f (p q.1) ≤ R0 ^ 2 := by
      unfold Zs
      calc _ ≤ R0 ^ 2 * 1 := mul_le_mul z2 z1 z0 (sq_nonneg _)
        _ = _ := mul_one _
    have z4 : ∀ x x', 0 ≤ dd rb c b b' x x' ∧ dd rb c b b' x x' ≤ 8 * c := fun x x' => by
      unfold dd
      split_ifs <;> constructor <;> nlinarith
    calc _ ≤ R0 ^ 2 * (8 * c) := mul_le_mul z3 (z4 _ _).2 (z4 _ _).1 (sq_nonneg _)
      _ = _ := by ring
  have h3 : 0 ≤ ∑ j, w j * t j ^ 4 / 2 := sum_nonneg fun j _ => by have := hw j; positivity
  beta_reduce
  refine le_trans ?_ h1
  set Y := ‖pert rb R0 T p sg b (q.1, q.2.1) - pert rb R0 T p sg b' (q.1, q.2.2)‖ with hY
  have h4 : Y ^ 4 ≤ 8 * c * R0 ^ 2 * Y ^ 2 := by
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  linarith

/-- The coefficient of the change of the loss. -/
noncomputable def Bc (rb : Bool) (G V lam C c4 c : ℝ) : ℝ :=
  (if rb then (G - 1) * (2 - c) * (1 - V / (2 * G)) + (V - G) else V - G)
    - lam * (C / 2 - c4 * c) * (2 * G * (V - G)
      + if rb then G * (G - 1) * (2 - c) else (V - G) * (V - G - 1) * (2 - c))

/-- The loss of the rotated encoder. -/
theorem pert_loss (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hd : 0 < d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : inner ℝ e f = (0 : ℝ)) {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : s ^ 2 = 2 * c - c ^ 2)
    (hT : IsTurn e f c s T) (hp : Measurable p) (hpe : ρ.map p = μ.prod (sphereLaw d)) (hsg : Measurable sg)
    (hsge : ν.map sg = coin) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hm : AdmissibleC ρ ν (pert rb R0 T p sg)) :
    lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) (pert rb R0 T p sg)
      ≤ lam * Fq t w N V (Am e t μ)
        + 2 * c * (m2 R0 μ * (2 / d)) / (V * d) * Bc rb G V lam (curv t w) (d * (∑ j, w j * t j ^ 4 / 2) * (8 * R0 ^ 2)) c := by
  have := sphereLaw_prob hd
  have hVp : 0 < V := by omega
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hVp⟩)⟩
  have hφ : Measurable fun s => (p s).1 • (p s).2 := (measurable_fst.comp hp).smul (measurable_snd.comp hp)
  have hKc := kc_cont (sphereLaw d) t w
  have hKb := kc_bdd (sphereLaw d) t w
  have hLc := kc_cont (sphereLaw d) t fun j => w j * gauss (t j)
  have hLb := kc_bdd (sphereLaw d) t fun j => w j * gauss (t j)
  have hcard : ((Fintype.card (Fin N × Fin V) : ℕ) : ℝ) = N * V := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hV' : (0 : ℝ) < V := by exact_mod_cast hVp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG0
  have te : (test (M := Fin N × Fin V) (sphereLaw d) t w) = fun z => quad (kc (sphereLaw d) t w)
      (kc (sphereLaw d) t fun j => w j * gauss (t j)) (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2) z :=
    funext fun z => by rw [test_eq, hcard]
  have i2 := (int_quad (P := (Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν)) hKc hLc hKb
    hLb (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2) (z := fun q => viewsC G (pert rb R0 T p sg) q.1 q.2)
    fun a => viewsC_meas hm.meas a).1
  have hF := radial_eq (N := N) (V := V) (ρ := ρ) hN0 hVp hd he t w hp hpe
  have hz := frozen_quadC (N := N) hVp hm.meas hφ (pert_mix (G := G) (ν := ν) (rb := rb) (R0 := R0) (T := T) hd hVp hp hpe hsg)
    hKc hLc hKb hLb (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2)
  rw [te] at hF ⊢
  beta_reduce at hF
  rw [hF] at hz
  unfold lossC
  rw [integral_add (int_invC hm hG0 hG).1 (i2.const_mul lam), (int_invC hm hG0 hG).2, integral_const_mul]
  set J : ℝ := ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else kc (sphereLaw d) t w 0
    - Sm ρ ν (pert rb R0 T p sg) (kc (sphereLaw d) t w) (ty G v) (ty G v') with hJ
  set c4 : ℝ := ∑ j, w j * t j ^ 4 / 2 with hc4
  have hJS : (curv t w / (2 * d) - c4 * (8 * c * R0 ^ 2)) * SC ρ ν G V (pert rb R0 T p sg) ≤ J := by
    rw [hJ, SC, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v' _ => ?_
    split_ifs
    · simp
    · exact pert_gap hd he hf hef hc0 hc1 hs hT hp hpe hsg t hw hm _ _
  have hS := pert_Sm (rb := rb) (R0 := R0) (ν := ν) hd he hf hef hs hT hp hpe hsg hsge
  rw [SC_eq hm hG, hS, hS, hS] at hJS
  rw [IC, hS, hS]
  generalize m2 R0 μ * (2 / d) = q at hJS ⊢
  have hz' : ∫ q : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), quad (kc (sphereLaw d) t w)
      (kc (sphereLaw d) t fun j => w j * gauss (t j)) (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2)
      (viewsC G (pert rb R0 T p sg) q.1 q.2) ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
      = Fq t w N V (Am e t μ) - J / V := by
    have : (N : ℝ) * J / (N * V) = J / V := by field_simp
    rw [this] at hz
    unfold Am
    linarith
  rw [hz']
  have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hJS hV'.le) hlam
  have h2 : N * Ival G V (q * md rb c true true) (q * md rb c false true) / (N * V * d)
      - lam * ((curv t w / (2 * d) - c4 * (8 * c * R0 ^ 2)) * (G * (G - 1) * (q * md rb c true true)
        + G * (V - G) * (q * md rb c false true + q * md rb c false true)
        + (V - G) * (V - G - 1) * (q * md rb c false false)) / V)
      = 2 * c * q / (V * d) * Bc rb G V lam (curv t w) (d * c4 * (8 * R0 ^ 2)) c := by
    cases rb
    · simp only [Ival, md, Bc, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false]
      field_simp <;> ring
    · simp only [Ival, md, Bc, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false]
      field_simp <;> ring
  linarith

end Pert

/-! ## The theorem -/

section Final

variable {𝓢 𝓤 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓤] {ρ : Measure 𝓢} {ν : Measure 𝓤}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {N V G d : ℕ} {ι : Type*} [Fintype ι] {t w : ι → ℝ}

/-- Radii cut at `k`: the value of any function of the scene is a limit of values of laws with bounded support. -/
theorem fun_value_ge {e : E d} (hd : 0 < d) {φ : 𝓢 → E d} (hφ : Measurable φ) {N V I : ℝ}
    (hI : ∀ μ, Bdd μ → I ≤ Fq t w N V (Am e t μ)) : I ≤ Fq t w N V fun j => ∫ s, Jd e (t j * ‖φ s‖) ∂ρ := by
  have hm : ∀ k : ℕ, Measurable fun s => min ‖φ s‖ (k : ℝ) := fun k => hφ.norm.min measurable_const
  have hJ : ∀ j, Measurable fun r : ℝ => Jd e (t j * r) := fun j =>
    (Jd_cont hd e).measurable.comp (measurable_const_mul (t j))
  have h1 : ∀ k : ℕ, I ≤ Fq t w N V fun j => ∫ s, Jd e (t j * min ‖φ s‖ (k : ℝ)) ∂ρ := fun k => by
    have h2 := hI (ρ.map fun s => min ‖φ s‖ (k : ℝ)) ⟨inferInstance, k, by
      rw [ae_map_iff (hm k).aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
      refine ae_of_all _ fun s => ?_
      rw [abs_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg k))]
      exact min_le_right _ _⟩
    have h3 : Am e t (ρ.map fun s => min ‖φ s‖ (k : ℝ)) = fun j => ∫ s, Jd e (t j * min ‖φ s‖ (k : ℝ)) ∂ρ :=
      funext fun j => integral_map (hm k).aemeasurable (hJ j).aestronglyMeasurable
    rwa [h3] at h2
  have h2 : Tendsto (fun k : ℕ => fun j => ∫ s, Jd e (t j * min ‖φ s‖ (k : ℝ)) ∂ρ) atTop
      (𝓝 fun j => ∫ s, Jd e (t j * ‖φ s‖) ∂ρ) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ((hJ j).comp (hm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun s => Jd_bdd hd e _) (ae_of_all _ fun s => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_ge ‖φ s‖
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [min_eq_left (hK.trans (by exact_mod_cast hk))]
  exact ge_of_tendsto' (((Fq_cont t w N V).tendsto _).comp h2) h1

/-- The coefficient of the change is negative for small angles above the threshold. -/
theorem exists_angle (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) {lam C : ℝ}
    (hcond : min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)) < lam * C) (c4 : ℝ) :
    ∃ rb : Bool, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Bc rb G V lam C c4 c < 0 := by
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hV' : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hVG : (V : ℝ) / G * G = V := div_mul_cancel₀ _ (by linarith)
  have hneg : ∃ rb : Bool, Bc rb G V lam C c4 0 < 0 := by
    have hglob : ((G : ℝ) - 2 + V / G) / (G * (V - 1)) < lam * C → Bc true G V lam C c4 0 < 0 := fun h => by
      rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))] at h
      have e : Bc true G V lam C c4 0 = (G - 2 + V / G) - lam * C * (G * (V - 1)) := by
        simp only [Bc, if_true]
        field_simp <;> ring
      rw [e]; linarith
    rcases min_lt_iff.1 hcond with h | h
    · exact ⟨true, hglob h⟩
    · rcases eq_or_lt_of_le hG with h1 | h1
      · refine ⟨true, hglob (lt_of_le_of_lt ?_ h)⟩
        subst h1
        rw [div_self (by linarith), div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      · refine ⟨false, ?_⟩
        rw [div_lt_iff₀ (by linarith)] at h
        have h2 : (0 : ℝ) < V - G := by
          have : (G : ℝ) < V := by exact_mod_cast h1
          linarith
        have e : Bc false G V lam C c4 0 = (V - G) * (1 - lam * C * (V - 1)) := by
          simp only [Bc, Bool.false_eq_true, if_false]
          ring
        rw [e]
        exact mul_neg_of_pos_of_neg h2 (by linarith)
  obtain ⟨rb, hrb⟩ := hneg
  have hcont : Continuous fun c : ℝ => Bc rb G V lam C c4 c := by
    cases rb
    · simp only [Bc, Bool.false_eq_true, if_false]; fun_prop
    · simp only [Bc, if_true]; fun_prop
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), Bc rb G V lam C c4 c < 0 := (hcont.tendsto 0).eventually (gt_mem_nhds hrb)
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), Bc rb G V lam C c4 c < 0 := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc, hc'⟩ := (h2.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨rb, c, hc'.1, hc'.2, hc⟩

/-- **Theorem 3, sharpness, for general nodes.** The scene and the nuisance have laws without atoms, `d ≥ 2`, `N ≥ 2`,
one normality test on all views, directions uniform on the unit sphere. If `lam * C` is larger than the bound of
Theorem 2, some encoder has a loss that is smaller, by a fixed amount, than the loss of every invariant encoder. The
invariant encoders are only assumed to be measurable. -/
theorem sharpness [StandardBorelSpace 𝓢] [NullSingletonClass ρ] [StandardBorelSpace 𝓤] [NullSingletonClass ν]
    (hN : 2 ≤ N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 2 ≤ d) (hn : GoodNodes t w) {lam : ℝ}
    (hcond : min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)) < lam * curv t w) :
    ∃ h : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h ∧ ¬ InvariantC ρ ν G V h ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) → InvariantC ρ ν G V h' →
        lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h + δ
          ≤ lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h' := by
  have hd0 : 0 < d := by omega
  have := sphereLaw_prob hd0
  have hN0 : 0 < N := by omega
  have hV0 : 0 < V := by omega
  obtain ⟨e, f, he, hf, hef⟩ := exists_plane hd
  have hdec := Jd_tendsto hd0 he hf hef
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hV' : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hC := hn.curv_pos
  have hlam : 0 < lam := by
    have h1 : 0 ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)) := by
      refine le_min (div_nonneg ?_ (mul_nonneg (by linarith) (by linarith))) (div_nonneg one_pos.le (by linarith))
      rcases eq_or_lt_of_le hG' with h2 | h2
      · rw [← h2]; linarith
      · have h3 : (2 : ℝ) ≤ G := by exact_mod_cast (by exact_mod_cast h2 : 1 < G)
        have : 0 ≤ (V : ℝ) / G := by positivity
        linarith
    by_contra hl
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hl) hC.le
    linarith
  -- the infimum over the laws with bounded support
  obtain ⟨D, hD, μ₁, hμ₁, hlt⟩ := exists_star (N := N) (V := V) hd0 he hdec hn (by linarith) hN'
  let S : Set ℝ := {x | ∃ μ, Bdd μ ∧ Fq t w N V (Am e t μ) = x}
  have hSb : BddBelow S := ⟨_, by rintro _ ⟨μ, _, rfl⟩; exact Fq_lower hn.nonneg (by linarith) (by linarith) _⟩
  have hSn : S.Nonempty := ⟨_, μ₁, hμ₁, rfl⟩
  have hI : ∀ μ, Bdd μ → sInf S ≤ Fq t w N V (Am e t μ) := fun μ hμ => csInf_le hSb ⟨μ, hμ, rfl⟩
  set I := sInf S with hIdef
  have hID : I < D := (hI μ₁ hμ₁).trans_lt hlt
  obtain ⟨R0, κ, hR0, hκ, hshell⟩ := shell (N := N) (V := V) hd0 he hdec hn (by linarith) hN' hD
    (show 0 < (D - I) / 2 by linarith)
  obtain ⟨rb, c, hc0, hc1, hB⟩ := exists_angle hG0 hG hV hcond (d * (∑ j, w j * t j ^ 4 / 2) * (8 * R0 ^ 2))
  set B := Bc rb G V lam (curv t w) (d * (∑ j, w j * t j ^ 4 / 2) * (8 * R0 ^ 2)) c with hBdef
  have hV0' : (0 : ℝ) < V := by linarith
  set g0 : ℝ := 2 * c * (κ * (2 / d)) / (V * d) * (-B) with hg0
  have hg : 0 < g0 := mul_pos (by positivity) (by linarith)
  -- a law that is almost optimal
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hμI⟩ := exists_lt_of_csInf_lt hSn
    (show sInf S < I + min ((D - I) / 2) (g0 / (2 * lam)) from
      lt_add_of_pos_right _ (lt_min (by linarith) (by positivity)))
  have hμp := hμ.1
  obtain ⟨R, hR⟩ := hμ.2
  have h1 : Fq t w N V (Am e t μ) < D - (D - I) / 2 := by
    have := min_le_left ((D - I) / 2) (g0 / (2 * lam)); linarith
  have h2 : lam * Fq t w N V (Am e t μ) < lam * I + g0 / 2 := by
    have h3 := min_le_right ((D - I) / 2) (g0 / (2 * lam))
    have h4 : lam * Fq t w N V (Am e t μ) < lam * (I + g0 / (2 * lam)) := mul_lt_mul_of_pos_left (by linarith) hlam
    have h5 : lam * (I + g0 / (2 * lam)) = lam * I + g0 / 2 := by field_simp
    linarith
  have hκ' := hshell μ hμp h1
  -- the encoder
  obtain ⟨p, hp, hpe⟩ := exists_map_eq ρ (μ.prod (sphereLaw d))
  obtain ⟨sg, hsg, hsge⟩ := exists_map_eq ν coin
  have hs : √(2 * c - c ^ 2) ^ 2 = 2 * c - c ^ 2 := Real.sq_sqrt (by nlinarith)
  set s := √(2 * c - c ^ 2) with hsdef
  obtain ⟨T1, hT1⟩ := exists_turn he hf hef (c := 1 - c) (s := s) (by rw [hs]; ring)
  obtain ⟨T2, hT2⟩ := exists_turn he hf hef (c := 1 - c) (s := -s) (by rw [neg_sq, hs]; ring)
  let T : Bool → E d ≃ₗᵢ[ℝ] E d := fun x => if x then T1 else T2
  have hT : IsTurn e f c s T := fun x y => by
    have hc : 1 - c - 1 = -c := by ring
    cases x
    · simp only [T, Bool.false_eq_true, if_false, hT2, hc]
    · simp only [T, if_true, hT1, hc]
  have hm : AdmissibleC ρ ν (pert rb R0 T p sg) := pert_admissible hd0 hp hpe hsg hR
  have hl := pert_loss (N := N) hN0 hG0 hG hd0 he hf hef hc0.le hc1.le hs hT hp hpe hsg hsge t hn.nonneg hlam.le hm
  rw [← hBdef] at hl
  have hgain : 2 * c * (m2 R0 μ * (2 / d)) / (V * d) * B ≤ -g0 := by
    have h3 : 2 * c * (κ * (2 / d)) / (V * d) ≤ 2 * c * (m2 R0 μ * (2 / d)) / (V * d) := by gcongr
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ -B by linarith)
    rw [hg0]
    linarith
  have hall : ∀ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) → InvariantC ρ ν G V h' →
      lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) (pert rb R0 T p sg) + g0 / 2
        ≤ lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h' := fun h' hm' hi => by
    obtain ⟨φ, hφ, hle⟩ := invariantC_loss_ge (N := N) (e := e) hN0 hG0 hG hd0 he t hn.nonneg hlam.le hV hm' hi
    have h3 := mul_le_mul_of_nonneg_left (fun_value_ge (ρ := ρ) (t := t) (w := w) (N := N) (V := V) hd0 hφ hI) hlam.le
    linarith
  refine ⟨pert rb R0 T p sg, hm, fun hi => ?_, g0 / 2, by linarith, hall⟩
  have := hall _ hm.meas hi
  linarith

end Final

/-! ## The nodes of the code: `t j = 3 j / 16`, `j = 0, ..., 16`, trapezoidal weights times the normal density -/

section Code

/-- The factors of the trapezoidal rule. -/
noncomputable def trap (j : ℕ) : ℝ := if j = 0 ∨ j = 16 then 1 else 2

/-- The nodes of the code. -/
noncomputable def codeT (j : Fin 17) : ℝ := 3 * (j : ℕ) / 16

/-- The weights of the code. -/
noncomputable def codeW (j : Fin 17) : ℝ := 3 / 16 * trap j * gauss (codeT j)

theorem trap_pos (j : ℕ) : 0 < trap j := by unfold trap; split_ifs <;> norm_num

theorem gauss_node (j : ℕ) : gauss (3 * j / 16) = Real.exp (-9 / 512) ^ (j ^ 2) := by
  unfold gauss
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem node_lower : (503 / 512 : ℝ) ≤ Real.exp (-9 / 512) := by
  have := Real.add_one_le_exp (-9 / 512 : ℝ)
  linarith

theorem node_upper : Real.exp (-9 / 512) ^ 2 ≤ (262144 / 271441 : ℝ) := by
  have h1 : Real.exp (-9 / 512) = (Real.exp (9 / 512))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have h2 : (521 / 512 : ℝ) ≤ Real.exp (9 / 512) := by
    have := Real.add_one_le_exp (9 / 512 : ℝ)
    linarith
  have h3 : Real.exp (-9 / 512) ≤ 512 / 521 := by
    rw [h1]
    exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  calc _ ≤ (512 / 521 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h3 2
    _ = _ := by norm_num

theorem code_curv : curv codeT codeW
    = 27 / 4096 * ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2) := by
  unfold curv
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => 27 / 4096 * (trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2)))]
  refine sum_congr rfl fun j _ => ?_
  rw [codeW, codeT, gauss_node]
  ring

/-- For the nodes of the code `λ C` exceeds `1 / 7` at `λ = 1 / 10`. -/
theorem code_curv_lower : 10 / 7 < curv codeT codeW := by
  rw [code_curv]
  have h1 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (503 / 512 : ℝ) ^ (j ^ 2)
      ≤ ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) node_lower _)
      (mul_nonneg (trap_pos j).le (sq_nonneg _))
  have h2 : (10 / 7 * (4096 / 27) : ℝ) < ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (503 / 512 : ℝ) ^ (j ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, trap]
    norm_num
  linarith

theorem code_nodes : GoodNodes codeT codeW := by
  refine ⟨fun j => ?_, ?_, ⟨1, 2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (trap_pos _).le) (gauss_pos _).le
  · have e1 : ∑ j, codeW j * codeT j ^ 2 * gauss (codeT j)
        = 27 / 4096 * ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (Real.exp (-9 / 512) ^ 2) ^ (j ^ 2) := by
      rw [mul_sum, ← Fin.sum_univ_eq_sum_range
        (fun j : ℕ => 27 / 4096 * (trap j * (j : ℝ) ^ 2 * (Real.exp (-9 / 512) ^ 2) ^ (j ^ 2)))]
      refine sum_congr rfl fun j _ => ?_
      rw [codeW, codeT, gauss_node, ← pow_mul, mul_comm 2, pow_mul]
      ring
    rw [e1, code_curv]
    have h1 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (503 / 512 : ℝ) ^ (j ^ 2)
        ≤ ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * Real.exp (-9 / 512) ^ (j ^ 2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) node_lower _)
        (mul_nonneg (trap_pos j).le (sq_nonneg _))
    have h2 : ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (Real.exp (-9 / 512) ^ 2) ^ (j ^ 2)
        ≤ ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (262144 / 271441 : ℝ) ^ (j ^ 2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) node_upper _)
        (mul_nonneg (trap_pos j).le (sq_nonneg _))
    have h3 : 2 * ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (262144 / 271441 : ℝ) ^ (j ^ 2)
        < ∑ j ∈ range 17, trap j * (j : ℝ) ^ 2 * (503 / 512 : ℝ) ^ (j ^ 2) := by
      simp only [sum_range_succ, sum_range_zero, trap]
      norm_num
    linarith
  · norm_num [codeT]
  · norm_num [codeT]
  · norm_num [codeT]
  · exact mul_pos (mul_pos (by norm_num) (trap_pos _)) (gauss_pos _)
  · exact mul_pos (mul_pos (by norm_num) (trap_pos _)) (gauss_pos _)

variable {𝓢 𝓤 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓤] {ρ : Measure 𝓢} {ν : Measure 𝓤}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {N V G d : ℕ}

/-- **Theorem 3, sharpness, for the nodes and weights of the code.** -/
theorem sharpness_code [StandardBorelSpace 𝓢] [NullSingletonClass ρ] [StandardBorelSpace 𝓤] [NullSingletonClass ν]
    (hN : 2 ≤ N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 2 ≤ d) {lam : ℝ}
    (hcond : min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)) < lam * curv codeT codeW) :
    ∃ h : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h ∧ ¬ InvariantC ρ ν G V h ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) → InvariantC ρ ν G V h' →
        lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) codeT codeW) h + δ
          ≤ lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) codeT codeW) h' :=
  sharpness hN hG0 hG hV hd code_nodes hcond

/-- An instance with the nodes of the code: scene and nuisance uniform in `[0, 1]`, batches of `256`, `2 + 6` views,
dimension `2`, weight `1 / 10`. -/
theorem instance_sharpness :
    ∃ h : Bool → unitInterval × unitInterval → E 2, AdmissibleC (volume : Measure unitInterval) (volume : Measure unitInterval) h ∧
      ¬ InvariantC (volume : Measure unitInterval) (volume : Measure unitInterval) 2 8 h ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ h' : Bool → unitInterval × unitInterval → E 2, (∀ b, Measurable (h' b)) →
        InvariantC (volume : Measure unitInterval) (volume : Measure unitInterval) 2 8 h' →
        lossC volume volume 2 (1 / 10) (test (M := Fin 256 × Fin 8) (sphereLaw 2) codeT codeW) h + δ
          ≤ lossC volume volume 2 (1 / 10) (test (M := Fin 256 × Fin 8) (sphereLaw 2) codeT codeW) h' := by
  refine sharpness_code (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl ?_
  refine (min_le_right _ _).trans_lt ?_
  have := code_curv_lower
  norm_num
  linarith

end Code

end SigregWeight
