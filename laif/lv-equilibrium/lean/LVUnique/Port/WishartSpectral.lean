/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/
-- Ported from CslibFrontier/Foundations/Probability/Gaussian/WishartSpectral.lean

import LVUnique.Port.Gordon
import LVUnique.Port.Moments
import LVUnique.Port.Multivariate

set_option maxHeartbeats 1600000

namespace ProbabilityTheory

open MeasureTheory Matrix Real Set Module
open scoped RealInnerProductSpace

section GaussianNormExpectation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second moment of the Euclidean norm under `stdGaussian E`: `E[‖x‖²] = finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hmp (i : Fin (finrank ℝ E)) :
      MeasurePreserving (fun x : E => ⟪b i, x⟫) (stdGaussian E) (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit (b.orthonormal.1 i)⟩
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ fun i _ => by
    simpa [Function.comp_def] using (hmp i).integrable_comp_of_integrable
      (by simpa using (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq)]
  have hcoord (i : Fin (finrank ℝ E)) : ∫ x, ⟪b i, x⟫ ^ 2 ∂stdGaussian E = 1 := by
    rw [← integral_sq_gaussianReal, ← (hmp i).map_eq,
      integral_map (hmp i).measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  simp [hcoord]

/-- Cauchy–Schwarz bound on the expected Euclidean norm: `E[‖x‖] ≤ √(finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le :
    ∫ x, ‖x‖ ∂stdGaussian E ≤ √(finrank ℝ E) := by
  have hmem : MemLp (fun x : E => ‖x‖) 2 (stdGaussian E) := IsGaussian.memLp_two_id.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (f := fun x : E => ‖x‖) (g := fun _ : E => (1 : ℝ))
    .two_two (by simpa using hmem) (by simpa using memLp_const (1 : ℝ))
  have h1 : (∫ _ : E, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂stdGaussian E) ^ (1 / (2 : ℝ)) = 1 := by
    simp [probReal_univ]
  rw [h1, mul_one] at hcs
  simp only [norm_norm, norm_one, mul_one, Real.rpow_two, integral_norm_sq_stdGaussian] at hcs
  rwa [← Real.sqrt_eq_rpow] at hcs

end GaussianNormExpectation

section ExtremeSingularValues

variable {R r : ℕ}

private abbrev Euclid (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def flatMulVec (G : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    Euclid (Fin R) :=
  WithLp.toLp 2 fun i => ∑ j, G.ofLp (i, j) * u.ofLp j

private noncomputable def outerVec (u : Euclid (Fin r)) (v : Euclid (Fin R)) :
    Euclid (Fin R × Fin r) :=
  WithLp.toLp 2 fun p => v.ofLp p.1 * u.ofLp p.2

private theorem inner_outerVec (u : Euclid (Fin r)) (v : Euclid (Fin R))
    (G : Euclid (Fin R × Fin r)) :
    ⟪outerVec u v, G⟫ = ⟪v, flatMulVec G u⟫ := by
  simp only [outerVec, flatMulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem norm_flatMulVec_le (G : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    ‖flatMulVec G u‖ ≤ ‖G‖ * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg G) (norm_nonneg u))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [flatMulVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => G.ofLp (i, j)) (fun j => u.ofLp j)

private theorem abs_norm_flatMulVec_sub_left (G G' : Euclid (Fin R × Fin r)) (u : Euclid (Fin r)) :
    |‖flatMulVec G u‖ - ‖flatMulVec G' u‖| ≤ ‖G - G'‖ * ‖u‖ := by
  have hsub : flatMulVec G u - flatMulVec G' u = flatMulVec (G - G') u := by
    ext i
    simp only [PiLp.sub_apply, flatMulVec, WithLp.ofLp_toLp, ← Finset.sum_sub_distrib, ← sub_mul]
  exact (abs_norm_sub_norm_le _ _).trans (hsub ▸ norm_flatMulVec_le (G - G') u)

private theorem iSup_add_inner_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] (c : ℝ) (w : F) :
    ⨆ v : Metric.sphere (0 : F) 1, (c + ⟪v.val, w⟫) = c + ‖w‖ := by
  have hup (v : Metric.sphere (0 : F) 1) : c + ⟪v.val, w⟫ ≤ c + ‖w‖ := by
    have h1 : ⟪v.val, w⟫ ≤ ‖w‖ := by
      simpa [norm_eq_of_mem_sphere] using real_inner_le_norm v.val w
    linarith
  have : Nonempty (Metric.sphere (0 : F) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine (ciSup_le hup).antisymm ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hup⟩
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩ ?_
    simp [real_inner_smul_left, sq, hw]

private theorem norm_pair_sub_sq {u u' : Euclid (Fin r)} {v v' : Euclid (Fin R)}
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    ‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u', v')‖ ^ 2 =
      ‖outerVec u v - outerVec u' v'‖ ^ 2 + 2 * ((1 - ⟪u, u'⟫) * (1 - ⟪v, v'⟫)) := by
  have houter (a b : Euclid (Fin r)) (c d : Euclid (Fin R)) :
      ⟪outerVec a c, outerVec b d⟫ = ⟪a, b⟫ * ⟪c, d⟫ := by
    rw [mul_comm ⟪a, b⟫]
    simp only [outerVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    WithLp.prod_inner_apply, houter, real_inner_comm u u', real_inner_comm v v']
  simp only [real_inner_self_eq_norm_sq, hu, hu', hv, hv']
  ring

private noncomputable def extremeSing (ε : ℝ) (G : Euclid (Fin R × Fin r)) : ℝ :=
  ⨆ u : Metric.sphere (0 : Euclid (Fin r)) 1, ε * ‖flatMulVec G u‖

private theorem sign_mul_le {ε a b c : ℝ} (hε : ε = 1 ∨ ε = -1) (h : |a - b| ≤ c) :
    ε * a ≤ ε * b + c := by
  rcases hε with rfl | rfl <;> linarith [abs_le.1 h]

private theorem le_extremeSing {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (G : Euclid (Fin R × Fin r))
    {u : Euclid (Fin r)} (hu : ‖u‖ = 1) :
    ε * ‖flatMulVec G u‖ ≤ extremeSing ε G := by
  refine le_ciSup (f := fun u : Metric.sphere (0 : Euclid (Fin r)) 1 => ε * ‖flatMulVec G u‖)
    ⟨‖G‖, ?_⟩ ⟨u, by simpa⟩
  rintro _ ⟨v, rfl⟩
  have hle : |‖flatMulVec G v‖ - 0| ≤ ‖G‖ := by
    simpa [norm_eq_of_mem_sphere] using norm_flatMulVec_le G v
  simpa using sign_mul_le hε hle

private theorem lipschitz_extremeSing [NeZero r] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    LipschitzWith 1 (extremeSing ε : Euclid (Fin R × Fin r) → ℝ) := by
  have : Nontrivial (Euclid (Fin r)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    simpa [finrank_euclideanSpace_fin] using NeZero.pos r)
  have : Nonempty (Metric.sphere (0 : Euclid (Fin r)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine LipschitzWith.of_le_add fun G G' => ciSup_le fun u => ?_
  calc ε * ‖flatMulVec G u‖
      ≤ ε * ‖flatMulVec G' u‖ + ‖G - G'‖ * ‖u.val‖ :=
        sign_mul_le hε (abs_norm_flatMulVec_sub_left ..)
    _ ≤ extremeSing ε G' + dist G G' := by
        rw [norm_eq_of_mem_sphere, mul_one, ← dist_eq_norm]
        gcongr
        exact le_extremeSing hε G' (norm_eq_of_mem_sphere u)

private theorem integral_extremeSing_le [NeZero r] [NeZero R] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∫ G, extremeSing ε G ∂stdGaussian (Euclid (Fin R × Fin r)) ≤
      ∫ h, ‖h‖ ∂stdGaussian (Euclid (Fin r)) + ε * ∫ g, ‖g‖ ∂stdGaussian (Euclid (Fin R)) := by
  let Sr := Metric.sphere (0 : Euclid (Fin r)) 1
  let SR := Metric.sphere (0 : Euclid (Fin R)) 1
  have : Nontrivial (Euclid (Fin r)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).symm ▸ NeZero.pos r)
  have : Nontrivial (Euclid (Fin R)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).symm ▸ NeZero.pos R)
  have : Nonempty Sr := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty SR := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hx_c : Continuous (Function.uncurry fun (u : Sr) (v : SR) => outerVec u.val v.val) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
      ((continuous_apply p.1).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))).mul ((continuous_apply p.2).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_fst))))
  have hcmp := gordon_comparison (ε := ε) (x := fun (u : Sr) (v : SR) => outerVec u.val v.val)
    (y := fun (u : Sr) (v : SR) => WithLp.toLp 2 (u.val, v.val)) hεabs hx_c
    ((WithLp.prod_continuous_toLp 2 _ _).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
    (fun u v v' => le_of_eq <| congrArg (ε * ·) <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
      by
        rw [norm_pair_sub_sq (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u)
          (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere v'), real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere]
        ring)
    (fun u v u' v' _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [norm_pair_sub_sq (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u')
        (norm_eq_of_mem_sphere v) (norm_eq_of_mem_sphere v')]
      have hsub {n : ℕ} (a b : Metric.sphere (0 : Euclid (Fin n)) 1) : 0 ≤ 1 - ⟪a.val, b.val⟫ :=
        sub_nonneg.2 (by simpa [norm_eq_of_mem_sphere] using real_inner_le_norm a.val b.val)
      linarith [mul_nonneg (hsub u u') (hsub v v')])
  have hlhs (G) : (⨆ u : Sr, ε * ⨆ v : SR, ⟪outerVec u.val v.val, G⟫) = extremeSing ε G := by
    simp only [extremeSing, Sr, inner_outerVec, show ∀ w : Euclid (Fin R),
      (⨆ v : SR, ⟪v.val, w⟫) = ‖w‖ from fun w => by simpa using iSup_add_inner_sphere 0 w]
  have hrhs (ω : WithLp 2 (Euclid (Fin r) × Euclid (Fin R))) :
      (⨆ u : Sr, ε * ⨆ v : SR, ⟪WithLp.toLp 2 (u.val, v.val), ω⟫) = ‖ω.fst‖ + ε * ‖ω.snd‖ := by
    simp_rw [show ∀ (u : Sr) (v : SR),
        ⟪WithLp.toLp 2 (u.val, v.val), ω⟫ = ⟪u.val, ω.fst⟫ + ⟪v.val, ω.snd⟫ from
        fun _ _ => by simp [WithLp.prod_inner_apply],
      show ∀ u : Sr, (⨆ v : SR, ⟪u.val, ω.fst⟫ + ⟪v.val, ω.snd⟫) = ⟪u.val, ω.fst⟫ + ‖ω.snd‖ from
        fun _ => iSup_add_inner_sphere _ _,
      show ∀ u : Sr, ε * (⟪u.val, ω.fst⟫ + ‖ω.snd‖) = ε * ‖ω.snd‖ + ⟪u.val, ε • ω.fst⟫ from
        fun u => by linarith [real_inner_smul_right u.val ω.fst ε]]
    rw [iSup_add_inner_sphere (ε * ‖ω.snd‖) (ε • ω.fst), norm_smul, Real.norm_eq_abs, hεabs,
      one_mul, add_comm]
  have hmp := measurePreserving_ofLp_stdGaussian (F₁ := Euclid (Fin r)) (F₂ := Euclid (Fin R))
  have hfst := measurePreserving_fst.comp hmp
  have hsnd := measurePreserving_snd.comp hmp
  simp_rw [hlhs, hrhs] at hcmp
  rw [integral_add
      (by simpa [Function.comp_def] using
        hfst.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm)
      (by simpa [Function.comp_def] using
        (hsnd.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm).const_mul ε),
    integral_const_mul] at hcmp
  rwa [← hfst.map_eq, ← hsnd.map_eq,
    integral_map hfst.measurable.aemeasurable continuous_norm.aestronglyMeasurable,
    integral_map hsnd.measurable.aemeasurable continuous_norm.aestronglyMeasurable]

end ExtremeSingularValues

/-- The upper singular value bound for a square matrix of independent standard normals. -/
theorem gaussianMatrix_opNorm_tail {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → Fin n → Fin n → ℝ}
    (hG : MeasurePreserving G μ
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * √(n : ℝ) + t < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (G ω))‖} ≤
      exp (-t ^ 2 / 2) := by
  let unc (f : Fin n → Fin n → ℝ) (p : Fin n × Fin n) := f p.1 p.2
  have hunc : Measurable unc :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hflat : MeasurePreserving unc
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1) := by
    refine ⟨hunc, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hunc (.univ_pi hs),
      show unc ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) from
        Set.ext fun f => by simp [unc],
      Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _
  have hpi := (measurePreserving_toLp_pi_gaussianReal (Fin n × Fin n)).comp (hflat.comp hG)
  have hlip := lipschitz_extremeSing (R := n) (r := n) (ε := 1) (.inl rfl)
  let m := ∫ g, extremeSing 1 g ∂stdGaussian (Euclid (Fin n × Fin n))
  have hmean : m ≤ 2 * √(n : ℝ) := by
    have hu : ∫ x, ‖x‖ ∂stdGaussian (Euclid (Fin n)) ≤ √(n : ℝ) := by
      simpa [finrank_euclideanSpace_fin] using integral_norm_stdGaussian_le (E := Euclid (Fin n))
    exact (integral_extremeSing_le (R := n) (r := n) (ε := 1) (.inl rfl)).trans (by linarith)
  have htail : (stdGaussian (Euclid (Fin n × Fin n))).real
      {g | m + t ≤ extremeSing 1 g} ≤ exp (-t ^ 2 / 2) := by
    simpa [m, le_sub_iff_add_le'] using (hasSubgaussianMGF_stdGaussian hlip).measure_ge_le ht
  have hclosed : MeasurableSet {g : Euclid (Fin n × Fin n) | m + t ≤ extremeSing 1 g} :=
    (isClosed_le continuous_const hlip.continuous).measurableSet
  rw [← hpi.measureReal_preimage hclosed.nullMeasurableSet] at htail
  refine le_trans (measureReal_mono ?_) htail
  intro ω hω
  change 2 * √(n : ℝ) + t < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of (G ω))‖ at hω
  change m + t ≤ extremeSing 1 (WithLp.toLp 2 (unc (G ω)))
  by_contra! hsmall
  apply (not_le_of_gt hω)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  have hle := le_extremeSing (ε := 1) (.inl rfl) (WithLp.toLp 2 (unc (G ω))) hu
  rw [one_mul] at hle
  change ‖flatMulVec (WithLp.toLp 2 (unc (G ω))) u‖ ≤ 2 * √(n : ℝ) + t
  exact hle.trans (hsmall.le.trans (add_le_add_left hmean _))

end ProbabilityTheory
