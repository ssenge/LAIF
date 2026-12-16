import Mathlib
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

section Gauss
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type} [Fintype κ] {X : κ → Ω → ℝ} {v : ℝ≥0}

lemma hasGaussianLaw_of_law (hmeas : ∀ a, Measurable (X a)) (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v)
    (a : κ) : HasGaussianLaw (X a) P := by
  haveI : IsGaussian (P.map (X a)) := by rw [hlaw]; infer_instance
  exact IsGaussian.hasGaussianLaw (hmeas a).aemeasurable

lemma variance_of_law (hmeas : ∀ a, Measurable (X a)) (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v)
    (a : κ) : variance (X a) P = v := by
  have h := variance_map (μ := P) (X := id) (Y := X a) (by rw [hlaw]; exact aemeasurable_id)
    (hmeas a).aemeasurable
  rw [hlaw, variance_id_gaussianReal] at h
  exact h.symm

lemma cov_X (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) (a b : κ) :
    cov[X a, X b; P] = if a = b then (v : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (hmeas a).aemeasurable, variance_of_law hmeas hlaw]
  · exact (hind.indepFun h).covariance_eq_zero (hasGaussianLaw_of_law hmeas hlaw a).memLp_two
      (hasGaussianLaw_of_law hmeas hlaw b).memLp_two

lemma cov_lin (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) (c d : κ → ℝ) :
    cov[fun ω => ∑ a, c a * X a ω, fun ω => ∑ a, d a * X a ω; P] = v * ∑ a, c a * d a := by
  rw [covariance_fun_sum_fun_sum (X := fun a ω => c a * X a ω) (Y := fun a ω => d a * X a ω)
    (fun a => (hasGaussianLaw_of_law hmeas hlaw a).memLp_two.const_mul _)
    (fun a => (hasGaussianLaw_of_law hmeas hlaw a).memLp_two.const_mul _)]
  have : ∀ a b, cov[fun ω => c a * X a ω, fun ω => d b * X b ω; P] = c a * d b * (if a = b then (v:ℝ) else 0) := by
    intro a b
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_X hmeas hind hlaw]; ring
  simp_rw [this]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma jointGaussian (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) {ι κ' : Type} [Fintype ι] [Fintype κ']
    (M : ι → κ' → κ → ℝ) :
    HasGaussianLaw (fun ω i k => ∑ a, M i k a * X a ω) P := by
  have hX : HasGaussianLaw (fun ω a => X a ω) P :=
    iIndepFun.hasGaussianLaw (fun a => hasGaussianLaw_of_law hmeas hlaw a) hind
  let Lf : (κ → ℝ) →ₗ[ℝ] (ι → κ' → ℝ) :=
    { toFun := fun x i k => ∑ a, M i k a * x a
      map_add' := by intro x y; ext i k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c x; ext i k; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
  let L : (κ → ℝ) →L[ℝ] (ι → κ' → ℝ) := LinearMap.toContinuousLinearMap Lf
  exact hX.map_fun L

lemma block_indep (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) {ι κ' : Type} [Fintype ι] [Fintype κ']
    (M : ι → κ' → κ → ℝ) (horth : ∀ i i', i ≠ i' → ∀ k k', ∑ a, M i k a * M i' k' a = 0) :
    iIndepFun (fun i ω k => ∑ a, M i k a * X a ω) P := by
  refine HasGaussianLaw.iIndepFun_of_covariance_eval (X := fun i k ω => ∑ a, M i k a * X a ω)
    (jointGaussian hmeas hind hlaw M) ?_
  intro i j hij k l
  rw [cov_lin hmeas hind hlaw, horth i j hij k l, mul_zero]

lemma within_indep (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) {κ' : Type} [Fintype κ']
    (M : κ' → κ → ℝ) (horth : ∀ k k', k ≠ k' → ∑ a, M k a * M k' a = 0) :
    iIndepFun (fun k ω => ∑ a, M k a * X a ω) P := by
  have h1 := jointGaussian hmeas hind hlaw (ι := Unit) (fun _ => M)
  have h2 : HasGaussianLaw (fun ω k => ∑ a, M k a * X a ω) P := h1.eval ()
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero h2 ?_
  intro k l hkl
  rw [cov_lin hmeas hind hlaw, horth k l hkl, mul_zero]

lemma law_lin (hmeas : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = gaussianReal 0 v) (c : κ → ℝ) :
    P.map (fun ω => ∑ a, c a * X a ω) = gaussianReal 0 (Real.toNNReal (v * ∑ a, c a * c a)) := by
  have h1 := jointGaussian hmeas hind hlaw (ι := Unit) (κ' := Unit) (fun _ _ => c)
  have h2 : HasGaussianLaw (fun ω => ∑ a, c a * X a ω) P := (h1.eval ()).eval ()
  rw [h2.map_eq_gaussianReal]
  have hm : P[fun ω => ∑ a, c a * X a ω] = 0 := by
    rw [integral_finsetSum _ (fun a _ => ((hasGaussianLaw_of_law hmeas hlaw a).integrable.const_mul _))]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul]
    have : ∫ ω, X a ω ∂P = 0 := by
      have := integral_map (μ := P) (φ := X a) (f := id) (hmeas a).aemeasurable
        (by rw [hlaw]; exact aestronglyMeasurable_id)
      rw [hlaw] at this
      simp only [id] at this
      rw [integral_id_gaussianReal] at this
      exact this.symm
    rw [this, mul_zero]
  have hv : variance (fun ω => ∑ a, c a * X a ω) P = v * ∑ a, c a * c a := by
    rw [← covariance_self (h2.aemeasurable), cov_lin hmeas hind hlaw]
  rw [hm, hv]

end Gauss
end NtruThreshold
