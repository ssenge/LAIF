import LatentRotation.RootMeanSquare
import LatentRotation.Worlds

/-! # Proposition 6: the standard deviation criterion for sums of functions of one latent each -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

variable {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]

/-- Absolutely continuous on every bounded interval. -/
def LocallyAC (f : ℝ → ℝ) : Prop := ∀ a b, AbsolutelyContinuousOnInterval f a b

theorem LocallyAC.ae_differentiableAt {f : ℝ → ℝ} (h : LocallyAC f) : ∀ᵐ t : ℝ, DifferentiableAt ℝ f t := by
  have h1 : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Set.uIcc (-(n : ℝ)) n → DifferentiableAt ℝ f t :=
    ae_all_iff.2 fun n => (h _ _).ae_differentiableAt
  filter_upwards [h1] with t ht
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  have h2 := abs_le.1 hn
  exact ht n (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨h2.1, h2.2⟩)

theorem locallyAC_of_lipschitz {f : ℝ → ℝ} {c : NNReal} (h : LipschitzWith c f) : LocallyAC f :=
  fun _ _ => (h.lipschitzOnWith).absolutelyContinuousOnInterval

section

variable {ν : K → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

theorem eval_int (k : K) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (ν k)) :
    ∫ z, f (z k) ∂(Measure.pi ν) = ∫ t, f t ∂(ν k) := by
  have hm := measurePreserving_eval ν k
  have h := integral_map (μ := Measure.pi ν) hm.measurable.aemeasurable (f := f) (by rwa [hm.map_eq])
  rw [hm.map_eq] at h
  exact h.symm

variable {ψ : R → K → ℝ → ℝ} (hm : ∀ r i, Measurable (ψ r i)) (h2 : ∀ r i, MemLp (ψ r i) 2 (ν i))
include hm h2

/-- The Jacobian minus its mean. -/
theorem centred_sqInt : SqInt (Measure.pi ν) fun z => (Matrix.of fun r k => ψ r k (z k) - ∫ t, ψ r k t ∂(ν k) :
    Matrix R K ℝ) := fun r k =>
  (((h2 r k).sub (memLp_const _)).comp_measurePreserving (measurePreserving_eval ν k) :
    MemLp ((fun t => ψ r k t - ∫ t, ψ r k t ∂(ν k)) ∘ Function.eval k) 2 (Measure.pi ν))

theorem centred_energy (r : R) (k l : K) : energy (Measure.pi ν)
    (fun z => (Matrix.of fun r k => ψ r k (z k) - ∫ t, ψ r k t ∂(ν k) : Matrix R K ℝ)) r k l
      = if k = l then Var[ψ r k; ν k] else 0 := by
  have hm' : ∀ k, Measurable fun t => ψ r k t - ∫ t, ψ r k t ∂(ν k) := fun k => (hm r k).sub_const _
  simp only [energy, Matrix.of_apply]
  split_ifs with hkl
  · subst hkl
    rw [variance_eq_integral (hm r k).aemeasurable,
      ← eval_int (ν := ν) k (f := fun t => (ψ r k t - ∫ t, ψ r k t ∂(ν k)) ^ 2) ((hm' k).pow_const 2).aestronglyMeasurable]
    simp_rw [sq]
  · have hi := (iIndepFun_pi (μ := ν) (X := fun k t => ψ r k t - ∫ t, ψ r k t ∂(ν k)) fun k => (hm' k).aemeasurable).indepFun hkl
    have h3 := hi.integral_mul_eq_mul_integral
      ((hm' k).comp (measurable_pi_apply k)).aestronglyMeasurable
      ((hm' l).comp (measurable_pi_apply l)).aestronglyMeasurable
    have h4 : ∫ z : K → ℝ, (ψ r k (z k) - ∫ t, ψ r k t ∂(ν k)) ∂(Measure.pi ν) = 0 := by
      rw [eval_int (ν := ν) k (f := fun t => ψ r k t - ∫ t, ψ r k t ∂(ν k)) (hm' k).aestronglyMeasurable,
        integral_sub ((h2 r k).integrable one_le_two) (integrable_const _)]
      simp
    exact h3.trans (by rw [h4, zero_mul])

theorem sd_eq_rms : sd (Measure.pi ν) (fun z => (Matrix.of fun r k => ψ r k (z k) : Matrix R K ℝ))
    = rms (Measure.pi ν) fun z => (Matrix.of fun r k => ψ r k (z k) - ∫ t, ψ r k t ∂(ν k) : Matrix R K ℝ) := by
  funext U
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => congrArg Real.sqrt ?_
  have hc : ∀ k, MemLp (fun z : K → ℝ => ψ r k (z k)) 2 (Measure.pi ν) := fun k =>
    ((h2 r k).comp_measurePreserving (measurePreserving_eval ν k) : MemLp (ψ r k ∘ Function.eval k) 2 (Measure.pi ν))
  have hme : Measurable fun z : K → ℝ => ∑ k, ψ r k (z k) * U k i :=
    Finset.measurable_fun_sum _ fun k _ => ((hm r k).comp (measurable_pi_apply k)).mul_const _
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [variance_eq_integral hme.aemeasurable]
  have h3 : ∫ z : K → ℝ, ∑ k, ψ r k (z k) * U k i ∂(Measure.pi ν) = ∑ k, (∫ t, ψ r k t ∂(ν k)) * U k i := by
    rw [integral_finsetSum _ fun k _ => ((hc k).integrable one_le_two).mul_const _]
    exact sum_congr rfl fun k _ => by
      rw [integral_mul_const, eval_int (ν := ν) k (hm r k).aestronglyMeasurable]
  rw [h3]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [← sum_sub_distrib, sub_mul]

end

variable {ν : K → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {φ : R → K → ℝ → ℝ}

/-- The observed variables are differentiable at almost every `z`. -/
theorem additive_ae (hν : ∀ i, ν i ≪ volume) (hφ : ∀ r i, LocallyAC (φ r i)) :
    ∀ᵐ z ∂(Measure.pi ν), DifferentiableAt ℝ (additive φ) z ∧
      jac (additive φ) z = Matrix.of fun r k => deriv (φ r k) (z k) := by
  have h : ∀ᵐ z ∂(Measure.pi ν), ∀ r i, DifferentiableAt ℝ (φ r i) (z i) :=
    ae_all_iff.2 fun r => ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (μ := ν) i).ae ((hν i).ae_le (hφ r i).ae_differentiableAt)
  filter_upwards [h] with z hz
  exact ⟨(hasFDerivAt_additive φ z hz).differentiableAt, jac_additive φ z hz⟩

/-- **Proposition 6**: for `x_r = Σ_i φ_ri(z_i)` with independent `z_i` that have densities, `φ_ri` locally absolutely
continuous and `φ_ri'(z_i)` square integrable, all minimizers of the standard deviation criterion are signed
permutations if and only if no two latents have the same variances `Var φ_ri'(z_i)` in all rows. -/
theorem sd_correct_iff (hν : ∀ i, ν i ≪ volume) (hφ : ∀ r i, LocallyAC (φ r i))
    (h2 : ∀ r i, MemLp (deriv (φ r i)) 2 (ν i)) :
    (AllMinimizersSigned (sd (Measure.pi ν) (jac (additive φ))) ↔
        ∀ k l, (∀ r, Var[deriv (φ r k); ν k] = Var[deriv (φ r l); ν l]) → k = l) ∧
      (Correct (sd (Measure.pi ν) (jac (additive φ))) ↔
        ∀ k l, (∀ r, Var[deriv (φ r k); ν k] = Var[deriv (φ r l); ν l]) → k = l) := by
  have hm : ∀ r i, Measurable (deriv (φ r i)) := fun r i => measurable_deriv _
  rw [sd_congr ((additive_ae hν hφ).mono fun z hz => hz.2), sd_eq_rms hm h2]
  have h := rms_correct_iff (centred_sqInt hm h2) fun r k l hkl => by rw [centred_energy hm h2, if_neg hkl]
  simpa only [centred_energy hm h2, if_true] using h

/-- **Proposition 6**, last sentence: if all minimizers are signed permutations, at most one latent acts on `x` only
through affine functions. -/
theorem sd_affine (hν : ∀ i, ν i ≪ volume) (hφ : ∀ r i, LocallyAC (φ r i))
    (h2 : ∀ r i, MemLp (deriv (φ r i)) 2 (ν i))
    (h : AllMinimizersSigned (sd (Measure.pi ν) (jac (additive φ)))) {k l : K}
    (hk : ∀ r, ∃ p q : ℝ, φ r k = fun t => p * t + q) (hl : ∀ r, ∃ p q : ℝ, φ r l = fun t => p * t + q) : k = l := by
  refine (sd_correct_iff hν hφ h2).1.1 h k l fun r => ?_
  have h0 : ∀ j, (∃ p q : ℝ, φ r j = fun t => p * t + q) → Var[deriv (φ r j); ν j] = 0 := by
    rintro j ⟨p, q, hj⟩
    have : deriv (φ r j) = fun _ => p := by
      funext t
      rw [hj]
      simp
    rw [this]
    simp [variance_eq_integral aemeasurable_const]
  rw [h0 k (hk r), h0 l (hl r)]

end LatentRotation
