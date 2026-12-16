import Mathlib
import U06R_Moment
namespace U06R
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type} [Fintype κ] {Z : κ → Ω → ℝ} {v : ℝ≥0}

lemma hgl (hmeas : ∀ a, Measurable (Z a)) (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v) (a : κ) :
    HasGaussianLaw (Z a) P := by
  haveI : IsGaussian (P.map (Z a)) := by rw [hlaw]; infer_instance
  exact IsGaussian.hasGaussianLaw (hmeas a).aemeasurable

lemma int_pow (hmeas : ∀ a, Measurable (Z a)) (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v)
    (a : κ) (k : ℕ) : ∫ ω, Z a ω ^ k ∂P = ∫ x, x ^ k ∂(gaussianReal 0 v) := by
  rw [← hlaw a, integral_map (hmeas a).aemeasurable (by fun_prop)]

lemma sq_memLp (hmeas : ∀ a, Measurable (Z a)) (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v) (a : κ) :
    MemLp (fun ω => Z a ω ^ 2) 2 P := by
  have h4 := (hgl hmeas hlaw a).memLp (p := 4) (by simp)
  have hi := h4.integrable_norm_pow (by simp)
  refine (memLp_two_iff_integrable_sq (by have := hmeas a; fun_prop)).2 ?_
  refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

lemma mean_sumsq (hmeas : ∀ a, Measurable (Z a)) (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v) :
    ∫ ω, ∑ a, Z a ω ^ 2 ∂P = Fintype.card κ * (v : ℝ) := by
  rw [integral_finsetSum _ (fun a _ => (sq_memLp hmeas hlaw a).integrable (by norm_num) |>.congr
    (Filter.Eventually.of_forall fun ω => rfl) |> fun h => by
      have := (hgl hmeas hlaw a).memLp_two.integrable_sq; exact this)]
  simp_rw [int_pow hmeas hlaw _ 2, gaussian_pow_two]
  simp

lemma var_sq (hmeas : ∀ a, Measurable (Z a)) (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v) (a : κ) :
    variance (fun ω => Z a ω ^ 2) P = 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (sq_memLp hmeas hlaw a)]
  have e1 : ∫ ω, ((fun ω => Z a ω ^ 2) ^ 2) ω ∂P = 3 * (v:ℝ) ^ 2 := by
    have : (fun ω => Z a ω ^ 2) ^ 2 = fun ω => Z a ω ^ 4 := by funext ω; simp only [Pi.pow_apply]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => congrFun this ω), int_pow hmeas hlaw a 4, gaussian_pow_four]
  have e2 : ∫ ω, Z a ω ^ 2 ∂P = (v:ℝ) := by rw [int_pow hmeas hlaw a 2, gaussian_pow_two]
  rw [e1, e2]; ring

lemma var_sumsq (hmeas : ∀ a, Measurable (Z a)) (hind : iIndepFun Z P)
    (hlaw : ∀ a, P.map (Z a) = gaussianReal 0 v) :
    variance (fun ω => ∑ a, Z a ω ^ 2) P = Fintype.card κ * (2 * (v : ℝ) ^ 2) := by
  have hY : iIndepFun (fun a ω => Z a ω ^ 2) P :=
    hind.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have h := IndepFun.variance_sum (μ := P) (X := fun a ω => Z a ω ^ 2) (s := Finset.univ)
    (fun a _ => sq_memLp hmeas hlaw a) (fun i _ j _ hij => hY.indepFun hij)
  have e : (fun ω => ∑ a, Z a ω ^ 2) = ∑ a ∈ Finset.univ, fun ω => Z a ω ^ 2 := by
    funext ω; simp
  rw [e, h]
  simp_rw [var_sq hmeas hlaw]
  simp

end
end U06R
