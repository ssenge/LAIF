import PermBarrier.Net
import PermBarrier.Moments

/-!
# The mean of the rectifier defect on a pair of coordinates
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace PermBarrier

variable {d : ℕ}

lemma relu_continuous : Continuous relu := by
  unfold relu; fun_prop

lemma gg_continuous : Continuous (fun p : ℝ × ℝ => gg p.1 p.2) := by
  unfold gg
  have := relu_continuous
  fun_prop

lemma continuous_gg_co (a b : Fin d) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => gg (co a x) (co b x)) :=
  gg_continuous.comp ((co_continuous a).prodMk (co_continuous b))

lemma min_abs_identity (a b : ℝ) :
    min |a| |b| = |a| + |b| - (|a + b| + |a - b|) / 2 := by
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (a + b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases (a - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    simp only [h1, h2, h3, h4, min_def] <;> split_ifs <;> linarith

lemma integral_min_abs [NeZero d] {a b : Fin d} (hab : a ≠ b) :
    ∫ x, min |co a x| |co b x| ∂(sphereLaw d) = (2 - √2) * ∫ x, |co a x| ∂(sphereLaw d) := by
  have hp := integral_proj _ (norm_pair hab 1 (by norm_num)) a (fun t => |t|)
  have hq := integral_proj _ (norm_pair hab (-1) (by norm_num)) a (fun t => |t|)
  simp_rw [inner_pair] at hp hq
  have hb : ∫ x, |co b x| ∂(sphereLaw d) = ∫ x, |co a x| ∂(sphereLaw d) :=
    integral_co_comm b a (fun t => |t|)
  have h2 : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have e : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      min |co a x| |co b x| = |co a x| + |co b x| - (√2 / 2) *
        (|(√2)⁻¹ * (co a x + 1 * co b x)| + |(√2)⁻¹ * (co a x + (-1) * co b x)|) := by
    intro x
    rw [min_abs_identity]
    have k1 : |co a x + co b x| = √2 * |(√2)⁻¹ * (co a x + 1 * co b x)| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr h2)]; field_simp
    have k2 : |co a x - co b x| = √2 * |(√2)⁻¹ * (co a x + (-1) * co b x)| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr h2)]; field_simp; rw [← sub_eq_add_neg]
    rw [k1, k2]; ring
  have ca := co_continuous a
  have cb := co_continuous b
  simp_rw [e]
  have ip : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      |(√2)⁻¹ * (co a x + 1 * co b x)| := by fun_prop
  have iq : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      |(√2)⁻¹ * (co a x + (-1) * co b x)| := by fun_prop
  rw [integral_sub (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
    integral_add (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
    integral_const_mul, integral_add (integrable_of_continuous ip) (integrable_of_continuous iq), hp, hq, hb]
  ring

lemma integral_gg_co [NeZero d] {a b : Fin d} (hab : a ≠ b) :
    ∫ x, gg (co a x) (co b x) ∂(sphereLaw d) = ((2 - √2) / 2) * ∫ x, |co a x| ∂(sphereLaw d) := by
  have hf := integral_flip hab (fun u v => gg u v)
  have hsum : ∫ x, min |co a x| |co b x| ∂(sphereLaw d) =
      ∫ x, gg (co a x) (co b x) ∂(sphereLaw d) + ∫ x, gg (co a x) (- co b x) ∂(sphereLaw d) := by
    rw [← integral_add]
    · exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (gg_flip _ _).symm))
    · exact integrable_of_continuous (continuous_gg_co a b)
    · exact integrable_of_continuous (gg_continuous.comp ((co_continuous a).prodMk (co_continuous b).neg))
  rw [← hf, integral_min_abs hab] at hsum
  linarith

end PermBarrier
