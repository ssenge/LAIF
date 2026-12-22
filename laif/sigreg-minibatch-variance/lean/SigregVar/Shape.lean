import Mathlib
import SigregVar.DoubleSum
import SigregVar.QuadKernel
import SigregVar.Directions
import SigregVar.Assemble

/-!
# The variance of the shape gradient

Knots `t_l`, real weights `w_l`.  A batch of `N` standard normal vectors in `R^K`, `M` uniform directions.
`Δ` symmetric with trace 0 and Frobenius norm 1, the batch moves as `z ↦ (I + ε Δ) z`, and `S'` is the derivative
at `ε = 0` of the sliced statistic.  This module computes `E S' = 0` and `Var S'` exactly.
-/

open MeasureTheory ProbabilityTheory Real Matrix

namespace SigregVar.Shape

/-! ### The normal pair with variances `s, s'` and covariance `c` -/

/-- The centred normal law on `R^2` with variances `s, s'` and covariance `c` (for `s > 0`, `c^2 ≤ s s'`). -/
noncomputable def covLaw (s s' c : ℝ) : Measure (ℝ × ℝ) :=
  (stdN.prod stdN).map fun p => (√s * p.1, c / √s * p.1 + √(s' - c ^ 2 / s) * p.2)

lemma measurable_covMap (s s' c : ℝ) :
    Measurable fun p : ℝ × ℝ => (√s * p.1, c / √s * p.1 + √(s' - c ^ 2 / s) * p.2) := by fun_prop

instance (s s' c : ℝ) : IsProbabilityMeasure (covLaw s s' c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_covMap s s' c).aemeasurable).2 inferInstance

/-- `q_s(t) = exp(-s t^2 / 2)`. -/
noncomputable def q (s a : ℝ) : ℝ := exp (-(s * a ^ 2) / 2)

lemma cov_vars {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s') (a b : ℝ) :
    (a * √s + b * (c / √s)) ^ 2 + (b * √(s' - c ^ 2 / s)) ^ 2 = a ^ 2 * s + 2 * a * b * c + b ^ 2 * s' := by
  have h0 : 0 ≤ s' - c ^ 2 / s := by
    rw [sub_nonneg, div_le_iff₀ hs]; linarith
  have h1 : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  have h2 : √s ^ 2 = s := sq_sqrt hs.le
  rw [mul_pow b, sq_sqrt h0]
  have h3 : a * √s + b * (c / √s) = (a * s + b * c) / √s := by
    field_simp; rw [h2]
  rw [h3, div_pow, h2]
  field_simp
  ring

lemma integral_covLaw (s s' c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂covLaw s s' c
      = ∫ p, f (√s * p.1, c / √s * p.1 + √(s' - c ^ 2 / s) * p.2) ∂(stdN.prod stdN) :=
  integral_map (measurable_covMap s s' c).aemeasurable hf.aestronglyMeasurable

lemma cos_covLaw {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s') (a b : ℝ) :
    ∫ z, cos (a * z.1 + b * z.2) ∂covLaw s s' c = exp (-(a ^ 2 * s + 2 * a * b * c + b ^ 2 * s') / 2) := by
  rw [integral_covLaw _ _ _ (by fun_prop)]
  have e : ∀ p : ℝ × ℝ, a * (√s * p.1) + b * (c / √s * p.1 + √(s' - c ^ 2 / s) * p.2)
      = (a * √s + b * (c / √s)) * p.1 + (b * √(s' - c ^ 2 / s)) * p.2 := fun p => by ring
  simp_rw [e]
  rw [integral_cos_lin]
  unfold gW
  rw [← exp_add, ← cov_vars hs hc a b]
  congr 1; ring

lemma sin_covLaw (s s' c : ℝ) (a b : ℝ) : ∫ z, sin (a * z.1 + b * z.2) ∂covLaw s s' c = 0 := by
  rw [integral_covLaw _ _ _ (by fun_prop)]
  have e : ∀ p : ℝ × ℝ, a * (√s * p.1) + b * (c / √s * p.1 + √(s' - c ^ 2 / s) * p.2)
      = (a * √s + b * (c / √s)) * p.1 + (b * √(s' - c ^ 2 / s)) * p.2 := fun p => by ring
  simp_rw [e]
  rw [integral_sin_lin]

section Moments

variable {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s')
include hs hc

lemma cos_fst (a : ℝ) : ∫ z, cos (a * z.1) ∂covLaw s s' c = q s a := by
  have h := cos_covLaw hs hc a 0
  simp only [zero_mul, add_zero] at h
  rw [h, q]; congr 1; ring

lemma cos_snd (b : ℝ) : ∫ z, cos (b * z.2) ∂covLaw s s' c = q s' b := by
  have h := cos_covLaw hs hc 0 b
  simp only [zero_mul, zero_add] at h
  rw [h, q]; congr 1; ring

omit hs hc in
lemma sin_fst (a : ℝ) : ∫ z, sin (a * z.1) ∂covLaw s s' c = 0 := by
  simpa using sin_covLaw s s' c a 0

omit hs hc in
lemma sin_snd (b : ℝ) : ∫ z, sin (b * z.2) ∂covLaw s s' c = 0 := by
  simpa using sin_covLaw s s' c 0 b

lemma cos_cos (a b : ℝ) :
    ∫ z, cos (a * z.1) * cos (b * z.2) ∂covLaw s s' c = q s a * q s' b * cosh (a * b * c) := by
  have e : ∀ z : ℝ × ℝ, cos (a * z.1) * cos (b * z.2)
      = (cos (a * z.1 + (-b) * z.2) + cos (a * z.1 + b * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [integral_div, integral_add (integrable_cos_comp (by fun_prop)) (integrable_cos_comp (by fun_prop)),
    cos_covLaw hs hc, cos_covLaw hs hc, cosh_eq, q, q]
  have h1 : exp (-(a ^ 2 * s + 2 * a * -b * c + (-b) ^ 2 * s') / 2)
      = exp (-(s * a ^ 2) / 2) * exp (-(s' * b ^ 2) / 2) * exp (a * b * c) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have h2 : exp (-(a ^ 2 * s + 2 * a * b * c + b ^ 2 * s') / 2)
      = exp (-(s * a ^ 2) / 2) * exp (-(s' * b ^ 2) / 2) * exp (-(a * b * c)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma sin_sin (a b : ℝ) :
    ∫ z, sin (a * z.1) * sin (b * z.2) ∂covLaw s s' c = q s a * q s' b * sinh (a * b * c) := by
  have e : ∀ z : ℝ × ℝ, sin (a * z.1) * sin (b * z.2)
      = (cos (a * z.1 + (-b) * z.2) - cos (a * z.1 + b * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [integral_div, integral_sub (integrable_cos_comp (by fun_prop)) (integrable_cos_comp (by fun_prop)),
    cos_covLaw hs hc, cos_covLaw hs hc, sinh_eq, q, q]
  have h1 : exp (-(a ^ 2 * s + 2 * a * -b * c + (-b) ^ 2 * s') / 2)
      = exp (-(s * a ^ 2) / 2) * exp (-(s' * b ^ 2) / 2) * exp (a * b * c) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have h2 : exp (-(a ^ 2 * s + 2 * a * b * c + b ^ 2 * s') / 2)
      = exp (-(s * a ^ 2) / 2) * exp (-(s' * b ^ 2) / 2) * exp (-(a * b * c)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h1, h2]; ring

end Moments

/-! ### The explicit covariance `Φ` and the mean of one slice -/

variable {L : ℕ} (t w : Fin L → ℝ)

/-- `P_lm = q_s(t_l) q_s'(t_m) (cosh(t_l t_m c) - 1)`. -/
noncomputable def Pk (s s' c : ℝ) (l m : Fin L) : ℝ := q s (t l) * q s' (t m) * (cosh (t l * t m * c) - 1)

/-- `Q_lm = q_s(t_l) q_s'(t_m) sinh(t_l t_m c)`. -/
noncomputable def Qk (s s' c : ℝ) (l m : Fin L) : ℝ := q s (t l) * q s' (t m) * sinh (t l * t m * c)

/-- `u_l(s) = q_s(t_l) - g_l`. -/
noncomputable def uu (s : ℝ) (l : Fin L) : ℝ := q s (t l) - gW (t l)

/-- The covariance of the statistics of two slices with variances `s, s'` and covariance `c`
(batch size `N`), as an explicit finite sum. -/
noncomputable def Phi (N : ℕ) (s s' c : ℝ) : ℝ :=
  2 * (1 - 1 / (N : ℝ)) * (∑ l, ∑ m, w l * w m * (Pk t s s' c l m ^ 2 + Qk t s s' c l m ^ 2))
    + (4 * ∑ l, ∑ m, w l * w m * gW (t l) * gW (t m) * Pk t s s' c l m) / N
    + 4 * (((N : ℝ) - 1) ^ 2 / N) * (∑ l, ∑ m, w l * w m * uu t s l * uu t s' m * Pk t s s' c l m)
    - 4 * (1 - 1 / (N : ℝ)) *
        (∑ l, ∑ m, w l * w m * (gW (t l) * uu t s' m + uu t s l * gW (t m)) * Pk t s s' c l m)

/-- The mean of the statistic of one slice with variance `s`: `N D(s) + B(s)`. -/
noncomputable def meanT (N : ℕ) (s : ℝ) : ℝ := ∑ l, w l * ((N : ℝ) * uu t s l ^ 2 + (1 - q s (t l) ^ 2))

/-- The part of the kernel with mean 0 in each argument. -/
noncomputable def Ht (s x y : ℝ) : ℝ :=
  ∑ l, w l * ((cos (t l * x) - q s (t l)) * (cos (t l * y) - q s (t l)) + sin (t l * x) * sin (t l * y))

/-- The first projection of the kernel. -/
noncomputable def hp (s x : ℝ) : ℝ := ∑ l, w l * uu t s l * (cos (t l * x) - q s (t l))

/-- The constant part of the kernel. -/
noncomputable def h0 (s : ℝ) : ℝ := ∑ l, w l * uu t s l ^ 2

lemma quadH_split (s x y : ℝ) :
    quadH t w x y = h0 t w s + hp t w s x + hp t w s y + Ht t w s x y := by
  unfold quadH h0 hp Ht uu
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma doubleSum_split (s : ℝ) {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    doubleSum (quadH t w) x = N * h0 t w s + 2 * ∑ j, hp t w s (x j) + doubleSum (Ht t w s) x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold doubleSum
  simp_rw [quadH_split t w s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

lemma measurable_Ht (s : ℝ) : Measurable (Function.uncurry (Ht t w s)) := by
  unfold Ht Function.uncurry; fun_prop

lemma measurable_hp (s : ℝ) : Measurable (hp t w s) := by
  unfold hp; fun_prop

lemma Ht_symm (s x y : ℝ) : Ht t w s x y = Ht t w s y x :=
  Finset.sum_congr rfl fun l _ => by ring

lemma abs_cos_sub_q (s a x : ℝ) : |cos (a * x) - q s a| ≤ 1 + q s a := by
  have h1 := abs_cos_le_one (a * x)
  have h2 : 0 ≤ q s a := (exp_pos _).le
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

lemma Ht_bdd (s : ℝ) : ∃ B, ∀ x y, |Ht t w s x y| ≤ B := by
  refine ⟨∑ l, |w l| * ((1 + q s (t l)) * (1 + q s (t l)) + 1 * 1), fun x y => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul]
    have := (abs_nonneg _).trans (abs_cos_sub_q s (t l) x)
    exact mul_le_mul (abs_cos_sub_q s (t l) x) (abs_cos_sub_q s (t l) y) (abs_nonneg _) this
  · rw [abs_mul]
    exact mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one

lemma hp_bdd (s : ℝ) : ∃ B, ∀ x, |hp t w s x| ≤ B := by
  refine ⟨∑ l, |w l * uu t s l| * (1 + q s (t l)), fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_q s (t l) x) (abs_nonneg _)

/-! ### Integrals of bounded functions -/

lemma memLp_of_bdd {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) (h : ∃ B, ∀ a, |f a| ≤ B) : MemLp f 2 ρ := by
  obtain ⟨B, hB⟩ := h
  exact MemLp.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun a => by
    simpa [Real.norm_eq_abs] using hB a)

lemma int_of_bdd {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) (h : ∃ B, ∀ a, |f a| ≤ B) : Integrable f ρ := by
  obtain ⟨B, hB⟩ := h
  exact integrable_of_abs_le hf B hB

lemma int_cos {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) : Integrable (fun a => cos (f a)) ρ := integrable_cos_comp hf

lemma int_sin {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) : Integrable (fun a => sin (f a)) ρ := integrable_sin_comp hf

lemma int_cc {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Integrable (fun a => cos (f a) * cos (g a)) ρ :=
  int_of_bdd (by fun_prop) ⟨1, fun a => by
    rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)⟩

lemma int_ss {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Integrable (fun a => sin (f a) * sin (g a)) ρ :=
  int_of_bdd (by fun_prop) ⟨1, fun a => by
    rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)⟩

/-! ### Moments of the kernel parts under the normal pair -/

section Kernel

variable {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s')
include hs hc

omit hs hc in
lemma int_centred {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {f : ℝ × ℝ → ℝ} (hf : Measurable f) (a b : ℝ)
    (h : ∫ z, cos (a * f z) ∂P = b) : ∫ z, (cos (a * f z) - b) ∂P = 0 := by
  rw [integral_sub (int_cos (by fun_prop)) (integrable_const _), h]; simp

lemma hp_mean_fst : ∫ z, hp t w s z.1 ∂covLaw s s' c = 0 := by
  unfold hp
  have i : ∀ l, Integrable (fun z : ℝ × ℝ => cos (t l * z.1) - q s (t l)) (covLaw s s' c) := fun l =>
    (int_cos (by fun_prop)).sub (integrable_const _)
  rw [integral_finsetSum _ fun l _ => (i l).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, int_centred measurable_fst _ _ (cos_fst hs hc _), mul_zero]

lemma hp_mean_snd : ∫ z, hp t w s' z.2 ∂covLaw s s' c = 0 := by
  unfold hp
  have i : ∀ l, Integrable (fun z : ℝ × ℝ => cos (t l * z.2) - q s' (t l)) (covLaw s s' c) := fun l =>
    (int_cos (by fun_prop)).sub (integrable_const _)
  rw [integral_finsetSum _ fun l _ => (i l).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, int_centred measurable_snd _ _ (cos_snd hs hc _), mul_zero]

lemma Ht_deg_fst (x : ℝ) : ∫ z, Ht t w s x z.1 ∂covLaw s s' c = 0 := by
  unfold Ht
  have i : ∀ l, Integrable (fun z : ℝ × ℝ => (cos (t l * x) - q s (t l)) * (cos (t l * z.1) - q s (t l)))
      (covLaw s s' c) := fun l => ((int_cos (by fun_prop)).sub (integrable_const _)).const_mul _
  have j : ∀ l, Integrable (fun z : ℝ × ℝ => sin (t l * x) * sin (t l * z.1)) (covLaw s s' c) := fun l =>
    (int_sin (by fun_prop)).const_mul _
  have ij : ∀ l, Integrable (fun z : ℝ × ℝ => (cos (t l * x) - q s (t l)) * (cos (t l * z.1) - q s (t l))
      + sin (t l * x) * sin (t l * z.1)) (covLaw s s' c) := fun l => (i l).add (j l)
  rw [integral_finsetSum _ fun l _ => (ij l).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, integral_add (i l) (j l), integral_const_mul, integral_const_mul,
    int_centred measurable_fst _ _ (cos_fst hs hc _), sin_fst]
  ring

lemma Ht_deg_snd (x : ℝ) : ∫ z, Ht t w s' x z.2 ∂covLaw s s' c = 0 := by
  unfold Ht
  have i : ∀ l, Integrable (fun z : ℝ × ℝ => (cos (t l * x) - q s' (t l)) * (cos (t l * z.2) - q s' (t l)))
      (covLaw s s' c) := fun l => ((int_cos (by fun_prop)).sub (integrable_const _)).const_mul _
  have j : ∀ l, Integrable (fun z : ℝ × ℝ => sin (t l * x) * sin (t l * z.2)) (covLaw s s' c) := fun l =>
    (int_sin (by fun_prop)).const_mul _
  have ij : ∀ l, Integrable (fun z : ℝ × ℝ => (cos (t l * x) - q s' (t l)) * (cos (t l * z.2) - q s' (t l))
      + sin (t l * x) * sin (t l * z.2)) (covLaw s s' c) := fun l => (i l).add (j l)
  rw [integral_finsetSum _ fun l _ => (ij l).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, integral_add (i l) (j l), integral_const_mul, integral_const_mul,
    int_centred measurable_snd _ _ (cos_snd hs hc _), sin_snd]
  ring

lemma centred_cos (a b : ℝ) :
    ∫ z, (cos (a * z.1) - q s a) * (cos (b * z.2) - q s' b) ∂covLaw s s' c
      = q s a * q s' b * (cosh (a * b * c) - 1) := by
  have e : ∀ z : ℝ × ℝ, (cos (a * z.1) - q s a) * (cos (b * z.2) - q s' b)
      = cos (a * z.1) * cos (b * z.2) - q s' b * cos (a * z.1) - q s a * cos (b * z.2) + q s a * q s' b :=
    fun z => by ring
  have i1 : Integrable (fun z : ℝ × ℝ => cos (a * z.1) * cos (b * z.2)) (covLaw s s' c) :=
    int_cc (by fun_prop) (by fun_prop)
  have i2 : Integrable (fun z : ℝ × ℝ => q s' b * cos (a * z.1)) (covLaw s s' c) :=
    (int_cos (by fun_prop)).const_mul _
  have i3 : Integrable (fun z : ℝ × ℝ => q s a * cos (b * z.2)) (covLaw s s' c) :=
    (int_cos (by fun_prop)).const_mul _
  have i12 : Integrable (fun z : ℝ × ℝ => cos (a * z.1) * cos (b * z.2) - q s' b * cos (a * z.1))
      (covLaw s s' c) := i1.sub i2
  have i123 : Integrable (fun z : ℝ × ℝ => cos (a * z.1) * cos (b * z.2) - q s' b * cos (a * z.1)
      - q s a * cos (b * z.2)) (covLaw s s' c) := i12.sub i3
  simp_rw [e]
  rw [integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, cos_cos hs hc, cos_fst hs hc, cos_snd hs hc]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- `E[h(X) h'(X')] = Σ u u' P`. -/
lemma hp_hp : ∫ z, hp t w s z.1 * hp t w s' z.2 ∂covLaw s s' c
    = ∑ l, ∑ m, w l * w m * uu t s l * uu t s' m * Pk t s s' c l m := by
  have e : ∀ z : ℝ × ℝ, hp t w s z.1 * hp t w s' z.2 = ∑ l, ∑ m, (w l * uu t s l * (w m * uu t s' m))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m))) := fun z => by
    unfold hp
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have i : ∀ l m, Integrable (fun z : ℝ × ℝ => (w l * uu t s l * (w m * uu t s' m))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m)))) (covLaw s s' c) := fun l m =>
    (int_of_bdd (by fun_prop) ⟨(1 + q s (t l)) * (1 + q s' (t m)), fun z => by
      rw [abs_mul]
      exact mul_le_mul (abs_cos_sub_q _ _ _) (abs_cos_sub_q _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_cos_sub_q s (t l) z.1))⟩).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => i l m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, centred_cos hs hc, Pk]
  ring

omit hs hc in
/-- The diagonal of the degenerate part. -/
lemma Ht_diag' (s x : ℝ) :
    Ht t w s x x = (∑ l, w l * (1 + q s (t l) ^ 2)) - ∑ l, w l * (2 * q s (t l)) * cos (t l * x) := by
  unfold Ht
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := Real.sin_sq_add_cos_sq (t l * x)
  linear_combination (w l) * this

lemma hp_Ht : ∫ z, hp t w s z.1 * Ht t w s' z.2 z.2 ∂covLaw s s' c
    = ∑ l, ∑ m, -2 * (w l * w m * uu t s l * q s' (t m)) * Pk t s s' c l m := by
  set A := ∑ m, w m * (1 + q s' (t m) ^ 2)
  have e : ∀ z : ℝ × ℝ, hp t w s z.1 * Ht t w s' z.2 z.2 = hp t w s z.1 * (A - ∑ m, w m * (2 * q s' (t m)) * q s' (t m))
      - ∑ l, ∑ m, (w l * uu t s l * (w m * (2 * q s' (t m))))
          * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m))) := fun z => by
    have hD : Ht t w s' z.2 z.2 = (A - ∑ m, w m * (2 * q s' (t m)) * q s' (t m))
        - ∑ m, w m * (2 * q s' (t m)) * (cos (t m * z.2) - q s' (t m)) := by
      rw [Ht_diag']
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hD, mul_sub]
    congr 1
    unfold hp
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have i : ∀ l m, Integrable (fun z : ℝ × ℝ => (w l * uu t s l * (w m * (2 * q s' (t m))))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m)))) (covLaw s s' c) := fun l m =>
    (int_of_bdd (by fun_prop) ⟨(1 + q s (t l)) * (1 + q s' (t m)), fun z => by
      rw [abs_mul]
      exact mul_le_mul (abs_cos_sub_q _ _ _) (abs_cos_sub_q _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_cos_sub_q s (t l) z.1))⟩).const_mul _
  have ih : Integrable (fun z : ℝ × ℝ => hp t w s z.1) (covLaw s s' c) :=
    int_of_bdd ((measurable_hp t w s).comp measurable_fst) (let ⟨B, hB⟩ := hp_bdd t w s; ⟨B, fun z => hB _⟩)
  simp_rw [e]
  have i2 : Integrable (fun z : ℝ × ℝ => ∑ l, ∑ m, (w l * uu t s l * (w m * (2 * q s' (t m))))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m)))) (covLaw s s' c) :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m
  rw [integral_sub (ih.mul_const _) i2, integral_mul_const, hp_mean_fst t w hs hc, zero_mul, zero_sub,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => i l m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, centred_cos hs hc, Pk]
  ring

lemma Ht_hp : ∫ z, Ht t w s z.1 z.1 * hp t w s' z.2 ∂covLaw s s' c
    = ∑ l, ∑ m, -2 * (w l * w m * q s (t l) * uu t s' m) * Pk t s s' c l m := by
  set A := ∑ l, w l * (1 + q s (t l) ^ 2)
  have e : ∀ z : ℝ × ℝ, Ht t w s z.1 z.1 * hp t w s' z.2 = hp t w s' z.2 * (A - ∑ l, w l * (2 * q s (t l)) * q s (t l))
      - ∑ l, ∑ m, (w l * (2 * q s (t l)) * (w m * uu t s' m))
          * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m))) := fun z => by
    have hD : Ht t w s z.1 z.1 = (A - ∑ l, w l * (2 * q s (t l)) * q s (t l))
        - ∑ l, w l * (2 * q s (t l)) * (cos (t l * z.1) - q s (t l)) := by
      rw [Ht_diag']
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hD, sub_mul, mul_comm (hp t w s' z.2)]
    congr 1
    unfold hp
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have i : ∀ l m, Integrable (fun z : ℝ × ℝ => (w l * (2 * q s (t l)) * (w m * uu t s' m))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m)))) (covLaw s s' c) := fun l m =>
    (int_of_bdd (by fun_prop) ⟨(1 + q s (t l)) * (1 + q s' (t m)), fun z => by
      rw [abs_mul]
      exact mul_le_mul (abs_cos_sub_q _ _ _) (abs_cos_sub_q _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_cos_sub_q s (t l) z.1))⟩).const_mul _
  have ih : Integrable (fun z : ℝ × ℝ => hp t w s' z.2) (covLaw s s' c) :=
    int_of_bdd ((measurable_hp t w s').comp measurable_snd) (let ⟨B, hB⟩ := hp_bdd t w s'; ⟨B, fun z => hB _⟩)
  simp_rw [e]
  have i2 : Integrable (fun z : ℝ × ℝ => ∑ l, ∑ m, (w l * (2 * q s (t l)) * (w m * uu t s' m))
      * ((cos (t l * z.1) - q s (t l)) * (cos (t m * z.2) - q s' (t m)))) (covLaw s s' c) :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m
  rw [integral_sub (ih.mul_const _) i2, integral_mul_const, hp_mean_snd t w hs hc, zero_mul, zero_sub,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => i l m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, centred_cos hs hc, Pk]
  ring

/-- `C* = E[H~(X,Y) H~'(X',Y')] = Σ (P^2 + Q^2)`. -/
lemma Ht_Ht : ∫ z, ∫ v, Ht t w s z.1 v.1 * Ht t w s' z.2 v.2 ∂covLaw s s' c ∂covLaw s s' c
    = ∑ l, ∑ m, w l * w m * (Pk t s s' c l m ^ 2 + Qk t s s' c l m ^ 2) := by
  set P := covLaw s s' c with hP
  have key : ∀ (f g : ℝ × ℝ → ℝ), ∫ z, ∫ v, f z * g v ∂P ∂P = (∫ z, f z ∂P) * ∫ v, g v ∂P := fun f g => by
    simp_rw [integral_const_mul, integral_mul_const]
  let C : Fin L → ℝ → ℝ := fun l x => cos (t l * x) - q s (t l)
  let C' : Fin L → ℝ → ℝ := fun l x => cos (t l * x) - q s' (t l)
  let Sn : Fin L → ℝ → ℝ := fun l x => sin (t l * x)
  have e : ∀ z v : ℝ × ℝ, Ht t w s z.1 v.1 * Ht t w s' z.2 v.2 = ∑ l, ∑ m, w l * w m *
      ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
        + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) := by
    intro z v
    unfold Ht
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by simp only [C, C', Sn]; ring
  have bC : ∀ l x, |C l x| ≤ 1 + q s (t l) := fun l x => abs_cos_sub_q _ _ _
  have bC' : ∀ l x, |C' l x| ≤ 1 + q s' (t l) := fun l x => abs_cos_sub_q _ _ _
  have bS : ∀ l x, |Sn l x| ≤ 1 := fun l x => abs_sin_le_one _
  have mC : ∀ l, Measurable (C l) := fun l => by simp only [C]; fun_prop
  have mC' : ∀ l, Measurable (C' l) := fun l => by simp only [C']; fun_prop
  have mS : ∀ l, Measurable (Sn l) := fun l => by simp only [Sn]; fun_prop
  have bdd2 : ∀ (a b : ℝ → ℝ), Measurable a → Measurable b → (∃ A, ∀ x, |a x| ≤ A) → (∃ B, ∀ x, |b x| ≤ B) →
      Measurable (fun z : ℝ × ℝ => a z.1 * b z.2) ∧ ∃ D, ∀ z : ℝ × ℝ, |a z.1 * b z.2| ≤ D := by
    rintro a b ha hb ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨by fun_prop, A * B, fun z => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hA z.1))
  have dbl : ∀ (f : ℝ × ℝ → ℝ), Measurable f → (∃ D, ∀ z, |f z| ≤ D) →
      (∀ z, Integrable (fun v => f z * f v) P) ∧ Integrable (fun z => ∫ v, f z * f v ∂P) P := by
    intro f hf hb
    have hi : Integrable f P := int_of_bdd hf hb
    refine ⟨fun z => hi.const_mul _, ?_⟩
    simp_rw [integral_const_mul]
    exact hi.mul_const _
  have T : ∀ l m,
      (∀ z : ℝ × ℝ, Integrable (fun v : ℝ × ℝ => w l * w m *
        ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
          + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2))) P) ∧
      Integrable (fun z : ℝ × ℝ => ∫ v, w l * w m *
        ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
          + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) ∂P) P ∧
      ∫ z, ∫ v, w l * w m *
        ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
          + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) ∂P ∂P
        = w l * w m * ((∫ z, C l z.1 * C' m z.2 ∂P) ^ 2 + (∫ z, C l z.1 * Sn m z.2 ∂P) ^ 2
          + (∫ z, Sn l z.1 * C' m z.2 ∂P) ^ 2 + (∫ z, Sn l z.1 * Sn m z.2 ∂P) ^ 2) := by
    intro l m
    obtain ⟨m1, b1⟩ := bdd2 (C l) (C' m) (mC l) (mC' m) ⟨_, bC l⟩ ⟨_, bC' m⟩
    obtain ⟨m2, b2⟩ := bdd2 (C l) (Sn m) (mC l) (mS m) ⟨_, bC l⟩ ⟨_, bS m⟩
    obtain ⟨m3, b3⟩ := bdd2 (Sn l) (C' m) (mS l) (mC' m) ⟨_, bS l⟩ ⟨_, bC' m⟩
    obtain ⟨m4, b4⟩ := bdd2 (Sn l) (Sn m) (mS l) (mS m) ⟨_, bS l⟩ ⟨_, bS m⟩
    obtain ⟨a1, c1⟩ := dbl _ m1 b1
    obtain ⟨a2, c2⟩ := dbl _ m2 b2
    obtain ⟨a3, c3⟩ := dbl _ m3 b3
    obtain ⟨a4, c4⟩ := dbl _ m4 b4
    have inner : ∀ z : ℝ × ℝ, ∫ v, w l * w m *
        ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
          + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) ∂P
        = w l * w m * ((∫ v, (C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) ∂P)
          + (∫ v, (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2) ∂P)
          + (∫ v, (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) ∂P)
          + (∫ v, (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2) ∂P)) := fun z => by
      have s12 : Integrable (fun v : ℝ × ℝ => (C l z.1 * C' m z.2) * (C l v.1 * C' m v.2)
          + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)) P := (a1 z).add (a2 z)
      have s123 : Integrable (fun v : ℝ × ℝ => (C l z.1 * C' m z.2) * (C l v.1 * C' m v.2)
          + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2) + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2)) P :=
        s12.add (a3 z)
      rw [integral_const_mul, integral_add s123 (a4 z), integral_add s12 (a3 z), integral_add (a1 z) (a2 z)]
    refine ⟨fun z => ((((a1 z).add (a2 z)).add (a3 z)).add (a4 z)).const_mul _, ?_, ?_⟩
    · simp_rw [inner]
      exact (((c1.add c2).add c3).add c4).const_mul _
    · have s12 : Integrable (fun z : ℝ × ℝ => (∫ v, (C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) ∂P)
          + ∫ v, (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2) ∂P) P := c1.add c2
      have s123 : Integrable (fun z : ℝ × ℝ => (∫ v, (C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) ∂P)
          + (∫ v, (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2) ∂P)
          + ∫ v, (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) ∂P) P := s12.add c3
      simp_rw [inner]
      rw [integral_const_mul, integral_add s123 c4, integral_add s12 c3, integral_add c1 c2,
        key (fun z => C l z.1 * C' m z.2) (fun v => C l v.1 * C' m v.2),
        key (fun z => C l z.1 * Sn m z.2) (fun v => C l v.1 * Sn m v.2),
        key (fun z => Sn l z.1 * C' m z.2) (fun v => Sn l v.1 * C' m v.2),
        key (fun z => Sn l z.1 * Sn m z.2) (fun v => Sn l v.1 * Sn m v.2)]
      ring
  simp_rw [e]
  have inner : ∀ z : ℝ × ℝ, ∫ v, ∑ l, ∑ m, w l * w m *
      ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
        + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) ∂P
      = ∑ l, ∑ m, ∫ v, w l * w m *
      ((C l z.1 * C' m z.2) * (C l v.1 * C' m v.2) + (C l z.1 * Sn m z.2) * (C l v.1 * Sn m v.2)
        + (Sn l z.1 * C' m z.2) * (Sn l v.1 * C' m v.2) + (Sn l z.1 * Sn m z.2) * (Sn l v.1 * Sn m v.2)) ∂P := by
    intro z
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => (T l m).1 z]
    exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun m _ => (T l m).1 z
  simp_rw [inner]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => (T l m).2.1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => (T l m).2.1]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(T l m).2.2]
  have h1 : ∫ z, C l z.1 * C' m z.2 ∂P = Pk t s s' c l m := by
    simp only [C, C', hP]; rw [centred_cos hs hc, Pk]
  have h2 : ∫ z, C l z.1 * Sn m z.2 ∂P = 0 := by
    have e2 : ∀ z : ℝ × ℝ, C l z.1 * Sn m z.2 = (sin (t l * z.1 + t m * z.2) + sin ((-t l) * z.1 + t m * z.2)) / 2
        - q s (t l) * sin (t m * z.2) := fun z => by
      simp only [C, Sn]; rw [neg_mul, sin_add, sin_add, cos_neg, sin_neg]; ring
    simp_rw [e2]
    have j1 : Integrable (fun z : ℝ × ℝ => sin (t l * z.1 + t m * z.2)) P := int_sin (by fun_prop)
    have j2 : Integrable (fun z : ℝ × ℝ => sin ((-t l) * z.1 + t m * z.2)) P := int_sin (by fun_prop)
    have j12 : Integrable (fun z : ℝ × ℝ => (sin (t l * z.1 + t m * z.2) + sin ((-t l) * z.1 + t m * z.2)) / 2) P :=
      (j1.add j2).div_const _
    have j3 : Integrable (fun z : ℝ × ℝ => q s (t l) * sin (t m * z.2)) P := (int_sin (by fun_prop)).const_mul _
    rw [integral_sub j12 j3, integral_div, integral_add j1 j2, integral_const_mul]
    simp only [hP, sin_covLaw, sin_snd]; ring
  have h3 : ∫ z, Sn l z.1 * C' m z.2 ∂P = 0 := by
    have e3 : ∀ z : ℝ × ℝ, Sn l z.1 * C' m z.2 = (sin (t l * z.1 + t m * z.2) + sin (t l * z.1 + (-t m) * z.2)) / 2
        - q s' (t m) * sin (t l * z.1) := fun z => by
      simp only [C', Sn]; rw [neg_mul, sin_add, sin_add, cos_neg, sin_neg]; ring
    simp_rw [e3]
    have j1 : Integrable (fun z : ℝ × ℝ => sin (t l * z.1 + t m * z.2)) P := int_sin (by fun_prop)
    have j2 : Integrable (fun z : ℝ × ℝ => sin (t l * z.1 + (-t m) * z.2)) P := int_sin (by fun_prop)
    have j12 : Integrable (fun z : ℝ × ℝ => (sin (t l * z.1 + t m * z.2) + sin (t l * z.1 + (-t m) * z.2)) / 2) P :=
      (j1.add j2).div_const _
    have j3 : Integrable (fun z : ℝ × ℝ => q s' (t m) * sin (t l * z.1)) P := (int_sin (by fun_prop)).const_mul _
    rw [integral_sub j12 j3, integral_div, integral_add j1 j2, integral_const_mul]
    simp only [hP, sin_covLaw, sin_fst]; ring
  have h4 : ∫ z, Sn l z.1 * Sn m z.2 ∂P = Qk t s s' c l m := by
    simp only [Sn, hP]; rw [sin_sin hs hc, Qk]
  rw [h1, h2, h3, h4]; ring

/-- Covariance of the diagonals of the two degenerate parts. -/
lemma cov_Ht_diag : cov[fun z => Ht t w s z.1 z.1, fun z => Ht t w s' z.2 z.2; covLaw s s' c]
    = 4 * ∑ l, ∑ m, w l * w m * q s (t l) * q s' (t m) * Pk t s s' c l m := by
  set P := covLaw s s' c with hP
  have hX : ∀ l, MemLp (fun z : ℝ × ℝ => cos (t l * z.1)) 2 P := fun l =>
    memLp_of_bdd (by fun_prop) ⟨1, fun _ => abs_cos_le_one _⟩
  have hY : ∀ l, MemLp (fun z : ℝ × ℝ => cos (t l * z.2)) 2 P := fun l =>
    memLp_of_bdd (by fun_prop) ⟨1, fun _ => abs_cos_le_one _⟩
  have iX : Integrable (fun z : ℝ × ℝ => ∑ l, w l * (2 * q s (t l)) * cos (t l * z.1)) P :=
    integrable_finsetSum _ fun l _ => (int_cos (by fun_prop)).const_mul _
  have iY : Integrable (fun z : ℝ × ℝ => ∑ l, w l * (2 * q s' (t l)) * cos (t l * z.2)) P :=
    integrable_finsetSum _ fun l _ => (int_cos (by fun_prop)).const_mul _
  simp_rw [Ht_diag']
  rw [covariance_const_sub_left iX, covariance_const_sub_right iY, neg_neg,
    covariance_fun_sum_fun_sum (fun l => (hX l).const_mul _) (fun m => (hY m).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have : cov[fun z : ℝ × ℝ => cos (t l * z.1), fun z => cos (t m * z.2); P] = Pk t s s' c l m := by
    unfold covariance
    rw [hP, cos_fst hs hc, cos_snd hs hc, centred_cos hs hc, Pk]
  rw [this]
  ring

end Kernel

/-! ### Target 1: the covariance of the statistics of two slices -/

section Phi

attribute [local irreducible] hp Ht h0 quadH covLaw q gW uu Pk

variable {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s')
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N : ℕ} {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ)
  (hlaw : ∀ j, μ.map (Z j) = covLaw s s' c)
include hs hc hZ hind hlaw

/-- `E[h(X_i) D(H~')] = E[h(X) H~'(X',X')] / N`. -/
lemma integral_hp_D (hN : 0 < N) (i : Fin N) :
    ∫ ω, hp t w s (Z i ω).1 * doubleSum (Ht t w s') (fun j => (Z j ω).2) ∂μ
      = (∫ z, hp t w s z.1 * Ht t w s' z.2 z.2 ∂covLaw s s' c) / N := by
  obtain ⟨Bh, hBh⟩ := hp_bdd t w s
  obtain ⟨BH, hBH⟩ := Ht_bdd t w s'
  have hm := measurable_hp t w s
  have hM := measurable_Ht t w s'
  have hM' : Measurable fun p : ℝ × ℝ => Ht t w s' p.1 p.2 := hM
  have hMm : ∀ j k : Fin N, Measurable fun ω => Ht t w s' (Z j ω).2 (Z k ω).2 := fun j k =>
    hM.comp ((hZ j).snd.prodMk (hZ k).snd)
  have bnd : ∀ j k : Fin N, ∀ ω, |hp t w s (Z i ω).1 * Ht t w s' (Z j ω).2 (Z k ω).2| ≤ Bh * BH := fun j k ω => by
    rw [abs_mul]
    exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
  have int : ∀ j k : Fin N, Integrable (fun ω => hp t w s (Z i ω).1 * Ht t w s' (Z j ω).2 (Z k ω).2) μ := fun j k =>
    integrable_of_abs_le ((hm.comp (hZ i).fst).mul (hMm j k)) _ (bnd j k)
  have term : ∀ j k : Fin N, ∫ ω, hp t w s (Z i ω).1 * Ht t w s' (Z j ω).2 (Z k ω).2 ∂μ
      = if j = i then (if k = i then ∫ z, hp t w s z.1 * Ht t w s' z.2 z.2 ∂covLaw s s' c else 0) else 0 := by
    intro j k
    by_cases hj : j = i
    · by_cases hk : k = i
      · subst hj; subst hk
        rw [if_pos rfl, if_pos rfl]
        exact integral_one hZ hlaw _ (f := fun z => hp t w s z.1 * Ht t w s' z.2 z.2)
          ((hm.comp measurable_fst).mul (hM.comp (measurable_snd.prodMk measurable_snd)))
      · rw [if_pos hj, if_neg hk, hj]
        refine integral_free hZ hind hlaw k {i} (by simpa using hk)
          (F := fun v z => hp t w s (v ⟨i, Finset.mem_singleton_self i⟩).1
            * Ht t w s' (v ⟨i, Finset.mem_singleton_self i⟩).2 z.2) ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_const_mul, Ht_deg_snd t w hs hc, mul_zero]
    · rw [if_neg hj]
      by_cases hk : k = i
      · rw [hk]
        have sw : (fun ω => hp t w s (Z i ω).1 * Ht t w s' (Z j ω).2 (Z i ω).2)
            = fun ω => hp t w s (Z i ω).1 * Ht t w s' (Z i ω).2 (Z j ω).2 :=
          funext fun ω => by rw [Ht_symm]
        rw [sw]
        refine integral_free hZ hind hlaw j {i} (by simpa using hj)
          (F := fun v z => hp t w s (v ⟨i, Finset.mem_singleton_self i⟩).1
            * Ht t w s' (v ⟨i, Finset.mem_singleton_self i⟩).2 z.2) ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_const_mul, Ht_deg_snd t w hs hc, mul_zero]
      · have hi : i ∉ ({j, k} : Finset (Fin N)) := by
          simp [Ne.symm hj, Ne.symm hk]
        refine integral_free hZ hind hlaw i {j, k} hi
          (F := fun v z => hp t w s z.1 * Ht t w s' (v ⟨j, by simp⟩).2 (v ⟨k, by simp⟩).2)
          ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_mul_const, hp_mean_fst t w hs hc, zero_mul]
  have e : ∀ ω, hp t w s (Z i ω).1 * doubleSum (Ht t w s') (fun j => (Z j ω).2)
      = (1 / (N : ℝ)) * ∑ j, ∑ k, hp t w s (Z i ω).1 * Ht t w s' (Z j ω).2 (Z k ω).2 := fun ω => by
    unfold doubleSum
    rw [mul_left_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int j k]
  simp_rw [integral_finsetSum _ fun k _ => int _ k, term]
  simp [Finset.sum_ite_eq']
  ring

/-- `E[D(H~) h'(X'_i)] = E[H~(X,X) h'(X')] / N`. -/
lemma integral_hp_D2 (hN : 0 < N) (i : Fin N) :
    ∫ ω, hp t w s' (Z i ω).2 * doubleSum (Ht t w s) (fun j => (Z j ω).1) ∂μ
      = (∫ z, hp t w s' z.2 * Ht t w s z.1 z.1 ∂covLaw s s' c) / N := by
  obtain ⟨Bh, hBh⟩ := hp_bdd t w s'
  obtain ⟨BH, hBH⟩ := Ht_bdd t w s
  have hm := measurable_hp t w s'
  have hM := measurable_Ht t w s
  have hM' : Measurable fun p : ℝ × ℝ => Ht t w s p.1 p.2 := hM
  have hMm : ∀ j k : Fin N, Measurable fun ω => Ht t w s (Z j ω).1 (Z k ω).1 := fun j k =>
    hM.comp ((hZ j).fst.prodMk (hZ k).fst)
  have bnd : ∀ j k : Fin N, ∀ ω, |hp t w s' (Z i ω).2 * Ht t w s (Z j ω).1 (Z k ω).1| ≤ Bh * BH := fun j k ω => by
    rw [abs_mul]
    exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
  have int : ∀ j k : Fin N, Integrable (fun ω => hp t w s' (Z i ω).2 * Ht t w s (Z j ω).1 (Z k ω).1) μ := fun j k =>
    integrable_of_abs_le ((hm.comp (hZ i).snd).mul (hMm j k)) _ (bnd j k)
  have term : ∀ j k : Fin N, ∫ ω, hp t w s' (Z i ω).2 * Ht t w s (Z j ω).1 (Z k ω).1 ∂μ
      = if j = i then (if k = i then ∫ z, hp t w s' z.2 * Ht t w s z.1 z.1 ∂covLaw s s' c else 0) else 0 := by
    intro j k
    by_cases hj : j = i
    · by_cases hk : k = i
      · subst hj; subst hk
        rw [if_pos rfl, if_pos rfl]
        exact integral_one hZ hlaw _ (f := fun z => hp t w s' z.2 * Ht t w s z.1 z.1)
          ((hm.comp measurable_snd).mul (hM.comp (measurable_fst.prodMk measurable_fst)))
      · rw [if_pos hj, if_neg hk, hj]
        refine integral_free hZ hind hlaw k {i} (by simpa using hk)
          (F := fun v z => hp t w s' (v ⟨i, Finset.mem_singleton_self i⟩).2
            * Ht t w s (v ⟨i, Finset.mem_singleton_self i⟩).1 z.1) ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_const_mul, Ht_deg_fst t w hs hc, mul_zero]
    · rw [if_neg hj]
      by_cases hk : k = i
      · rw [hk]
        have sw : (fun ω => hp t w s' (Z i ω).2 * Ht t w s (Z j ω).1 (Z i ω).1)
            = fun ω => hp t w s' (Z i ω).2 * Ht t w s (Z i ω).1 (Z j ω).1 :=
          funext fun ω => by rw [Ht_symm]
        rw [sw]
        refine integral_free hZ hind hlaw j {i} (by simpa using hj)
          (F := fun v z => hp t w s' (v ⟨i, Finset.mem_singleton_self i⟩).2
            * Ht t w s (v ⟨i, Finset.mem_singleton_self i⟩).1 z.1) ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_const_mul, Ht_deg_fst t w hs hc, mul_zero]
      · have hi : i ∉ ({j, k} : Finset (Fin N)) := by
          simp [Ne.symm hj, Ne.symm hk]
        refine integral_free hZ hind hlaw i {j, k} hi
          (F := fun v z => hp t w s' z.2 * Ht t w s (v ⟨j, by simp⟩).1 (v ⟨k, by simp⟩).1)
          ?_ (Bh * BH) (fun v z => ?_) (fun v => ?_)
        · unfold Function.uncurry; fun_prop
        · rw [abs_mul]
          exact mul_le_mul (hBh _) (hBH _ _) (abs_nonneg _) ((abs_nonneg _).trans (hBh 0))
        · rw [integral_mul_const, hp_mean_snd t w hs hc, zero_mul]
  have e : ∀ ω, hp t w s' (Z i ω).2 * doubleSum (Ht t w s) (fun j => (Z j ω).1)
      = (1 / (N : ℝ)) * ∑ j, ∑ k, hp t w s' (Z i ω).2 * Ht t w s (Z j ω).1 (Z k ω).1 := fun ω => by
    unfold doubleSum
    rw [mul_left_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int j k]
  simp_rw [integral_finsetSum _ fun k _ => int _ k, term]
  simp [Finset.sum_ite_eq']
  ring

omit hind in
lemma integral_Zfst {f : ℝ × ℝ → ℝ} (hf : Measurable f) (j : Fin N) :
    ∫ ω, f (Z j ω) ∂μ = ∫ z, f z ∂covLaw s s' c := integral_one hZ hlaw j hf

/-- `Cov(Σ h(X_j), Σ h'(X'_k)) = N E[h(X) h'(X')]`. -/
lemma cov_sum_hp :
    cov[fun ω => ∑ j, hp t w s (Z j ω).1, fun ω => ∑ k, hp t w s' (Z k ω).2; μ]
      = N * ∫ z, hp t w s z.1 * hp t w s' z.2 ∂covLaw s s' c := by
  obtain ⟨Bh, hBh⟩ := hp_bdd t w s
  obtain ⟨Bh', hBh'⟩ := hp_bdd t w s'
  have hm := measurable_hp t w s
  have hm' := measurable_hp t w s'
  have hX : ∀ j, MemLp (fun ω => hp t w s (Z j ω).1) 2 μ := fun j =>
    memLp_of_bdd (hm.comp (hZ j).fst) ⟨Bh, fun _ => hBh _⟩
  have hY : ∀ j, MemLp (fun ω => hp t w s' (Z j ω).2) 2 μ := fun j =>
    memLp_of_bdd (hm'.comp (hZ j).snd) ⟨Bh', fun _ => hBh' _⟩
  have mean : ∀ j, ∫ ω, hp t w s (Z j ω).1 ∂μ = 0 := fun j => by
    rw [integral_Zfst hs hc hZ hlaw (f := fun z => hp t w s z.1) (hm.comp measurable_fst) j,
      hp_mean_fst t w hs hc]
  have mean' : ∀ j, ∫ ω, hp t w s' (Z j ω).2 ∂μ = 0 := fun j => by
    rw [integral_Zfst hs hc hZ hlaw (f := fun z => hp t w s' z.2) (hm'.comp measurable_snd) j,
      hp_mean_snd t w hs hc]
  have term : ∀ j k : Fin N, cov[fun ω => hp t w s (Z j ω).1, fun ω => hp t w s' (Z k ω).2; μ]
      = if j = k then ∫ z, hp t w s z.1 * hp t w s' z.2 ∂covLaw s s' c else 0 := by
    intro j k
    split_ifs with h
    · subst h
      unfold covariance
      rw [mean, mean']
      simp only [sub_zero]
      exact integral_one hZ hlaw j (f := fun z => hp t w s z.1 * hp t w s' z.2)
        ((hm.comp measurable_fst).mul (hm'.comp measurable_snd))
    · have hi : IndepFun (fun ω => hp t w s (Z j ω).1) (fun ω => hp t w s' (Z k ω).2) μ :=
        (hind.indepFun h).comp (φ := fun z : ℝ × ℝ => hp t w s z.1) (ψ := fun z : ℝ × ℝ => hp t w s' z.2)
          (hm.comp measurable_fst) (hm'.comp measurable_snd)
      exact hi.covariance_eq_zero (hX j) (hY k)
  rw [covariance_fun_sum_fun_sum hX hY]
  simp_rw [term]
  simp [Finset.sum_ite_eq]

lemma cov_two_slices (hN : 0 < N) :
    cov[fun ω => doubleSum (quadH t w) (fun j => (Z j ω).1),
        fun ω => doubleSum (quadH t w) (fun j => (Z j ω).2); μ] = Phi t w N s s' c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨Bh, hBh⟩ := hp_bdd t w s
  obtain ⟨Bh', hBh'⟩ := hp_bdd t w s'
  obtain ⟨BH, hBH⟩ := Ht_bdd t w s
  obtain ⟨BH', hBH'⟩ := Ht_bdd t w s'
  have hm := measurable_hp t w s
  have hm' := measurable_hp t w s'
  set A := fun ω => ∑ j, hp t w s (Z j ω).1 with hA
  set A' := fun ω => ∑ j, hp t w s' (Z j ω).2 with hA'
  set D := fun ω => doubleSum (Ht t w s) (fun j => (Z j ω).1) with hD
  set D' := fun ω => doubleSum (Ht t w s') (fun j => (Z j ω).2) with hD'
  have LA : MemLp A 2 μ := memLp_finsetSum _ fun j _ =>
    memLp_of_bdd (hm.comp (hZ j).fst) ⟨Bh, fun _ => hBh _⟩
  have LA' : MemLp A' 2 μ := memLp_finsetSum _ fun j _ =>
    memLp_of_bdd (hm'.comp (hZ j).snd) ⟨Bh', fun _ => hBh' _⟩
  have LD : MemLp D 2 μ := by
    have m : ∀ j k : Fin N, MemLp (fun ω => Ht t w s (Z j ω).1 (Z k ω).1) 2 μ := fun j k => by
      have hM : Measurable fun p : ℝ × ℝ => Ht t w s p.1 p.2 := measurable_Ht t w s
      have hm : Measurable fun ω => Ht t w s (Z j ω).1 (Z k ω).1 :=
        hM.comp (f := fun ω => ((Z j ω).1, (Z k ω).1)) ((hZ j).fst.prodMk (hZ k).fst)
      exact memLp_of_bdd hm ⟨BH, fun _ => hBH _ _⟩
    have h2 : MemLp (fun ω => (1 / (N : ℝ)) * ∑ j, ∑ k, Ht t w s (Z j ω).1 (Z k ω).1) 2 μ :=
      (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => m j k).const_mul _
    exact h2
  have LD' : MemLp D' 2 μ := by
    have m : ∀ j k : Fin N, MemLp (fun ω => Ht t w s' (Z j ω).2 (Z k ω).2) 2 μ := fun j k => by
      have hM : Measurable fun p : ℝ × ℝ => Ht t w s' p.1 p.2 := measurable_Ht t w s'
      have hm : Measurable fun ω => Ht t w s' (Z j ω).2 (Z k ω).2 :=
        hM.comp (f := fun ω => ((Z j ω).2, (Z k ω).2)) ((hZ j).snd.prodMk (hZ k).snd)
      exact memLp_of_bdd hm ⟨BH', fun _ => hBH' _ _⟩
    have h2 : MemLp (fun ω => (1 / (N : ℝ)) * ∑ j, ∑ k, Ht t w s' (Z j ω).2 (Z k ω).2) 2 μ :=
      (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => m j k).const_mul _
    exact h2
  have e1 : (fun ω => doubleSum (quadH t w) (fun j => (Z j ω).1))
      = fun ω => (N * h0 t w s) + ((2 : ℝ) • A + D) ω := by
    funext ω
    rw [doubleSum_split t w s hN]; simp [A, D, add_assoc]
  have e2 : (fun ω => doubleSum (quadH t w) (fun j => (Z j ω).2))
      = fun ω => (N * h0 t w s') + ((2 : ℝ) • A' + D') ω := by
    funext ω
    rw [doubleSum_split t w s' hN]; simp [A', D', add_assoc]
  have I1 : Integrable ((2 : ℝ) • A + D) μ := ((LA.const_smul (2 : ℝ)).add LD).integrable one_le_two
  have I2 : Integrable ((2 : ℝ) • A' + D') μ := ((LA'.const_smul (2 : ℝ)).add LD').integrable one_le_two
  rw [e1, e2, covariance_const_add_left I1, covariance_const_add_right I2,
    covariance_add_left (LA.const_smul (2 : ℝ)) LD ((LA'.const_smul (2 : ℝ)).add LD'),
    covariance_add_right (LA.const_smul (2 : ℝ)) (LA'.const_smul (2 : ℝ)) LD',
    covariance_add_right LD (LA'.const_smul (2 : ℝ)) LD']
  simp only [covariance_smul_left, covariance_smul_right]
  have c1 : cov[A, A'; μ] = N * ∑ l, ∑ m, w l * w m * uu t s l * uu t s' m * Pk t s s' c l m := by
    rw [← hp_hp t w hs hc]
    exact cov_sum_hp t w hs hc hZ hind hlaw
  have mA : ∫ ω, A ω ∂μ = 0 := by
    simp only [A]
    rw [integral_finsetSum _ fun j _ => (memLp_of_bdd (ρ := μ) (f := fun ω => hp t w s (Z j ω).1)
      (hm.comp (hZ j).fst) ⟨Bh, fun _ => hBh _⟩).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_Zfst hs hc hZ hlaw (f := fun z => hp t w s z.1) (hm.comp measurable_fst) j,
      hp_mean_fst t w hs hc]
  have mA' : ∫ ω, A' ω ∂μ = 0 := by
    simp only [A']
    rw [integral_finsetSum _ fun j _ => (memLp_of_bdd (ρ := μ) (f := fun ω => hp t w s' (Z j ω).2)
      (hm'.comp (hZ j).snd) ⟨Bh', fun _ => hBh' _⟩).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_Zfst hs hc hZ hlaw (f := fun z => hp t w s' z.2) (hm'.comp measurable_snd) j,
      hp_mean_snd t w hs hc]
  have c2 : cov[A, D'; μ] = ∑ l, ∑ m, -2 * (w l * w m * uu t s l * q s' (t m)) * Pk t s s' c l m := by
    rw [covariance_eq_sub LA LD', mA, zero_mul, sub_zero, ← hp_Ht t w hs hc]
    have e : ∀ ω, (A * D') ω = ∑ i, hp t w s (Z i ω).1 * D' ω := fun ω => by
      simp [A, Finset.sum_mul]
    simp_rw [e]
    have ii : ∀ i, Integrable (fun ω => hp t w s (Z i ω).1 * D' ω) μ := fun i =>
      (memLp_of_bdd (ρ := μ) (f := fun ω => hp t w s (Z i ω).1)
        (hm.comp (hZ i).fst) ⟨Bh, fun _ => hBh _⟩).integrable_mul LD'
    rw [integral_finsetSum _ fun i _ => ii i]
    simp_rw [D', integral_hp_D t w hs hc hZ hind hlaw hN]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have c3 : cov[D, A'; μ] = ∑ l, ∑ m, -2 * (w l * w m * q s (t l) * uu t s' m) * Pk t s s' c l m := by
    rw [covariance_eq_sub LD LA', mA', mul_zero, sub_zero, ← Ht_hp t w hs hc]
    have e : ∀ ω, (D * A') ω = ∑ i, hp t w s' (Z i ω).2 * D ω := fun ω => by
      simp [A', Finset.mul_sum, mul_comm]
    simp_rw [e]
    have ii : ∀ i, Integrable (fun ω => hp t w s' (Z i ω).2 * D ω) μ := fun i =>
      (memLp_of_bdd (ρ := μ) (f := fun ω => hp t w s' (Z i ω).2)
        (hm'.comp (hZ i).snd) ⟨Bh', fun _ => hBh' _⟩).integrable_mul LD
    rw [integral_finsetSum _ fun i _ => ii i]
    simp_rw [D, integral_hp_D2 t w hs hc hZ hind hlaw hN]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [mul_comm (hp t w s' _)]
    field_simp
  have c4 : cov[D, D'; μ] = 2 * (1 - 1 / (N : ℝ))
        * (∑ l, ∑ m, w l * w m * (Pk t s s' c l m ^ 2 + Qk t s s' c l m ^ 2))
      + (4 * ∑ l, ∑ m, w l * w m * q s (t l) * q s' (t m) * Pk t s s' c l m) / N := by
    rw [← Ht_Ht t w hs hc, ← cov_Ht_diag t w hs hc]
    exact cov_doubleSum hN hZ hind hlaw (measurable_Ht t w s) (measurable_Ht t w s') (Ht_bdd t w s)
      (Ht_bdd t w s') (Ht_symm t w s) (Ht_symm t w s') (Ht_deg_fst t w hs hc) (Ht_deg_snd t w hs hc)
  rw [c1, c2, c3, c4]
  unfold Phi
  have key : 2 * (2 * ((N : ℝ) * ∑ l, ∑ m, w l * w m * uu t s l * uu t s' m * Pk t s s' c l m))
      + 2 * (∑ l, ∑ m, -2 * (w l * w m * uu t s l * q s' (t m)) * Pk t s s' c l m)
      + 2 * (∑ l, ∑ m, -2 * (w l * w m * q s (t l) * uu t s' m) * Pk t s s' c l m)
      + (4 * ∑ l, ∑ m, w l * w m * q s (t l) * q s' (t m) * Pk t s s' c l m) / N
      = (4 * ∑ l, ∑ m, w l * w m * gW (t l) * gW (t m) * Pk t s s' c l m) / N
        + 4 * (((N : ℝ) - 1) ^ 2 / N) * (∑ l, ∑ m, w l * w m * uu t s l * uu t s' m * Pk t s s' c l m)
        - 4 * (1 - 1 / (N : ℝ)) *
          (∑ l, ∑ m, w l * w m * (gW (t l) * uu t s' m + uu t s l * gW (t m)) * Pk t s s' c l m) := by
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    have h1 : q s (t l) = gW (t l) + uu t s l := by unfold uu; ring
    have h2 : q s' (t m) = gW (t m) + uu t s' m := by unfold uu; ring
    rw [h1, h2]
    field_simp
    ring
  linear_combination key

end Phi

/-! ### Partial derivatives of `Φ` and the chain rule -/

/-- `Φ_c(1,1,r)`. -/
noncomputable def PhiC (N : ℕ) (r : ℝ) : ℝ := deriv (fun c => Phi t w N 1 1 c) r

/-- `Φ_cc(1,1,r)`. -/
noncomputable def PhiCC (N : ℕ) (r : ℝ) : ℝ := deriv (deriv (fun c => Phi t w N 1 1 c)) r

/-- `Φ_sc(1,1,r)`. -/
noncomputable def PhiSC (N : ℕ) (r : ℝ) : ℝ := deriv (fun c => deriv (fun s => Phi t w N s 1 c) 1) r

/-- `Φ_ss'(1,1,r)`. -/
noncomputable def PhiSS (N : ℕ) (r : ℝ) : ℝ := deriv (fun s' => deriv (fun s => Phi t w N s s' r) 1) 1

section Separated

variable {ι : Type*} [Fintype ι] (F G β : ι → ℝ → ℝ)

/-- A finite sum of products of functions of one variable each. -/
noncomputable def sep (s s' c : ℝ) : ℝ := ∑ i, F i s * G i s' * β i c

variable (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i)) (hβ : ∀ i, ContDiff ℝ 2 (β i))

lemma hd1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable two_ne_zero x).hasDerivAt

lemma hd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt

include hβ in
lemma sep_dc (s s' c : ℝ) :
    HasDerivAt (fun c => sep F G β s s' c) (∑ i, F i s * G i s' * deriv (β i) c) c :=
  HasDerivAt.fun_sum fun i _ => (hd1 (hβ i) c).const_mul _

include hF in
lemma sep_ds (s s' c : ℝ) :
    HasDerivAt (fun s => sep F G β s s' c) (∑ i, deriv (F i) s * G i s' * β i c) s :=
  HasDerivAt.fun_sum fun i _ => ((hd1 (hF i) s).mul_const _).mul_const _

include hβ in
lemma sep_PhiC (r : ℝ) : deriv (fun c => sep F G β 1 1 c) r = ∑ i, F i 1 * G i 1 * deriv (β i) r :=
  (sep_dc F G β hβ 1 1 r).deriv

include hβ in
lemma sep_PhiCC (r : ℝ) : deriv (deriv (fun c => sep F G β 1 1 c)) r
    = ∑ i, F i 1 * G i 1 * deriv (deriv (β i)) r := by
  have e : deriv (fun c => sep F G β 1 1 c) = fun c => ∑ i, F i 1 * G i 1 * deriv (β i) c :=
    funext (sep_PhiC F G β hβ)
  rw [e]
  exact (HasDerivAt.fun_sum fun i _ => (hd2 (hβ i) r).const_mul _).deriv

include hF hβ in
lemma sep_PhiSC (r : ℝ) : deriv (fun c => deriv (fun s => sep F G β s 1 c) 1) r
    = ∑ i, deriv (F i) 1 * G i 1 * deriv (β i) r := by
  have e : (fun c => deriv (fun s => sep F G β s 1 c) 1) = fun c => ∑ i, deriv (F i) 1 * G i 1 * β i c :=
    funext fun c => (sep_ds F G β hF 1 1 c).deriv
  rw [e]
  exact (HasDerivAt.fun_sum fun i _ => (hd1 (hβ i) r).const_mul _).deriv

include hF hG in
lemma sep_PhiSS (r : ℝ) : deriv (fun s' => deriv (fun s => sep F G β s s' r) 1) 1
    = ∑ i, deriv (F i) 1 * deriv (G i) 1 * β i r := by
  have e : (fun s' => deriv (fun s => sep F G β s s' r) 1) = fun s' => ∑ i, deriv (F i) 1 * G i s' * β i r :=
    funext fun s' => (sep_ds F G β hF 1 s' r).deriv
  rw [e]
  exact (HasDerivAt.fun_sum fun i _ => ((hd1 (hG i) 1).const_mul _).mul_const _).deriv

include hF hG hβ in
/-- The chain rule for the mixed derivative along the two paths of variances and the covariance. -/
lemma sep_mixed (d n d' n' r e e' b : ℝ) :
    deriv (fun ε' => deriv (fun ε => sep F G β (1 + 2 * ε * d + ε ^ 2 * n) (1 + 2 * ε' * d' + ε' ^ 2 * n')
        (r + ε * e + ε' * e' + ε * ε' * b)) 0) 0
      = ∑ i, (4 * d * d' * (deriv (F i) 1 * deriv (G i) 1 * β i r)
          + 2 * d * e' * (deriv (F i) 1 * G i 1 * deriv (β i) r)
          + 2 * d' * e * (F i 1 * deriv (G i) 1 * deriv (β i) r)
          + e * e' * (F i 1 * G i 1 * deriv (deriv (β i)) r)
          + b * (F i 1 * G i 1 * deriv (β i) r)) := by
  have hpath : ∀ (d n x : ℝ), HasDerivAt (fun ε : ℝ => 1 + 2 * ε * d + ε ^ 2 * n) (2 * d + 2 * x * n) x := by
    intro d n x
    have h := (((hasDerivAt_id x).const_mul 2).mul_const d).const_add 1
    have h' := (hasDerivAt_pow 2 x).mul_const n
    refine (h.add h').congr_deriv ?_
    simp
  have inner : ∀ ε' : ℝ, deriv (fun ε => sep F G β (1 + 2 * ε * d + ε ^ 2 * n) (1 + 2 * ε' * d' + ε' ^ 2 * n')
        (r + ε * e + ε' * e' + ε * ε' * b)) 0
      = ∑ i, (deriv (F i) 1 * (2 * d) * G i (1 + 2 * ε' * d' + ε' ^ 2 * n') * β i (r + ε' * e')
        + F i 1 * G i (1 + 2 * ε' * d' + ε' ^ 2 * n') * (deriv (β i) (r + ε' * e') * (e + ε' * b))) := by
    intro ε'
    refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
    have h1 : HasDerivAt (fun ε : ℝ => F i (1 + 2 * ε * d + ε ^ 2 * n)) (deriv (F i) 1 * (2 * d)) 0 := by
      have hp := hpath d n 0
      simp only [mul_zero, zero_mul, add_zero] at hp
      have h0 : (1 : ℝ) + 2 * 0 * d + 0 ^ 2 * n = 1 := by ring
      have := (hd1 (hF i) (1 + 2 * 0 * d + 0 ^ 2 * n)).comp (0 : ℝ) hp
      rw [h0] at this
      exact this
    have h2 : HasDerivAt (fun ε : ℝ => r + ε * e + ε' * e' + ε * ε' * b) (e + ε' * b) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const e).const_add r).add_const (ε' * e')).add
        (((hasDerivAt_id (0 : ℝ)).mul_const ε').mul_const b)
      refine this.congr_deriv ?_
      ring
    have h3 := (hd1 (hβ i) (r + 0 * e + ε' * e' + 0 * ε' * b)).comp (0 : ℝ) h2
    have h0 : r + 0 * e + ε' * e' + 0 * ε' * b = r + ε' * e' := by ring
    rw [h0] at h3
    refine ((h1.mul_const (G i (1 + 2 * ε' * d' + ε' ^ 2 * n'))).mul h3).congr_deriv ?_
    have h4 : (1 : ℝ) + 2 * 0 * d + 0 ^ 2 * n = 1 := by ring
    simp only [Function.comp_apply, h4, h0]
  simp_rw [inner]
  refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
  have hG' : HasDerivAt (fun ε' : ℝ => G i (1 + 2 * ε' * d' + ε' ^ 2 * n')) (deriv (G i) 1 * (2 * d')) 0 := by
    have hp := hpath d' n' 0
    simp only [mul_zero, zero_mul, add_zero] at hp
    have h0 : (1 : ℝ) + 2 * 0 * d' + 0 ^ 2 * n' = 1 := by ring
    have := (hd1 (hG i) (1 + 2 * 0 * d' + 0 ^ 2 * n')).comp (0 : ℝ) hp
    rw [h0] at this
    exact this
  have hlin : HasDerivAt (fun ε' : ℝ => r + ε' * e') e' 0 := by
    simpa [id] using ((hasDerivAt_id (0 : ℝ)).mul_const e').const_add r
  have h0 : r + 0 * e' = r := by ring
  have hB : HasDerivAt (fun ε' : ℝ => β i (r + ε' * e')) (deriv (β i) r * e') 0 := by
    have := (hd1 (hβ i) (r + 0 * e')).comp (0 : ℝ) hlin
    rw [h0] at this
    exact this
  have hB' : HasDerivAt (fun ε' : ℝ => deriv (β i) (r + ε' * e')) (deriv (deriv (β i)) r * e') 0 := by
    have := (hd2 (hβ i) (r + 0 * e')).comp (0 : ℝ) hlin
    rw [h0] at this
    exact this
  have hE : HasDerivAt (fun ε' : ℝ => e + ε' * b) b 0 := by
    simpa [id] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add e
  refine (((hG'.const_mul (deriv (F i) 1 * (2 * d))).mul hB).add
    ((hG'.const_mul (F i 1)).mul (hB'.mul hE))).congr_deriv ?_
  have h5 : (1 : ℝ) + 2 * 0 * d' + 0 ^ 2 * n' = 1 := by ring
  simp only [Pi.mul_apply, h0, h5, zero_mul, add_zero]
  ring

end Separated

/-- The factors in the first variance. -/
noncomputable def sF (i : (Fin L × Fin L) × Fin 5) (s : ℝ) : ℝ :=
  ![q s (t i.1.1) ^ 2, gW (t i.1.1) * q s (t i.1.1), (q s (t i.1.1) - gW (t i.1.1)) * q s (t i.1.1),
    gW (t i.1.1) * q s (t i.1.1), (q s (t i.1.1) - gW (t i.1.1)) * q s (t i.1.1)] i.2

/-- The factors in the second variance. -/
noncomputable def sG (i : (Fin L × Fin L) × Fin 5) (s : ℝ) : ℝ :=
  ![q s (t i.1.2) ^ 2, gW (t i.1.2) * q s (t i.1.2), (q s (t i.1.2) - gW (t i.1.2)) * q s (t i.1.2),
    (q s (t i.1.2) - gW (t i.1.2)) * q s (t i.1.2), gW (t i.1.2) * q s (t i.1.2)] i.2

/-- The factors in the covariance. -/
noncomputable def sB (N : ℕ) (i : (Fin L × Fin L) × Fin 5) (c : ℝ) : ℝ :=
  w i.1.1 * w i.1.2 *
    ![2 * (1 - 1 / (N : ℝ)) * ((cosh (t i.1.1 * t i.1.2 * c) - 1) ^ 2 + sinh (t i.1.1 * t i.1.2 * c) ^ 2),
      4 / (N : ℝ) * (cosh (t i.1.1 * t i.1.2 * c) - 1),
      4 * (((N : ℝ) - 1) ^ 2 / N) * (cosh (t i.1.1 * t i.1.2 * c) - 1),
      -(4 * (1 - 1 / (N : ℝ))) * (cosh (t i.1.1 * t i.1.2 * c) - 1),
      -(4 * (1 - 1 / (N : ℝ))) * (cosh (t i.1.1 * t i.1.2 * c) - 1)] i.2

lemma Phi_sep (N : ℕ) (s s' c : ℝ) : Phi t w N s s' c = sep (sF t) (sG t) (sB t w N) s s' c := by
  unfold Phi sep
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.sum_univ_five, sF, sG, sB, Pk, Qk, uu, Matrix.cons_val]
  ring

lemma sF_smooth (i : (Fin L × Fin L) × Fin 5) : ContDiff ℝ 2 (sF t i) := by
  obtain ⟨p, k⟩ := i
  show ContDiff ℝ 2 fun x => sF t (p, k) x
  fin_cases k <;> simp only [sF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> unfold q <;> fun_prop

lemma sG_smooth (i : (Fin L × Fin L) × Fin 5) : ContDiff ℝ 2 (sG t i) := by
  obtain ⟨p, k⟩ := i
  show ContDiff ℝ 2 fun x => sG t (p, k) x
  fin_cases k <;> simp only [sG, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> unfold q <;> fun_prop

lemma sB_smooth (N : ℕ) (i : (Fin L × Fin L) × Fin 5) : ContDiff ℝ 2 (sB t w N i) := by
  obtain ⟨p, k⟩ := i
  show ContDiff ℝ 2 fun x => sB t w N (p, k) x
  fin_cases k <;> simp only [sB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

lemma PhiC_sep (N : ℕ) (r : ℝ) :
    PhiC t w N r = ∑ i, sF t i 1 * sG t i 1 * deriv (sB t w N i) r := by
  unfold PhiC; simp_rw [Phi_sep]; exact sep_PhiC _ _ _ (sB_smooth t w N) r

lemma PhiCC_sep (N : ℕ) (r : ℝ) :
    PhiCC t w N r = ∑ i, sF t i 1 * sG t i 1 * deriv (deriv (sB t w N i)) r := by
  unfold PhiCC; simp_rw [Phi_sep]; exact sep_PhiCC _ _ _ (sB_smooth t w N) r

lemma PhiSC_sep (N : ℕ) (r : ℝ) :
    PhiSC t w N r = ∑ i, deriv (sF t i) 1 * sG t i 1 * deriv (sB t w N i) r := by
  unfold PhiSC; simp_rw [Phi_sep]; exact sep_PhiSC _ _ _ (sF_smooth t) (sB_smooth t w N) r

lemma PhiSS_sep (N : ℕ) (r : ℝ) :
    PhiSS t w N r = ∑ i, deriv (sF t i) 1 * deriv (sG t i) 1 * sB t w N i r := by
  unfold PhiSS; simp_rw [Phi_sep]; exact sep_PhiSS _ _ _ (sF_smooth t) (sG_smooth t) r

lemma Phi_symm (N : ℕ) (s s' c : ℝ) : Phi t w N s s' c = Phi t w N s' s c := by
  have sw : ∀ f : Fin L → Fin L → ℝ, ∑ l, ∑ m, f l m = ∑ l, ∑ m, f m l := fun f => Finset.sum_comm
  unfold Phi
  congr 1
  congr 1
  congr 1
  · congr 1
    rw [sw]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    unfold Pk Qk; rw [mul_comm (t m) (t l)]; ring
  · congr 1; congr 1
    rw [sw]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    unfold Pk; rw [mul_comm (t m) (t l)]; ring
  · congr 1
    rw [sw]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    unfold Pk; rw [mul_comm (t m) (t l)]; ring
  · congr 1
    rw [sw]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    unfold Pk; rw [mul_comm (t m) (t l)]; ring

/-- `Φ_s'c = Φ_sc` on the diagonal. -/
lemma PhiSC_symm (N : ℕ) (r : ℝ) : deriv (fun c => deriv (fun s' => Phi t w N 1 s' c) 1) r = PhiSC t w N r := by
  unfold PhiSC
  congr 1
  funext c
  congr 1
  funext s'
  exact Phi_symm t w N 1 s' c

lemma Phi_mixed (N : ℕ) (d n d' n' r e b : ℝ) :
    deriv (fun ε' => deriv (fun ε => Phi t w N (1 + 2 * ε * d + ε ^ 2 * n) (1 + 2 * ε' * d' + ε' ^ 2 * n')
        (r + ε * e + ε' * e + ε * ε' * b)) 0) 0
      = 4 * d * d' * PhiSS t w N r + 2 * (d + d') * e * PhiSC t w N r + e ^ 2 * PhiCC t w N r
        + b * PhiC t w N r := by
  simp_rw [Phi_sep t w N (1 + _ + _)]
  rw [sep_mixed _ _ _ (sF_smooth t) (sG_smooth t) (sB_smooth t w N)]
  have h' : ∑ i, sF t i 1 * deriv (sG t i) 1 * deriv (sB t w N i) r = PhiSC t w N r := by
    rw [← PhiSC_symm]
    have : (fun c => deriv (fun s' => Phi t w N 1 s' c) 1)
        = fun c => ∑ i, sF t i 1 * deriv (sG t i) 1 * sB t w N i c := by
      funext c
      simp_rw [Phi_sep]
      refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
      exact ((hd1 (sG_smooth t i) 1).const_mul _).mul_const _
    rw [this]
    exact ((HasDerivAt.fun_sum fun i _ => (hd1 (sB_smooth t w N i) r).const_mul _).deriv).symm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h', ← PhiSS_sep, ← PhiSC_sep, ← PhiCC_sep, ← PhiC_sep]
  ring

/-! ### Target 1 -/

/-- **The covariance of the statistics of two slices.** `(X_j, X'_j)` are independent centred normal pairs with
variances `s, s' > 0` and covariance `c`. -/
theorem Phi_formula {s s' c : ℝ} (hs : 0 < s) (_hs' : 0 < s') (hc : c ^ 2 ≤ s * s')
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ)
    (hlaw : ∀ j, μ.map (Z j) = covLaw s s' c) :
    cov[fun ω => doubleSum (quadH t w) (fun j => (Z j ω).1),
        fun ω => doubleSum (quadH t w) (fun j => (Z j ω).2); μ] = Phi t w N s s' c :=
  cov_two_slices t w hs hc hZ hind hlaw hN

/-! ### Slices of a Gaussian batch -/

lemma sq_dot_le {K : ℕ} (u v : Fin K → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using this

lemma map_dots {K : ℕ} {u v : Fin K → ℝ} (hu : 0 < u ⬝ᵥ u) (hv : 0 < v ⬝ᵥ v) :
    (stdPi K).map (fun z => (u ⬝ᵥ z, v ⬝ᵥ z)) = covLaw (u ⬝ᵥ u) (v ⬝ᵥ v) (u ⬝ᵥ v) := by
  set s := u ⬝ᵥ u with hs
  set s' := v ⬝ᵥ v with hs'
  have a0 : √s ≠ 0 := (sqrt_pos.2 hu).ne'
  have a0' : √s' ≠ 0 := (sqrt_pos.2 hv).ne'
  set a := (√s)⁻¹ • u with ha
  set a' := (√s')⁻¹ • v with ha'
  set r := u ⬝ᵥ v / (√s * √s') with hr
  have h1 : a ⬝ᵥ a = 1 := by
    rw [ha, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hu.le, inv_mul_cancel₀ hu.ne']
  have h2 : a' ⬝ᵥ a' = 1 := by
    rw [ha', smul_dotProduct, dotProduct_smul, ← hs', smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have h3 : a ⬝ᵥ a' = r := by
    rw [ha, ha', smul_dotProduct, dotProduct_smul, hr, smul_eq_mul, smul_eq_mul, div_eq_inv_mul, mul_inv,
      mul_assoc]
  have h4 : r ^ 2 ≤ 1 := by
    rw [hr, div_pow, mul_pow, sq_sqrt hu.le, sq_sqrt hv.le, div_le_one (mul_pos hu hv)]
    exact sq_dot_le u v
  have key := map_pair h1 h2 h3 h4
  have e : (fun z : Fin K → ℝ => (u ⬝ᵥ z, v ⬝ᵥ z))
      = (fun p : ℝ × ℝ => (√s * p.1, √s' * p.2)) ∘ fun z => (a ⬝ᵥ z, a' ⬝ᵥ z) := by
    funext z
    simp only [Function.comp, ha, ha', smul_dotProduct, smul_eq_mul]
    rw [mul_inv_cancel_left₀ a0, mul_inv_cancel_left₀ a0']
  have m1 : Measurable fun z : Fin K → ℝ => (a ⬝ᵥ z, a' ⬝ᵥ z) := by unfold dotProduct; fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => (√s * p.1, √s' * p.2) := by fun_prop
  rw [e, ← Measure.map_map m2 m1, key]
  unfold corrLaw covLaw
  rw [Measure.map_map m2 (measurable_corrMap r)]
  congr 1
  funext p
  have c1 : u ⬝ᵥ v / √s = r * √s' := by
    rw [hr]; field_simp
  have c2 : s' - (u ⬝ᵥ v) ^ 2 / s = s' * (1 - r ^ 2) := by
    rw [hr, div_pow, mul_pow, sq_sqrt hu.le, sq_sqrt hv.le]
    field_simp
  simp only [Function.comp]
  rw [c1, c2, sqrt_mul hv.le]
  congr 1
  ring

/-- The statistic of a slice as a function of the batch, moved by `ε` in the direction `u`. -/
noncomputable def Tst {K N : ℕ} (a u : Fin K → ℝ) (ε : ℝ) (z : Fin N → Fin K → ℝ) : ℝ :=
  doubleSum (quadH t w) (fun j => a ⬝ᵥ z j + ε * (u ⬝ᵥ z j))

/-- `∂_1 H`. -/
noncomputable def H1 (x y : ℝ) : ℝ :=
  ∑ l, w l * (-(sin (t l * x) * t l) * (cos (t l * y) - gW (t l)) + cos (t l * x) * t l * sin (t l * y))

/-- The derivative in `ε` of `Tst`. -/
noncomputable def dTst {K N : ℕ} (a u : Fin K → ℝ) (ε : ℝ) (z : Fin N → Fin K → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j, ∑ k,
    (H1 t w (a ⬝ᵥ z j + ε * (u ⬝ᵥ z j)) (a ⬝ᵥ z k + ε * (u ⬝ᵥ z k)) * (u ⬝ᵥ z j)
      + H1 t w (a ⬝ᵥ z k + ε * (u ⬝ᵥ z k)) (a ⬝ᵥ z j + ε * (u ⬝ᵥ z j)) * (u ⬝ᵥ z k))

lemma hasDerivAt_quadH (x y u v ε : ℝ) :
    HasDerivAt (fun ε => quadH t w (x + ε * u) (y + ε * v))
      (H1 t w (x + ε * u) (y + ε * v) * u + H1 t w (y + ε * v) (x + ε * u) * v) ε := by
  unfold quadH H1
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun l _ => ?_
  have hx : HasDerivAt (fun ε => t l * (x + ε * u)) (t l * u) ε := by
    simpa using (((hasDerivAt_id ε).mul_const u).const_add x).const_mul (t l)
  have hy : HasDerivAt (fun ε => t l * (y + ε * v)) (t l * v) ε := by
    simpa using (((hasDerivAt_id ε).mul_const v).const_add y).const_mul (t l)
  refine (((((hx.cos).sub_const (gW (t l))).mul ((hy.cos).sub_const (gW (t l)))).add
    ((hx.sin).mul (hy.sin))).const_mul (w l)).congr_deriv ?_
  ring

lemma hasDerivAt_Tst {K N : ℕ} (a u : Fin K → ℝ) (ε : ℝ) (z : Fin N → Fin K → ℝ) :
    HasDerivAt (fun ε => Tst t w a u ε z) (dTst t w a u ε z) ε := by
  unfold Tst dTst doubleSum
  exact (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => hasDerivAt_quadH t w _ _ _ _ _).const_mul _

lemma H1_bdd : ∃ B, 0 ≤ B ∧ ∀ x y, |H1 t w x y| ≤ B := by
  refine ⟨∑ l, |w l| * (|t l| * (1 + gW (t l)) + |t l|), Finset.sum_nonneg fun l _ => ?_, fun x y => ?_⟩
  · have : 0 < gW (t l) := exp_pos _
    positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul, abs_neg, abs_mul]
    have h : |cos (t l * y) - gW (t l)| ≤ 1 + gW (t l) := by
      have h0 : 0 < gW (t l) := exp_pos _
      have h1 := abs_le.1 (abs_cos_le_one (t l * y))
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) h (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma abs_dTst_le {K N : ℕ} (hN : 0 < N) (a u : Fin K → ℝ) (ε : ℝ) (z : Fin N → Fin K → ℝ) {B : ℝ}
    (hB : ∀ x y, |H1 t w x y| ≤ B) : |dTst t w a u ε z| ≤ 2 * B * ∑ j, |u ⬝ᵥ z j| := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold dTst
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)]
  have h : |∑ j, ∑ k,
      (H1 t w (a ⬝ᵥ z j + ε * (u ⬝ᵥ z j)) (a ⬝ᵥ z k + ε * (u ⬝ᵥ z k)) * (u ⬝ᵥ z j)
        + H1 t w (a ⬝ᵥ z k + ε * (u ⬝ᵥ z k)) (a ⬝ᵥ z j + ε * (u ⬝ᵥ z j)) * (u ⬝ᵥ z k))|
      ≤ ∑ j : Fin N, ∑ k : Fin N, (B * |u ⬝ᵥ z j| + B * |u ⬝ᵥ z k|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul_of_nonneg_right (hB _ _) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp
  ring

lemma memLp_coord {K N : ℕ} (j : Fin N) (i : Fin K) :
    MemLp (fun z : Fin N → Fin K → ℝ => z j i) 2 (Measure.pi fun _ => stdPi K) := by
  have h : MemLp (fun x : ℝ => x) 2 stdN := memLp_id_gaussianReal 2
  have h1 : MemLp (fun y : Fin K → ℝ => y i) 2 (stdPi K) :=
    h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K => stdN) i)
  exact h1.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => stdPi K) j)

lemma memLp_dot {K N : ℕ} (u : Fin K → ℝ) (j : Fin N) :
    MemLp (fun z : Fin N → Fin K → ℝ => u ⬝ᵥ z j) 2 (Measure.pi fun _ => stdPi K) := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => (memLp_coord j i).const_mul _

lemma measurable_Tst {K N : ℕ} (a u : Fin K → ℝ) (ε : ℝ) :
    Measurable (Tst t w (N := N) a u ε) := by
  unfold Tst doubleSum quadH dotProduct; fun_prop

lemma measurable_dTst {K N : ℕ} (a u : Fin K → ℝ) (ε : ℝ) :
    Measurable (dTst t w (N := N) a u ε) := by
  unfold dTst H1 dotProduct; fun_prop

lemma Tst_bdd {K N : ℕ} (a u : Fin K → ℝ) :
    ∃ B, ∀ (ε : ℝ) (z : Fin N → Fin K → ℝ), |Tst t w a u ε z| ≤ B := by
  obtain ⟨B, hB⟩ := quadH_bounded t w
  refine ⟨|1 / (N : ℝ)| * ∑ _j : Fin N, ∑ _k : Fin N, B, fun ε z => ?_⟩
  unfold Tst doubleSum
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hB _ _))

/-! ### Mean of one slice -/

lemma integral_slice_mean {s s' c : ℝ} (hs : 0 < s) (hc : c ^ 2 ≤ s * s')
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ)
    (hlaw : ∀ j, μ.map (Z j) = covLaw s s' c) :
    ∫ ω, doubleSum (quadH t w) (fun j => (Z j ω).1) ∂μ = meanT t w N s := by
  obtain ⟨Bh, hBh⟩ := hp_bdd t w s
  obtain ⟨BH, hBH⟩ := Ht_bdd t w s
  have hm := measurable_hp t w s
  have hM : Measurable fun p : ℝ × ℝ => Ht t w s p.1 p.2 := measurable_Ht t w s
  have ih : ∀ j, Integrable (fun ω => hp t w s (Z j ω).1) μ := fun j =>
    int_of_bdd (hm.comp (hZ j).fst) ⟨Bh, fun _ => hBh _⟩
  have iD : Integrable (fun ω => doubleSum (Ht t w s) (fun j => (Z j ω).1)) μ := by
    have m : ∀ j k : Fin N, Integrable (fun ω => Ht t w s (Z j ω).1 (Z k ω).1) μ := fun j k =>
      int_of_bdd (hM.comp (f := fun ω => ((Z j ω).1, (Z k ω).1)) ((hZ j).fst.prodMk (hZ k).fst))
        ⟨BH, fun _ => hBH _ _⟩
    have h2 : Integrable (fun ω => (1 / (N : ℝ)) * ∑ j, ∑ k, Ht t w s (Z j ω).1 (Z k ω).1) μ :=
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => m j k).const_mul _
    exact h2
  have i1 : Integrable (fun ω => ∑ j, hp t w s (Z j ω).1) μ := integrable_finsetSum _ fun j _ => ih j
  have i2 : Integrable (fun ω => (N : ℝ) * h0 t w s + 2 * ∑ j, hp t w s (Z j ω).1) μ :=
    (integrable_const _).add (i1.const_mul 2)
  simp_rw [doubleSum_split t w s hN]
  rw [integral_add i2 iD, integral_add (integrable_const _) (i1.const_mul 2), integral_const_mul (2 : ℝ),
    integral_finsetSum _ fun j _ => ih j,
    integral_doubleSum hN hZ hind hlaw (measurable_Ht t w s) (Ht_bdd t w s) (Ht_deg_fst t w hs hc)]
  have z1 : ∀ j, ∫ ω, hp t w s (Z j ω).1 ∂μ = 0 := fun j => by
    rw [integral_one hZ hlaw j (f := fun z => hp t w s z.1) (hm.comp measurable_fst), hp_mean_fst t w hs hc]
  have d : ∫ z, Ht t w s z.1 z.1 ∂covLaw s s' c = ∑ l, w l * (1 - q s (t l) ^ 2) := by
    simp_rw [Ht_diag']
    have ic : ∀ l, Integrable (fun z : ℝ × ℝ => w l * (2 * q s (t l)) * cos (t l * z.1)) (covLaw s s' c) :=
      fun l => (int_cos (by fun_prop)).const_mul _
    have is : Integrable (fun z : ℝ × ℝ => ∑ l, w l * (2 * q s (t l)) * cos (t l * z.1)) (covLaw s s' c) :=
      integrable_finsetSum _ fun l _ => ic l
    rw [integral_sub (integrable_const _) is, integral_finsetSum _ fun l _ => ic l]
    simp_rw [integral_const_mul, cos_fst hs hc]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [z1, d, Finset.sum_const_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  unfold h0 meanT
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma hasDerivAt_meanT (N : ℕ) : HasDerivAt (meanT t w N) (quadS2 t w) 1 := by
  unfold meanT quadS2
  refine HasDerivAt.fun_sum fun l _ => ?_
  have hq : HasDerivAt (fun s => q s (t l)) (gW (t l) * (-(t l ^ 2) / 2)) 1 := by
    have h : HasDerivAt (fun s => -(s * t l ^ 2) / 2) (-(t l ^ 2) / 2) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).mul_const (t l ^ 2)).neg).div_const 2
    have := h.exp
    have e : exp (-(1 * t l ^ 2) / 2) = gW (t l) := by rw [gW, one_mul]
    rw [e] at this
    exact this
  have h1 : q 1 (t l) = gW (t l) := by rw [q, gW, one_mul]
  have hu : HasDerivAt (fun s => uu t s l) (gW (t l) * (-(t l ^ 2) / 2)) 1 := hq.sub_const _
  refine ((((hu.pow 2).const_mul (N : ℝ)).add ((hq.pow 2).const_sub 1)).const_mul (w l)).congr_deriv ?_
  simp only [uu, h1, sub_self]
  ring

/-! ### Target 2: the covariance of the derivative statistics -/

section Deriv

variable {K N : ℕ} (hN : 0 < N)

/-- The integrable majorant of the derivative. -/
noncomputable def Gm (B : ℝ) (u : Fin K → ℝ) (z : Fin N → Fin K → ℝ) : ℝ := 2 * B * ∑ j, |u ⬝ᵥ z j|

lemma memLp_Gm (B : ℝ) (u : Fin K → ℝ) : MemLp (Gm (N := N) B u) 2 (Measure.pi fun _ => stdPi K) := by
  have h1 : ∀ j : Fin N, MemLp (fun z : Fin N → Fin K → ℝ => |u ⬝ᵥ z j|) 2 (Measure.pi fun _ => stdPi K) :=
    fun j => (memLp_dot u j).abs
  have h2 : MemLp (fun z : Fin N → Fin K → ℝ => 2 * B * ∑ j, |u ⬝ᵥ z j|) 2 (Measure.pi fun _ => stdPi K) :=
    (memLp_finsetSum _ fun j _ => h1 j).const_mul _
  exact h2

lemma iid_dots {u v : Fin K → ℝ} (hu : 0 < u ⬝ᵥ u) (hv : 0 < v ⬝ᵥ v) :
    (∀ j : Fin N, Measurable fun z : Fin N → Fin K → ℝ => (u ⬝ᵥ z j, v ⬝ᵥ z j)) ∧
      iIndepFun (fun (j : Fin N) (z : Fin N → Fin K → ℝ) => (u ⬝ᵥ z j, v ⬝ᵥ z j)) (Measure.pi fun _ => stdPi K) ∧
      ∀ j : Fin N, (Measure.pi fun _ : Fin N => stdPi K).map (fun z => (u ⬝ᵥ z j, v ⬝ᵥ z j))
        = covLaw (u ⬝ᵥ u) (v ⬝ᵥ v) (u ⬝ᵥ v) := by
  have m : Measurable fun x : Fin K → ℝ => (u ⬝ᵥ x, v ⬝ᵥ x) := by unfold dotProduct; fun_prop
  refine ⟨fun j => m.comp (measurable_pi_apply j), ?_, fun j => ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin N => stdPi K) (X := fun _ x => (u ⬝ᵥ x, v ⬝ᵥ x)) fun _ => m.aemeasurable
  · rw [← map_dots hu hv]
    have h := (measurePreserving_eval (fun _ : Fin N => stdPi K) j).map_eq
    have e : (fun z : Fin N → Fin K → ℝ => (u ⬝ᵥ z j, v ⬝ᵥ z j))
        = (fun x => (u ⬝ᵥ x, v ⬝ᵥ x)) ∘ Function.eval j := rfl
    rw [e, ← Measure.map_map m (measurable_pi_apply j), h]

lemma Tst_zero (a u : Fin K → ℝ) (ε : ℝ) :
    Tst t w (N := N) a u ε = fun z => doubleSum (quadH t w) (fun j => (a + ε • u) ⬝ᵥ z j) := by
  funext z
  unfold Tst
  congr 1
  funext j
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

include hN in
/-- `E[T_a T_a'] = Φ + m(s) m(s')`. -/
lemma integral_Tst_mul (a u a' u' : Fin K → ℝ) (ε ε' : ℝ) (h : 0 < (a + ε • u) ⬝ᵥ (a + ε • u))
    (h' : 0 < (a' + ε' • u') ⬝ᵥ (a' + ε' • u')) :
    ∫ z, Tst t w a u ε z * Tst t w a' u' ε' z ∂(Measure.pi fun _ : Fin N => stdPi K)
      = Phi t w N ((a + ε • u) ⬝ᵥ (a + ε • u)) ((a' + ε' • u') ⬝ᵥ (a' + ε' • u'))
          ((a + ε • u) ⬝ᵥ (a' + ε' • u'))
        + meanT t w N ((a + ε • u) ⬝ᵥ (a + ε • u)) * meanT t w N ((a' + ε' • u') ⬝ᵥ (a' + ε' • u')) := by
  obtain ⟨hZ, hind, hlaw⟩ := iid_dots (N := N) h h'
  have hc := sq_dot_le (a + ε • u) (a' + ε' • u')
  have e1 := integral_slice_mean t w h hc hN hZ hind hlaw
  obtain ⟨hZ', hind', hlaw'⟩ := iid_dots (N := N) h' h
  have hc' := sq_dot_le (a' + ε' • u') (a + ε • u)
  have e2 := integral_slice_mean t w h' hc' hN hZ' hind' hlaw'
  have c := Phi_formula t w h h' hc (N := N) hN hZ hind hlaw
  obtain ⟨B, hB⟩ := Tst_bdd t w (N := N) a u
  obtain ⟨B', hB'⟩ := Tst_bdd t w (N := N) a' u'
  have L1 : MemLp (Tst t w (N := N) a u ε) 2 (Measure.pi fun _ => stdPi K) :=
    memLp_of_bdd (measurable_Tst t w a u ε) ⟨B, hB ε⟩
  have L2 : MemLp (Tst t w (N := N) a' u' ε') 2 (Measure.pi fun _ => stdPi K) :=
    memLp_of_bdd (measurable_Tst t w a' u' ε') ⟨B', hB' ε'⟩
  have s := covariance_eq_sub L1 L2
  rw [Tst_zero, Tst_zero] at s ⊢
  rw [c, e1, e2] at s
  have : ∫ z, doubleSum (quadH t w) (fun j => (a + ε • u) ⬝ᵥ z j) *
        doubleSum (quadH t w) (fun j => (a' + ε' • u') ⬝ᵥ z j) ∂(Measure.pi fun _ : Fin N => stdPi K)
      = Phi t w N ((a + ε • u) ⬝ᵥ (a + ε • u)) ((a' + ε' • u') ⬝ᵥ (a' + ε' • u'))
          ((a + ε • u) ⬝ᵥ (a' + ε' • u'))
        + meanT t w N ((a + ε • u) ⬝ᵥ (a + ε • u)) * meanT t w N ((a' + ε' • u') ⬝ᵥ (a' + ε' • u')) := by
    simp only [Pi.mul_apply] at s
    linarith
  exact this

include hN in
/-- Mixed derivative under the expectation. -/
lemma deriv_deriv_integral (a u a' u' : Fin K → ℝ) :
    deriv (fun ε' => deriv (fun ε => ∫ z, Tst t w a u ε z * Tst t w a' u' ε' z
        ∂(Measure.pi fun _ : Fin N => stdPi K)) 0) 0
      = ∫ z, dTst t w a u 0 z * dTst t w a' u' 0 z ∂(Measure.pi fun _ : Fin N => stdPi K) := by
  obtain ⟨B, hB0, hB⟩ := H1_bdd t w
  obtain ⟨C, hC⟩ := Tst_bdd t w (N := N) a u
  obtain ⟨C', hC'⟩ := Tst_bdd t w (N := N) a' u'
  set μ := Measure.pi fun _ : Fin N => stdPi K with hμ
  have iG : Integrable (Gm (N := N) B u) μ := (memLp_Gm B u).integrable one_le_two
  have hd : ∀ (ε : ℝ) z, |dTst t w a u ε z| ≤ Gm B u z := fun ε z => abs_dTst_le t w hN a u ε z hB
  have hd' : ∀ (ε : ℝ) z, |dTst t w a' u' ε z| ≤ Gm B u' z := fun ε z => abs_dTst_le t w hN a' u' ε z hB
  have inner : ∀ ε' : ℝ, deriv (fun ε => ∫ z, Tst t w a u ε z * Tst t w a' u' ε' z ∂μ) 0
      = ∫ z, dTst t w a u 0 z * Tst t w a' u' ε' z ∂μ := by
    intro ε'
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F' := fun ε z => dTst t w a u ε z * Tst t w a' u' ε' z)
      (bound := fun z => Gm B u z * C') Filter.univ_mem
      (Filter.Eventually.of_forall fun ε =>
        ((measurable_Tst t w a u ε).mul (measurable_Tst t w a' u' ε')).aestronglyMeasurable)
      ?_ ((measurable_dTst t w a u 0).mul (measurable_Tst t w a' u' ε')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ε _ => ?_) (iG.mul_const _)
      (Filter.Eventually.of_forall fun z ε _ => ?_)).2.deriv
    · exact int_of_bdd ((measurable_Tst t w a u 0).mul (measurable_Tst t w a' u' ε')) ⟨C * C', fun z => by
        simp only [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hC _ _) (hC' _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0 z))⟩
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hd _ _) (hC' _ _) (abs_nonneg _) ((abs_nonneg _).trans (hd ε z))
    · exact (hasDerivAt_Tst t w a u ε z).mul_const _
  simp_rw [inner]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F' := fun ε' z => dTst t w a u 0 z * dTst t w a' u' ε' z)
    (bound := fun z => Gm B u z * Gm B u' z) Filter.univ_mem
    (Filter.Eventually.of_forall fun ε' =>
      ((measurable_dTst t w a u 0).mul (measurable_Tst t w a' u' ε')).aestronglyMeasurable)
    ?_ ((measurable_dTst t w a u 0).mul (measurable_dTst t w a' u' 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ε _ => ?_) ((memLp_Gm B u).integrable_mul (memLp_Gm B u'))
    (Filter.Eventually.of_forall fun z ε _ => ?_)).2.deriv
  · refine (iG.mul_const C').mono' ((measurable_dTst t w a u 0).mul (measurable_Tst t w a' u' 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hd _ _) (hC' _ _) (abs_nonneg _) ((abs_nonneg _).trans (hd 0 z))
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hd _ _) (hd' _ _) (abs_nonneg _) ((abs_nonneg _).trans (hd 0 z))
  · exact (hasDerivAt_Tst t w a' u' ε z).const_mul _

include hN in
/-- `E[∂T_a] = m'(1) · 2 a·u`. -/
lemma integral_dTst (a u : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) :
    ∫ z, dTst t w a u 0 z ∂(Measure.pi fun _ : Fin N => stdPi K) = quadS2 t w * (2 * (a ⬝ᵥ u)) := by
  obtain ⟨B, hB0, hB⟩ := H1_bdd t w
  obtain ⟨C, hC⟩ := Tst_bdd t w (N := N) a u
  set μ := Measure.pi fun _ : Fin N => stdPi K with hμ
  have s_eq : ∀ ε : ℝ, (a + ε • u) ⬝ᵥ (a + ε • u) = 1 + 2 * ε * (a ⬝ᵥ u) + ε ^ 2 * (u ⬝ᵥ u) := fun ε => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha,
      dotProduct_comm u a]
    ring
  have pos : ∀ᶠ ε : ℝ in nhds 0, 0 < (a + ε • u) ⬝ᵥ (a + ε • u) := by
    simp_rw [s_eq]
    have hc : ContinuousAt (fun ε : ℝ => 1 + 2 * ε * (a ⬝ᵥ u) + ε ^ 2 * (u ⬝ᵥ u)) 0 := by fun_prop
    exact hc.eventually_const_lt (by norm_num)
  have e1 : (fun ε => ∫ z, Tst t w a u ε z ∂μ) =ᶠ[nhds 0]
      fun ε => meanT t w N (1 + 2 * ε * (a ⬝ᵥ u) + ε ^ 2 * (u ⬝ᵥ u)) := by
    filter_upwards [pos] with ε h
    obtain ⟨hZ, hind, hlaw⟩ := iid_dots (N := N) h h
    have := integral_slice_mean t w h (sq_dot_le _ _) hN hZ hind hlaw
    rw [Tst_zero, ← s_eq]
    exact this
  have d1 : HasDerivAt (fun ε => ∫ z, Tst t w a u ε z ∂μ) (∫ z, dTst t w a u 0 z ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F' := fun ε z => dTst t w a u ε z) (bound := Gm B u) Filter.univ_mem
      (Filter.Eventually.of_forall fun ε => (measurable_Tst t w a u ε).aestronglyMeasurable)
      (int_of_bdd (measurable_Tst t w a u 0) ⟨C, hC 0⟩)
      (measurable_dTst t w a u 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ε _ => abs_dTst_le t w hN a u ε z hB)
      ((memLp_Gm B u).integrable one_le_two)
      (Filter.Eventually.of_forall fun z ε _ => hasDerivAt_Tst t w a u ε z)).2
  have d2 : HasDerivAt (fun ε : ℝ => meanT t w N (1 + 2 * ε * (a ⬝ᵥ u) + ε ^ 2 * (u ⬝ᵥ u)))
      (quadS2 t w * (2 * (a ⬝ᵥ u))) 0 := by
    have hp : HasDerivAt (fun ε : ℝ => 1 + 2 * ε * (a ⬝ᵥ u) + ε ^ 2 * (u ⬝ᵥ u)) (2 * (a ⬝ᵥ u)) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (a ⬝ᵥ u)).const_add 1).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (u ⬝ᵥ u))
      refine h.congr_deriv ?_
      simp
    have h0 : (1 : ℝ) + 2 * 0 * (a ⬝ᵥ u) + 0 ^ 2 * (u ⬝ᵥ u) = 1 := by ring
    have hm := hasDerivAt_meanT t w N
    rw [← h0] at hm
    exact hm.comp (0 : ℝ) hp
  rw [← d1.deriv, e1.deriv_eq, d2.deriv]

/-- The chain rule expression of the mixed derivative, for directions `a, a'` and the shape `Δ`. -/
noncomputable def mixD (N : ℕ) (Δ : Matrix (Fin K) (Fin K) ℝ) (a a' : Fin K → ℝ) : ℝ :=
  4 * (a ⬝ᵥ Δ *ᵥ a) * (a' ⬝ᵥ Δ *ᵥ a') * PhiSS t w N (a ⬝ᵥ a')
    + 2 * ((a ⬝ᵥ Δ *ᵥ a) + (a' ⬝ᵥ Δ *ᵥ a')) * (a ⬝ᵥ Δ *ᵥ a') * PhiSC t w N (a ⬝ᵥ a')
    + (a ⬝ᵥ Δ *ᵥ a') ^ 2 * PhiCC t w N (a ⬝ᵥ a')
    + ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a')) * PhiC t w N (a ⬝ᵥ a')

lemma symm_dot {Δ : Matrix (Fin K) (Fin K) ℝ} (hΔ : Δ.IsSymm) (x y : Fin K → ℝ) :
    (Δ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Δ *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hΔ.eq]

include hN in
/-- `E[∂T_a ∂T_a'] = ∂∂Φ + (m'(1))^2 · 4 d d'`. -/
lemma integral_dTst_mul (a a' : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1)
    {Δ : Matrix (Fin K) (Fin K) ℝ} (hΔ : Δ.IsSymm) :
    ∫ z, dTst t w a (Δ *ᵥ a) 0 z * dTst t w a' (Δ *ᵥ a') 0 z ∂(Measure.pi fun _ : Fin N => stdPi K)
      = mixD t w N Δ a a'
        + (quadS2 t w * (2 * (a ⬝ᵥ Δ *ᵥ a))) * (quadS2 t w * (2 * (a' ⬝ᵥ Δ *ᵥ a'))) := by
  set d := a ⬝ᵥ Δ *ᵥ a with hd
  set d' := a' ⬝ᵥ Δ *ᵥ a' with hd'
  set e := a ⬝ᵥ Δ *ᵥ a' with he
  set r := a ⬝ᵥ a' with hr
  set n := (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) with hn
  set n' := (Δ *ᵥ a') ⬝ᵥ (Δ *ᵥ a') with hn'
  set b := (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a') with hb
  have s_eq : ∀ ε : ℝ, (a + ε • (Δ *ᵥ a)) ⬝ᵥ (a + ε • (Δ *ᵥ a)) = 1 + 2 * ε * d + ε ^ 2 * n := fun ε => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha,
      dotProduct_comm (Δ *ᵥ a) a, ← hd, ← hn]
    ring
  have s_eq' : ∀ ε : ℝ, (a' + ε • (Δ *ᵥ a')) ⬝ᵥ (a' + ε • (Δ *ᵥ a')) = 1 + 2 * ε * d' + ε ^ 2 * n' := fun ε => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha',
      dotProduct_comm (Δ *ᵥ a') a', ← hd', ← hn']
    ring
  have c_eq : ∀ ε ε' : ℝ, (a + ε • (Δ *ᵥ a)) ⬝ᵥ (a' + ε' • (Δ *ᵥ a')) = r + ε * e + ε' * e + ε * ε' * b :=
    fun ε ε' => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      symm_dot hΔ a a', ← hr, ← he, ← hb]
    ring
  have pos : ∀ (d n : ℝ), ∀ᶠ ε : ℝ in nhds 0, 0 < 1 + 2 * ε * d + ε ^ 2 * n := fun d n => by
    have hc : ContinuousAt (fun ε : ℝ => 1 + 2 * ε * d + ε ^ 2 * n) 0 := by fun_prop
    exact hc.eventually_const_lt (by norm_num)
  set F := fun ε ε' : ℝ => Phi t w N (1 + 2 * ε * d + ε ^ 2 * n) (1 + 2 * ε' * d' + ε' ^ 2 * n')
    (r + ε * e + ε' * e + ε * ε' * b) with hF
  set m1 := fun ε : ℝ => meanT t w N (1 + 2 * ε * d + ε ^ 2 * n) with hm1
  set m2 := fun ε : ℝ => meanT t w N (1 + 2 * ε * d' + ε ^ 2 * n') with hm2
  have md : ∀ (d n : ℝ), HasDerivAt (fun ε : ℝ => meanT t w N (1 + 2 * ε * d + ε ^ 2 * n))
      (quadS2 t w * (2 * d)) 0 := fun d n => by
    have hp : HasDerivAt (fun ε : ℝ => 1 + 2 * ε * d + ε ^ 2 * n) (2 * d) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const d).const_add 1).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const n)
      refine h.congr_deriv ?_
      simp
    have h0 : (1 : ℝ) + 2 * 0 * d + 0 ^ 2 * n = 1 := by ring
    have hm := hasDerivAt_meanT t w N
    rw [← h0] at hm
    exact hm.comp (0 : ℝ) hp
  have Fd : ∀ ε' : ℝ, Differentiable ℝ fun ε => F ε ε' := fun ε' => by
    simp only [hF, Phi_sep, sep]
    refine Differentiable.fun_sum fun i _ => ?_
    have h1 := (sF_smooth t i).differentiable two_ne_zero
    have h3 := (sB_smooth t w N i).differentiable two_ne_zero
    fun_prop
  have Fd' : Differentiable ℝ fun ε' => deriv (fun ε => F ε ε') 0 := by
    have key : ∀ ε' : ℝ, deriv (fun ε => F ε ε') 0
        = ∑ i, (deriv (sF t i) 1 * (2 * d) * sG t i (1 + 2 * ε' * d' + ε' ^ 2 * n') * sB t w N i (r + ε' * e)
          + sF t i 1 * sG t i (1 + 2 * ε' * d' + ε' ^ 2 * n')
              * (deriv (sB t w N i) (r + ε' * e) * (e + ε' * b))) := by
      intro ε'
      simp only [hF, Phi_sep, sep]
      refine (HasDerivAt.fun_sum fun i _ => ?_).deriv
      have hp : HasDerivAt (fun ε : ℝ => 1 + 2 * ε * d + ε ^ 2 * n) (2 * d) 0 := by
        have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const d).const_add 1).add
          ((hasDerivAt_pow 2 (0 : ℝ)).mul_const n)
        refine h.congr_deriv ?_
        simp
      have h0 : (1 : ℝ) + 2 * 0 * d + 0 ^ 2 * n = 1 := by ring
      have h1 := hd1 (sF_smooth t i) 1
      rw [← h0] at h1
      have h1' := h1.comp (0 : ℝ) hp
      rw [h0] at h1'
      have h2 : HasDerivAt (fun ε : ℝ => r + ε * e + ε' * e + ε * ε' * b) (e + ε' * b) 0 := by
        have h := ((((hasDerivAt_id (0 : ℝ)).mul_const e).const_add r).add_const (ε' * e)).add
          (((hasDerivAt_id (0 : ℝ)).mul_const ε').mul_const b)
        refine h.congr_deriv ?_
        ring
      have h4 : r + 0 * e + ε' * e + 0 * ε' * b = r + ε' * e := by ring
      have h3 := hd1 (sB_smooth t w N i) (r + ε' * e)
      rw [← h4] at h3
      have h3' := h3.comp (0 : ℝ) h2
      rw [h4] at h3'
      refine ((h1'.mul_const _).mul h3').congr_deriv ?_
      simp only [Function.comp_apply, h0, h4]
    simp_rw [key]
    refine Differentiable.fun_sum fun i _ => ?_
    have h2 := (sG_smooth t i).differentiable two_ne_zero
    have h3 := (sB_smooth t w N i).differentiable two_ne_zero
    have h4 : Differentiable ℝ (deriv (sB t w N i)) :=
      ((sB_smooth t w N i).deriv' (n := 1)).differentiable one_ne_zero
    fun_prop
  have md1 : Differentiable ℝ m1 := by
    simp only [hm1]; unfold meanT uu q; fun_prop
  have md2 : Differentiable ℝ m2 := by
    simp only [hm2]; unfold meanT uu q; fun_prop
  have eqI : ∀ᶠ ε' in nhds (0 : ℝ), ∀ᶠ ε in nhds (0 : ℝ),
      ∫ z, Tst t w a (Δ *ᵥ a) ε z * Tst t w a' (Δ *ᵥ a') ε' z ∂(Measure.pi fun _ : Fin N => stdPi K)
        = F ε ε' + m1 ε * m2 ε' := by
    filter_upwards [pos d' n'] with ε' h'
    filter_upwards [pos d n] with ε h
    rw [integral_Tst_mul t w hN _ _ _ _ _ _ (by rw [s_eq]; exact h) (by rw [s_eq']; exact h'),
      s_eq, s_eq', c_eq]
  have eqD : (fun ε' => deriv (fun ε => ∫ z, Tst t w a (Δ *ᵥ a) ε z * Tst t w a' (Δ *ᵥ a') ε' z
        ∂(Measure.pi fun _ : Fin N => stdPi K)) 0)
      =ᶠ[nhds 0] fun ε' => deriv (fun ε => F ε ε') 0 + quadS2 t w * (2 * d) * m2 ε' := by
    filter_upwards [eqI] with ε' h
    have h' : (fun ε => ∫ z, Tst t w a (Δ *ᵥ a) ε z * Tst t w a' (Δ *ᵥ a') ε' z
        ∂(Measure.pi fun _ : Fin N => stdPi K)) =ᶠ[nhds 0] fun ε => F ε ε' + m1 ε * m2 ε' := h
    rw [h'.deriv_eq]
    exact ((Fd ε' 0).hasDerivAt.add ((md d n).mul_const _)).deriv
  rw [← deriv_deriv_integral t w hN, eqD.deriv_eq,
    ((Fd' 0).hasDerivAt.fun_add ((md d' n').const_mul (quadS2 t w * (2 * d)))).deriv]
  congr 1
  exact Phi_mixed t w N d n d' n' r e b

include hN in
/-- **The covariance of the derivative statistics of two slices** is the mixed derivative of
`Φ(s(ε), s'(ε'), c(ε,ε'))`, and the chain rule gives `4dd'Φ_ss' + 2(d+d')eΦ_sc + e^2Φ_cc + bΦ_c`. -/
theorem deriv_cov (a a' : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1)
    {Δ : Matrix (Fin K) (Fin K) ℝ} (hΔ : Δ.IsSymm) :
    cov[fun z => deriv (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a ⬝ᵥ (1 + ε • Δ) *ᵥ z j)) 0,
        fun z => deriv (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a' ⬝ᵥ (1 + ε • Δ) *ᵥ z j)) 0;
        Measure.pi fun _ : Fin N => stdPi K]
      = deriv (fun ε' => deriv (fun ε => Phi t w N
            (1 + 2 * ε * (a ⬝ᵥ Δ *ᵥ a) + ε ^ 2 * ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a)))
            (1 + 2 * ε' * (a' ⬝ᵥ Δ *ᵥ a') + ε' ^ 2 * ((Δ *ᵥ a') ⬝ᵥ (Δ *ᵥ a')))
            (a ⬝ᵥ a' + ε * (a ⬝ᵥ Δ *ᵥ a') + ε' * (a ⬝ᵥ Δ *ᵥ a') + ε * ε' * ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a')))) 0) 0 ∧
      cov[fun z => deriv (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a ⬝ᵥ (1 + ε • Δ) *ᵥ z j)) 0,
        fun z => deriv (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a' ⬝ᵥ (1 + ε • Δ) *ᵥ z j)) 0;
        Measure.pi fun _ : Fin N => stdPi K] = mixD t w N Δ a a' := by
  have e : ∀ a : Fin K → ℝ, (fun z : Fin N → Fin K → ℝ =>
      deriv (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a ⬝ᵥ (1 + ε • Δ) *ᵥ z j)) 0)
      = dTst t w a (Δ *ᵥ a) 0 := fun a => by
    funext z
    have : (fun ε : ℝ => doubleSum (quadH t w) (fun j : Fin N => a ⬝ᵥ (1 + ε • Δ) *ᵥ z j))
        = fun ε => Tst t w a (Δ *ᵥ a) ε z := by
      funext ε
      unfold Tst
      congr 1
      funext j
      rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        symm_dot hΔ]
    rw [this]
    exact (hasDerivAt_Tst t w _ _ _ _).deriv
  have L2 : ∀ a : Fin K → ℝ, MemLp (dTst t w (N := N) a (Δ *ᵥ a) 0) 2 (Measure.pi fun _ => stdPi K) := fun a => by
    obtain ⟨B, hB0, hB⟩ := H1_bdd t w
    refine MemLp.mono' (g := Gm B (Δ *ᵥ a)) (memLp_Gm B _) (measurable_dTst t w _ _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    exact abs_dTst_le t w hN _ _ _ _ hB
  have c : cov[dTst t w a (Δ *ᵥ a) 0, dTst t w a' (Δ *ᵥ a') 0; Measure.pi fun _ : Fin N => stdPi K]
      = mixD t w N Δ a a' := by
    rw [covariance_eq_sub (L2 a) (L2 a')]
    simp only [Pi.mul_apply]
    rw [integral_dTst_mul t w hN a a' ha ha' hΔ, integral_dTst t w hN a _ ha, integral_dTst t w hN a' _ ha']
    ring
  rw [e a, e a']
  exact ⟨c.trans (Phi_mixed t w N _ _ _ _ _ _ _).symm, c⟩

end Deriv

/-! ### Target 3: averages over the sphere -/

section Sphere

variable {K : ℕ}

/-- Reflection in the hyperplane orthogonal to the unit vector `v`. -/
noncomputable def refl (v : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ := 1 - (2 : ℝ) • vecMulVec v v

lemma refl_apply (v x : Fin K → ℝ) : refl v *ᵥ x = x - (2 * (v ⬝ᵥ x)) • v := by
  unfold refl
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  funext i
  simp
  ring

lemma refl_symm (v : Fin K → ℝ) : (refl v).IsSymm := by
  unfold refl Matrix.IsSymm
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

lemma refl_orth (v : Fin K → ℝ) (hv : v ⬝ᵥ v = 1) : refl v * (refl v)ᵀ = 1 := by
  rw [(refl_symm v).eq]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, one_mulVec, refl_apply, refl_apply, dotProduct_sub, dotProduct_smul, hv, smul_eq_mul]
  funext j
  simp
  ring

lemma refl_dot (v x y : Fin K → ℝ) (hv : v ⬝ᵥ v = 1) : (refl v *ᵥ x) ⬝ᵥ (refl v *ᵥ y) = x ⬝ᵥ y := by
  simp only [refl_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv,
    dotProduct_comm x v]
  ring

lemma integral_refl (v : Fin K → ℝ) (hv : v ⬝ᵥ v = 1) (g : (Fin K → ℝ) → ℝ) (hg : Measurable g) :
    ∫ x, g (refl v *ᵥ x) ∂uniformSphere K = ∫ x, g x ∂uniformSphere K := by
  have h := uniform_map_orthogonal (refl v) (refl_orth v hv)
  have m := measurable_mulVec' (refl v)
  conv_rhs => rw [← h]
  rw [integral_map m.aemeasurable hg.aestronglyMeasurable]

lemma prob_uniform (hK : 0 < K) : IsProbabilityMeasure (uniformSphere K) := by
  unfold uniformSphere
  exact (Measure.isProbabilityMeasure_map_iff measurable_normalise.aemeasurable).2 inferInstance

/-- The unit vector along `x`. -/
lemma unit_of {x : Fin K → ℝ} (hx : 0 < x ⬝ᵥ x) : ((√(x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((√(x ⬝ᵥ x))⁻¹ • x) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma dot_self_nonneg' (x : Fin K → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

variable (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ r, |f r| ≤ C)

include hf hC in
lemma int_f [NeZero K] (a : Fin K → ℝ) (g : (Fin K → ℝ) → ℝ) (hg : Measurable g) (D : ℝ)
    (hD : ∀ᵐ x ∂uniformSphere K, |g x| ≤ D) : Integrable (fun x => g x * f (a ⬝ᵥ x)) (uniformSphere K) := by
  have := prob_uniform (K := K) (Nat.pos_of_neZero K)
  have m : Measurable fun x : Fin K → ℝ => f (a ⬝ᵥ x) := hf.comp (by unfold dotProduct; fun_prop)
  refine (integrable_const (D * C)).mono' (hg.mul m).aestronglyMeasurable ?_
  filter_upwards [hD] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx (hC _) (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma coord_bdd (hK : 0 < K) (x : Fin K → ℝ) : ∀ᵐ a ∂uniformSphere K, |x ⬝ᵥ a| ≤ √(x ⬝ᵥ x) := by
  filter_upwards [uniform_unit hK] with a ha
  refine Real.abs_le_sqrt ?_
  have := sq_dot_le x a
  rwa [ha, mul_one] at this

/-- `E[g(a') f(a·a')]` is unchanged by a reflection that fixes `a`. -/
lemma refl_inv (a v : Fin K → ℝ) (hv : v ⬝ᵥ v = 1) (hva : v ⬝ᵥ a = 0) (g : (Fin K → ℝ) → ℝ)
    (hg : Measurable g) (hf : Measurable f) :
    ∫ x, g (refl v *ᵥ x) * f (a ⬝ᵥ x) ∂uniformSphere K = ∫ x, g x * f (a ⬝ᵥ x) ∂uniformSphere K := by
  have ra : refl v *ᵥ a = a := by rw [refl_apply, hva]; simp
  have e : ∀ x, a ⬝ᵥ (refl v *ᵥ x) = a ⬝ᵥ x := fun x => by
    conv_lhs => rw [← ra]
    exact refl_dot v a x hv
  have m : Measurable fun x : Fin K → ℝ => g x * f (a ⬝ᵥ x) :=
    hg.mul (hf.comp (by unfold dotProduct; fun_prop))
  have := integral_refl v hv _ m
  simpa only [e] using this

include hf in
/-- `E[f(a·a')]` does not depend on the unit vector `a`. -/
lemma mean_const (a a0 : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) (ha0 : a0 ⬝ᵥ a0 = 1) :
    ∫ x, f (a ⬝ᵥ x) ∂uniformSphere K = ∫ x, f (a0 ⬝ᵥ x) ∂uniformSphere K := by
  by_cases h : a = a0
  · rw [h]
  have pos : 0 < (a - a0) ⬝ᵥ (a - a0) :=
    lt_of_le_of_ne (dot_self_nonneg' _) fun h0 => h (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0.symm))
  set v := (√((a - a0) ⬝ᵥ (a - a0)))⁻¹ • (a - a0) with hv
  have v1 : v ⬝ᵥ v = 1 := unit_of pos
  have ra : refl v *ᵥ a = a0 := by
    rw [refl_apply, hv, smul_dotProduct, smul_eq_mul, smul_smul]
    have e : (a - a0) ⬝ᵥ (a - a0) = 2 * ((a - a0) ⬝ᵥ a) := by
      simp only [sub_dotProduct, dotProduct_sub, ha, ha0, dotProduct_comm a0 a]; ring
    have k : 2 * ((√((a - a0) ⬝ᵥ (a - a0)))⁻¹ * ((a - a0) ⬝ᵥ a)) * (√((a - a0) ⬝ᵥ (a - a0)))⁻¹ = 1 := by
      have : (√((a - a0) ⬝ᵥ (a - a0)))⁻¹ * (√((a - a0) ⬝ᵥ (a - a0)))⁻¹ = ((a - a0) ⬝ᵥ (a - a0))⁻¹ := by
        rw [← mul_inv, mul_self_sqrt pos.le]
      calc _ = (2 * ((a - a0) ⬝ᵥ a)) * ((√((a - a0) ⬝ᵥ (a - a0)))⁻¹ * (√((a - a0) ⬝ᵥ (a - a0)))⁻¹) := by ring
        _ = 1 := by rw [this, ← e, mul_inv_cancel₀ pos.ne']
    rw [k, one_smul]; abel
  have m : Measurable fun x : Fin K → ℝ => f (a0 ⬝ᵥ x) := hf.comp (by unfold dotProduct; fun_prop)
  have e : ∀ x, a0 ⬝ᵥ (refl v *ᵥ x) = a ⬝ᵥ x := fun x => by
    conv_lhs => rw [← ra]
    exact refl_dot v a x v1
  have := integral_refl v v1 _ m
  simpa only [e] using this

/-- `E f(r)` over two independent uniform directions. -/
noncomputable def Er (K : ℕ) (f : ℝ → ℝ) : ℝ := ∫ a, ∫ a', f (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K

include hf in
lemma inner_eq_Er (hK : 0 < K) (a : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) :
    ∫ x, f (a ⬝ᵥ x) ∂uniformSphere K = Er K f := by
  have := prob_uniform hK
  have h : ∀ᵐ b ∂uniformSphere K, ∫ x, f (b ⬝ᵥ x) ∂uniformSphere K = ∫ x, f (a ⬝ᵥ x) ∂uniformSphere K := by
    filter_upwards [uniform_unit hK] with b hb
    exact mean_const f hf b a hb ha
  unfold Er
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

include hf hC in
/-- `E[(x·a') f(a·a') | a] = (x·a) E[r f]`. -/
lemma first_moment (hK : 0 < K) (a x : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) :
    ∫ y, (x ⬝ᵥ y) * f (a ⬝ᵥ y) ∂uniformSphere K = (x ⬝ᵥ a) * Er K (fun r => r * f r) := by
  have : NeZero K := ⟨hK.ne'⟩
  have mdot : ∀ z : Fin K → ℝ, Measurable fun y : Fin K → ℝ => z ⬝ᵥ y := fun z => by unfold dotProduct; fun_prop
  have I : ∀ z : Fin K → ℝ, Integrable (fun y => (z ⬝ᵥ y) * f (a ⬝ᵥ y)) (uniformSphere K) := fun z =>
    int_f f hf C hC a _ (mdot z) _ (coord_bdd hK z)
  set p := x - (x ⬝ᵥ a) • a with hp
  have pa : p ⬝ᵥ a = 0 := by rw [hp, sub_dotProduct, smul_dotProduct, ha]; simp
  have zero : ∫ y, (p ⬝ᵥ y) * f (a ⬝ᵥ y) ∂uniformSphere K = 0 := by
    by_cases h0 : p = 0
    · simp [h0]
    have pos : 0 < p ⬝ᵥ p :=
      lt_of_le_of_ne (dot_self_nonneg' _) fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
    set v := (√(p ⬝ᵥ p))⁻¹ • p with hv
    have v1 : v ⬝ᵥ v = 1 := unit_of pos
    have va : v ⬝ᵥ a = 0 := by rw [hv, smul_dotProduct, pa, smul_zero]
    have pr : refl v *ᵥ p = -p := by
      rw [refl_apply, hv, smul_dotProduct, smul_eq_mul, smul_smul]
      have k : 2 * ((√(p ⬝ᵥ p))⁻¹ * (p ⬝ᵥ p)) * (√(p ⬝ᵥ p))⁻¹ = 2 := by
        have : (√(p ⬝ᵥ p))⁻¹ * (√(p ⬝ᵥ p))⁻¹ = (p ⬝ᵥ p)⁻¹ := by rw [← mul_inv, mul_self_sqrt pos.le]
        calc _ = (2 * (p ⬝ᵥ p)) * ((√(p ⬝ᵥ p))⁻¹ * (√(p ⬝ᵥ p))⁻¹) := by ring
          _ = 2 := by rw [this]; field_simp
      rw [k, two_smul]; abel
    have h := refl_inv f a v v1 va (fun y => p ⬝ᵥ y) (mdot p) hf
    have e : ∀ y, p ⬝ᵥ (refl v *ᵥ y) = -(p ⬝ᵥ y) := fun y => by
      rw [← symm_dot (refl_symm v), pr, neg_dotProduct]
    simp only [e, neg_mul, integral_neg] at h
    linarith
  have e : ∀ y, (x ⬝ᵥ y) * f (a ⬝ᵥ y) = (p ⬝ᵥ y) * f (a ⬝ᵥ y) + (x ⬝ᵥ a) * ((a ⬝ᵥ y) * f (a ⬝ᵥ y)) := fun y => by
    rw [hp, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_add (I p) ((I a).const_mul _), zero, zero_add, integral_const_mul,
    inner_eq_Er (fun r => r * f r) (measurable_id.mul hf) hK a ha]

/-- The bilinear form `E[(x·a')(y·a') f(a·a')]`. -/
noncomputable def Bf (a x y : Fin K → ℝ) : ℝ := ∫ z, (x ⬝ᵥ z) * (y ⬝ᵥ z) * f (a ⬝ᵥ z) ∂uniformSphere K

include hf hC in
lemma int_B (hK : 0 < K) (a x y : Fin K → ℝ) :
    Integrable (fun z => (x ⬝ᵥ z) * (y ⬝ᵥ z) * f (a ⬝ᵥ z)) (uniformSphere K) := by
  have : NeZero K := ⟨hK.ne'⟩
  refine int_f f hf C hC a _ (by unfold dotProduct; fun_prop) (√(x ⬝ᵥ x) * √(y ⬝ᵥ y)) ?_
  filter_upwards [coord_bdd hK x, coord_bdd hK y] with z h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (sqrt_nonneg _)

lemma Bf_comm (a x y : Fin K → ℝ) : Bf f a x y = Bf f a y x := by
  unfold Bf
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)

include hf hC in
lemma Bf_add (hK : 0 < K) (a x x' y : Fin K → ℝ) (c c' : ℝ) :
    Bf f a (c • x + c' • x') y = c * Bf f a x y + c' * Bf f a x' y := by
  unfold Bf
  have e : ∀ z, ((c • x + c' • x') ⬝ᵥ z) * (y ⬝ᵥ z) * f (a ⬝ᵥ z)
      = c * ((x ⬝ᵥ z) * (y ⬝ᵥ z) * f (a ⬝ᵥ z)) + c' * ((x' ⬝ᵥ z) * (y ⬝ᵥ z) * f (a ⬝ᵥ z)) := fun z => by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_add ((int_B f hf C hC hK a x y).const_mul _) ((int_B f hf C hC hK a x' y).const_mul _),
    integral_const_mul, integral_const_mul]

include hf in
lemma Bf_refl (a v x y : Fin K → ℝ) (hv : v ⬝ᵥ v = 1) (hva : v ⬝ᵥ a = 0) :
    Bf f a (refl v *ᵥ x) (refl v *ᵥ y) = Bf f a x y := by
  unfold Bf
  simp_rw [symm_dot (refl_symm v)]
  exact refl_inv f a v hv hva (fun z => (x ⬝ᵥ z) * (y ⬝ᵥ z)) (by unfold dotProduct; fun_prop) hf

include hf hC in
/-- `E[a' a'^T f(a·a') | a] = α (I - a a^T) + μ a a^T`. -/
lemma second_moment (hK : 2 ≤ K) (a : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) :
    ∃ α : ℝ, ∀ x y : Fin K → ℝ, Bf f a x y
      = α * (x ⬝ᵥ y - (x ⬝ᵥ a) * (y ⬝ᵥ a)) + (x ⬝ᵥ a) * (y ⬝ᵥ a) * Bf f a a a := by
  have hK0 : 0 < K := by omega
  -- a form that is invariant under the reflections fixing `a` vanishes between orthogonal directions
  have refl_self : ∀ v : Fin K → ℝ, v ⬝ᵥ v = 1 → refl v *ᵥ v = (-1 : ℝ) • v + (0 : ℝ) • v := fun v hv => by
    rw [refl_apply, hv]; funext i; simp; ring
  have refl_fix : ∀ v x : Fin K → ℝ, v ⬝ᵥ x = 0 → refl v *ᵥ x = x := fun v x h => by
    rw [refl_apply, h]; simp
  have ortho : ∀ v x : Fin K → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ a = 0 → v ⬝ᵥ x = 0 → Bf f a v x = 0 := by
    intro v x hv hva hvx
    have h := Bf_refl f hf a v v x hv hva
    rw [refl_fix v x hvx, refl_self v hv, Bf_add f hf C hC hK0] at h
    linarith
  have normal : ∀ p : Fin K → ℝ, p ≠ 0 → ∃ (c : ℝ) (v : Fin K → ℝ), v ⬝ᵥ v = 1 ∧ p = c • v ∧ v = c⁻¹ • p ∧ 0 < c :=
    fun p hp => by
    have pos : 0 < p ⬝ᵥ p :=
      lt_of_le_of_ne (dot_self_nonneg' _) fun h => hp (dotProduct_self_eq_zero.1 h.symm)
    refine ⟨√(p ⬝ᵥ p), (√(p ⬝ᵥ p))⁻¹ • p, unit_of pos, ?_, rfl, sqrt_pos.2 pos⟩
    rw [smul_smul, mul_inv_cancel₀ (sqrt_pos.2 pos).ne', one_smul]
  have smulL : ∀ (c : ℝ) (x y : Fin K → ℝ), Bf f a (c • x) y = c * Bf f a x y := fun c x y => by
    have := Bf_add f hf C hC hK0 a x x y c 0
    simpa using this
  -- a unit vector orthogonal to `a`
  obtain ⟨v0, v01, v0a⟩ : ∃ v : Fin K → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ a = 0 := by
    let i : Fin K := ⟨0, hK0⟩
    let j : Fin K := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have : ∃ p : Fin K → ℝ, p ≠ 0 ∧ p ⬝ᵥ a = 0 := by
      by_cases h : a i = 0
      · refine ⟨Pi.single i 1, fun h0 => ?_, by simpa using h⟩
        simpa using congrFun h0 i
      · refine ⟨Pi.single i (a j) - Pi.single j (a i), fun h0 => ?_, ?_⟩
        · have := congrFun h0 j
          simp [hij.symm] at this
          exact h this
        · rw [sub_dotProduct, single_dotProduct, single_dotProduct]; ring
    obtain ⟨p, hp, hpa⟩ := this
    obtain ⟨c, v, hv, _, hvp, _⟩ := normal p hp
    exact ⟨v, hv, by rw [hvp, smul_dotProduct, hpa, smul_zero]⟩
  set α := Bf f a v0 v0 with hα
  have same : ∀ v : Fin K → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ a = 0 → Bf f a v v = α := by
    intro v hv hva
    by_cases h : v = v0
    · rw [h]
    have hne : v - v0 ≠ 0 := sub_ne_zero.2 h
    obtain ⟨c, u, hu, hcu, huc, hc⟩ := normal _ hne
    have ua : u ⬝ᵥ a = 0 := by rw [huc, smul_dotProduct, sub_dotProduct, hva, v0a]; simp
    have c2 : c * c = 2 * (1 - v ⬝ᵥ v0) := by
      have : (v - v0) ⬝ᵥ (v - v0) = c * c := by
        rw [hcu, smul_dotProduct, dotProduct_smul, hu]; simp
      rw [← this]
      simp only [sub_dotProduct, dotProduct_sub, hv, v01, dotProduct_comm v0 v]; ring
    have uv : u ⬝ᵥ v = c / 2 := by
      rw [huc, smul_dotProduct, sub_dotProduct, hv, dotProduct_comm v0 v, smul_eq_mul]
      have : 1 - v ⬝ᵥ v0 = c * c / 2 := by rw [c2]; ring
      rw [this]; field_simp
    have ru : refl u *ᵥ v = v0 := by
      rw [refl_apply, uv, show (2 : ℝ) * (c / 2) = c by ring, ← hcu]; abel
    have := Bf_refl f hf a u v v hu ua
    rw [ru] at this
    exact this.symm
  have perp : ∀ p q : Fin K → ℝ, p ⬝ᵥ a = 0 → q ⬝ᵥ a = 0 → Bf f a p q = α * (p ⬝ᵥ q) := by
    intro p q hp hq
    by_cases h0 : p = 0
    · have := smulL 0 p q
      simp [h0] at this ⊢
      exact this
    obtain ⟨c, v, hv, hcv, hvc, hc⟩ := normal p h0
    have va : v ⬝ᵥ a = 0 := by rw [hvc, smul_dotProduct, hp, smul_zero]
    set q' := q - (v ⬝ᵥ q) • v with hq'
    have vq' : v ⬝ᵥ q' = 0 := by rw [hq', dotProduct_sub, dotProduct_smul, hv]; simp
    have eq : q = (v ⬝ᵥ q) • v + (1 : ℝ) • q' := by rw [hq', one_smul]; abel
    have : Bf f a v q = α * (v ⬝ᵥ q) := by
      rw [Bf_comm]
      conv_lhs => rw [eq]
      rw [Bf_add f hf C hC hK0, same v hv va, Bf_comm f a q', ortho v q' hv va vq']; ring
    rw [hcv, smulL, this, smul_dotProduct, smul_eq_mul]; ring
  have pa0 : ∀ p : Fin K → ℝ, p ⬝ᵥ a = 0 → Bf f a p a = 0 := by
    intro p hp
    by_cases h0 : p = 0
    · have := smulL 0 p a
      simpa [h0] using this
    obtain ⟨c, v, hv, hcv, hvc, hc⟩ := normal p h0
    have va : v ⬝ᵥ a = 0 := by rw [hvc, smul_dotProduct, hp, smul_zero]
    rw [hcv, smulL, ortho v a hv va va, mul_zero]
  refine ⟨α, fun x y => ?_⟩
  set p := x - (x ⬝ᵥ a) • a with hp
  set q := y - (y ⬝ᵥ a) • a with hq
  have pa : p ⬝ᵥ a = 0 := by rw [hp, sub_dotProduct, smul_dotProduct, ha]; simp
  have qa : q ⬝ᵥ a = 0 := by rw [hq, sub_dotProduct, smul_dotProduct, ha]; simp
  have ex : x = (1 : ℝ) • p + (x ⬝ᵥ a) • a := by rw [hp, one_smul]; abel
  have ey : y = (1 : ℝ) • q + (y ⬝ᵥ a) • a := by rw [hq, one_smul]; abel
  have pq : p ⬝ᵥ q = x ⬝ᵥ y - (x ⬝ᵥ a) * (y ⬝ᵥ a) := by
    rw [hp, hq]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha,
      dotProduct_comm a y]
    ring
  have Y : ∀ z : Fin K → ℝ, Bf f a z y = Bf f a z q + (y ⬝ᵥ a) * Bf f a z a := fun z => by
    rw [Bf_comm]
    conv_lhs => rw [ey]
    rw [Bf_add f hf C hC hK0, Bf_comm f a q, Bf_comm f a a, one_mul]
  conv_lhs => rw [ex]
  rw [Bf_add f hf C hC hK0, one_mul, Y, Y, perp p q pa qa, pa0 p pa, Bf_comm f a a q, pa0 q qa, pq]
  ring

/-! #### Moments of the outer direction -/

variable (Δ : Matrix (Fin K) (Fin K) ℝ) (hΔ : Δ.IsSymm) (htr : Δ.trace = 0) (hfr : ∑ i, ∑ j, Δ i j ^ 2 = 1)

lemma int_cont (hK : 0 < K) {g : (Fin K → ℝ) → ℝ} (hg : Continuous g) : Integrable g (uniformSphere K) := by
  have := prob_uniform hK
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin K => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine (integrable_const B).mono' hg.measurable.aestronglyMeasurable ?_
  filter_upwards [uniform_unit hK] with a ha
  exact hB a fun i _ => abs_le.1 (abs_coord_le ha i)

lemma cont_dot_mul (Δ : Matrix (Fin K) (Fin K) ℝ) : Continuous fun a : Fin K → ℝ => a ⬝ᵥ Δ *ᵥ a := by
  unfold mulVec dotProduct; fun_prop

lemma cont_norm_mul (Δ : Matrix (Fin K) (Fin K) ℝ) : Continuous fun a : Fin K → ℝ => (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) := by
  unfold mulVec dotProduct; fun_prop

include htr in
lemma mean_d (hK : 0 < K) : ∫ a, a ⬝ᵥ Δ *ᵥ a ∂uniformSphere K = 0 := by
  have := prob_uniform hK
  have h2 := second_of_fourth (uniform_unit hK) (uniform_fourth_moments hK)
  have i : ∀ i j, Integrable (fun a : Fin K → ℝ => Δ i j * (a i * a j)) (uniformSphere K) := fun i j =>
    int_cont hK (by fun_prop)
  have e : ∀ a : Fin K → ℝ, a ⬝ᵥ Δ *ᵥ a = ∑ i, ∑ j, Δ i j * (a i * a j) := fun a => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i' _ => integrable_finsetSum _ fun j _ => i i' j]
  simp_rw [integral_finsetSum _ fun j _ => i _ j, integral_const_mul, h2]
  simp only [ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_mul]
  have : ∑ i, Δ i i = 0 := htr
  rw [this, zero_mul]

include hfr in
lemma mean_norm (hK : 0 < K) : ∫ a, (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) ∂uniformSphere K = 1 / K := by
  have := prob_uniform hK
  have h2 := second_of_fourth (uniform_unit hK) (uniform_fourth_moments hK)
  have i : ∀ i j k, Integrable (fun a : Fin K → ℝ => (Δ i j * Δ i k) * (a j * a k)) (uniformSphere K) :=
    fun i j k => int_cont hK (by fun_prop)
  have e : ∀ a : Fin K → ℝ, (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) = ∑ i, ∑ j, ∑ k, (Δ i j * Δ i k) * (a j * a k) := fun a => by
    simp only [dotProduct, mulVec, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i' _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i i' j k]
  simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i _ j k,
    integral_finsetSum _ fun k _ => i _ _ k, integral_const_mul, h2]
  simp only [ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_mul, ← sq]
  rw [hfr, one_mul]

include hΔ htr hfr in
lemma mean_d_sq (hK : 0 < K) : ∫ a, (a ⬝ᵥ Δ *ᵥ a) ^ 2 ∂uniformSphere K = 2 / ((K : ℝ) * (K + 2)) := by
  have := prob_uniform hK
  have h4 : ∀ i j k l : Fin K, ∫ a, a i * a j * a k * a l ∂uniformSphere K
      = ((if i = j then 1 else 0) * (if k = l then 1 else 0) + (if i = k then 1 else 0) * (if j = l then 1 else 0)
        + (if i = l then 1 else 0) * (if j = k then 1 else 0)) / ((K : ℝ) * (K + 2)) := uniform_fourth_moments hK
  have i : ∀ i j k l, Integrable (fun a : Fin K → ℝ => (Δ i j * Δ k l) * (a i * a j * a k * a l))
      (uniformSphere K) := fun i j k l => int_cont hK (by fun_prop)
  have e : ∀ a : Fin K → ℝ, (a ⬝ᵥ Δ *ᵥ a) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, (Δ i j * Δ k l) * (a i * a j * a k * a l) := by
    intro a
    have e1 : a ⬝ᵥ Δ *ᵥ a = ∑ i, ∑ j, a i * (Δ i j * a j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [sq, e1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have sw : ∀ i j, Δ j i = Δ i j := fun i j => by
    have := congrFun (congrFun hΔ.eq i) j
    simpa [transpose_apply] using this
  have tr0 : ∑ i, Δ i i = 0 := htr
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
    integrable_finsetSum _ fun d _ => i a b c d]
  simp_rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    i _ b c d, integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => i _ _ c d,
    integral_finsetSum _ fun d _ => i _ _ _ d, integral_const_mul, h4]
  have expand : ∀ a b c d : Fin K, Δ a b * Δ c d *
      (((if a = b then 1 else 0) * (if c = d then 1 else 0) + (if a = c then 1 else 0) * (if b = d then 1 else 0)
        + (if a = d then 1 else 0) * (if b = c then 1 else 0)) / ((K : ℝ) * (K + 2)))
      = ((if a = b then (if c = d then Δ a b * Δ c d else 0) else 0)
        + (if a = c then (if b = d then Δ a b * Δ c d else 0) else 0)
        + (if a = d then (if b = c then Δ a b * Δ c d else 0) else 0)) / ((K : ℝ) * (K + 2)) := fun a b c d => by
    split_ifs <;> ring
  simp_rw [expand, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_add_distrib]
  have s1 : ∑ a, ∑ b, ∑ c, ∑ d, (if a = b then (if c = d then Δ a b * Δ c d else 0) else 0) = 0 := by
    have : ∀ a b : Fin K, ∑ c, ∑ d, (if a = b then (if c = d then Δ a b * Δ c d else 0) else 0)
        = if a = b then Δ a b * ∑ c, Δ c c else 0 := fun a b => by
      split_ifs
      · simp [Finset.mul_sum]
      · simp
    simp only [this, tr0, mul_zero, ite_self, Finset.sum_const_zero]
  have s2 : ∑ a, ∑ b, ∑ c, ∑ d, (if a = c then (if b = d then Δ a b * Δ c d else 0) else 0) = 1 := by
    rw [← hfr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : ∀ c : Fin K, ∑ d, (if a = c then (if b = d then Δ a b * Δ c d else 0) else 0)
        = if a = c then Δ a b * Δ c b else 0 := fun c => by split_ifs <;> simp_all
    simp [this, sq]
  have s3 : ∑ a, ∑ b, ∑ c, ∑ d, (if a = d then (if b = c then Δ a b * Δ c d else 0) else 0) = 1 := by
    rw [← hfr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : ∀ c : Fin K, ∑ d, (if a = d then (if b = c then Δ a b * Δ c d else 0) else 0)
        = if b = c then Δ a b * Δ c a else 0 := fun c => by split_ifs <;> simp_all
    simp [this, sq, sw a b]
  rw [s1, s2, s3]; norm_num

/-! #### The four averages -/

/-- `ρ = 2 / (K (K + 2))`. -/
noncomputable def rho (K : ℕ) : ℝ := 2 / ((K : ℝ) * (K + 2))

/-- `P_2(r) = (K r^2 - 1) / (K - 1)`. -/
noncomputable def P2 (K : ℕ) (r : ℝ) : ℝ := ((K : ℝ) * r ^ 2 - 1) / ((K : ℝ) - 1)

include hf hC hΔ htr hfr in
/-- The four averages, first with the inner direction integrated out. -/
lemma inner_averages (hK : 2 ≤ K) (a : Fin K → ℝ) (ha : a ⬝ᵥ a = 1) :
    (∫ x, (x ⬝ᵥ Δ *ᵥ x) * f (a ⬝ᵥ x) ∂uniformSphere K = (a ⬝ᵥ Δ *ᵥ a) * Er K (fun r => f r * P2 K r)) ∧
    (∫ x, (a ⬝ᵥ Δ *ᵥ x) * f (a ⬝ᵥ x) ∂uniformSphere K = (a ⬝ᵥ Δ *ᵥ a) * Er K (fun r => r * f r)) ∧
    (∫ x, (a ⬝ᵥ Δ *ᵥ x) ^ 2 * f (a ⬝ᵥ x) ∂uniformSphere K
      = (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) * (Er K (fun r => f r * (1 - r ^ 2)) / ((K : ℝ) - 1))
        + (a ⬝ᵥ Δ *ᵥ a) ^ 2 * Er K (fun r => f r * P2 K r)) ∧
    (∫ x, ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ x)) * f (a ⬝ᵥ x) ∂uniformSphere K
      = (a ⬝ᵥ Δ *ᵥ (Δ *ᵥ a)) * Er K (fun r => r * f r)) := by
  have hK0 : 0 < K := by omega
  have := prob_uniform hK0
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    intro h; linarith
  obtain ⟨α, hα⟩ := second_moment f hf C hC hK a ha
  have mμ : Bf f a a a = Er K (fun r => r ^ 2 * f r) := by
    rw [← inner_eq_Er (fun r => r ^ 2 * f r) ((measurable_id.pow_const 2).mul hf) hK0 a ha]
    unfold Bf
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [sq])
  -- the trace of the form
  have trace : α * ((K : ℝ) - 1) + Bf f a a a = Er K f := by
    have s1 : ∑ i : Fin K, Bf f a (Pi.single i 1) (Pi.single i 1) = Er K f := by
      unfold Bf
      rw [← integral_finsetSum _ fun i _ => int_B f hf C hC hK0 a _ _, ← inner_eq_Er f hf hK0 a ha]
      refine integral_congr_ae ?_
      filter_upwards [uniform_unit hK0] with z hz
      simp only [single_dotProduct, one_mul]
      rw [← Finset.sum_mul]
      have : ∑ i, z i * z i = 1 := hz
      rw [this, one_mul]
    rw [← s1]
    rw [Finset.sum_congr rfl fun (i : Fin K) _ => hα (Pi.single i 1) (Pi.single i 1)]
    simp only [single_dotProduct, one_mul, Pi.single_eq_same]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∑ i, a i * a i = 1 := ha
    simp [this]
  have iE : ∀ g : ℝ → ℝ, Measurable g → (∃ D, ∀ r, |r| ≤ 1 → |g r| ≤ D) →
      Integrable (fun x => g (a ⬝ᵥ x)) (uniformSphere K) := by
    intro g hg ⟨D, hD⟩
    have m : Measurable fun x : Fin K → ℝ => g (a ⬝ᵥ x) := hg.comp (by unfold dotProduct; fun_prop)
    refine (integrable_const D).mono' m.aestronglyMeasurable ?_
    filter_upwards [uniform_unit hK0] with x hx
    refine hD _ ?_
    have h := sq_dot_le a x
    rw [ha, hx, mul_one] at h
    exact (sq_le_one_iff_abs_le_one _).1 h
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have i0 : Integrable (fun x => f (a ⬝ᵥ x)) (uniformSphere K) := iE f hf ⟨C, fun r _ => hC r⟩
  have i2 : Integrable (fun x => (a ⬝ᵥ x) ^ 2 * f (a ⬝ᵥ x)) (uniformSphere K) :=
    iE (fun r => r ^ 2 * f r) ((measurable_id.pow_const 2).mul hf) ⟨C, fun r hr => by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)).trans (hC r)⟩
  have e2 : Er K (fun r => f r * (1 - r ^ 2)) = Er K f - Bf f a a a := by
    rw [mμ, ← inner_eq_Er (fun r => f r * (1 - r ^ 2)) (hf.mul (by fun_prop)) hK0 a ha,
      ← inner_eq_Er f hf hK0 a ha,
      ← inner_eq_Er (fun r => r ^ 2 * f r) ((measurable_id.pow_const 2).mul hf) hK0 a ha, ← integral_sub i0 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  have e3 : Er K (fun r => f r * P2 K r) = ((K : ℝ) * Bf f a a a - Er K f) / ((K : ℝ) - 1) := by
    have mP : Measurable fun r => f r * P2 K r := hf.mul (by unfold P2; fun_prop)
    rw [mμ, ← inner_eq_Er _ mP hK0 a ha, ← inner_eq_Er f hf hK0 a ha,
      ← inner_eq_Er (fun r => r ^ 2 * f r) ((measurable_id.pow_const 2).mul hf) hK0 a ha,
      ← integral_const_mul, ← integral_sub (i2.const_mul _) i0, ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by unfold P2; ring)
  have αv : α = Er K (fun r => f r * (1 - r ^ 2)) / ((K : ℝ) - 1) := by
    rw [e2, eq_div_iff hK1]; linear_combination trace
  have βv : Er K (fun r => f r * P2 K r) = Bf f a a a - α := by
    rw [e3, div_eq_iff hK1]; linear_combination trace
  have sym : ∀ x y : Fin K → ℝ, x ⬝ᵥ Δ *ᵥ y = (Δ *ᵥ x) ⬝ᵥ y := fun x y => (symm_dot hΔ x y).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ x : Fin K → ℝ, (x ⬝ᵥ Δ *ᵥ x) * f (a ⬝ᵥ x)
        = ∑ i, ∑ j, Δ i j * ((Pi.single i 1 ⬝ᵥ x) * (Pi.single j 1 ⬝ᵥ x) * f (a ⬝ᵥ x)) := fun x => by
      simp only [single_dotProduct, one_mul]
      simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have ib : ∀ i j : Fin K, Integrable (fun x => Δ i j * ((Pi.single i 1 ⬝ᵥ x) * (Pi.single j 1 ⬝ᵥ x)
        * f (a ⬝ᵥ x))) (uniformSphere K) := fun i j => (int_B f hf C hC hK0 a _ _).const_mul _
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ib i j]
    simp_rw [integral_finsetSum _ fun j _ => ib _ j, integral_const_mul]
    have : ∀ i j : Fin K, ∫ x, (Pi.single i 1 ⬝ᵥ x) * (Pi.single j 1 ⬝ᵥ x) * f (a ⬝ᵥ x) ∂uniformSphere K
        = α * ((if i = j then 1 else 0) - a i * a j) + a i * a j * Bf f a a a := fun i j => by
      change Bf f a (Pi.single i 1) (Pi.single j 1) = _
      rw [hα]
      simp [single_dotProduct, Pi.single_apply, eq_comm]
    simp_rw [this]
    have split : ∀ i j : Fin K, Δ i j * (α * ((if i = j then 1 else 0) - a i * a j) + a i * a j * Bf f a a a)
        = α * (if i = j then Δ i j else 0) + (Bf f a a a - α) * (a i * (Δ i j * a j)) := fun i j => by
      split_ifs <;> ring
    have dd : ∑ i, ∑ j, a i * (Δ i j * a j) = a ⬝ᵥ Δ *ᵥ a := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have tr0 : ∑ i, Δ i i = 0 := htr
    simp_rw [split, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [tr0, βv]
    rw [← dd, mul_zero, zero_add, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp_rw [sym a]
    rw [first_moment f hf C hC hK0 a _ ha, symm_dot hΔ]
  · have e : ∀ x : Fin K → ℝ, (a ⬝ᵥ Δ *ᵥ x) ^ 2 * f (a ⬝ᵥ x)
        = ((Δ *ᵥ a) ⬝ᵥ x) * ((Δ *ᵥ a) ⬝ᵥ x) * f (a ⬝ᵥ x) := fun x => by rw [sym a, sq]
    simp_rw [e]
    have h := hα (Δ *ᵥ a) (Δ *ᵥ a)
    unfold Bf at h
    rw [h, symm_dot hΔ a a, ← αv, βv]
    unfold Bf
    ring
  · have e : ∀ x : Fin K → ℝ, (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ x) = (Δ *ᵥ (Δ *ᵥ a)) ⬝ᵥ x := fun x => by
      rw [sym, ]
    simp_rw [e]
    rw [first_moment f hf C hC hK0 a _ ha, dotProduct_comm]

include hf hC hΔ htr hfr in
/-- **The four averages** over two independent uniform directions, with `d = a·Δa`, `d' = a'·Δa'`,
`e = a·Δa'`, `b = a·Δ²a'`, `r = a·a'`. -/
theorem sphere_averages (hK : 2 ≤ K) :
    (∫ a, ∫ a', (a ⬝ᵥ Δ *ᵥ a) * (a' ⬝ᵥ Δ *ᵥ a') * f (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K
      = rho K * Er K (fun r => f r * P2 K r)) ∧
    (∫ a, ∫ a', (a ⬝ᵥ Δ *ᵥ a) * (a ⬝ᵥ Δ *ᵥ a') * f (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K
      = rho K * Er K (fun r => r * f r)) ∧
    (∫ a, ∫ a', (a ⬝ᵥ Δ *ᵥ a') ^ 2 * f (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K
      = Er K (fun r => f r * (1 - r ^ 2)) / ((K : ℝ) * ((K : ℝ) - 1)) + rho K * Er K (fun r => f r * P2 K r)) ∧
    (∫ a, ∫ a', ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a')) * f (a ⬝ᵥ a') ∂uniformSphere K ∂uniformSphere K
      = Er K (fun r => r * f r) / K) := by
  have hK0 : 0 < K := by omega
  have := prob_uniform hK0
  have U := uniform_unit (K := K) hK0
  have H := fun a ha => inner_averages f hf C hC Δ hΔ htr hfr hK a ha
  have sym : ∀ x y : Fin K → ℝ, x ⬝ᵥ Δ *ᵥ y = (Δ *ᵥ x) ⬝ᵥ y := fun x y => (symm_dot hΔ x y).symm
  have i2 : Integrable (fun a : Fin K → ℝ => (a ⬝ᵥ Δ *ᵥ a) ^ 2) (uniformSphere K) :=
    int_cont hK0 ((cont_dot_mul Δ).pow 2)
  have d2 := mean_d_sq Δ hΔ htr hfr hK0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ᵐ a ∂uniformSphere K, ∫ a', (a ⬝ᵥ Δ *ᵥ a) * (a' ⬝ᵥ Δ *ᵥ a') * f (a ⬝ᵥ a') ∂uniformSphere K
        = (a ⬝ᵥ Δ *ᵥ a) ^ 2 * Er K (fun r => f r * P2 K r) := by
      filter_upwards [U] with a ha
      simp_rw [mul_assoc (a ⬝ᵥ Δ *ᵥ a)]
      rw [integral_const_mul, (H a ha).1]; ring
    rw [integral_congr_ae e, integral_mul_const, d2, rho]
  · have e : ∀ᵐ a ∂uniformSphere K, ∫ a', (a ⬝ᵥ Δ *ᵥ a) * (a ⬝ᵥ Δ *ᵥ a') * f (a ⬝ᵥ a') ∂uniformSphere K
        = (a ⬝ᵥ Δ *ᵥ a) ^ 2 * Er K (fun r => r * f r) := by
      filter_upwards [U] with a ha
      simp_rw [mul_assoc (a ⬝ᵥ Δ *ᵥ a)]
      rw [integral_const_mul, (H a ha).2.1]; ring
    rw [integral_congr_ae e, integral_mul_const, d2, rho]
  · have e : ∀ᵐ a ∂uniformSphere K, ∫ a', (a ⬝ᵥ Δ *ᵥ a') ^ 2 * f (a ⬝ᵥ a') ∂uniformSphere K
        = (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) * (Er K (fun r => f r * (1 - r ^ 2)) / ((K : ℝ) - 1))
          + (a ⬝ᵥ Δ *ᵥ a) ^ 2 * Er K (fun r => f r * P2 K r) := by
      filter_upwards [U] with a ha
      exact (H a ha).2.2.1
    have i1 : Integrable (fun a : Fin K → ℝ => (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a)) (uniformSphere K) :=
      int_cont hK0 (cont_norm_mul Δ)
    rw [integral_congr_ae e, integral_add (i1.mul_const _) (i2.mul_const _), integral_mul_const,
      integral_mul_const, mean_norm Δ hfr hK0, d2, rho]
    generalize Er K (fun r => f r * (1 - r ^ 2)) = A
    generalize Er K (fun r => f r * P2 K r) = B
    rw [div_mul_div_comm, one_mul]
  · have e : ∀ᵐ a ∂uniformSphere K, ∫ a', ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a')) * f (a ⬝ᵥ a') ∂uniformSphere K
        = (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a) * Er K (fun r => r * f r) := by
      filter_upwards [U] with a ha
      rw [(H a ha).2.2.2, sym]
    rw [integral_congr_ae e, integral_mul_const, mean_norm Δ hfr hK0]
    ring

end Sphere

/-! ### Target 4: the exact variance of the shape gradient -/

/-- `S'`: the derivative at `ε = 0` of the sliced statistic when the batch moves by `z ↦ (I + ε Δ) z`.
Here `ω.1` are the directions and `ω.2` the batch. -/
noncomputable def dS {K M N : ℕ} (Δ : Matrix (Fin K) (Fin K) ℝ)
    (ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) : ℝ :=
  deriv (fun ε : ℝ => sQuad t w (ω.1, fun j => (1 + ε • Δ) *ᵥ ω.2 j)) 0

lemma dS_eq {K M N : ℕ} (hN : 1 ≤ N) {Δ : Matrix (Fin K) (Fin K) ℝ} (hΔ : Δ.IsSymm)
    (ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ)) :
    dS t w Δ ω = (1 / (M : ℝ)) * ∑ m, dTst t w (ω.1 m) (Δ *ᵥ ω.1 m) 0 ω.2 := by
  unfold dS
  have e : (fun ε : ℝ => sQuad t w (ω.1, fun j => (1 + ε • Δ) *ᵥ ω.2 j))
      = fun ε => (1 / (M : ℝ)) * ∑ m, Tst t w (ω.1 m) (Δ *ᵥ ω.1 m) ε ω.2 := by
    funext ε
    rw [sQuad_eq_sliced t w hN]
    unfold sliced Tst
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    funext j
    dsimp only
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, symm_dot hΔ]
  rw [e]
  exact ((HasDerivAt.fun_sum fun m _ => hasDerivAt_Tst t w _ _ _ _).const_mul _).deriv

section Assembly

variable {K : ℕ}

lemma continuous_sB_deriv (N : ℕ) (i : (Fin L × Fin L) × Fin 5) :
    Continuous (sB t w N i) ∧ Continuous (deriv (sB t w N i)) ∧ Continuous (deriv (deriv (sB t w N i))) := by
  have h := sB_smooth t w N i
  refine ⟨h.continuous, (h.deriv' (n := 1)).continuous, ?_⟩
  exact ((h.deriv' (n := 1)).deriv' (n := 0)).continuous

lemma continuous_PhiC (N : ℕ) : Continuous (PhiC t w N) := by
  rw [funext (PhiC_sep t w N)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_sB_deriv t w N i).2.1

lemma continuous_PhiCC (N : ℕ) : Continuous (PhiCC t w N) := by
  rw [funext (PhiCC_sep t w N)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_sB_deriv t w N i).2.2

lemma continuous_PhiSC (N : ℕ) : Continuous (PhiSC t w N) := by
  rw [funext (PhiSC_sep t w N)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_sB_deriv t w N i).2.1

lemma continuous_PhiSS (N : ℕ) : Continuous (PhiSS t w N) := by
  rw [funext (PhiSS_sep t w N)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_sB_deriv t w N i).1

lemma continuous_clip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)

lemma clip_of {r : ℝ} (h : |r| ≤ 1) : clip r = r := by
  rw [abs_le] at h
  unfold clip
  rw [min_eq_right h.2, max_eq_right h.1]

lemma clip_bdd {f : ℝ → ℝ} (hf : Continuous f) : ∃ C, ∀ r, |f (clip r)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun r => hC _ (abs_le.1 (abs_clip_le r))⟩

lemma dot_unit_le {a a' : Fin K → ℝ} (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1) : |a ⬝ᵥ a'| ≤ 1 := by
  have h := sq_dot_le a a'
  rw [ha, ha', mul_one] at h
  exact (sq_le_one_iff_abs_le_one _).1 h

lemma unit_pair (hK : 0 < K) : ∀ᵐ p ∂(uniformSphere K).prod (uniformSphere K), p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 := by
  have := prob_uniform hK
  exact (Measure.quasiMeasurePreserving_fst.ae (uniform_unit hK)).and
    (Measure.quasiMeasurePreserving_snd.ae (uniform_unit hK))

lemma int_cont2 (hK : 0 < K) {g : (Fin K → ℝ) × (Fin K → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g ((uniformSphere K).prod (uniformSphere K)) := by
  have := prob_uniform hK
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin K => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := (hc.prod hc).exists_bound_of_continuousOn hg.continuousOn
  refine (integrable_const B).mono' hg.measurable.aestronglyMeasurable ?_
  filter_upwards [unit_pair hK] with p hp
  exact hB p ⟨fun i _ => abs_le.1 (abs_coord_le hp.1 i), fun i _ => abs_le.1 (abs_coord_le hp.2 i)⟩

lemma unit_all (hK : 0 < K) (M : ℕ) :
    ∀ᵐ A ∂Measure.pi (fun _ : Fin M => uniformSphere K), ∀ m, A m ⬝ᵥ A m = 1 := by
  have := prob_uniform hK
  refine ae_all_iff.2 fun m => ?_
  exact (measurePreserving_eval (fun _ : Fin M => uniformSphere K) m).quasiMeasurePreserving.ae (uniform_unit hK)

lemma int_contM (hK : 0 < K) {M : ℕ} {g : (Fin M → Fin K → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g (Measure.pi fun _ : Fin M => uniformSphere K) := by
  have := prob_uniform hK
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin M => Set.pi Set.univ fun _ : Fin K => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine (integrable_const B).mono' hg.measurable.aestronglyMeasurable ?_
  filter_upwards [unit_all hK M] with A hA
  exact hB A fun m _ i _ => abs_le.1 (abs_coord_le (hA m) i)

lemma integral_pi_two (hK : 0 < K) {M : ℕ} {m n : Fin M} (hmn : m ≠ n)
    {g : (Fin K → ℝ) × (Fin K → ℝ) → ℝ} (hg : Continuous g) :
    ∫ A, g (A m, A n) ∂(Measure.pi fun _ : Fin M => uniformSphere K)
      = ∫ p, g p ∂(uniformSphere K).prod (uniformSphere K) := by
  have := prob_uniform hK
  have hi : iIndepFun (fun (i : Fin M) (A : Fin M → Fin K → ℝ) => A i)
      (Measure.pi fun _ => uniformSphere K) :=
    iIndepFun_pi (μ := fun _ : Fin M => uniformSphere K) (X := fun _ x => x) fun _ => aemeasurable_id
  have hmap : (Measure.pi fun _ : Fin M => uniformSphere K).map (fun A => (A m, A n))
      = (uniformSphere K).prod (uniformSphere K) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
      (measurable_pi_apply n).aemeasurable).1 (hi.indepFun hmn),
      (measurePreserving_eval (fun _ : Fin M => uniformSphere K) m).map_eq,
      (measurePreserving_eval (fun _ : Fin M => uniformSphere K) n).map_eq]
  rw [← hmap, integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- `E[S'_a S'_a' | a, a']`. -/
noncomputable def Ek (N : ℕ) (Δ : Matrix (Fin K) (Fin K) ℝ) (p : (Fin K → ℝ) × (Fin K → ℝ)) : ℝ :=
  mixD t w N Δ p.1 p.2
    + (quadS2 t w * (2 * (p.1 ⬝ᵥ Δ *ᵥ p.1))) * (quadS2 t w * (2 * (p.2 ⬝ᵥ Δ *ᵥ p.2)))

lemma continuous_Ek (N : ℕ) (Δ : Matrix (Fin K) (Fin K) ℝ) : Continuous (Ek t w N Δ) := by
  have h1 := continuous_PhiC t w N
  have h2 := continuous_PhiCC t w N
  have h3 := continuous_PhiSC t w N
  have h4 := continuous_PhiSS t w N
  unfold Ek mixD dotProduct mulVec dotProduct
  fun_prop

variable (Δ : Matrix (Fin K) (Fin K) ℝ) (hΔ : Δ.IsSymm) (htr : Δ.trace = 0) (hfr : ∑ i, ∑ j, Δ i j ^ 2 = 1)

include hΔ htr hfr in
/-- Equal directions. -/
lemma diag_value (hK : 2 ≤ K) (N : ℕ) :
    ∫ a, Ek t w N Δ (a, a) ∂uniformSphere K
      = rho K * (4 * PhiSS t w N 1 + 4 * PhiSC t w N 1 + PhiCC t w N 1) + PhiC t w N 1 / K
        + 4 * rho K * quadS2 t w ^ 2 := by
  have hK0 : 0 < K := by omega
  have := prob_uniform hK0
  set c2 := 4 * PhiSS t w N 1 + 4 * PhiSC t w N 1 + PhiCC t w N 1 + 4 * quadS2 t w ^ 2 with hc2
  have e : ∀ᵐ a ∂uniformSphere K, Ek t w N Δ (a, a)
      = (a ⬝ᵥ Δ *ᵥ a) ^ 2 * c2 + ((Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a)) * PhiC t w N 1 := by
    filter_upwards [uniform_unit hK0] with a ha
    unfold Ek mixD
    simp only [ha, hc2]
    ring
  have i1 : Integrable (fun a : Fin K → ℝ => (a ⬝ᵥ Δ *ᵥ a) ^ 2) (uniformSphere K) :=
    int_cont hK0 ((cont_dot_mul Δ).pow 2)
  have i2 : Integrable (fun a : Fin K → ℝ => (Δ *ᵥ a) ⬝ᵥ (Δ *ᵥ a)) (uniformSphere K) :=
    int_cont hK0 (cont_norm_mul Δ)
  rw [integral_congr_ae e, integral_add (i1.mul_const _) (i2.mul_const _), integral_mul_const,
    integral_mul_const, mean_d_sq Δ hΔ htr hfr hK0, mean_norm Δ hfr hK0, hc2, rho]
  ring

include hΔ htr hfr in
/-- Two independent directions. -/
lemma off_value (hK : 2 ≤ K) (N : ℕ) :
    ∫ p, Ek t w N Δ p ∂(uniformSphere K).prod (uniformSphere K)
      = 4 * rho K * Er K (fun r => PhiSS t w N r * P2 K r) + 4 * rho K * Er K (fun r => r * PhiSC t w N r)
        + Er K (fun r => PhiCC t w N r * (1 - r ^ 2)) / ((K : ℝ) * ((K : ℝ) - 1))
        + rho K * Er K (fun r => PhiCC t w N r * P2 K r) + Er K (fun r => r * PhiC t w N r) / K := by
  have hK0 : 0 < K := by omega
  have := prob_uniform hK0
  set μ := (uniformSphere K).prod (uniformSphere K) with hμ
  have U : ∀ᵐ p ∂μ, p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 := unit_pair hK0
  have Uc : ∀ᵐ p ∂μ, clip (p.1 ⬝ᵥ p.2) = p.1 ⬝ᵥ p.2 := by
    filter_upwards [U] with p hp
    exact clip_of (dot_unit_le hp.1 hp.2)
  have Ec : ∀ F : ℝ → ℝ → ℝ, Er K (fun r => F r (clip r)) = Er K (fun r => F r r) := by
    intro F
    unfold Er
    refine integral_congr_ae ?_
    filter_upwards [uniform_unit hK0] with a ha
    refine integral_congr_ae ?_
    filter_upwards [uniform_unit hK0] with a' ha'
    rw [clip_of (dot_unit_le ha ha')]
  set fSS := fun r => PhiSS t w N (clip r) with hfSS
  set fSC := fun r => PhiSC t w N (clip r) with hfSC
  set fCC := fun r => PhiCC t w N (clip r) with hfCC
  set fC := fun r => PhiC t w N (clip r) with hfC
  have cSS : Continuous fSS := (continuous_PhiSS t w N).comp continuous_clip
  have cSC : Continuous fSC := (continuous_PhiSC t w N).comp continuous_clip
  have cCC : Continuous fCC := (continuous_PhiCC t w N).comp continuous_clip
  have cC : Continuous fC := (continuous_PhiC t w N).comp continuous_clip
  obtain ⟨BSS, bSS⟩ : ∃ C, ∀ r, |fSS r| ≤ C := clip_bdd (continuous_PhiSS t w N)
  obtain ⟨BSC, bSC⟩ : ∃ C, ∀ r, |fSC r| ≤ C := clip_bdd (continuous_PhiSC t w N)
  obtain ⟨BCC, bCC⟩ : ∃ C, ∀ r, |fCC r| ≤ C := clip_bdd (continuous_PhiCC t w N)
  obtain ⟨BC, bC⟩ : ∃ C, ∀ r, |fC r| ≤ C := clip_bdd (continuous_PhiC t w N)
  set d := fun a : Fin K → ℝ => a ⬝ᵥ Δ *ᵥ a with hd
  have cd : Continuous d := cont_dot_mul Δ
  have ce : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 ⬝ᵥ Δ *ᵥ p.2 := by
    unfold mulVec dotProduct; fun_prop
  have cb : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => (Δ *ᵥ p.1) ⬝ᵥ (Δ *ᵥ p.2) := by
    unfold mulVec dotProduct; fun_prop
  have cr : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct; fun_prop
  set T1 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => d p.1 * d p.2 * fSS (p.1 ⬝ᵥ p.2) with hT1
  set T2 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => d p.1 * (p.1 ⬝ᵥ Δ *ᵥ p.2) * fSC (p.1 ⬝ᵥ p.2) with hT2
  set T3 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => d p.2 * (p.1 ⬝ᵥ Δ *ᵥ p.2) * fSC (p.1 ⬝ᵥ p.2) with hT3
  set T4 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => (p.1 ⬝ᵥ Δ *ᵥ p.2) ^ 2 * fCC (p.1 ⬝ᵥ p.2) with hT4
  set T5 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => ((Δ *ᵥ p.1) ⬝ᵥ (Δ *ᵥ p.2)) * fC (p.1 ⬝ᵥ p.2) with hT5
  set T6 := fun p : (Fin K → ℝ) × (Fin K → ℝ) => d p.1 * d p.2 with hT6
  have I1 : Integrable T1 μ := int_cont2 hK0 (((cd.comp continuous_fst).mul (cd.comp continuous_snd)).mul
    (cSS.comp cr))
  have I2 : Integrable T2 μ := int_cont2 hK0 (((cd.comp continuous_fst).mul ce).mul (cSC.comp cr))
  have I3 : Integrable T3 μ := int_cont2 hK0 (((cd.comp continuous_snd).mul ce).mul (cSC.comp cr))
  have I4 : Integrable T4 μ := int_cont2 hK0 ((ce.pow 2).mul (cCC.comp cr))
  have I5 : Integrable T5 μ := int_cont2 hK0 (cb.mul (cC.comp cr))
  have I6 : Integrable T6 μ := int_cont2 hK0 ((cd.comp continuous_fst).mul (cd.comp continuous_snd))
  have e : ∀ᵐ p ∂μ, Ek t w N Δ p = 4 * T1 p + 2 * T2 p + 2 * T3 p + T4 p + T5 p + (4 * quadS2 t w ^ 2) * T6 p := by
    filter_upwards [Uc] with p hp
    simp only [Ek, mixD, hT1, hT2, hT3, hT4, hT5, hT6, hfSS, hfSC, hfCC, hfC, hd, hp]
    ring
  have J1 : Integrable (fun p => 4 * T1 p) μ := I1.const_mul _
  have J2 : Integrable (fun p => 4 * T1 p + 2 * T2 p) μ := J1.add (I2.const_mul _)
  have J3 : Integrable (fun p => 4 * T1 p + 2 * T2 p + 2 * T3 p) μ := J2.add (I3.const_mul _)
  have J4 : Integrable (fun p => 4 * T1 p + 2 * T2 p + 2 * T3 p + T4 p) μ := J3.add I4
  have J5 : Integrable (fun p => 4 * T1 p + 2 * T2 p + 2 * T3 p + T4 p + T5 p) μ := J4.add I5
  rw [integral_congr_ae e, integral_add J5 (I6.const_mul _), integral_add J4 I5, integral_add J3 I4,
    integral_add J2 (I3.const_mul _), integral_add J1 (I2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have v1 : ∫ p, T1 p ∂μ = rho K * Er K (fun r => fSS r * P2 K r) := by
    rw [integral_prod T1 I1]
    exact (sphere_averages fSS cSS.measurable BSS bSS Δ hΔ htr hfr hK).1
  have v2 : ∫ p, T2 p ∂μ = rho K * Er K (fun r => r * fSC r) := by
    rw [integral_prod T2 I2]
    exact (sphere_averages fSC cSC.measurable BSC bSC Δ hΔ htr hfr hK).2.1
  have v3 : ∫ p, T3 p ∂μ = rho K * Er K (fun r => r * fSC r) := by
    have sw : ∫ p, T3 p ∂μ = ∫ p, T2 p ∂μ := by
      rw [← integral_prod_swap T2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have h1 : p.2 ⬝ᵥ Δ *ᵥ p.1 = p.1 ⬝ᵥ Δ *ᵥ p.2 := by
        rw [dotProduct_comm, symm_dot hΔ]
      simp only [hT2, hT3, Prod.fst_swap, Prod.snd_swap, h1, dotProduct_comm p.2 p.1]
    rw [sw, v2]
  have v4 : ∫ p, T4 p ∂μ = Er K (fun r => fCC r * (1 - r ^ 2)) / ((K : ℝ) * ((K : ℝ) - 1))
      + rho K * Er K (fun r => fCC r * P2 K r) := by
    rw [integral_prod T4 I4]
    exact (sphere_averages fCC cCC.measurable BCC bCC Δ hΔ htr hfr hK).2.2.1
  have v5 : ∫ p, T5 p ∂μ = Er K (fun r => r * fC r) / K := by
    rw [integral_prod T5 I5]
    exact (sphere_averages fC cC.measurable BC bC Δ hΔ htr hfr hK).2.2.2
  have v6 : ∫ p, T6 p ∂μ = 0 := by
    rw [hT6, integral_prod_mul d d, hd, mean_d Δ htr hK0, zero_mul]
  rw [v1, v2, v3, v4, v5, v6]
  have s1 := Ec (fun r c => PhiSS t w N c * P2 K r)
  have s2 := Ec (fun r c => r * PhiSC t w N c)
  have s3 := Ec (fun r c => PhiCC t w N c * (1 - r ^ 2))
  have s4 := Ec (fun r c => PhiCC t w N c * P2 K r)
  have s5 := Ec (fun r c => r * PhiC t w N c)
  simp only [hfSS, hfSC, hfCC, hfC]
  rw [s1, s2, s3, s4, s5]
  ring

include hΔ htr hfr in
/-- **Proposition 4, exact form.** For all `K ≥ 2` and `M, N ≥ 1`: `E S' = 0` and `Var S'` is the explicit
expression below, where `Er K f` is the mean of `f(a·a')` over two independent uniform directions. -/
theorem var_shape_exact (hK : 2 ≤ K) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∫ ω, dS t w Δ ω ∂slicedLaw K M N = 0 ∧
    Var[fun ω => dS t w Δ ω; slicedLaw K M N]
      = (1 / (M : ℝ)) * (rho K * (4 * PhiSS t w N 1 + 4 * PhiSC t w N 1 + PhiCC t w N 1) + PhiC t w N 1 / K
            + 4 * rho K * quadS2 t w ^ 2)
        + (1 - 1 / (M : ℝ)) * (4 * rho K * Er K (fun r => PhiSS t w N r * P2 K r)
            + 4 * rho K * Er K (fun r => r * PhiSC t w N r)
            + Er K (fun r => PhiCC t w N r * (1 - r ^ 2)) / ((K : ℝ) * ((K : ℝ) - 1))
            + rho K * Er K (fun r => PhiCC t w N r * P2 K r) + Er K (fun r => r * PhiC t w N r) / K) := by
  have hK0 : 0 < K := by omega
  have hN0 : 0 < N := hN
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have := prob_uniform hK0
  set νM := Measure.pi fun _ : Fin M => uniformSphere K with hνM
  set μz := Measure.pi fun _ : Fin N => stdPi K with hμz
  have hlaw : slicedLaw K M N = νM.prod μz := rfl
  rw [hlaw]
  obtain ⟨B, hB0, hB⟩ := H1_bdd t w
  set F := fun ω : (Fin M → Fin K → ℝ) × (Fin N → Fin K → ℝ) =>
    (1 / (M : ℝ)) * ∑ m, dTst t w (ω.1 m) (Δ *ᵥ ω.1 m) 0 ω.2 with hF
  have eF : (fun ω => dS t w Δ ω) = F := funext fun ω => dS_eq t w hN hΔ ω
  -- a square integrable majorant that does not depend on the directions
  set G := fun z : Fin N → Fin K → ℝ => 2 * B * ∑ j, (K : ℝ) * ∑ i, |z j i| with hG
  have LG : MemLp G 2 μz := by
    have h1 : ∀ j : Fin N, MemLp (fun z : Fin N → Fin K → ℝ => (K : ℝ) * ∑ i, |z j i|) 2 μz := fun j =>
      (memLp_finsetSum _ fun i _ => (memLp_coord j i).abs).const_mul _
    have h2 : MemLp (fun z : Fin N → Fin K → ℝ => 2 * B * ∑ j, (K : ℝ) * ∑ i, |z j i|) 2 μz :=
      (memLp_finsetSum _ fun j _ => h1 j).const_mul _
    exact h2
  have Δ1 : ∀ i j, |Δ i j| ≤ 1 := fun i j => by
    have h1 : Δ i j ^ 2 ≤ 1 := by
      rw [← hfr]
      exact (Finset.single_le_sum (fun j _ => sq_nonneg (Δ i j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, Δ i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
    exact (sq_le_one_iff_abs_le_one _).1 h1
  have bnd : ∀ (a : Fin K → ℝ), a ⬝ᵥ a = 1 → ∀ z, |dTst t w a (Δ *ᵥ a) 0 z| ≤ G z := by
    intro a ha z
    refine (abs_dTst_le t w hN0 _ _ _ _ hB).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    unfold dotProduct
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold mulVec dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k, |Δ i k * a k| ≤ 1 := fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Δ1 i k)).trans (abs_coord_le ha k)
    exact (Finset.sum_le_sum fun k _ => this k).trans (by simp)
  have mF : Measurable F := by
    simp only [hF]; unfold dTst H1 mulVec dotProduct; fun_prop
  have U : ∀ᵐ ω ∂νM.prod μz, ∀ m, ω.1 m ⬝ᵥ ω.1 m = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (unit_all hK0 M)
  have LF : MemLp F 2 (νM.prod μz) := by
    refine MemLp.mono' (g := fun ω => G ω.2) (LG.comp_snd νM) mF.aestronglyMeasurable ?_
    filter_upwards [U] with ω hω
    simp only [hF]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M)]
    have h : |∑ m, dTst t w (ω.1 m) (Δ *ᵥ ω.1 m) 0 ω.2| ≤ ∑ _m : Fin M, G ω.2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => bnd _ (hω m) _)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have L2a : ∀ a : Fin K → ℝ, a ⬝ᵥ a = 1 → MemLp (dTst t w (N := N) a (Δ *ᵥ a) 0) 2 μz := fun a ha =>
    LG.mono' (measurable_dTst t w _ _ _).aestronglyMeasurable (Filter.Eventually.of_forall fun z => bnd a ha z)
  have mean0 : ∫ ω, F ω ∂νM.prod μz = 0 := by
    rw [integral_prod F (LF.integrable one_le_two)]
    have e : ∀ᵐ A ∂νM, ∫ z, F (A, z) ∂μz
        = (1 / (M : ℝ)) * ∑ m, quadS2 t w * (2 * (A m ⬝ᵥ Δ *ᵥ A m)) := by
      filter_upwards [unit_all hK0 M] with A hA
      simp only [hF]
      rw [integral_const_mul, integral_finsetSum _ fun m _ => (L2a _ (hA m)).integrable one_le_two]
      congr 1
      exact Finset.sum_congr rfl fun m _ => integral_dTst t w hN0 _ _ (hA m)
    have i : ∀ m : Fin M, Integrable (fun A : Fin M → Fin K → ℝ => quadS2 t w * (2 * (A m ⬝ᵥ Δ *ᵥ A m))) νM :=
      fun m => int_contM hK0 (by
        have := (cont_dot_mul Δ).comp (continuous_apply (A := fun _ : Fin M => Fin K → ℝ) m)
        exact continuous_const.mul (continuous_const.mul this))
    rw [integral_congr_ae e, integral_const_mul, integral_finsetSum _ fun m _ => i m]
    have z : ∀ m : Fin M, ∫ A, quadS2 t w * (2 * (A m ⬝ᵥ Δ *ᵥ A m)) ∂νM = 0 := fun m => by
      have h := (measurePreserving_eval (fun _ : Fin M => uniformSphere K) m).map_eq
      have e2 : ∫ A, (A m ⬝ᵥ Δ *ᵥ A m) ∂νM = ∫ a, a ⬝ᵥ Δ *ᵥ a ∂uniformSphere K := by
        rw [← h, integral_map (measurable_pi_apply m).aemeasurable (cont_dot_mul Δ).aestronglyMeasurable]
      rw [integral_const_mul, integral_const_mul, e2, mean_d Δ htr hK0, mul_zero, mul_zero]
    rw [Finset.sum_eq_zero fun m _ => z m, mul_zero]
  have second : ∫ ω, F ω ^ 2 ∂νM.prod μz
      = (1 / (M : ℝ)) ^ 2 * ∑ m : Fin M, ∑ n : Fin M, ∫ A, Ek t w N Δ (A m, A n) ∂νM := by
    rw [integral_prod _ LF.integrable_sq]
    have e : ∀ᵐ A ∂νM, ∫ z, F (A, z) ^ 2 ∂μz
        = (1 / (M : ℝ)) ^ 2 * ∑ m, ∑ n, Ek t w N Δ (A m, A n) := by
      filter_upwards [unit_all hK0 M] with A hA
      have i : ∀ m n : Fin M, Integrable (fun z => dTst t w (A m) (Δ *ᵥ A m) 0 z
          * dTst t w (A n) (Δ *ᵥ A n) 0 z) μz := fun m n => (L2a _ (hA m)).integrable_mul (L2a _ (hA n))
      have sq' : ∀ z, F (A, z) ^ 2 = (1 / (M : ℝ)) ^ 2 * ∑ m, ∑ n,
          dTst t w (A m) (Δ *ᵥ A m) 0 z * dTst t w (A n) (Δ *ᵥ A n) 0 z := fun z => by
        simp only [hF]
        rw [mul_pow, sq (∑ m, _), Finset.sum_mul_sum]
      simp_rw [sq']
      rw [integral_const_mul, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => i m n]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ fun n _ => i m n]
      exact Finset.sum_congr rfl fun n _ => integral_dTst_mul t w hN0 _ _ (hA m) (hA n) hΔ
    have i : ∀ m n : Fin M, Integrable (fun A : Fin M → Fin K → ℝ => Ek t w N Δ (A m, A n)) νM := fun m n =>
      int_contM hK0 ((continuous_Ek t w N Δ).comp ((continuous_apply m).prodMk (continuous_apply n)))
    rw [integral_congr_ae e, integral_const_mul,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => i m n]
    congr 1
    exact Finset.sum_congr rfl fun m _ => integral_finsetSum _ fun n _ => i m n
  set Dv := ∫ a, Ek t w N Δ (a, a) ∂uniformSphere K with hDv
  set Ov := ∫ p, Ek t w N Δ p ∂(uniformSphere K).prod (uniformSphere K) with hOv
  have term : ∀ m n : Fin M, ∫ A, Ek t w N Δ (A m, A n) ∂νM = Ov + (if m = n then Dv - Ov else 0) := by
    intro m n
    split_ifs with h
    · subst h
      have hm := (measurePreserving_eval (fun _ : Fin M => uniformSphere K) m).map_eq
      have c : Continuous fun a : Fin K → ℝ => Ek t w N Δ (a, a) :=
        (continuous_Ek t w N Δ).comp (continuous_id.prodMk continuous_id)
      have : ∫ A, Ek t w N Δ (A m, A m) ∂νM = Dv := by
        rw [hDv, ← hm, integral_map (measurable_pi_apply m).aemeasurable c.aestronglyMeasurable]
      rw [this]; ring
    · rw [add_zero]
      exact integral_pi_two hK0 h (continuous_Ek t w N Δ)
  have total : ∑ m : Fin M, ∑ n : Fin M, ∫ A, Ek t w N Δ (A m, A n) ∂νM
      = (M : ℝ) * M * Ov + M * (Dv - Ov) := by
    simp_rw [term, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨by rw [eF]; exact mean0, ?_⟩
  rw [eF, variance_eq_sub LF, mean0]
  simp only [Pi.pow_apply]
  rw [second, total, ← diag_value t w Δ hΔ htr hfr hK N, ← off_value t w Δ hΔ htr hfr hK N, ← hDv, ← hOv]
  field_simp
  ring

end Assembly

/-! ### Non-vacuity -/

lemma Phi_one (N : ℕ) (hN : 1 ≤ N) (r : ℝ) : Phi t w N 1 1 r = quadF t w N r := by
  have hu : ∀ l, uu t 1 l = 0 := fun l => by
    unfold uu q gW; rw [one_mul, sub_self]
  have hq : ∀ a, q 1 a = gW a := fun a => by unfold q gW; rw [one_mul]
  unfold Phi quadF quadC quadV
  simp only [hu, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero, Pk, Qk, hq]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  · congr 1; congr 1
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- The covariance in `Phi_formula` can be nonzero. -/
theorem Phi_formula_content :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ^ 2 ≤ 1 * 1 ∧ 0 < Phi (L := 1) (fun _ => 1) (fun _ => 1) 1 1 1 1 := by
  refine ⟨one_pos, by norm_num, ?_⟩
  rw [Phi_one _ _ 1 le_rfl]
  have h := quad_content.2.1
  unfold quadF
  simpa using h

/-- The shape `diag(1, -1)/√2`. -/
noncomputable def shape2 : Matrix (Fin 2) (Fin 2) ℝ := !![(√2)⁻¹, 0; 0, -(√2)⁻¹]

lemma shape2_props : shape2.IsSymm ∧ shape2.trace = 0 ∧ ∑ i, ∑ j, shape2 i j ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shape2]
  · simp [shape2, Matrix.trace_fin_two]
  · simp [shape2, Fin.sum_univ_two, inv_pow]
    norm_num

/-- The covariance of the derivative statistics can be nonzero: one knot, `N = 1`, equal directions. -/
theorem deriv_cov_content :
    let a : Fin 2 → ℝ := ![1, 0]
    a ⬝ᵥ a = 1 ∧ shape2.IsSymm ∧ 0 < mixD (L := 1) (fun _ => 1) (fun _ => 1) 1 shape2 a a := by
  intro a
  have ha : a ⬝ᵥ a = 1 := by simp [a, dotProduct, Fin.sum_univ_two]
  refine ⟨ha, shape2_props.1, ?_⟩
  set t : Fin 1 → ℝ := fun _ => 1 with ht
  set g := gW 1 with hg
  have hd : a ⬝ᵥ shape2 *ᵥ a = (√2)⁻¹ := by
    simp [a, shape2, dotProduct, mulVec, Fin.sum_univ_two]
  have hb : (shape2 *ᵥ a) ⬝ᵥ (shape2 *ᵥ a) = ((√2)⁻¹) ^ 2 := by
    simp [a, shape2, dotProduct, mulVec, Fin.sum_univ_two, sq]
  have hPhi : ∀ s s' c : ℝ, Phi t t 1 s s' c = (g * q s 1) * (g * q s' 1) * (4 * (cosh c - 1)) := by
    intro s s' c
    unfold Phi Pk
    simp only [ht, Fin.sum_univ_one, Nat.cast_one, div_one, sub_self, mul_zero, zero_mul, zero_pow two_ne_zero,
      add_zero, zero_add, sub_zero, mul_one, one_mul, ← hg]
    ring
  have dq : HasDerivAt (fun s => g * q s 1) (g * (g * (-(1 / 2)))) 1 := by
    have h : HasDerivAt (fun s : ℝ => -(s * 1 ^ 2) / 2) (-(1 / 2)) 1 := by
      refine (((hasDerivAt_id (1 : ℝ)).mul_const (1 ^ 2)).neg.div_const 2).congr_deriv ?_
      norm_num
    have h2 := h.exp
    have e : exp (-(1 * 1 ^ 2) / 2) = g := by rw [hg, gW, one_mul]
    rw [e] at h2
    exact h2.const_mul g
  have q1 : q 1 1 = g := by rw [hg, q, gW, one_mul]
  have dc : ∀ c : ℝ, HasDerivAt (fun c => 4 * (cosh c - 1)) (4 * sinh c) c := fun c =>
    ((hasDerivAt_cosh c).sub_const 1).const_mul 4
  have dcf : deriv (fun c => 4 * (cosh c - 1)) = fun c => 4 * sinh c := funext fun c => (dc c).deriv
  have pC : PhiC t t 1 1 = (g * g) * (g * g) * (4 * sinh 1) := by
    unfold PhiC
    simp_rw [hPhi, q1]
    exact ((dc 1).const_mul _).deriv
  have pCC : PhiCC t t 1 1 = (g * g) * (g * g) * (4 * cosh 1) := by
    unfold PhiCC
    simp_rw [hPhi, q1]
    have e : deriv (fun c => (g * g) * (g * g) * (4 * (cosh c - 1))) = fun c => (g * g) * (g * g) * (4 * sinh c) :=
      funext fun c => ((dc c).const_mul _).deriv
    rw [e]
    exact (((hasDerivAt_sinh 1).const_mul 4).const_mul _).deriv
  have pSC : PhiSC t t 1 1 = (g * (g * (-(1 / 2)))) * (g * g) * (4 * sinh 1) := by
    unfold PhiSC
    have e : (fun c => deriv (fun s => Phi t t 1 s 1 c) 1)
        = fun c => (g * (g * (-(1 / 2)))) * (g * g) * (4 * (cosh c - 1)) := by
      funext c
      simp_rw [hPhi, q1]
      exact ((dq.mul_const _).mul_const _).deriv
    rw [e]
    exact ((dc 1).const_mul _).deriv
  have pSS : PhiSS t t 1 1 = (g * (g * (-(1 / 2)))) * (g * (g * (-(1 / 2)))) * (4 * (cosh 1 - 1)) := by
    unfold PhiSS
    have e : (fun s' => deriv (fun s => Phi t t 1 s s' 1) 1)
        = fun s' => (g * (g * (-(1 / 2)))) * (g * q s' 1) * (4 * (cosh 1 - 1)) := by
      funext s'
      simp_rw [hPhi]
      exact ((dq.mul_const _).mul_const _).deriv
    rw [e]
    exact ((dq.const_mul _).mul_const _).deriv
  unfold mixD
  rw [ha, hd, hb, pC, pCC, pSC, pSS]
  have g0 : 0 < g := exp_pos _
  have s0 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have key : 0 < 2 * cosh 1 - sinh 1 - 1 := by
    have h1 := sinh_lt_cosh 1
    have h2 := one_le_cosh 1
    linarith
  have : 0 < 4 * ((√2)⁻¹) ^ 2 * g ^ 4 * (2 * cosh 1 - sinh 1 - 1) := by positivity
  refine this.trans_eq ?_
  ring

/-- The four averages are not all trivial: `K = 2`, `f(r) = clip(r)^2`. -/
theorem sphere_averages_content :
    0 < ∫ a, ∫ a', (a ⬝ᵥ shape2 *ᵥ a) * (a' ⬝ᵥ shape2 *ᵥ a') * clip (a ⬝ᵥ a') ^ 2
        ∂uniformSphere 2 ∂uniformSphere 2 := by
  have hK0 : 0 < 2 := two_pos
  have := prob_uniform (K := 2) hK0
  obtain ⟨h1, h2, h3⟩ := shape2_props
  have b : ∀ r, |clip r ^ 2| ≤ 1 := fun r => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_clip_le r)
  rw [(sphere_averages (fun r => clip r ^ 2) (measurable_clip.pow_const 2) 1 b shape2 h1 h2 h3 le_rfl).1]
  have U := uniform_unit (K := 2) hK0
  have m2 := moment_two (ν := uniformSphere 2) U
    (second_of_fourth U (uniform_fourth_moments hK0))
  have m4 := moment_four (ν := uniformSphere 2) U (uniform_fourth_moments hK0)
  have i : ∀ n : ℕ, ∀ᵐ a ∂uniformSphere 2,
      Integrable (fun a' => (a ⬝ᵥ a') ^ n) (uniformSphere 2) := fun n => by
    filter_upwards with a
    exact int_cont hK0 (by unfold dotProduct; fun_prop)
  have I : ∀ n : ℕ, Integrable (fun a => ∫ a', (a ⬝ᵥ a') ^ n ∂uniformSphere 2) (uniformSphere 2) := fun n => by
    have h := int_cont2 (K := 2) hK0 (g := fun p => (p.1 ⬝ᵥ p.2) ^ n) (by unfold dotProduct; fun_prop)
    exact h.integral_prod_left
  have v : Er 2 (fun r => clip r ^ 2 * P2 2 r) = 1 / 4 := by
    have e : Er 2 (fun r => clip r ^ 2 * P2 2 r)
        = ∫ a, (2 * (∫ a', (a ⬝ᵥ a') ^ 4 ∂uniformSphere 2) - ∫ a', (a ⬝ᵥ a') ^ 2 ∂uniformSphere 2)
            ∂uniformSphere 2 := by
      unfold Er
      refine integral_congr_ae ?_
      filter_upwards [U, i 2, i 4] with a ha i2 i4
      rw [← integral_const_mul, ← integral_sub (i4.const_mul _) i2]
      refine integral_congr_ae ?_
      filter_upwards [U] with a' ha'
      rw [clip_of (dot_unit_le ha ha')]
      unfold P2
      push_cast
      ring
    rw [e, integral_sub ((I 4).const_mul _) (I 2), integral_const_mul, m2, m4]
    norm_num
  rw [v]
  unfold rho
  norm_num

/-- The hypotheses of `var_shape_exact` hold together and the variance is positive: `K = 2`, `M = N = 1`,
one knot with weight 1. -/
theorem var_shape_exact_content :
    shape2.IsSymm ∧ shape2.trace = 0 ∧ (∑ i, ∑ j, shape2 i j ^ 2 = 1) ∧
      0 < Var[fun ω => dS (L := 1) (fun _ => 1) (fun _ => 1) shape2 ω; slicedLaw 2 1 1] := by
  obtain ⟨h1, h2, h3⟩ := shape2_props
  refine ⟨h1, h2, h3, ?_⟩
  set t : Fin 1 → ℝ := fun _ => 1 with ht
  have hK0 : 0 < 2 := two_pos
  have := prob_uniform (K := 2) hK0
  rw [(var_shape_exact t t shape2 h1 h2 h3 (le_refl 2) (le_refl 1) (le_refl 1)).2]
  rw [Nat.cast_one, div_one, sub_self, zero_mul, add_zero, one_mul,
    ← diag_value t t shape2 h1 h2 h3 le_rfl 1]
  have S : 0 < quadS2 t t := by
    unfold quadS2 gW
    simp only [ht, Fin.sum_univ_one, one_mul, one_pow]
    positivity
  have low : ∀ᵐ a ∂uniformSphere 2, (quadS2 t t * (2 * (a ⬝ᵥ shape2 *ᵥ a))) ^ 2 ≤ Ek t t 1 shape2 (a, a) := by
    filter_upwards [uniform_unit (K := 2) hK0] with a ha
    have hm : ∫ z, dTst t t a (shape2 *ᵥ a) 0 z * dTst t t a (shape2 *ᵥ a) 0 z
        ∂(Measure.pi fun _ : Fin 1 => stdPi 2) = Ek t t 1 shape2 (a, a) :=
      integral_dTst_mul t t one_pos a a ha ha h1
    have h1' := integral_dTst t t (N := 1) one_pos a (shape2 *ᵥ a) ha
    have L2 : MemLp (dTst t t (N := 1) a (shape2 *ᵥ a) 0) 2 (Measure.pi fun _ => stdPi 2) := by
      obtain ⟨B, hB0, hB⟩ := H1_bdd t t
      exact (memLp_Gm B (shape2 *ᵥ a)).mono' (measurable_dTst t t _ _ _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => abs_dTst_le t t one_pos _ _ _ _ hB)
    have v := variance_nonneg (dTst t t (N := 1) a (shape2 *ᵥ a) 0) (Measure.pi fun _ => stdPi 2)
    rw [variance_eq_sub L2] at v
    simp only [Pi.pow_apply] at v
    rw [h1'] at v
    simp_rw [sq (dTst t t a (shape2 *ᵥ a) 0 _)] at v
    rw [hm] at v
    linarith
  have i1 : Integrable (fun a : Fin 2 → ℝ => (quadS2 t t * (2 * (a ⬝ᵥ shape2 *ᵥ a))) ^ 2) (uniformSphere 2) :=
    int_cont hK0 ((continuous_const.mul (continuous_const.mul (cont_dot_mul shape2))).pow 2)
  have i2 : Integrable (fun a : Fin 2 → ℝ => Ek t t 1 shape2 (a, a)) (uniformSphere 2) :=
    int_cont hK0 ((continuous_Ek t t 1 shape2).comp (continuous_id.prodMk continuous_id))
  refine lt_of_lt_of_le ?_ (integral_mono_ae i1 i2 low)
  have e : ∀ a : Fin 2 → ℝ, (quadS2 t t * (2 * (a ⬝ᵥ shape2 *ᵥ a))) ^ 2
      = (4 * quadS2 t t ^ 2) * (a ⬝ᵥ shape2 *ᵥ a) ^ 2 := fun a => by ring
  simp_rw [e]
  rw [integral_const_mul, mean_d_sq shape2 h1 h2 h3 hK0]
  positivity

/-! ### Target 5: the leading form and its remainder -/

/-- `D''(1) = Σ w t^4 g^2 / 2`, the curvature of `D(s) = Σ w (q_s - g)^2` at `s = 1`. -/
noncomputable def D2 : ℝ := (∑ l, w l * t l ^ 4 * gW (t l) ^ 2) / 2

/-- `η = E[(∂_1 H)(X,Y)^2]` for independent standard normal `X, Y`. -/
noncomputable def eta : ℝ := ∫ x, ∫ y, H1 t w x y ^ 2 ∂stdN ∂stdN

/-- `Γ(r)`. -/
noncomputable def Gam (r : ℝ) : ℝ :=
  (∑ l, ∑ m, w l * w m * t l ^ 2 * t m ^ 2 * gW (t l) ^ 2 * gW (t m) ^ 2 * (cosh (t l * t m * r) - 1)) / 4

/-- `γ = Γ(1)`. -/
noncomputable def gam : ℝ := Gam t w 1

lemma hasDerivAt_q (a s : ℝ) : HasDerivAt (fun s => q s a) (q s a * (-(a ^ 2) / 2)) s := by
  have h : HasDerivAt (fun s => -(s * a ^ 2) / 2) (-(a ^ 2) / 2) s := by
    refine (((hasDerivAt_id s).mul_const (a ^ 2)).neg.div_const 2).congr_deriv ?_
    ring
  exact h.exp

/-- `D2` is the second derivative of `D` at 1. -/
lemma D2_eq : deriv (deriv (fun s => ∑ l, w l * uu t s l ^ 2)) 1 = D2 t w := by
  have h1 : deriv (fun s => ∑ l, w l * uu t s l ^ 2)
      = fun s => ∑ l, w l * (2 * uu t s l * (q s (t l) * (-(t l ^ 2) / 2))) := by
    funext s
    refine (HasDerivAt.fun_sum fun l _ => ?_).deriv
    refine ((((hasDerivAt_q (t l) s).sub_const (gW (t l))).pow 2).const_mul (w l)).congr_deriv ?_
    simp [uu]
  have h2 : HasDerivAt (fun s => ∑ l, w l * (2 * uu t s l * (q s (t l) * (-(t l ^ 2) / 2))))
      (D2 t w) 1 := by
    unfold D2
    rw [Finset.sum_div]
    refine HasDerivAt.fun_sum fun l _ => ?_
    have hu : HasDerivAt (fun s => uu t s l) (q 1 (t l) * (-(t l ^ 2) / 2)) 1 :=
      (hasDerivAt_q (t l) 1).sub_const _
    refine (((hu.const_mul 2).mul ((hasDerivAt_q (t l) 1).mul_const _)).const_mul (w l)).congr_deriv ?_
    have q1 : q 1 (t l) = gW (t l) := by rw [q, gW, one_mul]
    simp only [uu, q1, sub_self]
    ring
  rw [h1]
  exact h2.deriv

lemma sin_sin_std (a b : ℝ) : ∫ x, sin (a * x) * sin (b * x) ∂stdN = gW a * gW b * sinh (a * b) := by
  have e : ∀ x : ℝ, sin (a * x) * sin (b * x) = (cos ((a - b) * x) - cos ((a + b) * x)) / 2 := fun x => by
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [integral_div, integral_sub (int_cos (by fun_prop)) (int_cos (by fun_prop)), integral_cos_mul,
    integral_cos_mul, sinh_eq]
  have h1 : gW (a - b) = gW a * gW b * exp (a * b) := by
    unfold gW; rw [← exp_add, ← exp_add]; congr 1; ring
  have h2 : gW (a + b) = gW a * gW b * exp (-(a * b)) := by
    unfold gW; rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma cos_cos_std (a b : ℝ) : ∫ x, cos (a * x) * cos (b * x) ∂stdN = gW a * gW b * cosh (a * b) := by
  have e : ∀ x : ℝ, cos (a * x) * cos (b * x) = (cos ((a - b) * x) + cos ((a + b) * x)) / 2 := fun x => by
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [integral_div, integral_add (int_cos (by fun_prop)) (int_cos (by fun_prop)), integral_cos_mul,
    integral_cos_mul, cosh_eq]
  have h1 : gW (a - b) = gW a * gW b * exp (a * b) := by
    unfold gW; rw [← exp_add, ← exp_add]; congr 1; ring
  have h2 : gW (a + b) = gW a * gW b * exp (-(a * b)) := by
    unfold gW; rw [← exp_add, ← exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma cos_sin_std (a b c : ℝ) : ∫ x, (cos (a * x) - c) * sin (b * x) ∂stdN = 0 := by
  have e : ∀ x : ℝ, (cos (a * x) - c) * sin (b * x)
      = (sin ((b + a) * x) + sin ((b - a) * x)) / 2 - c * sin (b * x) := fun x => by
    rw [add_mul b a, sub_mul b a, sin_add, sin_sub]; ring
  simp_rw [e]
  have i1 : Integrable (fun x => sin ((b + a) * x)) stdN := int_sin (by fun_prop)
  have i2 : Integrable (fun x => sin ((b - a) * x)) stdN := int_sin (by fun_prop)
  have i12 : Integrable (fun x => (sin ((b + a) * x) + sin ((b - a) * x)) / 2) stdN := (i1.add i2).div_const _
  have i3 : Integrable (fun x => c * sin (b * x)) stdN := (int_sin (by fun_prop)).const_mul _
  rw [integral_sub i12 i3, integral_div, integral_add i1 i2, integral_const_mul, integral_sin_mul,
    integral_sin_mul, integral_sin_mul]
  ring

lemma ccent_std (a b : ℝ) :
    ∫ x, (cos (a * x) - gW a) * (cos (b * x) - gW b) ∂stdN = gW a * gW b * (cosh (a * b) - 1) := by
  have e : ∀ x : ℝ, (cos (a * x) - gW a) * (cos (b * x) - gW b)
      = cos (a * x) * cos (b * x) - gW b * cos (a * x) - gW a * cos (b * x) + gW a * gW b := fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x => cos (a * x) * cos (b * x)) stdN := int_cc (by fun_prop) (by fun_prop)
  have i2 : Integrable (fun x => gW b * cos (a * x)) stdN := (int_cos (by fun_prop)).const_mul _
  have i3 : Integrable (fun x => gW a * cos (b * x)) stdN := (int_cos (by fun_prop)).const_mul _
  have i12 : Integrable (fun x => cos (a * x) * cos (b * x) - gW b * cos (a * x)) stdN := i1.sub i2
  have i123 : Integrable (fun x => cos (a * x) * cos (b * x) - gW b * cos (a * x) - gW a * cos (b * x)) stdN :=
    i12.sub i3
  rw [integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, cos_cos_std, integral_cos_mul, integral_cos_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The closed form of `η`. -/
lemma eta_eq : eta t w = ∑ l, ∑ m, w l * w m * gW (t l) ^ 2 * gW (t m) ^ 2 *
    (t l * t m * sinh (t l * t m) * (2 * cosh (t l * t m) - 1)) := by
  set C : Fin L → ℝ → ℝ := fun l x => cos (t l * x) - gW (t l) with hC
  set S : Fin L → ℝ → ℝ := fun l x => sin (t l * x) with hS
  have mC : ∀ l, Measurable (C l) := fun l => by simp only [hC]; fun_prop
  have mS : ∀ l, Measurable (S l) := fun l => by simp only [hS]; fun_prop
  have bC : ∀ l x, |C l x| ≤ 1 + gW (t l) := fun l x => by
    have h0 : 0 < gW (t l) := exp_pos _
    have h1 := abs_le.1 (abs_cos_le_one (t l * x))
    simp only [hC]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have bS : ∀ l x, |S l x| ≤ 1 := fun l x => abs_sin_le_one _
  have I : ∀ (f g : ℝ → ℝ), Measurable f → Measurable g → (∃ A, ∀ x, |f x| ≤ A) → (∃ B, ∀ x, |g x| ≤ B) →
      Integrable (fun x => f x * g x) stdN := by
    rintro f g hf hg ⟨A, hA⟩ ⟨B, hB⟩
    exact int_of_bdd (hf.mul hg) ⟨A * B, fun x => by
      rw [abs_mul]; exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hA x))⟩
  have e : ∀ x y : ℝ, H1 t w x y ^ 2 = ∑ l, ∑ m, w l * w m * t l * t m *
      ((S l x * S m x) * (C l y * C m y) - (S l x * (C m x + gW (t m))) * (C l y * S m y)
        - ((C l x + gW (t l)) * S m x) * (S l y * C m y) + (C l x + gW (t l)) * (C m x + gW (t m)) * (S l y * S m y)) := by
    intro x y
    unfold H1
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [hC, hS]; ring
  -- inner integral
  have inner : ∀ x : ℝ, ∫ y, H1 t w x y ^ 2 ∂stdN = ∑ l, ∑ m, w l * w m * t l * t m *
      ((S l x * S m x) * (∫ y, C l y * C m y ∂stdN)
        + (C l x + gW (t l)) * (C m x + gW (t m)) * (∫ y, S l y * S m y ∂stdN)) := by
    intro x
    have z1 : ∀ l m, ∫ y, C l y * S m y ∂stdN = 0 := fun l m => cos_sin_std _ _ _
    have z2 : ∀ l m, ∫ y, S l y * C m y ∂stdN = 0 := fun l m => by
      rw [← z1 m l]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
    have i1 : ∀ l m, Integrable (fun y => (S l x * S m x) * (C l y * C m y)) stdN := fun l m =>
      (I _ _ (mC l) (mC m) ⟨_, bC l⟩ ⟨_, bC m⟩).const_mul _
    have i2 : ∀ l m, Integrable (fun y => (S l x * (C m x + gW (t m))) * (C l y * S m y)) stdN := fun l m =>
      (I _ _ (mC l) (mS m) ⟨_, bC l⟩ ⟨_, bS m⟩).const_mul _
    have i3 : ∀ l m, Integrable (fun y => ((C l x + gW (t l)) * S m x) * (S l y * C m y)) stdN := fun l m =>
      (I _ _ (mS l) (mC m) ⟨_, bS l⟩ ⟨_, bC m⟩).const_mul _
    have i4 : ∀ l m, Integrable (fun y => (C l x + gW (t l)) * (C m x + gW (t m)) * (S l y * S m y)) stdN :=
      fun l m => (I _ _ (mS l) (mS m) ⟨_, bS l⟩ ⟨_, bS m⟩).const_mul _
    have i12 : ∀ l m, Integrable (fun y => (S l x * S m x) * (C l y * C m y)
        - (S l x * (C m x + gW (t m))) * (C l y * S m y)) stdN := fun l m => (i1 l m).sub (i2 l m)
    have i123 : ∀ l m, Integrable (fun y => (S l x * S m x) * (C l y * C m y)
        - (S l x * (C m x + gW (t m))) * (C l y * S m y) - ((C l x + gW (t l)) * S m x) * (S l y * C m y)) stdN := fun l m =>
      (i12 l m).sub (i3 l m)
    have i : ∀ l m, Integrable (fun y => w l * w m * t l * t m *
        ((S l x * S m x) * (C l y * C m y) - (S l x * (C m x + gW (t m))) * (C l y * S m y)
          - ((C l x + gW (t l)) * S m x) * (S l y * C m y) + (C l x + gW (t l)) * (C m x + gW (t m)) * (S l y * S m y)))
        stdN := fun l m => ((i123 l m).add (i4 l m)).const_mul _
    simp_rw [e x]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => i l m]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_add (i123 l m) (i4 l m), integral_sub (i12 l m) (i3 l m),
      integral_sub (i1 l m) (i2 l m), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, z1, z2]
    ring
  unfold eta
  simp_rw [inner]
  have j1 : ∀ l m, Integrable (fun x => (S l x * S m x) * (∫ y, C l y * C m y ∂stdN)) stdN := fun l m =>
    (I _ _ (mS l) (mS m) ⟨_, bS l⟩ ⟨_, bS m⟩).mul_const _
  have j2 : ∀ l m, Integrable (fun x => (C l x + gW (t l)) * (C m x + gW (t m))
      * (∫ y, S l y * S m y ∂stdN)) stdN := fun l m => by
    refine Integrable.mul_const ?_ _
    have : ∀ x, (C l x + gW (t l)) * (C m x + gW (t m)) = cos (t l * x) * cos (t m * x) := fun x => by
      simp [hC]
    simp_rw [this]
    exact int_cc (by fun_prop) (by fun_prop)
  have j : ∀ l m, Integrable (fun x => w l * w m * t l * t m * ((S l x * S m x) * (∫ y, C l y * C m y ∂stdN)
      + (C l x + gW (t l)) * (C m x + gW (t m)) * (∫ y, S l y * S m y ∂stdN))) stdN := fun l m =>
    ((j1 l m).add (j2 l m)).const_mul _
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => j l m]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => j l m]
  refine Finset.sum_congr rfl fun m _ => ?_
  have a1 : ∫ x, S l x * S m x ∂stdN = gW (t l) * gW (t m) * sinh (t l * t m) := sin_sin_std _ _
  have a2 : ∫ x, C l x * C m x ∂stdN = gW (t l) * gW (t m) * (cosh (t l * t m) - 1) := ccent_std _ _
  have a3 : ∫ x, (C l x + gW (t l)) * (C m x + gW (t m)) ∂stdN = gW (t l) * gW (t m) * cosh (t l * t m) := by
    rw [← cos_cos_std]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [hC])
  rw [integral_const_mul, integral_add (j1 l m) (j2 l m), integral_mul_const, integral_mul_const, a1, a2, a3]
  ring

/-! #### The partial derivatives at unit variances -/

/-- `(cosh(xr) - 1)^2 + sinh(xr)^2`. -/
noncomputable def bA (x r : ℝ) : ℝ := (cosh (x * r) - 1) ^ 2 + sinh (x * r) ^ 2
/-- First derivative of `bA` in `r`. -/
noncomputable def bA1 (x r : ℝ) : ℝ := 2 * x * (sinh (2 * (x * r)) - sinh (x * r))
/-- Second derivative of `bA` in `r`. -/
noncomputable def bA2 (x r : ℝ) : ℝ := 2 * x * (2 * x * cosh (2 * (x * r)) - x * cosh (x * r))

lemma hasDerivAt_mul_x (x r : ℝ) : HasDerivAt (fun r => x * r) x r := by
  simpa using (hasDerivAt_id r).const_mul x

lemma hasDerivAt_bB (x r : ℝ) : HasDerivAt (fun r => cosh (x * r) - 1) (x * sinh (x * r)) r := by
  refine ((hasDerivAt_mul_x x r).cosh.sub_const 1).congr_deriv ?_
  ring

lemma hasDerivAt_bB1 (x r : ℝ) : HasDerivAt (fun r => x * sinh (x * r)) (x ^ 2 * cosh (x * r)) r := by
  refine ((hasDerivAt_mul_x x r).sinh.const_mul x).congr_deriv ?_
  ring

lemma hasDerivAt_bA (x r : ℝ) : HasDerivAt (bA x) (bA1 x r) r := by
  refine (((hasDerivAt_bB x r).pow 2).add ((hasDerivAt_mul_x x r).sinh.pow 2)).congr_deriv ?_
  unfold bA1
  rw [sinh_two_mul]
  push_cast
  ring

lemma hasDerivAt_bA1 (x r : ℝ) : HasDerivAt (bA1 x) (bA2 x r) r := by
  have h2 : HasDerivAt (fun r => 2 * (x * r)) (2 * x) r := (hasDerivAt_mul_x x r).const_mul 2
  refine ((h2.sinh.sub (hasDerivAt_mul_x x r).sinh).const_mul (2 * x)).congr_deriv ?_
  unfold bA2; ring

/-- `W_lm = w_l w_m g_l^2 g_m^2`. -/
noncomputable def Wg (l m : Fin L) : ℝ := w l * w m * gW (t l) ^ 2 * gW (t m) ^ 2

lemma Phi_one_fun (N : ℕ) (hN : 1 ≤ N) : (fun c => Phi t w N 1 1 c)
    = fun c => ∑ l, ∑ m, Wg t w l m * (2 * (1 - 1 / (N : ℝ)) * bA (t l * t m) c
        + 4 / (N : ℝ) * (cosh (t l * t m * c) - 1)) := by
  funext c
  rw [Phi_one t w N hN]
  unfold quadF quadC quadV Wg bA
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

lemma PhiC_fun (N : ℕ) (hN : 1 ≤ N) : PhiC t w N
    = fun r => ∑ l, ∑ m, Wg t w l m * (2 * (1 - 1 / (N : ℝ)) * bA1 (t l * t m) r
        + 4 / (N : ℝ) * (t l * t m * sinh (t l * t m * r))) := by
  funext r
  unfold PhiC
  rw [Phi_one_fun t w N hN]
  exact (HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun m _ =>
    (((hasDerivAt_bA _ r).const_mul _).add ((hasDerivAt_bB _ r).const_mul _)).const_mul _).deriv

lemma PhiCC_fun (N : ℕ) (hN : 1 ≤ N) : PhiCC t w N
    = fun r => ∑ l, ∑ m, Wg t w l m * (2 * (1 - 1 / (N : ℝ)) * bA2 (t l * t m) r
        + 4 / (N : ℝ) * ((t l * t m) ^ 2 * cosh (t l * t m * r))) := by
  funext r
  have e : PhiCC t w N r = deriv (PhiC t w N) r := rfl
  rw [e, PhiC_fun t w N hN]
  exact (HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun m _ =>
    (((hasDerivAt_bA1 _ r).const_mul _).add ((hasDerivAt_bB1 _ r).const_mul _)).const_mul _).deriv

lemma sF_one (p : Fin L × Fin L) :
    (∀ k : Fin 5, sF t (p, k) 1 = ![gW (t p.1) ^ 2, gW (t p.1) ^ 2, 0, gW (t p.1) ^ 2, 0] k) ∧
    (∀ k : Fin 5, sG t (p, k) 1 = ![gW (t p.2) ^ 2, gW (t p.2) ^ 2, 0, 0, gW (t p.2) ^ 2] k) := by
  have q1 : ∀ a, q 1 a = gW a := fun a => by rw [q, gW, one_mul]
  constructor <;> intro k <;> fin_cases k <;> simp [sF, sG, q1, sq]

lemma sF_deriv (p : Fin L × Fin L) (k : Fin 5) :
    deriv (sF t (p, k)) 1
      = ![-(t p.1 ^ 2) * gW (t p.1) ^ 2, -(t p.1 ^ 2) * gW (t p.1) ^ 2 / 2, -(t p.1 ^ 2) * gW (t p.1) ^ 2 / 2,
          -(t p.1 ^ 2) * gW (t p.1) ^ 2 / 2, -(t p.1 ^ 2) * gW (t p.1) ^ 2 / 2] k := by
  have q1 : ∀ a, q 1 a = gW a := fun a => by rw [q, gW, one_mul]
  have h := hasDerivAt_q (t p.1) 1
  have h1 := h.pow 2
  have h2 := h.const_mul (gW (t p.1))
  have h3 := (h.sub_const (gW (t p.1))).mul h
  refine HasDerivAt.deriv ?_
  fin_cases k <;>
    [refine h1.congr_deriv ?_; refine h2.congr_deriv ?_; refine h3.congr_deriv ?_; refine h2.congr_deriv ?_;
      refine h3.congr_deriv ?_] <;> simp [q1] <;> ring

lemma sG_deriv (p : Fin L × Fin L) (k : Fin 5) :
    deriv (sG t (p, k)) 1
      = ![-(t p.2 ^ 2) * gW (t p.2) ^ 2, -(t p.2 ^ 2) * gW (t p.2) ^ 2 / 2, -(t p.2 ^ 2) * gW (t p.2) ^ 2 / 2,
          -(t p.2 ^ 2) * gW (t p.2) ^ 2 / 2, -(t p.2 ^ 2) * gW (t p.2) ^ 2 / 2] k := by
  have q1 : ∀ a, q 1 a = gW a := fun a => by rw [q, gW, one_mul]
  have h := hasDerivAt_q (t p.2) 1
  have h1 := h.pow 2
  have h2 := h.const_mul (gW (t p.2))
  have h3 := (h.sub_const (gW (t p.2))).mul h
  refine HasDerivAt.deriv ?_
  fin_cases k <;>
    [refine h1.congr_deriv ?_; refine h2.congr_deriv ?_; refine h3.congr_deriv ?_; refine h3.congr_deriv ?_;
      refine h2.congr_deriv ?_] <;> simp [q1] <;> ring

lemma sB_deriv (N : ℕ) (p : Fin L × Fin L) (k : Fin 5) (r : ℝ) :
    deriv (sB t w N (p, k)) r = w p.1 * w p.2 *
      ![2 * (1 - 1 / (N : ℝ)) * bA1 (t p.1 * t p.2) r,
        4 / (N : ℝ) * (t p.1 * t p.2 * sinh (t p.1 * t p.2 * r)),
        4 * (((N : ℝ) - 1) ^ 2 / N) * (t p.1 * t p.2 * sinh (t p.1 * t p.2 * r)),
        -(4 * (1 - 1 / (N : ℝ))) * (t p.1 * t p.2 * sinh (t p.1 * t p.2 * r)),
        -(4 * (1 - 1 / (N : ℝ))) * (t p.1 * t p.2 * sinh (t p.1 * t p.2 * r))] k := by
  have hb := hasDerivAt_bB (t p.1 * t p.2) r
  have ha := hasDerivAt_bA (t p.1 * t p.2) r
  refine HasDerivAt.deriv ?_
  fin_cases k <;>
    [exact (ha.const_mul _).const_mul _; exact (hb.const_mul _).const_mul _; exact (hb.const_mul _).const_mul _;
      exact (hb.const_mul _).const_mul _; exact (hb.const_mul _).const_mul _]

lemma PhiSC_fun (N : ℕ) (r : ℝ) : PhiSC t w N r
    = ∑ l, ∑ m, Wg t w l m * t l ^ 2 * (-(2 * (1 - 1 / (N : ℝ))) * bA1 (t l * t m) r
        + (2 * (1 - 1 / (N : ℝ)) - 2 / (N : ℝ)) * (t l * t m * sinh (t l * t m * r))) := by
  rw [PhiSC_sep, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.sum_univ_five, sF_deriv, (sF_one t (l, m)).2, sB_deriv, Matrix.cons_val, Wg]
  ring

lemma PhiSS_fun (N : ℕ) (hN : 1 ≤ N) (r : ℝ) : PhiSS t w N r
    = 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w r
      + ∑ l, ∑ m, Wg t w l m * (t l * t m) ^ 2 * (2 * (1 - 1 / (N : ℝ)) * bA (t l * t m) r
        + (3 / (N : ℝ) - 2) * (cosh (t l * t m * r) - 1)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [PhiSS_sep, Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold Gam
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.sum_univ_five, sF_deriv, sG_deriv, sB, Matrix.cons_val, Wg, bA]
  field_simp
  ring

/-! #### Taylor bounds -/

lemma taylor_all : ∃ K : ℝ, 0 ≤ K ∧ ∀ (l m : Fin L) (r : ℝ), |r| ≤ 1 →
    |bA (t l * t m) r| ≤ K * r ^ 2 ∧
    |cosh (t l * t m * r) - 1| ≤ K * r ^ 2 ∧
    |cosh (t l * t m * r) - 1 - (t l * t m * r) ^ 2 / 2| ≤ K * r ^ 4 ∧
    |bA1 (t l * t m) r| ≤ K * |r| ∧
    |t l * t m * sinh (t l * t m * r)| ≤ K * |r| ∧
    |bA1 (t l * t m) r - 2 * (t l * t m) ^ 2 * r| ≤ K * |r| ^ 3 ∧
    |t l * t m * sinh (t l * t m * r) - (t l * t m) ^ 2 * r| ≤ K * |r| ^ 3 ∧
    |bA2 (t l * t m) r - 2 * (t l * t m) ^ 2| ≤ K * r ^ 2 ∧
    |(t l * t m) ^ 2 * cosh (t l * t m * r) - (t l * t m) ^ 2| ≤ K * r ^ 2 := by
  set X := ∑ l, ∑ m, |t l * t m| with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set U := 2 * X with hU
  obtain ⟨K0, K00, hK0⟩ := exists_cosh_sinh_bound U
  set c := 1 + K0 * U ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  set E := 1 + c + K0 with hE
  have E1 : 1 ≤ E := by linarith
  have EE : E ≤ E ^ 2 := le_self_pow₀ E1 two_ne_zero
  have cE : c ≤ E := by linarith
  have KE : K0 ≤ E := by linarith
  set K := 1000 * (1 + X) ^ 6 * E ^ 2 with hK
  refine ⟨K, by positivity, fun l m r hr => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t l * t m := ⟨_, rfl⟩
  rw [← hx]
  have hxX : |x| ≤ X := hx ▸ (Finset.single_le_sum (f := fun m => |t l * t m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m)).trans (Finset.single_le_sum (f := fun l => ∑ m, |t l * t m|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  have r0 : (0 : ℝ) ≤ |r| := abs_nonneg _
  -- bounds for one argument `v` with `|v| ≤ U`
  have one : ∀ v : ℝ, |v| ≤ U → |cosh v - 1| ≤ c * v ^ 2 ∧ |sinh v - v| ≤ K0 * |v| ^ 3 ∧
      |cosh v - 1 - v ^ 2 / 2| ≤ K0 * v ^ 4 := by
    intro v hv
    obtain ⟨h1, h2⟩ := hK0 v hv
    have v2 : v ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    refine ⟨?_, ?_, h1⟩
    · have h3 : v ^ 4 ≤ U ^ 2 * v ^ 2 := by
        have := mul_le_mul_of_nonneg_right v2 (sq_nonneg v)
        linarith [this, show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      have h4 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h3 K00))
      have h5 : 0 ≤ cosh v - 1 := sub_nonneg.2 (one_le_cosh v)
      rw [abs_of_nonneg h5, hc]
      nlinarith [h4.2, sq_nonneg v]
    · by_cases hv0 : v = 0
      · simp [hv0]
      have av : 0 < |v| := abs_pos.2 hv0
      have key : 2 * |v| ≤ |sinh v + v| := by
        rcases le_total 0 v with h | h
        · have := self_le_sinh_iff.2 h
          rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ sinh v + v)]; linarith
        · have := sinh_le_self_iff.2 h
          rw [abs_of_nonpos h, abs_of_nonpos (by linarith : sinh v + v ≤ 0)]; linarith
      have e : sinh v ^ 2 - v ^ 2 = (sinh v - v) * (sinh v + v) := by ring
      rw [e, abs_mul] at h2
      have h6 : |sinh v - v| * (2 * |v|) ≤ K0 * v ^ 4 :=
        (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans h2
      have e4 : v ^ 4 = |v| ^ 3 * |v| := by
        rw [← pow_succ]; exact (Even.pow_abs (by decide) v).symm
      rw [e4] at h6
      have : |sinh v - v| * 2 ≤ K0 * |v| ^ 3 := by
        refine le_of_mul_le_mul_right ?_ av
        linarith
      linarith [abs_nonneg (sinh v - v)]
  have xr : |x * r| ≤ X * |r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxX r0
  have xrU : |x * r| ≤ U := by
    refine xr.trans ((mul_le_of_le_one_right X0 hr).trans ?_); rw [hU]; linarith
  have xr2 : |2 * (x * r)| ≤ 2 * X * |r| := by
    rw [abs_mul, abs_of_nonneg ((zero_le_two : (0 : ℝ) ≤ 2)), mul_assoc]
    exact mul_le_mul_of_nonneg_left xr zero_le_two
  have xr2U : |2 * (x * r)| ≤ U := xr2.trans (mul_le_of_le_one_right (by positivity) hr)
  obtain ⟨a1, a2, a3⟩ := one _ xrU
  obtain ⟨b1, b2, _⟩ := one _ xr2U
  set Y := 1 + X with hY
  have Y1 : 1 ≤ Y := by linarith
  have XY : X ≤ Y := by linarith
  have xY : |x| ≤ Y := hxX.trans XY
  have xrY : |x * r| ≤ Y * |r| := xr.trans (mul_le_mul_of_nonneg_right XY r0)
  have xr2Y : |2 * (x * r)| ≤ 2 * Y * |r| :=
    xr2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left XY zero_le_two) r0)
  have e2 : (x * r) ^ 2 ≤ Y ^ 2 * r ^ 2 := by
    rw [← sq_abs, ← sq_abs r, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) xrY 2
  have e3 : |x * r| ^ 3 ≤ Y ^ 3 * |r| ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) xrY 3
  have e4 : (x * r) ^ 4 ≤ Y ^ 4 * r ^ 4 := by
    have := pow_le_pow_left₀ (sq_nonneg _) e2 2
    calc (x * r) ^ 4 = ((x * r) ^ 2) ^ 2 := by ring
      _ ≤ (Y ^ 2 * r ^ 2) ^ 2 := this
      _ = Y ^ 4 * r ^ 4 := by ring
  have f3 : |2 * (x * r)| ^ 3 ≤ 8 * Y ^ 3 * |r| ^ 3 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) xr2Y 3).trans_eq ?_; ring
  have f2 : (2 * (x * r)) ^ 2 ≤ 4 * Y ^ 2 * r ^ 2 := by
    rw [mul_pow]; nlinarith [e2]
  have r2 : (0 : ℝ) ≤ r ^ 2 := sq_nonneg r
  have big : ∀ (a : ℝ) (n : ℕ), a ≤ 1000 * E ^ 2 → n ≤ 6 → a * Y ^ n ≤ K := by
    intro a n ha hn
    calc a * Y ^ n ≤ (1000 * E ^ 2) * Y ^ 6 :=
          mul_le_mul ha (pow_le_pow_right₀ Y1 hn) (by positivity) (by positivity)
      _ = K := by rw [hK]; ring
  have bigr : ∀ (z a : ℝ) (n : ℕ) (w : ℝ), 0 ≤ w → z ≤ a * Y ^ n * w → a ≤ 1000 * E ^ 2 → n ≤ 6 → z ≤ K * w :=
    fun z a n w hw h ha hn => h.trans (mul_le_mul_of_nonneg_right (big a n ha hn) hw)
  have C1 : |cosh (x * r) - 1| ≤ c * Y ^ 2 * r ^ 2 := by
    exact a1.trans ((mul_le_mul_of_nonneg_left e2 c0).trans_eq (by ring))
  have C2 : |cosh (2 * (x * r)) - 1| ≤ 4 * c * Y ^ 2 * r ^ 2 := by
    refine b1.trans ((mul_le_mul_of_nonneg_left f2 c0).trans_eq ?_); ring
  have S1 : |sinh (x * r) - x * r| ≤ K0 * Y ^ 3 * |r| ^ 3 := by
    exact a2.trans ((mul_le_mul_of_nonneg_left e3 K00).trans_eq (by ring))
  have S2 : |sinh (2 * (x * r)) - 2 * (x * r)| ≤ 8 * K0 * Y ^ 3 * |r| ^ 3 := by
    refine b2.trans ((mul_le_mul_of_nonneg_left f3 K00).trans_eq ?_); ring
  have r3 : |r| ^ 3 ≤ |r| := by
    calc |r| ^ 3 ≤ |r| ^ 1 := pow_le_pow_of_le_one r0 hr (by norm_num)
      _ = |r| := pow_one _
  have S1' : |sinh (x * r)| ≤ (K0 * Y ^ 3 + Y) * |r| := by
    have h := abs_add_le (sinh (x * r) - x * r) (x * r)
    rw [sub_add_cancel] at h
    refine h.trans ?_
    have := S1.trans (mul_le_mul_of_nonneg_left r3 (by positivity : (0 : ℝ) ≤ K0 * Y ^ 3))
    linarith [xrY]
  have S2' : |sinh (2 * (x * r))| ≤ (8 * K0 * Y ^ 3 + 2 * Y) * |r| := by
    have h := abs_add_le (sinh (2 * (x * r)) - 2 * (x * r)) (2 * (x * r))
    rw [sub_add_cancel] at h
    refine h.trans ?_
    have := S2.trans (mul_le_mul_of_nonneg_left r3 (by positivity : (0 : ℝ) ≤ 8 * K0 * Y ^ 3))
    linarith [xr2Y]
  have x2 : x ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) xY 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : sinh (x * r) ^ 2 ≤ ((K0 * Y ^ 3 + Y) * |r|) ^ 2 := by
      rw [← sq_abs (sinh _)]; exact pow_le_pow_left₀ (abs_nonneg _) S1' 2
    have hA : bA x r = 2 * cosh (x * r) * (cosh (x * r) - 1) := by
      unfold bA; rw [sinh_sq]; ring
    have hch : cosh (x * r) ≤ 1 + c * Y ^ 2 := by
      have := (abs_le.1 C1).2
      have h1 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hr
      have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ c * Y ^ 2) h1
      linarith
    rw [hA, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * cosh (x * r))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hch zero_le_two) C1 (abs_nonneg _) (by positivity)).trans ?_
    have e : 2 * (1 + c * Y ^ 2) * (c * Y ^ 2 * r ^ 2) = (2 * c * Y ^ 2 + 2 * c ^ 2 * Y ^ 4) * r ^ 2 := by ring
    rw [e]
    have h1 : c ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ c0 cE 2
    have Y24 : Y ^ 2 ≤ Y ^ 4 := pow_le_pow_right₀ Y1 (by norm_num)
    refine bigr _ (2 * c + 2 * c ^ 2) 4 _ r2 (mul_le_mul_of_nonneg_right ?_ r2) (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left Y24 (by positivity : (0 : ℝ) ≤ 2 * c)
    linarith
  · exact bigr _ c 2 _ r2 C1 (by linarith) (by norm_num)
  · have h : |cosh (x * r) - 1 - (x * r) ^ 2 / 2| ≤ K0 * Y ^ 4 * r ^ 4 :=
      a3.trans ((mul_le_mul_of_nonneg_left e4 K00).trans_eq (by ring))
    exact bigr _ K0 4 _ (by positivity) h (by linarith) (by norm_num)
  · have h : |bA1 x r| ≤ (18 * K0 * Y ^ 4 + 6 * Y ^ 2) * |r| := by
      unfold bA1
      rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      have h1 := (abs_sub (sinh (2 * (x * r))) (sinh (x * r))).trans (add_le_add S2' S1')
      refine (mul_le_mul (mul_le_mul_of_nonneg_left xY zero_le_two) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have Y24 : Y ^ 2 ≤ Y ^ 4 := pow_le_pow_right₀ Y1 (by norm_num)
    refine bigr _ (18 * K0 + 6) 4 _ r0 (h.trans (mul_le_mul_of_nonneg_right ?_ r0)) (by linarith) (by norm_num)
    linarith
  · have h : |x * sinh (x * r)| ≤ (K0 * Y ^ 4 + Y ^ 2) * |r| := by
      rw [abs_mul]
      refine (mul_le_mul xY S1' (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have Y24 : Y ^ 2 ≤ Y ^ 4 := pow_le_pow_right₀ Y1 (by norm_num)
    refine bigr _ (K0 + 1) 4 _ r0 (h.trans (mul_le_mul_of_nonneg_right ?_ r0)) (by linarith) (by norm_num)
    linarith
  · have h : |bA1 x r - 2 * x ^ 2 * r| ≤ 18 * K0 * Y ^ 4 * |r| ^ 3 := by
      have e : bA1 x r - 2 * x ^ 2 * r
          = 2 * x * ((sinh (2 * (x * r)) - 2 * (x * r)) - (sinh (x * r) - x * r)) := by unfold bA1; ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      have h1 := (abs_sub (sinh (2 * (x * r)) - 2 * (x * r)) (sinh (x * r) - x * r)).trans (add_le_add S2 S1)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left xY zero_le_two) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact bigr _ (18 * K0) 4 _ (by positivity) h (by linarith) (by norm_num)
  · have h : |x * sinh (x * r) - x ^ 2 * r| ≤ K0 * Y ^ 4 * |r| ^ 3 := by
      have e : x * sinh (x * r) - x ^ 2 * r = x * (sinh (x * r) - x * r) := by ring
      rw [e, abs_mul]
      refine (mul_le_mul xY S1 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact bigr _ K0 4 _ (by positivity) h (by linarith) (by norm_num)
  · have h : |bA2 x r - 2 * x ^ 2| ≤ 18 * c * Y ^ 4 * r ^ 2 := by
      have e : bA2 x r - 2 * x ^ 2
          = 2 * x ^ 2 * (2 * (cosh (2 * (x * r)) - 1) - (cosh (x * r) - 1)) := by unfold bA2; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x ^ 2)]
      have h1 : |2 * (cosh (2 * (x * r)) - 1) - (cosh (x * r) - 1)| ≤ 9 * c * Y ^ 2 * r ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        linarith
      refine (mul_le_mul (mul_le_mul_of_nonneg_left x2 zero_le_two) h1 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact bigr _ (18 * c) 4 _ r2 h (by linarith) (by norm_num)
  · have h : |x ^ 2 * cosh (x * r) - x ^ 2| ≤ c * Y ^ 4 * r ^ 2 := by
      have e : x ^ 2 * cosh (x * r) - x ^ 2 = x ^ 2 * (cosh (x * r) - 1) := by ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg x)]
      refine (mul_le_mul x2 C1 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact bigr _ c 4 _ r2 h (by linarith) (by norm_num)

/-! #### Moments of `r = a·a'` -/

section Moments6

variable {K : ℕ}

lemma Er_eq (hK : 0 < K) {f : ℝ → ℝ} (hf : Continuous f) :
    Er K f = ∫ p, f (p.1 ⬝ᵥ p.2) ∂(uniformSphere K).prod (uniformSphere K) := by
  have := prob_uniform hK
  have c : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) => f (p.1 ⬝ᵥ p.2) :=
    hf.comp (by unfold dotProduct; fun_prop)
  rw [integral_prod _ (int_cont2 hK c)]
  rfl

lemma Er_int (hK : 0 < K) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => f (p.1 ⬝ᵥ p.2))
      ((uniformSphere K).prod (uniformSphere K)) :=
  int_cont2 hK (hf.comp (by unfold dotProduct; fun_prop))

lemma Er_add (hK : 0 < K) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Er K (fun r => f r + g r) = Er K f + Er K g := by
  rw [Er_eq hK (f := fun r => f r + g r) (hf.add hg), Er_eq hK hf, Er_eq hK hg, integral_add (Er_int hK hf) (Er_int hK hg)]

lemma Er_smul (hK : 0 < K) {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Er K (fun r => c * f r) = c * Er K f := by
  rw [Er_eq hK (f := fun r => c * f r) (continuous_const.mul hf), Er_eq hK hf, integral_const_mul]

lemma Er_le (hK : 0 < K) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r, |r| ≤ 1 → |f r| ≤ g r) : |Er K f| ≤ Er K g := by
  rw [Er_eq hK hf, Er_eq hK hg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (Er_int hK hg) ?_
  filter_upwards [unit_pair hK] with p hp
  exact h _ (dot_unit_le hp.1 hp.2)

lemma Er_one (hK : 0 < K) : Er K (fun _ => 1) = 1 := by
  have := prob_uniform hK
  rw [Er_eq hK continuous_const]
  simp

lemma Er_two (hK : 0 < K) : Er K (fun r => r ^ 2) = 1 / K := by
  have := prob_uniform hK
  exact moment_two (uniform_unit hK) (second_of_fourth (uniform_unit hK) (uniform_fourth_moments hK))

lemma Er_four (hK : 0 < K) : Er K (fun r => r ^ 4) = 3 / ((K : ℝ) * (K + 2)) := by
  have := prob_uniform hK
  exact moment_four (uniform_unit hK) (uniform_fourth_moments hK)

/-- `E[x^6]` for a standard normal `x`. -/
noncomputable def c6 : ℝ := ∫ x, x ^ 6 ∂stdN

lemma c6_nonneg : 0 ≤ c6 := integral_nonneg fun x => by
  have : x ^ 6 = (x ^ 3) ^ 2 := by ring
  simp only [Pi.zero_apply, this]
  positivity

/-- `E r^6 ≤ c_6 / K^3`: compare `a·g` for a standard normal `g` with `|g| (a·g/|g|)`. -/
lemma Er_six (hK : 0 < K) : Er K (fun r => r ^ 6) ≤ c6 / (K : ℝ) ^ 3 := by
  have := prob_uniform hK
  set ν := uniformSphere K with hν
  have mdot : Measurable fun p : (Fin K → ℝ) × (Fin K → ℝ) => (p.1 ⬝ᵥ p.2) ^ 6 := by
    unfold dotProduct; fun_prop
  -- integrability
  have coord : ∀ i : Fin K, MemLp (fun g : Fin K → ℝ => g i) 6 (stdPi K) := fun i => by
    have h : MemLp (fun x : ℝ => x) 6 stdN := memLp_id_gaussianReal 6
    exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K => stdN) i)
  have LS : MemLp (fun g : Fin K → ℝ => ∑ i, |g i|) 6 (stdPi K) :=
    memLp_finsetSum _ fun i _ => (coord i).abs
  have iS : Integrable (fun g : Fin K → ℝ => (∑ i, |g i|) ^ 6) (stdPi K) := by
    have h := LS.integrable_norm_pow (p := 6) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun g => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (g i))]
  have I : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => (p.1 ⬝ᵥ p.2) ^ 6) (ν.prod (stdPi K)) := by
    refine (iS.comp_snd ν).mono' mdot.aestronglyMeasurable ?_
    have U : ∀ᵐ p ∂ν.prod (stdPi K), p.1 ⬝ᵥ p.1 = 1 :=
      Measure.quasiMeasurePreserving_fst.ae (uniform_unit hK)
    filter_upwards [U] with p hp
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 6
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_coord_le hp i)
  have lhs : ∫ a, ∫ g, (a ⬝ᵥ g) ^ 6 ∂stdPi K ∂ν = c6 := by
    have e : ∀ᵐ a ∂ν, ∫ g, (a ⬝ᵥ g) ^ 6 ∂stdPi K = c6 := by
      filter_upwards [uniform_unit hK] with a ha
      have m : Measurable fun g : Fin K → ℝ => a ⬝ᵥ g := by unfold dotProduct; fun_prop
      unfold c6
      rw [← map_slice ha, integral_map m.aemeasurable (by fun_prop)]
    rw [integral_congr_ae e]
    simp
  set m6 := Er K (fun r => r ^ 6) with hm6
  have m60 : 0 ≤ m6 := by
    rw [hm6, Er_eq hK (by fun_prop)]
    exact integral_nonneg fun p => by
      have : (p.1 ⬝ᵥ p.2) ^ 6 = ((p.1 ⬝ᵥ p.2) ^ 3) ^ 2 := by ring
      simp only [Pi.zero_apply, this]
      positivity
  have rhs : ∀ g : Fin K → ℝ, ∫ a, (a ⬝ᵥ g) ^ 6 ∂ν = (g ⬝ᵥ g) ^ 3 * m6 := by
    intro g
    by_cases h0 : g = 0
    · simp [h0]
    have pos : 0 < g ⬝ᵥ g :=
      lt_of_le_of_ne (dot_self_nonneg' _) fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
    set b := (√(g ⬝ᵥ g))⁻¹ • g with hb
    have b1 : b ⬝ᵥ b = 1 := unit_of pos
    have gb : g = √(g ⬝ᵥ g) • b := by
      rw [hb, smul_smul, mul_inv_cancel₀ (sqrt_pos.2 pos).ne', one_smul]
    have e : ∀ a : Fin K → ℝ, (a ⬝ᵥ g) ^ 6 = (g ⬝ᵥ g) ^ 3 * (b ⬝ᵥ a) ^ 6 := fun a => by
      conv_lhs => rw [gb]
      rw [dotProduct_smul, smul_eq_mul, mul_pow, dotProduct_comm a b]
      congr 1
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt pos.le]
    simp_rw [e]
    rw [integral_const_mul, inner_eq_Er (fun r => r ^ 6) (measurable_id.pow_const 6) hK b b1]
  have swap := integral_integral_swap (f := fun (a g : Fin K → ℝ) => (a ⬝ᵥ g) ^ 6) (μ := ν) (ν := stdPi K) I
  rw [lhs] at swap
  simp_rw [rhs] at swap
  rw [integral_mul_const] at swap
  -- `E |g|^6 ≥ K^3`
  have i2 : ∀ i : Fin K, Integrable (fun g : Fin K → ℝ => g i * g i) (stdPi K) := fun i => by
    have h : MemLp (fun g : Fin K → ℝ => g i) 2 (stdPi K) := (coord i).mono_exponent (by norm_num)
    exact h.integrable_mul h
  have sq1 : ∫ x : ℝ, x * x ∂stdN = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
    simpa [sq] using h
  have Eg : ∫ g : Fin K → ℝ, g ⬝ᵥ g ∂stdPi K = K := by
    unfold dotProduct
    rw [integral_finsetSum _ fun i _ => i2 i]
    have e : ∀ i : Fin K, ∫ g : Fin K → ℝ, g i * g i ∂stdPi K = 1 := fun i => by
      have h := (measurePreserving_eval (fun _ : Fin K => stdN) i).map_eq
      rw [← sq1]
      conv_rhs => rw [← h]
      rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    simp [e]
  have i6 : Integrable (fun g : Fin K → ℝ => (g ⬝ᵥ g) ^ 3) (stdPi K) := by
    have m : Measurable fun g : Fin K → ℝ => (g ⬝ᵥ g) ^ 3 := by unfold dotProduct; fun_prop
    refine iS.mono' m.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (dot_self_nonneg' g),
      show (∑ i, |g i|) ^ 6 = ((∑ i, |g i|) ^ 2) ^ 3 by ring]
    refine pow_le_pow_left₀ (dot_self_nonneg' g) ?_ 3
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |g i|) fun i _ => abs_nonneg _
    simpa [dotProduct, sq_abs, sq] using h
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have low : (K : ℝ) ^ 3 ≤ ∫ g : Fin K → ℝ, (g ⬝ᵥ g) ^ 3 ∂stdPi K := by
    have ig : Integrable (fun g : Fin K → ℝ => g ⬝ᵥ g) (stdPi K) := by
      unfold dotProduct; exact integrable_finsetSum _ fun i _ => i2 i
    have il : Integrable (fun g : Fin K → ℝ => 3 * (K : ℝ) ^ 2 * (g ⬝ᵥ g) - 2 * (K : ℝ) ^ 3) (stdPi K) :=
      (ig.const_mul _).sub (integrable_const _)
    have h := integral_mono il i6 fun g => by
      have y0 := dot_self_nonneg' g
      nlinarith [mul_nonneg (sq_nonneg (g ⬝ᵥ g - K)) (by positivity : (0 : ℝ) ≤ g ⬝ᵥ g + 2 * K)]
    rw [integral_sub (ig.const_mul _) (integrable_const _), integral_const_mul, Eg] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith [show 3 * (K : ℝ) ^ 2 * K - 2 * (K : ℝ) ^ 3 = (K : ℝ) ^ 3 by ring]
  rw [le_div_iff₀ (by positivity)]
  calc m6 * (K : ℝ) ^ 3 ≤ m6 * ∫ g : Fin K → ℝ, (g ⬝ᵥ g) ^ 3 ∂stdPi K := mul_le_mul_of_nonneg_left low m60
    _ = c6 := by rw [mul_comm]; exact swap.symm

end Moments6

/-! #### Bounds on the partial derivatives, uniform in `N` -/

lemma quadS2_sq : quadS2 t w ^ 2 = ∑ l, ∑ m, Wg t w l m * (t l * t m) ^ 2 := by
  unfold quadS2 Wg
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

lemma abs_sum2 {a b : Fin L → Fin L → ℝ} (h : ∀ l m, |a l m| ≤ b l m) :
    |∑ l, ∑ m, a l m| ≤ ∑ l, ∑ m, b l m :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => h l m))

lemma partial_bounds : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, |r| ≤ 1 →
    |PhiC t w N r - 4 * quadS2 t w ^ 2 * r| ≤ B * |r| ^ 3 ∧
    |PhiCC t w N r - 4 * quadS2 t w ^ 2| ≤ B * r ^ 2 ∧
    |PhiSC t w N r| ≤ B * |r| ∧
    |PhiSS t w N r - 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w r| ≤ B * r ^ 2 ∧
    |PhiC t w N 1 - 4 * eta t w| ≤ B / N ∧
    |Gam t w r - D2 t w ^ 2 / 2 * r ^ 2| ≤ B * r ^ 4 := by
  obtain ⟨K, K0, hK⟩ := taylor_all t
  set T := ∑ l, ∑ m, |Wg t w l m| * (1 + (t l * t m) ^ 2 + t l ^ 2) with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨10 * K * T, by positivity, fun N hN r hr => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0 : ℝ) < N := by linarith
  set θ := 1 / (N : ℝ) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one N0]; exact N1
  have h4 : 4 / (N : ℝ) = 4 * θ := by rw [hθ]; ring
  have h3 : 3 / (N : ℝ) = 3 * θ := by rw [hθ]; ring
  have h2 : 2 / (N : ℝ) = 2 * θ := by rw [hθ]; ring
  have c1 : |2 * (1 - θ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have c2 : |4 * θ| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  -- the common summation step
  have S : ∀ (a : Fin L → Fin L → ℝ) (e : ℝ), 0 ≤ e →
      (∀ l m, |a l m| ≤ |Wg t w l m| * (1 + (t l * t m) ^ 2 + t l ^ 2) * (10 * K * e)) →
      |∑ l, ∑ m, a l m| ≤ 10 * K * T * e := by
    intro a e he h
    refine (abs_sum2 h).trans_eq ?_
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have S' : ∀ (l m : Fin L) (f y e : ℝ), 0 ≤ e → 0 ≤ f → f ≤ 1 + (t l * t m) ^ 2 + t l ^ 2 → |y| ≤ 10 * K * e →
      |Wg t w l m * f * y| ≤ |Wg t w l m| * (1 + (t l * t m) ^ 2 + t l ^ 2) * (10 * K * e) := by
    intro l m f y e he f0 hf hy
    rw [abs_mul, abs_mul, abs_of_nonneg f0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hy (abs_nonneg _) (by positivity)
  have one_le : ∀ l m : Fin L, (1 : ℝ) ≤ 1 + (t l * t m) ^ 2 + t l ^ 2 := fun l m => by
    nlinarith [sq_nonneg (t l * t m), sq_nonneg (t l)]
  have mix : ∀ (α β y z e : ℝ), |α| ≤ 2 → |β| ≤ 4 → 0 ≤ e → |y| ≤ K * e → |z| ≤ K * e →
      |α * y + β * z| ≤ 10 * K * e := by
    intro α β y z e hα hβ he hy hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hα hy (abs_nonneg _) zero_le_two
    have h2' := mul_le_mul hβ hz (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have : 0 ≤ K * e := by positivity
    nlinarith [h1, h2']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : PhiC t w N r - 4 * quadS2 t w ^ 2 * r = ∑ l, ∑ m, Wg t w l m * 1 *
        (2 * (1 - θ) * (bA1 (t l * t m) r - 2 * (t l * t m) ^ 2 * r)
          + 4 * θ * (t l * t m * sinh (t l * t m * r) - (t l * t m) ^ 2 * r)) := by
      rw [PhiC_fun t w N hN, quadS2_sq]
      simp only [h4, ← hθ]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    refine S _ _ (by positivity) fun l m => ?_
    obtain ⟨_, _, _, _, _, q6, q7, _, _⟩ := hK l m r hr
    exact S' l m 1 _ _ (by positivity) zero_le_one (one_le l m) (mix _ _ _ _ _ c1 c2 (by positivity) q6 q7)
  · have e : PhiCC t w N r - 4 * quadS2 t w ^ 2 = ∑ l, ∑ m, Wg t w l m * 1 *
        (2 * (1 - θ) * (bA2 (t l * t m) r - 2 * (t l * t m) ^ 2)
          + 4 * θ * ((t l * t m) ^ 2 * cosh (t l * t m * r) - (t l * t m) ^ 2)) := by
      rw [PhiCC_fun t w N hN, quadS2_sq]
      simp only [h4, ← hθ]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    refine S _ _ (by positivity) fun l m => ?_
    obtain ⟨_, _, _, _, _, _, _, q8, q9⟩ := hK l m r hr
    exact S' l m 1 _ _ (by positivity) zero_le_one (one_le l m) (mix _ _ _ _ _ c1 c2 (by positivity) q8 q9)
  · rw [PhiSC_fun]
    refine S _ _ (abs_nonneg _) fun l m => ?_
    obtain ⟨_, _, _, q4, q5, _, _, _, _⟩ := hK l m r hr
    simp only [h2, ← hθ]
    refine S' l m (t l ^ 2) _ _ (abs_nonneg _) (sq_nonneg _) ?_ (mix _ _ _ _ _ ?_ ?_ (abs_nonneg _) q4 q5)
    · nlinarith [sq_nonneg (t l * t m)]
    · rw [abs_neg]; exact c1
    · rw [abs_le]; constructor <;> linarith
  · rw [PhiSS_fun t w N hN, add_sub_cancel_left]
    refine S _ _ (sq_nonneg r) fun l m => ?_
    obtain ⟨q1, q2, _, _, _, _, _, _, _⟩ := hK l m r hr
    simp only [h3, ← hθ]
    refine S' l m _ _ _ (sq_nonneg r) (sq_nonneg _) ?_ (mix _ _ _ _ _ c1 ?_ (sq_nonneg r) q1 q2)
    · nlinarith [sq_nonneg (t l)]
    · rw [abs_le]; constructor <;> linarith
  · have e : PhiC t w N 1 - 4 * eta t w = θ * ∑ l, ∑ m, Wg t w l m * 1 *
        ((-2) * bA1 (t l * t m) 1 + 4 * (t l * t m * sinh (t l * t m * 1))) := by
      rw [PhiC_fun t w N hN, eta_eq]
      simp only [h4, ← hθ]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      unfold bA1 Wg
      rw [mul_one, sinh_two_mul]
      ring
    rw [e, abs_mul, abs_of_nonneg θ0, show 10 * K * T / (N : ℝ) = θ * (10 * K * T * 1) by rw [hθ]; ring]
    refine mul_le_mul_of_nonneg_left (S _ _ zero_le_one fun l m => ?_) θ0
    obtain ⟨_, _, _, q4, q5, _, _, _, _⟩ := hK l m 1 (by simp)
    rw [abs_one] at q4 q5
    refine S' l m 1 _ _ zero_le_one zero_le_one (one_le l m) (mix _ _ _ _ _ ?_ ?_ zero_le_one q4 q5)
    · rw [abs_neg, abs_two]
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  · have e : Gam t w r - D2 t w ^ 2 / 2 * r ^ 2 = ∑ l, ∑ m, Wg t w l m * (t l * t m) ^ 2 *
        ((cosh (t l * t m * r) - 1 - (t l * t m * r) ^ 2 / 2) / 4) := by
      have d : D2 t w ^ 2 = (∑ l, ∑ m, Wg t w l m * (t l * t m) ^ 4) / 4 := by
        unfold D2 Wg
        rw [div_pow, sq (∑ l, _), Finset.sum_mul_sum]
        norm_num
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
      rw [d]
      unfold Gam
      simp only [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      unfold Wg; ring
    rw [e]
    have r4 : 0 ≤ r ^ 4 := by positivity
    refine S _ _ r4 fun l m => ?_
    obtain ⟨_, _, q3, _, _, _, _, _, _⟩ := hK l m r hr
    refine S' l m _ _ _ r4 (sq_nonneg _) (by nlinarith [sq_nonneg (t l)]) ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have : 0 ≤ K * r ^ 4 := by positivity
    linarith [abs_nonneg (cosh (t l * t m * r) - 1 - (t l * t m * r) ^ 2 / 2)]

lemma continuous_Gam : Continuous (Gam t w) := by unfold Gam; fun_prop

lemma cm {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun r => f r * g r := hf.mul hg

/-! #### The leading form -/

attribute [local irreducible] PhiC PhiCC PhiSC PhiSS Gam Er eta rho quadS2 D2 gam in
set_option maxHeartbeats 8000000 in
include t w in
/-- **Proposition 4, leading form.** One constant `C`, depending only on the knots and weights, for all
`K ≥ 2`, `M, N ≥ 1` and all admissible `Δ`. -/
theorem var_shape_leading : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K M N : ℕ), 2 ≤ K → 1 ≤ M → 1 ≤ N →
    ∀ Δ : Matrix (Fin K) (Fin K) ℝ, Δ.IsSymm → Δ.trace = 0 → ∑ i, ∑ j, Δ i j ^ 2 = 1 →
    |Var[fun ω => dS t w Δ ω; slicedLaw K M N]
        - (4 * eta t w / ((M : ℝ) * K) + 32 * N * gam t w / ((M : ℝ) * K * (K + 2))
            + (8 * quadS2 t w ^ 2 * (K : ℝ) ^ 2 + 32 * D2 t w ^ 2 * N) / (K : ℝ) ^ 4)|
      ≤ C * (1 / ((M : ℝ) * K) * (1 / N + 1 / K) + 1 / (K : ℝ) ^ 3
          + N / (K : ℝ) ^ 4 * (1 / K + 1 / M)) := by
  obtain ⟨B, B0, hB⟩ := partial_bounds t w
  set S := quadS2 t w ^ 2 with hS
  set D := D2 t w ^ 2 with hD
  set G := |gam t w| with hG
  have S0 : 0 ≤ S := sq_nonneg _
  have D0 : 0 ≤ D := sq_nonneg _
  have G0 : 0 ≤ G := abs_nonneg _
  have c60 := c6_nonneg
  set C1 := 96 * G + 32 * B + 8 * S * 2 + 2 * (4 * B + 4 * B + 4 * S + 4 * B + 4 * S) with hC1
  set C2 := 2000 * (D + B + B * c6 + S) with hC2
  have C10 : 0 ≤ C1 := by positivity
  have C20 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2 + 8 * S + 32 * D, by positivity, fun K M N hK hM hN Δ hΔ htr hfr => ?_⟩
  have hK0 : 0 < K := by omega
  have kk : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have mm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have nn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have k0 : (0 : ℝ) < K := by linarith
  have m0 : (0 : ℝ) < M := by linarith
  have n0 : (0 : ℝ) < N := by linarith
  have k1 : (0 : ℝ) < K - 1 := by linarith
  set k := (K : ℝ) with hk
  set ρ := rho K with hρ
  have ρ0 : 0 ≤ ρ := by rw [hρ]; unfold rho; positivity
  have ρk : ρ ≤ 2 / k ^ 2 := by
    rw [hρ]; unfold rho
    refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
    rw [← hk]; nlinarith
  have ρv : ρ = 2 / (k * (k + 2)) := by rw [hρ, hk]; unfold rho; rfl
  have inv1 : 1 / (k - 1) ≤ 2 / k := by
    rw [div_le_div_iff₀ k1 k0]; linarith
  set θ := 1 / (N : ℝ) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one n0]; exact nn
  have Nq : ((N : ℝ) - 1) ^ 2 / N = N - 2 + θ := by rw [hθ]; field_simp; ring
  -- continuity
  have cC := continuous_PhiC t w N
  have cCC := continuous_PhiCC t w N
  have cSC := continuous_PhiSC t w N
  have cSS := continuous_PhiSS t w N
  have cG := continuous_Gam t w
  have cP : Continuous (P2 K) := by unfold P2; fun_prop
  -- values at `r = 1`
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hB N hN 1 (by simp)
  simp only [abs_one, one_pow, mul_one] at u1 u2 u3 u4 u5 u6
  have γG : |gam t w| = G := rfl
  have Gg : Gam t w 1 = gam t w := by unfold gam; rfl
  -- the first bracket
  set b1 := ρ * (4 * PhiSS t w N 1 + 4 * PhiSC t w N 1 + PhiCC t w N 1) + PhiC t w N 1 / k + 4 * ρ * S with hb1
  set e1 := b1 - 4 * eta t w / k - 32 * N * gam t w / (k * (k + 2)) with he1
  have E1 : |e1| ≤ C1 * (1 / k * (θ + 1 / k)) := by
    set x1 := PhiSS t w N 1 - 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w 1 with hx1
    have v : e1 = ρ * (16 * gam t w * (θ - 2) + 4 * x1 + 4 * PhiSC t w N 1 + PhiCC t w N 1 + 4 * S)
        + (PhiC t w N 1 - 4 * eta t w) / k := by
      have h32 : 32 * N * gam t w / (k * (k + 2)) = 16 * N * gam t w * ρ := by rw [ρv]; ring
      rw [he1, hb1, h32, hx1, Nq, Gg]; ring
    have inner : |16 * gam t w * (θ - 2) + 4 * x1 + 4 * PhiSC t w N 1 + PhiCC t w N 1 + 4 * S|
        ≤ 32 * G + 4 * B + 4 * B + (B + 4 * S) + 4 * S := by
      have a1 : |16 * gam t w * (θ - 2)| ≤ 32 * G := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), γG]
        have : |θ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        nlinarith
      have a2 : |PhiCC t w N 1| ≤ B + 4 * S := by
        have h := abs_add_le (PhiCC t w N 1 - 4 * S) (4 * S)
        rw [sub_add_cancel, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * S)] at h
        linarith
      have h4 : |4 * x1| ≤ 4 * B := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith
      have h5 : |4 * PhiSC t w N 1| ≤ 4 * B := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith
      have h6 : |4 * S| = 4 * S := abs_of_nonneg (by positivity)
      have t1 := abs_add_le (16 * gam t w * (θ - 2) + 4 * x1 + 4 * PhiSC t w N 1 + PhiCC t w N 1) (4 * S)
      have t2 := abs_add_le (16 * gam t w * (θ - 2) + 4 * x1 + 4 * PhiSC t w N 1) (PhiCC t w N 1)
      have t3 := abs_add_le (16 * gam t w * (θ - 2) + 4 * x1) (4 * PhiSC t w N 1)
      have t4 := abs_add_le (16 * gam t w * (θ - 2)) (4 * x1)
      linarith
    have last : |(PhiC t w N 1 - 4 * eta t w) / k| ≤ B * θ / k := by
      rw [abs_div, abs_of_pos k0]
      refine div_le_div_of_nonneg_right ?_ k0.le
      rw [hθ, mul_one_div]; exact u5
    rw [v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ρ0]
    refine (add_le_add (mul_le_mul ρk inner (abs_nonneg _) (by positivity)) last).trans ?_
    have h1 : B ≤ C1 := by rw [hC1]; linarith
    have h2 : 2 * (32 * G + 4 * B + 4 * B + (B + 4 * S) + 4 * S) ≤ C1 := by rw [hC1]; linarith
    have e : C1 * (1 / k * (θ + 1 / k)) = C1 / k ^ 2 + C1 * θ / k := by field_simp; ring
    have e' : 2 / k ^ 2 * (32 * G + 4 * B + 4 * B + (B + 4 * S) + 4 * S)
        = 2 * (32 * G + 4 * B + 4 * B + (B + 4 * S) + 4 * S) / k ^ 2 := by ring
    rw [e, e']
    exact add_le_add (div_le_div_of_nonneg_right h2 (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 θ0) k0.le)
  -- moments
  have m2 : Er K (fun r => r ^ 2) = 1 / k := Er_two hK0
  have m4 : Er K (fun r => r ^ 4) = 3 / (k * (k + 2)) := Er_four hK0
  have m4' : Er K (fun r => r ^ 4) ≤ 3 / k ^ 2 := by
    rw [m4]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have m6 : Er K (fun r => r ^ 6) ≤ c6 / k ^ 3 := Er_six hK0
  have m1 : Er K (fun _ => 1) = 1 := Er_one hK0
  -- `E P_2 = 0` and `E r^2 P_2`
  have EP : ∀ (f : ℝ → ℝ), Continuous f → Er K (fun r => f r * P2 K r)
      = (k * Er K (fun r => f r * r ^ 2) - Er K f) / (k - 1) := by
    intro f hf
    have c1 : Continuous fun r => f r * r ^ 2 := hf.mul (by fun_prop)
    have e : (fun r => f r * P2 K r) = fun r => (k / (k - 1)) * (f r * r ^ 2) + (-(1 / (k - 1))) * f r := by
      funext r; unfold P2; rw [← hk]; ring
    rw [e, Er_add hK0 (f := fun r => (k / (k - 1)) * (f r * r ^ 2)) (g := fun r => (-(1 / (k - 1))) * f r)
      (cm continuous_const c1) (cm continuous_const hf), Er_smul hK0 c1, Er_smul hK0 hf]
    ring
  have P0 : Er K (fun r => 1 * P2 K r) = 0 := by
    rw [EP (fun _ => 1) continuous_const]
    simp only [one_mul, m1, m2]
    rw [mul_one_div_cancel k0.ne', sub_self, zero_div]
  have P2r : Er K (fun r => r ^ 2 * P2 K r) = 2 / (k * (k + 2)) := by
    rw [EP (fun r => r ^ 2) (by fun_prop)]
    have e : (fun r : ℝ => r ^ 2 * r ^ 2) = fun r => r ^ 4 := by funext r; ring
    rw [e, m4, m2]
    field_simp
    ring
  have Pbound : ∀ (f : ℝ → ℝ) (n : ℕ) (b : ℝ), Continuous f → 0 ≤ b → (∀ r, |r| ≤ 1 → |f r| ≤ b * r ^ n) →
      Even n → |Er K (fun r => f r * P2 K r)|
        ≤ b * (2 / k) * (k * Er K (fun r => r ^ (n + 2)) + Er K (fun r => r ^ n)) := by
    intro f n b hf b0 h hn
    have c2 : Continuous fun r : ℝ => r ^ (n + 2) := by fun_prop
    have c3 : Continuous fun r : ℝ => r ^ n := by fun_prop
    have cg : Continuous fun r : ℝ => (b / (k - 1)) * (k * r ^ (n + 2) + r ^ n) := by fun_prop
    have h1 := Er_le hK0 (cm hf cP) cg fun r hr => by
      have rn : 0 ≤ r ^ n := hn.pow_nonneg r
      have hP : |P2 K r| ≤ (k * r ^ 2 + 1) / (k - 1) := by
        unfold P2
        rw [← hk, abs_div, abs_of_pos k1]
        refine div_le_div_of_nonneg_right ?_ k1.le
        rw [abs_le]
        have : 0 ≤ k * r ^ 2 := by positivity
        constructor <;> linarith
      rw [abs_mul]
      refine (mul_le_mul (h r hr) hP (abs_nonneg _) (mul_nonneg b0 rn)).trans_eq ?_
      rw [pow_add]; ring
    refine h1.trans ?_
    rw [Er_smul hK0 (f := fun r => k * r ^ (n + 2) + r ^ n) (by fun_prop),
      Er_add hK0 (f := fun r => k * r ^ (n + 2)) (g := fun r => r ^ n) (continuous_const.mul c2) c3,
      Er_smul hK0 c2]
    have nonneg : ∀ j : ℕ, Even j → 0 ≤ Er K (fun r => r ^ j) := fun j hj => by
      rw [Er_eq hK0 (by fun_prop)]
      exact integral_nonneg fun p => hj.pow_nonneg _
    have : 0 ≤ k * Er K (fun r => r ^ (n + 2)) + Er K (fun r => r ^ n) :=
      add_nonneg (mul_nonneg k0.le (nonneg _ (hn.add even_two))) (nonneg _ hn)
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left inv1 b0
  -- the second bracket
  set T1 := Er K (fun r => PhiSS t w N r * P2 K r) with hT1
  set T2 := Er K (fun r => r * PhiSC t w N r) with hT2
  set T3 := Er K (fun r => PhiCC t w N r * (1 - r ^ 2)) with hT3
  set T4 := Er K (fun r => PhiCC t w N r * P2 K r) with hT4
  set T5 := Er K (fun r => r * PhiC t w N r) with hT5
  set δ := Er K (fun r => (Gam t w r - D2 t w ^ 2 / 2 * r ^ 2) * P2 K r) with hδ
  set x1 := Er K (fun r => (PhiSS t w N r - 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w r) * P2 K r) with hx1
  have cΓ : Continuous fun r => Gam t w r - D2 t w ^ 2 / 2 * r ^ 2 := cG.sub (by fun_prop)
  have cX : Continuous fun r => PhiSS t w N r - 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w r :=
    cSS.sub (continuous_const.mul cG)
  have dδ : |δ| ≤ 2 * B * (c6 + 3) / k ^ 3 := by
    refine (Pbound _ 4 B cΓ B0 (fun r hr => (hB N hN r hr).2.2.2.2.2) (by decide)).trans ?_
    have h : k * Er K (fun r => r ^ (4 + 2)) + Er K (fun r => r ^ 4) ≤ (c6 + 3) / k ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left m6 k0.le
      have e : k * (c6 / k ^ 3) = c6 / k ^ 2 := by field_simp
      rw [add_div]
      exact add_le_add (h1.trans_eq e) m4'
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  have dx1 : |x1| ≤ 8 * B / k ^ 2 := by
    refine (Pbound _ 2 B cX B0 (fun r hr => (hB N hN r hr).2.2.2.1) (by decide)).trans ?_
    have h : k * Er K (fun r => r ^ (2 + 2)) + Er K (fun r => r ^ 2) ≤ 4 / k := by
      have h1 := mul_le_mul_of_nonneg_left m4' k0.le
      have e : k * (3 / k ^ 2) = 3 / k := by field_simp
      rw [show (4 : ℝ) / k = 3 / k + 1 / k by ring]
      exact add_le_add (h1.trans_eq e) m2.le
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
    ring
  have vT1 : T1 = 4 * (N - 2 + θ) * (D / (k * (k + 2)) + δ) + x1 := by
    have e : (fun r => PhiSS t w N r * P2 K r)
        = fun r => (4 * (((N : ℝ) - 1) ^ 2 / N)) * ((D / 2) * (r ^ 2 * P2 K r)
              + (Gam t w r - D2 t w ^ 2 / 2 * r ^ 2) * P2 K r)
            + (PhiSS t w N r - 4 * (((N : ℝ) - 1) ^ 2 / N) * Gam t w r) * P2 K r := by
      funext r; rw [hD]; ring
    have a1 : Continuous fun r => (D / 2) * (r ^ 2 * P2 K r) := continuous_const.mul ((by fun_prop : Continuous
      fun r : ℝ => r ^ 2).mul cP)
    have a2 : Continuous fun r => (Gam t w r - D2 t w ^ 2 / 2 * r ^ 2) * P2 K r := cΓ.mul cP
    have a12 : Continuous fun r => (D / 2) * (r ^ 2 * P2 K r)
        + (Gam t w r - D2 t w ^ 2 / 2 * r ^ 2) * P2 K r := a1.add a2
    rw [hT1, e, Er_add hK0 (cm continuous_const a12) (cm cX cP), Er_smul hK0 a12, Er_add hK0 a1 a2,
      Er_smul hK0 (cm (by fun_prop : Continuous fun r : ℝ => r ^ 2) cP), P2r, ← hδ, ← hx1, Nq]
    ring
  have dT2 : |T2| ≤ B / k := by
    have h := Er_le hK0 (f := fun r => r * PhiSC t w N r) (g := fun r => B * r ^ 2) (cm continuous_id cSC)
      (by fun_prop) fun r hr => by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hB N hN r hr).2.2.1 (abs_nonneg _)).trans_eq ?_
        rw [← sq_abs r]; ring
    rw [Er_smul hK0 (by fun_prop), m2, mul_one_div] at h
    exact h
  have c12 : Continuous fun r : ℝ => 1 - r ^ 2 := by fun_prop
  have cY : Continuous fun r => PhiCC t w N r - 4 * S := cCC.sub continuous_const
  set x3 := Er K (fun r => (PhiCC t w N r - 4 * S) * (1 - r ^ 2)) with hx3
  have dx3 : |x3| ≤ B / k := by
    have h := Er_le hK0 (f := fun r => (PhiCC t w N r - 4 * S) * (1 - r ^ 2)) (g := fun r => B * r ^ 2)
      (cm cY c12) (by fun_prop) fun r hr => by
        have r1 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hr
        have : |1 - r ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [sq_nonneg r]
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) this).trans (hB N hN r hr).2.1
    rw [Er_smul hK0 (by fun_prop), m2, mul_one_div] at h
    exact h
  have vT3 : T3 = 4 * S * (1 - 1 / k) + x3 := by
    have e : (fun r => PhiCC t w N r * (1 - r ^ 2))
        = fun r => (4 * S) * (1 + (-1) * r ^ 2) + (PhiCC t w N r - 4 * S) * (1 - r ^ 2) := by
      funext r; ring
    have a1 : Continuous fun r : ℝ => (-1) * r ^ 2 := by fun_prop
    have a2 : Continuous fun r : ℝ => 1 + (-1) * r ^ 2 := by fun_prop
    rw [hT3, e, Er_add hK0 (cm continuous_const a2) (cm cY c12), Er_smul hK0 a2,
      Er_add hK0 continuous_const a1, Er_smul hK0 (by fun_prop), m1, m2, ← hx3]
    ring
  set x4 := Er K (fun r => (PhiCC t w N r - 4 * S) * P2 K r) with hx4
  have dx4 : |x4| ≤ 8 * B / k ^ 2 := by
    refine (Pbound _ 2 B cY B0 (fun r hr => (hB N hN r hr).2.1) (by decide)).trans ?_
    have h : k * Er K (fun r => r ^ (2 + 2)) + Er K (fun r => r ^ 2) ≤ 4 / k := by
      have h1 := mul_le_mul_of_nonneg_left m4' k0.le
      have e : k * (3 / k ^ 2) = 3 / k := by field_simp
      rw [show (4 : ℝ) / k = 3 / k + 1 / k by ring]
      exact add_le_add (h1.trans_eq e) m2.le
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
    ring
  have vT4 : T4 = x4 := by
    have e : (fun r => PhiCC t w N r * P2 K r)
        = fun r => (4 * S) * (1 * P2 K r) + (PhiCC t w N r - 4 * S) * P2 K r := by
      funext r; ring
    have a1 : Continuous fun r : ℝ => 1 * P2 K r := continuous_const.mul cP
    rw [hT4, e, Er_add hK0 (cm continuous_const a1) (cm cY cP), Er_smul hK0 a1, P0, ← hx4]
    ring
  have cZ : Continuous fun r => PhiC t w N r - 4 * S * r := cC.sub (by fun_prop)
  set x5 := Er K (fun r => r * (PhiC t w N r - 4 * S * r)) with hx5
  have dx5 : |x5| ≤ 3 * B / k ^ 2 := by
    have h := Er_le hK0 (f := fun r => r * (PhiC t w N r - 4 * S * r)) (g := fun r => B * r ^ 4)
      (cm continuous_id cZ) (by fun_prop) fun r hr => by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hB N hN r hr).1 (abs_nonneg _)).trans_eq ?_
        rw [← Even.pow_abs (by decide : Even 4) r]; ring
    rw [Er_smul hK0 (by fun_prop)] at h
    refine h.trans ((mul_le_mul_of_nonneg_left m4' B0).trans_eq ?_)
    ring
  have vT5 : T5 = 4 * S / k + x5 := by
    have e : (fun r => r * PhiC t w N r) = fun r => (4 * S) * r ^ 2 + r * (PhiC t w N r - 4 * S * r) := by
      funext r; ring
    have a1 : Continuous fun r : ℝ => r ^ 2 := by fun_prop
    have a2 : Continuous fun r => r * (PhiC t w N r - 4 * S * r) := continuous_id.mul cZ
    rw [hT5, e, Er_add hK0 (cm continuous_const a1) a2, Er_smul hK0 a1, m2, ← hx5]
    ring
  set b2 := 4 * ρ * T1 + 4 * ρ * T2 + T3 / (k * (k - 1)) + ρ * T4 + T5 / k with hb2
  set e2 := b2 - 8 * S / k ^ 2 - 32 * D * N / k ^ 4 with he2
  have E2 : |e2| ≤ C2 * (1 / k ^ 3 + N / k ^ 5) := by
    clear_value T1 T2 T3 T4 T5 δ x1 x3 x4 x5 ρ S D θ k
    set y1 := 32 * D * N * (1 / (k ^ 2 * (k + 2) ^ 2) - 1 / k ^ 4) with hy1
    set y2 := 16 * ρ * (θ - 2) * (D / (k * (k + 2))) with hy2
    set y3 := 16 * ρ * (N - 2 + θ) * δ with hy3
    set y4 := 4 * ρ * x1 with hy4
    set y5 := 4 * ρ * T2 with hy5
    set y6 := x3 / (k * (k - 1)) with hy6
    set y7 := ρ * x4 with hy7
    set y8 := x5 / k with hy8
    have v : e2 = y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 := by
      rw [he2, hb2, vT1, vT3, vT4, vT5, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, ρv]
      have k1' : k - 1 ≠ 0 := k1.ne'
      have k2' : k + 2 ≠ 0 := by positivity
      have k0' : k ≠ 0 := k0.ne'
      field_simp
      ring
    clear_value y1 y2 y3 y4 y5 y6 y7 y8 e2
    have a1 : |y1| ≤ 128 * D * (N / k ^ 5) := by
      have h : |1 / (k ^ 2 * (k + 2) ^ 2) - 1 / k ^ 4| ≤ 4 / k ^ 5 := by
        have le : 1 / (k ^ 2 * (k + 2) ^ 2) ≤ 1 / k ^ 4 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : k ^ 2 ≤ (k + 2) ^ 2 := pow_le_pow_left₀ k0.le (by linarith) 2
          exact (pow_add k 2 2).le.trans (mul_le_mul_of_nonneg_left this (sq_nonneg k))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
        have e : 1 / k ^ 4 - 1 / (k ^ 2 * (k + 2) ^ 2) = (4 * k + 4) / (k ^ 4 * (k + 2) ^ 2) := by
          field_simp; ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : 0 ≤ k ^ 4 * (12 * k + 16) := by positivity
        nlinarith only [h0]
      rw [hy1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 32 * D * N)]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      ring
    have kk2 : D / (k * (k + 2)) ≤ D / k ^ 2 :=
      div_le_div_of_nonneg_left D0 (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_two) k0.le)
    have a2 : |y2| ≤ 64 * D / k ^ 4 := by
      have h : |θ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      rw [hy2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_of_nonneg ρ0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ D / (k * (k + 2)))]
      have h1 : 16 * ρ * |θ - 2| ≤ 16 * (2 / k ^ 2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ρk (by norm_num)) h (abs_nonneg _) (by positivity)
      refine (mul_le_mul h1 kk2 (by positivity) (by positivity)).trans_eq ?_
      ring
    have a3 : |y3| ≤ 64 * B * (c6 + 3) * (N / k ^ 5) := by
      have h : |(N : ℝ) - 2 + θ| ≤ N := by
        have : (N : ℝ) - 2 + θ = ((N : ℝ) - 1) ^ 2 / N := Nq.symm
        rw [this, abs_of_nonneg (by positivity), div_le_iff₀ n0]
        nlinarith
      rw [hy3, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_of_nonneg ρ0]
      have h1 : 16 * ρ * |(N : ℝ) - 2 + θ| ≤ 16 * (2 / k ^ 2) * N :=
        mul_le_mul (mul_le_mul_of_nonneg_left ρk (by norm_num)) h (abs_nonneg _) (by positivity)
      refine (mul_le_mul h1 dδ (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have a4 : |y4| ≤ 64 * B / k ^ 4 := by
      rw [hy4, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg ρ0]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ρk (by norm_num)) dx1 (abs_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    have a5 : |y5| ≤ 8 * B / k ^ 3 := by
      rw [hy5, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg ρ0]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ρk (by norm_num)) dT2 (abs_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    have a6 : |y6| ≤ 2 * B / k ^ 3 := by
      rw [hy6, abs_div, abs_of_pos (mul_pos k0 k1)]
      have e : |x3| / (k * (k - 1)) = |x3| * (1 / k) * (1 / (k - 1)) := by
        have := k1.ne'; field_simp
      rw [e]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right dx3 (by positivity)) inv1
        (one_div_nonneg.2 k1.le) (by positivity)).trans_eq ?_
      field_simp
    have a7 : |y7| ≤ 16 * B / k ^ 4 := by
      rw [hy7, abs_mul, abs_of_nonneg ρ0]
      refine (mul_le_mul ρk dx4 (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have a8 : |y8| ≤ 3 * B / k ^ 3 := by
      rw [hy8, abs_div, abs_of_pos k0]
      refine (div_le_div_of_nonneg_right dx5 k0.le).trans_eq ?_
      field_simp
    have k34 : 1 / k ^ 4 ≤ 1 / k ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have w : ∀ c : ℝ, 0 ≤ c → c / k ^ 4 ≤ c * (1 / k ^ 3) := fun c hc => by
      rw [show c / k ^ 4 = c * (1 / k ^ 4) by ring]
      exact mul_le_mul_of_nonneg_left k34 hc
    have b2' := a2.trans (w (64 * D) (by positivity))
    have b4' := a4.trans (w (64 * B) (by positivity))
    have b7' := a7.trans (w (16 * B) (by positivity))
    have b5' : |y5| ≤ 8 * B * (1 / k ^ 3) := a5.trans_eq (by ring)
    have b6' : |y6| ≤ 2 * B * (1 / k ^ 3) := a6.trans_eq (by ring)
    have b8' : |y8| ≤ 3 * B * (1 / k ^ 3) := a8.trans_eq (by ring)
    have tri : |e2| ≤ |y1| + |y2| + |y3| + |y4| + |y5| + |y6| + |y7| + |y8| := by
      rw [v]
      have h1 := abs_add_le (y1 + y2 + y3 + y4 + y5 + y6 + y7) y8
      have h2 := abs_add_le (y1 + y2 + y3 + y4 + y5 + y6) y7
      have h3 := abs_add_le (y1 + y2 + y3 + y4 + y5) y6
      have h4 := abs_add_le (y1 + y2 + y3 + y4) y5
      have h5 := abs_add_le (y1 + y2 + y3) y4
      have h6 := abs_add_le (y1 + y2) y3
      have h7 := abs_add_le y1 y2
      linarith
    have cN : 128 * D + 64 * B * (c6 + 3) ≤ C2 := by
      have : 0 ≤ B * c6 := mul_nonneg B0 c60
      rw [hC2]; linarith
    have cK : 64 * D + 64 * B + 16 * B + 8 * B + 2 * B + 3 * B ≤ C2 := by
      have : 0 ≤ B * c6 := mul_nonneg B0 c60
      rw [hC2]; linarith
    have p1 : (0 : ℝ) ≤ 1 / k ^ 3 := by positivity
    have p2 : (0 : ℝ) ≤ N / k ^ 5 := by positivity
    have f1 := mul_le_mul_of_nonneg_right cK p1
    have f2 := mul_le_mul_of_nonneg_right cN p2
    rw [mul_add]
    linarith
  -- assembly
  rw [(var_shape_exact t w Δ hΔ htr hfr hK hM hN).2, ← hρ, ← hk, ← hS, ← hT1, ← hT2, ← hT3, ← hT4, ← hT5,
    ← hb1, ← hb2]
  set μ := 1 / (M : ℝ) with hμ
  have μ0 : 0 ≤ μ := by positivity
  have μ1 : μ ≤ 1 := by rw [hμ, div_le_one m0]; exact mm
  have v : μ * b1 + (1 - μ) * b2 - (4 * eta t w / ((M : ℝ) * k) + 32 * N * gam t w / ((M : ℝ) * k * (k + 2))
        + (8 * S * k ^ 2 + 32 * D * N) / k ^ 4)
      = μ * e1 + (1 - μ) * e2 - μ * (8 * S / k ^ 2) - μ * (32 * D * N / k ^ 4) := by
    rw [he1, he2, hμ]
    field_simp
    ring
  rw [v]
  set X := 1 / ((M : ℝ) * k) * (1 / (N : ℝ) + 1 / k) with hX
  set Y := 1 / k ^ 3 with hY
  set Z := (N : ℝ) / k ^ 4 * (1 / k + 1 / (M : ℝ)) with hZ
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  have Z0 : 0 ≤ Z := by positivity
  have t1 : |μ * e1| ≤ C1 * X := by
    rw [abs_mul, abs_of_nonneg μ0]
    refine (mul_le_mul_of_nonneg_left E1 μ0).trans_eq ?_
    rw [hX, hμ, hθ]; field_simp
  have t2 : |(1 - μ) * e2| ≤ C2 * (Y + Z) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - μ)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (E2.trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) C20
    have e : (N : ℝ) / k ^ 5 = N / k ^ 4 * (1 / k) := by field_simp
    rw [hZ, e]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right μ0) (by positivity)
  have t3 : |μ * (8 * S / k ^ 2)| ≤ 8 * S * X := by
    rw [abs_of_nonneg (by positivity)]
    have h : 1 / ((M : ℝ) * k) * (1 / k) ≤ X :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have e : μ * (8 * S / k ^ 2) = 8 * S * (1 / ((M : ℝ) * k) * (1 / k)) := by rw [hμ]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have t4 : |μ * (32 * D * N / k ^ 4)| ≤ 32 * D * Z := by
    rw [abs_of_nonneg (by positivity)]
    have h : (N : ℝ) / k ^ 4 * (1 / (M : ℝ)) ≤ Z :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have e : μ * (32 * D * N / k ^ 4) = 32 * D * ((N : ℝ) / k ^ 4 * (1 / (M : ℝ))) := by rw [hμ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have tri : |μ * e1 + (1 - μ) * e2 - μ * (8 * S / k ^ 2) - μ * (32 * D * N / k ^ 4)|
      ≤ |μ * e1| + |(1 - μ) * e2| + |μ * (8 * S / k ^ 2)| + |μ * (32 * D * N / k ^ 4)| := by
    have h1 := abs_sub (μ * e1 + (1 - μ) * e2 - μ * (8 * S / k ^ 2)) (μ * (32 * D * N / k ^ 4))
    have h2 := abs_sub (μ * e1 + (1 - μ) * e2) (μ * (8 * S / k ^ 2))
    have h3 := abs_add_le (μ * e1) ((1 - μ) * e2)
    linarith
  have n1 : 0 ≤ C1 * (Y + Z) := by positivity
  have n2 : 0 ≤ C2 * X := by positivity
  have n3 : 0 ≤ 8 * S * (Y + Z) := by positivity
  have n4 : 0 ≤ 32 * D * (X + Y) := by positivity
  linarith [tri, t1, t2, t3, t4,
    show (C1 + C2 + 8 * S + 32 * D) * (X + Y + Z) = C1 * X + C2 * (Y + Z) + 8 * S * X + 32 * D * Z
      + (C1 * (Y + Z) + C2 * X + 8 * S * (Y + Z) + 32 * D * (X + Y)) by ring]

/-- The bound of `var_shape_leading` is about a nonzero leading form: for one knot with weight 1 the term
`8 S_2^2 K^2 + 32 D''(1)^2 N` is positive. -/
theorem var_shape_leading_content :
    0 < quadS2 (L := 1) (fun _ => 1) (fun _ => 1) ∧ 0 < D2 (L := 1) (fun _ => 1) (fun _ => 1) ∧
      shape2.IsSymm ∧ shape2.trace = 0 ∧ ∑ i, ∑ j, shape2 i j ^ 2 = 1 := by
  have g : 0 < gW 1 := exp_pos _
  refine ⟨?_, ?_, shape2_props⟩
  · unfold quadS2
    simp only [Fin.sum_univ_one, one_mul, one_pow]
    positivity
  · unfold D2
    simp only [Fin.sum_univ_one, one_mul, one_pow]
    positivity

end SigregVar.Shape
