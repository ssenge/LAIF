import Mathlib

/-!
# Unfolding of integrals over `ℝ²` onto the unit square, and Gaussian integrals

Measure-theoretic tools on `ℝ² = EuclideanSpace ℝ (Fin 2)`: the decomposition of the integral of a
function over `ℝ²` into integrals over the translates `S0 + k`, `k ∈ ℤ²`, of the unit square, the
scaling formula for the Lebesgue measure, the Gaussian integral and the Gaussian integral against
the periodic function `cos²(π x₀) cos²(π x₁)`.
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace U11N35

/-- The plane `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The unit square `[0,1)²`. -/
def S0 : Set R2 := {x | ∀ j, 0 ≤ x j ∧ x j < 1}

/-- The integer translation vector of `k : Fin 2 → ℤ`. -/
def kv (k : Fin 2 → ℤ) : R2 := WithLp.toLp 2 (fun j => (k j : ℝ))

/-- The translate `S0 + k` of the unit square. -/
def Sk (k : Fin 2 → ℤ) : Set R2 := {x | ∀ j, (k j : ℝ) ≤ x j ∧ x j < (k j : ℝ) + 1}

lemma measurable_coord (j : Fin 2) : Measurable (fun x : R2 => x j) := by
  have : Continuous (fun x : R2 => x j) := by fun_prop
  exact this.measurable

lemma measurableSet_Sk (k : Fin 2 → ℤ) : MeasurableSet (Sk k) := by
  have : Sk k = ⋂ j : Fin 2, ({x : R2 | (k j : ℝ) ≤ x j} ∩ {x : R2 | x j < (k j : ℝ) + 1}) := by
    ext x; simp [Sk]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (measurable_coord j)).inter
      (measurableSet_lt (measurable_coord j) measurable_const)

lemma measurableSet_S0 : MeasurableSet S0 := by
  have : S0 = ⋂ j : Fin 2, ({x : R2 | 0 ≤ x j} ∩ {x : R2 | x j < 1}) := by
    ext x; simp [S0]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (measurable_coord j)).inter
      (measurableSet_lt (measurable_coord j) measurable_const)

lemma add_kv_apply (β : R2) (k : Fin 2 → ℤ) (j : Fin 2) : (β + kv k) j = β j + (k j : ℝ) := by
  simp [kv]

lemma add_kv_mem_Sk_iff (β : R2) (k : Fin 2 → ℤ) : β + kv k ∈ Sk k ↔ β ∈ S0 := by
  constructor
  · intro h j
    have := h j
    rw [add_kv_apply] at this
    constructor <;> linarith [this.1, this.2]
  · intro h j
    rw [add_kv_apply]
    constructor <;> linarith [(h j).1, (h j).2]

/-- Unfolding: an integral over `ℝ²` is the sum of the integrals over the unit square of the
integer translates. -/
theorem lintegral_unfold (F : R2 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x = ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, F (β + kv k) := by
  have h1 : ∀ x : R2, F x = ∑' k : Fin 2 → ℤ, (Sk k).indicator F x := by
    intro x
    rw [tsum_eq_single (fun j => ⌊x j⌋)]
    · have hx : x ∈ Sk (fun j => ⌊x j⌋) := fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      rw [Set.indicator_of_mem hx]
    · intro k hk
      apply Set.indicator_of_notMem
      intro hx
      apply hk
      funext j
      exact (Int.floor_eq_iff.2 ⟨(hx j).1, (hx j).2⟩).symm
  calc ∫⁻ x, F x = ∫⁻ x, ∑' k : Fin 2 → ℤ, (Sk k).indicator F x := lintegral_congr h1
    _ = ∑' k : Fin 2 → ℤ, ∫⁻ x, (Sk k).indicator F x :=
        lintegral_tsum fun k => (hF.indicator (measurableSet_Sk k)).aemeasurable
    _ = ∑' k : Fin 2 → ℤ, ∫⁻ β in S0, F (β + kv k) := by
        refine tsum_congr fun k => ?_
        have e := lintegral_add_right_eq_self (μ := (volume : Measure R2))
          (fun x => (Sk k).indicator F x) (kv k)
        rw [← e, ← lintegral_indicator measurableSet_S0]
        refine lintegral_congr fun β => ?_
        by_cases hβ : β ∈ S0
        · rw [Set.indicator_of_mem ((add_kv_mem_Sk_iff β k).2 hβ), Set.indicator_of_mem hβ]
        · rw [Set.indicator_of_notMem (fun h => hβ ((add_kv_mem_Sk_iff β k).1 h)),
            Set.indicator_of_notMem hβ]

/-- Scaling of the Lebesgue measure on `ℝ²`. -/
theorem lintegral_smul_R2 {c : ℝ} (hc : 0 < c) (h : R2 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h (c • x) = ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ x, h x := by
  have hm := Measure.map_addHaar_smul (volume : Measure R2) hc.ne'
  rw [finrank_euclideanSpace_fin] at hm
  rw [← lintegral_map hh (measurable_const_smul c), hm, lintegral_smul_measure,
    abs_of_pos (by positivity), smul_eq_mul]

/-- Integrals over `ℝ²` of functions of the two coordinates. -/
theorem lintegral_R2 (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : R2, f (x 0, x 1) = ∫⁻ p : ℝ × ℝ, f p := by
  have h1 : MeasurePreserving (fun x : R2 => (x 0, x 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact h1.lintegral_comp hf

lemma gauss1 (s : ℝ) (hs : 0 < s) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-π * (x / s) ^ 2)) = ENNReal.ofReal s := by
  have hb : 0 < π / s ^ 2 := by positivity
  have hint : Integrable (fun x : ℝ => Real.exp (-(π / s ^ 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have h : ∫ x : ℝ, Real.exp (-(π / s ^ 2) * x ^ 2) = s := by
    rw [integral_gaussian, show π / (π / s ^ 2) = s ^ 2 by field_simp]
    exact Real.sqrt_sq hs.le
  have e : ∀ x : ℝ, Real.exp (-π * (x / s) ^ 2) = Real.exp (-(π / s ^ 2) * x ^ 2) := by
    intro x; congr 1; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), h]

lemma cos_gauss (s : ℝ) (hs : 0 < s) :
    ∫ x : ℝ, Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2) =
      s * Real.exp (-(π * s ^ 2)) := by
  have hb : 0 < π / s ^ 2 := by positivity
  have hbc : 0 < ((π / s ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  have h := fourierIntegral_gaussian hbc ((2 * π : ℝ) : ℂ)
  have hpt : ∀ x : ℝ, Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) =
      ((Real.exp (-π * (x / s) ^ 2) : ℝ) : ℂ) * (Real.cos (2 * (π * x)) : ℂ) +
      (((Real.exp (-π * (x / s) ^ 2) * Real.sin (2 * (π * x)) : ℝ)) : ℂ) * Complex.I := by
    intro x
    have e1 : Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ) = ((2 * (π * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : -((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-π * (x / s) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hre : ∀ x : ℝ, (Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)).re =
      Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2) := by
    intro x
    rw [hpt x]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hintc : Integrable (fun x : ℝ => Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    have hg : Integrable (fun x : ℝ => Real.exp (-(π / s ^ 2) * x ^ 2)) :=
      integrable_exp_neg_mul_sq hb
    refine Integrable.mono' hg (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have n1 : ‖Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ))‖ = 1 := by
      have e1 : Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e1]
      exact Complex.norm_exp_ofReal_mul_I _
    have n2 : ‖Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)‖ =
        Real.exp (-(π / s ^ 2) * x ^ 2) := by
      have e2 : -((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-(π / s ^ 2) * x ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e2, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [n1, n2, one_mul]
  have hre2 := congrArg Complex.re h
  have hr := integral_re hintc
  simp only [RCLike.re_to_complex] at hr
  have hr2 : ∫ x : ℝ, (Complex.exp (Complex.I * ((2 * π : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-((π / s ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => hre x)
  rw [← hr2, hr]
  refine hre2.trans ?_
  have hsq : ((π : ℂ) / ((π / s ^ 2 : ℝ) : ℂ)) = ((s ^ 2 : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp
  rw [hsq]
  have hs2 : (((s ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (s : ℂ) := by
    have h' := Complex.ofReal_cpow (sq_nonneg s) (1 / 2 : ℝ)
    have e : ((s ^ 2) ^ (1 / 2 : ℝ) : ℝ) = s := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hs.le
    have e2 : (((1 / 2 : ℝ)) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [e, e2] at h'
    exact h'.symm
  rw [hs2]
  have hexp : (-((2 * π : ℝ) : ℂ) ^ 2 / (4 * ((π / s ^ 2 : ℝ) : ℂ))) =
      ((-(π * s ^ 2) : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp; norm_num
  rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma cosgauss1 (s : ℝ) (hs : 0 < s) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.cos (π * x) ^ 2 * Real.exp (-π * (x / s) ^ 2)) =
      ENNReal.ofReal (s * ((1 + Real.exp (-(π * s ^ 2))) / 2)) := by
  have hb : 0 < π / s ^ 2 := by positivity
  have hg : Integrable (fun x : ℝ => Real.exp (-π * (x / s) ^ 2)) := by
    have e : ∀ x : ℝ, Real.exp (-π * (x / s) ^ 2) = Real.exp (-(π / s ^ 2) * x ^ 2) := by
      intro x; congr 1; ring
    simp_rw [e]; exact integrable_exp_neg_mul_sq hb
  have hgi : ∫ x : ℝ, Real.exp (-π * (x / s) ^ 2) = s := by
    have e : ∀ x : ℝ, Real.exp (-π * (x / s) ^ 2) = Real.exp (-(π / s ^ 2) * x ^ 2) := by
      intro x; congr 1; ring
    simp_rw [e]
    rw [integral_gaussian, show π / (π / s ^ 2) = s ^ 2 by field_simp]
    exact Real.sqrt_sq hs.le
  have hmeas : Measurable (fun x : ℝ => Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2)) := by
    fun_prop
  have hgc : Integrable (fun x : ℝ => Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2)) := by
    refine Integrable.mono' hg hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_cos_le_one (2 * (π * x))
    nlinarith [Real.exp_pos (-π * (x / s) ^ 2)]
  have hpt : ∀ x : ℝ, Real.cos (π * x) ^ 2 * Real.exp (-π * (x / s) ^ 2) =
      (1 / 2) * Real.exp (-π * (x / s) ^ 2) +
        (1 / 2) * (Real.cos (2 * (π * x)) * Real.exp (-π * (x / s) ^ 2)) := by
    intro x; rw [Real.cos_sq]; ring
  have hnn : ∀ x : ℝ, 0 ≤ Real.cos (π * x) ^ 2 * Real.exp (-π * (x / s) ^ 2) :=
    fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hint : Integrable (fun x : ℝ => Real.cos (π * x) ^ 2 * Real.exp (-π * (x / s) ^ 2)) := by
    simp_rw [hpt]
    exact (hg.const_mul _).add (hgc.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  congr 1
  simp_rw [hpt]
  rw [integral_add (hg.const_mul _) (hgc.const_mul _), integral_const_mul, integral_const_mul,
    hgi, cos_gauss s hs]
  ring

/-- The periodic test function `cos²(π x₀) cos²(π x₁)` on `ℝ²`. -/
def Gf (x : R2) : ℝ := Real.cos (π * x 0) ^ 2 * Real.cos (π * x 1) ^ 2

lemma gauss2 (s : ℝ) (hs : 0 < s) :
    ∫⁻ x : R2, ENNReal.ofReal (Real.exp (-π * ∑ j, (x j / s) ^ 2)) = ENNReal.ofReal (s ^ 2) := by
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-π * (p.1 / s) ^ 2)) *
      ENNReal.ofReal (Real.exp (-π * (p.2 / s) ^ 2))) := by fun_prop
  have e : ∀ x : R2, ENNReal.ofReal (Real.exp (-π * ∑ j, (x j / s) ^ 2)) =
      (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-π * (p.1 / s) ^ 2)) *
        ENNReal.ofReal (Real.exp (-π * (p.2 / s) ^ 2))) (x 0, x 1) := by
    intro x
    simp only [Fin.sum_univ_two, mul_add, Real.exp_add]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [e]
  rw [lintegral_R2 _ hf, Measure.volume_eq_prod]
  refine (lintegral_prod_mul (f := fun a : ℝ => ENNReal.ofReal (Real.exp (-π * (a / s) ^ 2)))
    (g := fun a : ℝ => ENNReal.ofReal (Real.exp (-π * (a / s) ^ 2)))
    (by fun_prop) (by fun_prop)).trans ?_
  rw [gauss1 s hs, ← ENNReal.ofReal_mul hs.le]
  congr 1; ring

lemma cosgauss2 (s : ℝ) (hs : 0 < s) :
    ∫⁻ x : R2, ENNReal.ofReal (Gf x * Real.exp (-π * ∑ j, (x j / s) ^ 2)) =
      ENNReal.ofReal (s ^ 2 * ((1 + Real.exp (-(π * s ^ 2))) / 2) ^ 2) := by
  have hpos : ∀ x : ℝ, 0 ≤ Real.cos (π * x) ^ 2 * Real.exp (-π * (x / s) ^ 2) :=
    fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have e : ∀ x : R2, ENNReal.ofReal (Gf x * Real.exp (-π * ∑ j, (x j / s) ^ 2)) =
      (fun p : ℝ × ℝ => ENNReal.ofReal (Real.cos (π * p.1) ^ 2 * Real.exp (-π * (p.1 / s) ^ 2)) *
        ENNReal.ofReal (Real.cos (π * p.2) ^ 2 * Real.exp (-π * (p.2 / s) ^ 2))) (x 0, x 1) := by
    intro x
    beta_reduce
    rw [← ENNReal.ofReal_mul (hpos _)]
    congr 1
    simp only [Gf, Fin.sum_univ_two, mul_add, Real.exp_add]
    ring
  have hf : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.cos (π * p.1) ^ 2 * Real.exp (-π * (p.1 / s) ^ 2)) *
        ENNReal.ofReal (Real.cos (π * p.2) ^ 2 * Real.exp (-π * (p.2 / s) ^ 2))) := by fun_prop
  simp_rw [e]
  rw [lintegral_R2 _ hf, Measure.volume_eq_prod]
  refine (lintegral_prod_mul
    (f := fun a : ℝ => ENNReal.ofReal (Real.cos (π * a) ^ 2 * Real.exp (-π * (a / s) ^ 2)))
    (g := fun a : ℝ => ENNReal.ofReal (Real.cos (π * a) ^ 2 * Real.exp (-π * (a / s) ^ 2)))
    (by fun_prop) (by fun_prop)).trans ?_
  rw [cosgauss1 s hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end U11N35

end
