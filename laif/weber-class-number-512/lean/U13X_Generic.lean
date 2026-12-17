import Mathlib

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section
namespace Weber512

/-- A finite family of disjoint fibres with a prescribed size. -/
lemma sum_over_fibres {α β : Type} (s : Finset α) (f : β → α) (n : ℕ)
    (h : ∀ a ∈ s, ∃ t : Finset β, t.card = n ∧ ∀ b ∈ t, f b = a)
    (w : α → ℝ) :
    ∃ t : Finset β, (∀ b ∈ t, f b ∈ s) ∧
      ∑ b ∈ t, w (f b) = (n : ℝ) * ∑ a ∈ s, w a := by
  classical
  choose! t ht he using h
  have hd : (↑s : Set α).PairwiseDisjoint t := by
    intro a ha b hb hab
    exact Finset.disjoint_left.mpr fun x hx hy => hab ((he a ha x hx).symm.trans (he b hb x hy))
  refine ⟨s.biUnion t, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
    rwa [he a ha b hba]
  · rw [Finset.sum_biUnion hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    calc
      _ = ∑ _b ∈ t a, w a := Finset.sum_congr rfl fun b hb => congrArg w (he a ha b hb)
      _ = _ := by rw [Finset.sum_const, ht a ha, nsmul_eq_mul]

lemma strict_sum_of_omitted {α : Type} (w : α → ℝ) (hw : Summable w)
    (hp : ∀ a, 0 < w a) (s : Finset α) {a : α} (ha : a ∉ s) :
    ∑ i ∈ s, w i < ∑' i, w i := by
  classical
  refine lt_of_lt_of_le ?_ (hw.sum_le_tsum (insert a s) fun i _ => (hp i).le)
  rw [Finset.sum_insert ha]
  exact lt_add_of_pos_left _ (hp a)

/-- The real part of a bilateral Gaussian integral. -/
def gaussianTransform (c : ℝ) (s : ℂ) : ℝ :=
  (∫ x : ℝ, Complex.exp (((-(1 / c ^ 2) : ℝ) : ℂ) * x ^ 2 +
    (s - 1 / 2) * x + 0)).re

lemma gaussianTransform_eval {c : ℝ} (hc : 0 < c) (s : ℂ) :
    gaussianTransform c s = c * √π *
      (Complex.exp ((s - 1 / 2) ^ 2 * (c : ℂ) ^ 2 / 4)).re := by
  have hb : (((-(1 / c ^ 2) : ℝ) : ℂ)).re < 0 := by
    rw [Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have he : ((π : ℂ) / -((-(1 / c ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((c * √π : ℝ) : ℂ) := by
    have hh : c * √π = (c ^ 2 * π) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    rw [hh, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp <;> ring
  have hd : 0 - (s - 1 / 2) ^ 2 / (4 * ((-(1 / c ^ 2) : ℝ) : ℂ)) =
      (s - 1 / 2) ^ 2 * (c : ℂ) ^ 2 / 4 := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    <;> ring
  rw [gaussianTransform, integral_cexp_quadratic hb, he, hd, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma gaussianTransform_pole {c : ℝ} (hc : 0 < c) :
    2 * gaussianTransform c 1 = 2 * c * √π * exp (c ^ 2 / 16) := by
  have hh : (1 - 1 / 2 : ℂ) ^ 2 * (c : ℂ) ^ 2 / 4 = ((c ^ 2 / 16 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [gaussianTransform_eval hc, hh, ← Complex.ofReal_exp, Complex.ofReal_re]
  ring

lemma gaussianTransform_line {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s.re = 1 / 2) :
    0 < gaussianTransform c s := by
  have h : s - 1 / 2 = (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hh : (s - 1 / 2) ^ 2 * (c : ℂ) ^ 2 / 4 =
      ((-(s.im ^ 2) * c ^ 2 / 4 : ℝ) : ℂ) := by
    rw [h, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [gaussianTransform_eval hc, hh, ← Complex.ofReal_exp, Complex.ofReal_re]
  positivity

/-- Upper integral estimate from an increasing primitive with finite limit. -/
lemma integral_bound_by_primitive (f g d : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt g (d x) x)
    (hle : ∀ x : ℝ, 0 < x → 0 ≤ f x ∧ f x ≤ d x)
    (ht : Tendsto g atTop (𝓝 0)) :
    (∫ x in Ioi (0 : ℝ), f x) ≤ 0 - g 0 := by
  have hder : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (d x) x := fun x _ => hd x
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ d x := fun x hx => (hle x hx).1.trans (hle x hx).2
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos ht]
  by_cases hf : IntegrableOn f (Ioi 0)
  · exact setIntegral_mono_on hf (integrableOn_Ioi_deriv_of_nonneg' hder hpos ht)
      measurableSet_Ioi (fun x hx => (hle x hx).2)
  · rw [integral_undef hf]
    exact setIntegral_nonneg measurableSet_Ioi hpos

lemma decay_monomial (a b : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun x : ℝ => b * x ^ n * exp (-a * x)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, mul_assoc, mul_zero] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) a ha).const_mul b

/-- One step of the trapezoidal lower estimate for the harmonic constant. -/
lemma log_ratio_trapezoid (x : ℝ) (hx : 0 < x) :
    log (x + 1) - log x ≤ 1 / (x + 1) - (1 / (x + 1)) / 2 + (1 / x) / 2 := by
  rw [← Real.log_div (by positivity) hx.ne']
  have hh : 1 ≤ (x + 1) / x := (one_le_div hx).mpr (by linarith)
  refine (Real.self_le_sinh_iff.mpr (Real.log_nonneg hh)).trans ?_
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity)]
  apply le_of_eq
  field_simp
  <;> ring

lemma harmonic_lower (n : ℕ) (hn : 0 < n) :
    (harmonic n : ℝ) - log n - (1 / (n : ℝ)) / 2 ≤ eulerMascheroniConstant := by
  let f : ℕ → ℝ := fun k => harmonic k - log k - (1 / (k : ℝ)) / 2
  have ht : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa [f] using Real.tendsto_harmonic_sub_log.sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with k hk
  change f n ≤ f k
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    refine ih.trans ?_
    have hk : 0 < (k : ℝ) := by exact_mod_cast hn.trans_le h
    simp only [f, harmonic_succ, Nat.cast_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_one, one_div]
    have := log_ratio_trapezoid k hk
    simp only [one_div] at this
    linarith

lemma deriv_decay_monomial (x a b : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => b * y ^ n * exp (-a * y))
      ((b * (n * x ^ (n - 1)) - a * (b * x ^ n)) * exp (-a * x)) x := by
  have hpow := ((hasDerivAt_id' x).fun_pow n).const_mul b
  have hexp := (hasDerivAt_const_mul (x := x) (-a)).exp
  refine (hpow.mul hexp).congr_deriv ?_
  ring

def expPoly (x : ℝ) : ℝ :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 +
    x^8/40320 + x^9/362880

lemma expPoly_eq (x : ℝ) :
    (∑ i ∈ Finset.range 10, x ^ i / (i.factorial : ℝ)) = expPoly x := by
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num [expPoly] <;> ring

lemma exp_upper_test {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 16)
    (ht : (expPoly (x/16) + (x/16)^10 * 11 / 36288000)^16 < y) : exp x < y := by
  have he := Real.exp_bound' (show 0 ≤ x/16 by positivity)
    (show x/16 ≤ 1 by linarith) (by decide : (0 : ℕ) < 10)
  rw [expPoly_eq] at he
  norm_num [Nat.factorial] at he
  have hh : exp x = exp (x/16)^16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hh]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le he 16) ht

lemma exp_lower_test {x y : ℝ} (hx : 0 ≤ x)
    (ht : y < (expPoly (x/16))^16) : y < exp x := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ x/16 by positivity) 10
  rw [expPoly_eq] at he
  have hh : exp x = exp (x/16)^16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hh]
  have hp : 0 ≤ expPoly (x/16) := by unfold expPoly; positivity
  exact ht.trans_le (pow_le_pow_left₀ hp he 16)

end Weber512
