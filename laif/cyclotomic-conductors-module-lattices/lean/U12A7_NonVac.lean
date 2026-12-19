import U12A7_Main

/-!
# Non-vacuity and failing cases

The hypotheses of the tail bound hold together on explicit finite probability spaces, and the
conclusion fails for an explicit family that is not independent.
-/

open MeasureTheory ProbabilityTheory Finset

namespace U12A7

noncomputable section

/-! ### Two-point probability measures on `Bool` -/

/-- The measure on `Bool` giving mass `a` to `false` and `b` to `true`. -/
def bern (a b : ℝ) : Measure Bool :=
  ENNReal.ofReal a • Measure.dirac false + ENNReal.ofReal b • Measure.dirac true

lemma bern_apply (a b : ℝ) (s : Set Bool) :
    bern a b s = ENNReal.ofReal a * s.indicator 1 false + ENNReal.ofReal b * s.indicator 1 true := by
  simp [bern, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

lemma bern_singleton_false (a b : ℝ) : bern a b {false} = ENNReal.ofReal a := by
  simp [bern_apply]

lemma bern_singleton_true (a b : ℝ) : bern a b {true} = ENNReal.ofReal b := by
  simp [bern_apply]

lemma bern_prob (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    IsProbabilityMeasure (bern a b) := by
  refine ⟨?_⟩
  rw [bern_apply]
  simp [← ENNReal.ofReal_add ha hb, h]

lemma bern_integral (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (f : Bool → ℝ) :
    ∫ x, f x ∂bern a b = a * f false + b * f true := by
  haveI := bern_prob a b ha hb h
  rw [integral_fintype (f := f) Integrable.of_finite]
  simp [Measure.real, bern_singleton_false, bern_singleton_true, Fintype.sum_bool,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  ring

/-! ### The norm bound -/

open Targets U12L12 U12L19 in
/-- Non-vacuity of `form_le_tau`: for `x = 1` the form is positive, the inequality holds, and it
fails when the constant `τ_c^2` is replaced by `0`. -/
theorem form_le_tau_nonvac (c : ℕ) [NeZero c] :
    ∃ x : Rc c, 0 < (form c (Kc c) x x : ℝ) ∧
      (form c (Kc c) x x : ℝ) ≤ tauC c ^ 2 * ∑ i, ((coef c x i : ℤ) : ℝ) ^ 2 ∧
      ¬ ((form c (Kc c) x x : ℝ) ≤ 0 * ∑ i, ((coef c x i : ℤ) : ℝ) ^ 2) := by
  have hx : ((1 : Rc c) : Kc c) ≠ 0 := by simp
  have hp : (0 : ℝ) < (form c (Kc c) (1 : Rc c) (1 : Rc c) : ℝ) := by
    exact_mod_cast form_self_pos c (Kc c) hx
  exact ⟨1, hp, form_le_tau c 1, by rw [zero_mul]; exact not_le.2 hp⟩

/-! ### An instance with a positive tail event -/

/-- The variable with values `0` and `3`. -/
def y03 : Fin 1 → Bool → ℤ := fun _ b => if b then 3 else 0

lemma y03_prob : IsProbabilityMeasure (bern (8 / 9) (1 / 9)) :=
  bern_prob _ _ (by norm_num) (by norm_num) (by norm_num)

lemma y03_sumEvent : sumEvent (Finset.univ : Finset (Fin 1)) y03 1 1 = {true} := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  have h4 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  ext ω
  cases ω <;> simp [sumEvent, y03] <;> norm_num <;> linarith

lemma y03_bigEvent : bigEvent (Finset.univ : Finset (Fin 1)) y03 1 3 = ∅ := by
  ext ω
  cases ω <;> simp [bigEvent, y03]

/-- Non-vacuity of `sumsq_tail`: independent integer variables with `E y^2 = σ^2 = 1`, `B0 = 3`,
`η = 1`. The tail event has probability `1/9`, which is positive, and the bound
`exp(-1/81) ≥ 80/81` holds. -/
theorem sumsq_tail_nonvac :
    ∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧
      SecondMoment μ (Finset.univ : Finset (Fin 1)) y03 1 ∧
      iIndepFun y03 μ ∧
      μ (sumEvent (Finset.univ : Finset (Fin 1)) y03 1 1) = ENNReal.ofReal (1 / 9) ∧
      0 < μ (sumEvent (Finset.univ : Finset (Fin 1)) y03 1 1) ∧
      μ (bigEvent (Finset.univ : Finset (Fin 1)) y03 1 3) = 0 ∧
      (1 / 9 : ℝ) ≤ Real.exp (-(1 ^ 2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / 3 ^ 4)) ∧
      μ (sumEvent (Finset.univ : Finset (Fin 1)) y03 1 1) ≤
        μ (bigEvent (Finset.univ : Finset (Fin 1)) y03 1 3) +
          ENNReal.ofReal (Real.exp (-(1 ^ 2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / 3 ^ 4))) := by
  have := y03_prob
  have hE : SecondMoment (bern (8 / 9) (1 / 9)) (Finset.univ : Finset (Fin 1)) y03 1 := by
    intro i _
    refine ⟨Integrable.of_finite, ?_⟩
    rw [bern_integral _ _ (by norm_num) (by norm_num) (by norm_num)]
    simp [y03]; norm_num
  have hsum : bern (8 / 9) (1 / 9) (sumEvent (Finset.univ : Finset (Fin 1)) y03 1 1) =
      ENNReal.ofReal (1 / 9) := by
    rw [y03_sumEvent, bern_singleton_true]
  have hnum : (1 / 9 : ℝ) ≤ Real.exp (-(1 ^ 2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / 3 ^ 4)) := by
    have := Real.add_one_le_exp (-(1 ^ 2 * ((Finset.univ : Finset (Fin 1)).card : ℝ) / 3 ^ 4))
    simp at this ⊢
    linarith
  refine ⟨bern (8 / 9) (1 / 9), y03_prob, hE, iIndepFun.of_subsingleton, hsum, ?_, ?_, hnum, ?_⟩
  · rw [hsum]; exact ENNReal.ofReal_pos.2 (by norm_num)
  · rw [y03_bigEvent]; simp
  · refine sumsq_tail _ _ _ (fun i => measurable_of_countable _) iIndepFun.of_subsingleton
      1 3 1 one_pos (by norm_num) one_pos hE

/-! ### The failing case without independence -/

/-- Twenty copies of one variable `Z` with values `0` and `2`. -/
def yZ : Fin 20 → Bool → ℤ := fun _ b => if b then 2 else 0

lemma yZ_sumEvent : sumEvent (Finset.univ : Finset (Fin 20)) yZ (Real.sqrt 2) 1 = {true} := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  have h4 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext ω
  cases ω <;> simp [sumEvent, yZ, h5] <;> norm_num <;> nlinarith

lemma yZ_bigEvent : bigEvent (Finset.univ : Finset (Fin 20)) yZ (Real.sqrt 2) 2 = ∅ := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  ext ω
  cases ω <;> simp [bigEvent, yZ] <;> linarith

lemma exp_five_fourths_lt : Real.exp (-(1 ^ 2 * ((Finset.univ : Finset (Fin 20)).card : ℝ) / 2 ^ 4))
    < 1 / 2 := by
  have h : (9 / 4 : ℝ) ≤ Real.exp (5 / 4) := by
    have := Real.add_one_le_exp (5 / 4 : ℝ); linarith
  have e : -(1 ^ 2 * ((Finset.univ : Finset (Fin 20)).card : ℝ) / 2 ^ 4) = -(5 / 4 : ℝ) := by
    simp; norm_num
  rw [e, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Failing case of `sumsq_tail` without independence: all other hypotheses hold (`σ^2 = 2`,
`E Z^2 = 2`, `B0 = 2`, `η = 1`, `|I| = 20`), the variables are not independent, and the
inequality of `sumsq_tail` is false: the tail event has probability `1/2`, the other event is
empty, and `exp(-5/4) < 1/2`. -/
theorem sumsq_tail_fails :
    ∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧
      (∀ i, Measurable (yZ i)) ∧
      SecondMoment μ (Finset.univ : Finset (Fin 20)) yZ (Real.sqrt 2) ∧
      ¬ iIndepFun yZ μ ∧
      ¬ (μ (sumEvent (Finset.univ : Finset (Fin 20)) yZ (Real.sqrt 2) 1) ≤
        μ (bigEvent (Finset.univ : Finset (Fin 20)) yZ (Real.sqrt 2) 2) +
          ENNReal.ofReal (Real.exp
            (-(1 ^ 2 * ((Finset.univ : Finset (Fin 20)).card : ℝ) / 2 ^ 4)))) := by
  have hp : IsProbabilityMeasure (bern (1 / 2) (1 / 2)) :=
    bern_prob _ _ (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨bern (1 / 2) (1 / 2), hp, fun i => measurable_of_countable _, ?_, ?_, ?_⟩
  · intro i _
    refine ⟨Integrable.of_finite, ?_⟩
    rw [bern_integral _ _ (by norm_num) (by norm_num) (by norm_num), hsq]
    simp [yZ]; norm_num
  · intro h
    have hi := h.indepFun (i := 0) (j := 1) (by decide)
    have hm : MeasurableSet ({2} : Set ℤ) := MeasurableSet.of_discrete
    have := hi.measure_inter_preimage_eq_mul {2} {2} hm hm
    have e : yZ 0 ⁻¹' {2} = {true} := by ext b; cases b <;> simp [yZ]
    have e' : yZ 1 ⁻¹' {2} = {true} := by ext b; cases b <;> simp [yZ]
    rw [e, e', Set.inter_self, bern_singleton_true] at this
    have := congrArg ENNReal.toReal this
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
    norm_num at this
  · rw [yZ_sumEvent, yZ_bigEvent, bern_singleton_true]
    simp only [measure_empty, zero_add, not_le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 exp_five_fourths_lt

/-! ### Two independent Rademacher signs -/

/-- The sign variable `±1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The two coordinates of a pair of signs. -/
def yR : Fin 2 → (Fin 2 → Bool) → ℤ := fun i ω => sgn (ω i)

/-- The product measure of two fair sign measures. -/
def muR : Measure (Fin 2 → Bool) := Measure.pi (fun _ => bern (1 / 2) (1 / 2))

instance bernHalf : IsProbabilityMeasure (bern (1 / 2) (1 / 2)) :=
  bern_prob _ _ (by norm_num) (by norm_num) (by norm_num)

lemma muR_prob : IsProbabilityMeasure muR := by
  unfold muR; infer_instance

lemma yR_indep : iIndepFun yR muR :=
  iIndepFun_pi (X := fun _ => sgn) (μ := fun _ => bern (1 / 2) (1 / 2))
    (fun _ => (measurable_of_countable _).aemeasurable)

/-- Non-vacuity of the independence hypotheses of `sumsq_tail`: two independent Rademacher signs
satisfy all the hypotheses with `σ = B0 = η = 1`, the tail event is empty and the bound holds. -/
theorem sumsq_tail_rademacher :
    IsProbabilityMeasure muR ∧ iIndepFun yR muR ∧
      SecondMoment muR (Finset.univ : Finset (Fin 2)) yR 1 ∧
      muR (sumEvent (Finset.univ : Finset (Fin 2)) yR 1 1) = 0 ∧
      muR (sumEvent (Finset.univ : Finset (Fin 2)) yR 1 1) ≤
        muR (bigEvent (Finset.univ : Finset (Fin 2)) yR 1 1) +
          ENNReal.ofReal (Real.exp
            (-(1 ^ 2 * ((Finset.univ : Finset (Fin 2)).card : ℝ) / 1 ^ 4))) := by
  have := muR_prob
  have hsq : ∀ b, ((sgn b : ℤ) : ℝ) ^ 2 = 1 := by intro b; cases b <;> simp [sgn]
  have hE : SecondMoment muR (Finset.univ : Finset (Fin 2)) yR 1 := by
    intro i _
    simp only [yR, hsq]
    exact ⟨integrable_const _, by simp⟩
  have hev : sumEvent (Finset.univ : Finset (Fin 2)) yR 1 1 = ∅ := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    ext ω
    simp only [sumEvent, yR, hsq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    simp
  refine ⟨muR_prob, yR_indep, hE, by rw [hev]; simp, ?_⟩
  exact sumsq_tail muR _ yR (fun i => measurable_of_countable _) yR_indep 1 1 1 one_pos one_pos
    one_pos hE

end
end U12A7
