import U11Z_Circuit

/-!
# Uniform input

Conditioning on the first block, the output seed and all public rows
leaves a product of uniform torus coordinates. Each shifted harmonic
integrates to zero over a full period.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory MlweA

namespace U11Z

variable {M k q m n : ℕ}

abbrev Public (M k q m n : ℕ) :=
  ((Fin m → Sample M k q) × ℝ) × (Fin n → Key M k q)

def publicLaw (M k q m n : ℕ) [NeZero q] : Measure (Public M k q m n) :=
  ((Measure.pi fun _ : Fin m =>
    (keyLaw M k q).prod (Measure.pi fun _ : Fin (2 * M) => unifI)).prod unifI).prod
      (Measure.pi fun _ : Fin n => keyLaw M k q)

instance publicLaw_prob (M k q m n : ℕ) [NeZero q] :
    IsProbabilityMeasure (publicLaw M k q m n) := by
  unfold publicLaw
  infer_instance

def uniformBlock (x : Fin m → Sample M k q) : Fin m → Sample M k q :=
  fun i => uniformSample (x i).1 (x i).2

def uniformGuess (W : Solver M k q m) (w : Public M k q m n) : Key M k q :=
  guess W (uniformBlock w.1.1) w.1.2

def uniformAcceptance [NeZero q] (W : Solver M k q m) (α δ : ℝ) : ℝ :=
  ((publicLaw M k q m (mpp δ)).prod (unifModel δ (2 * M))).real
    {p | TW W α δ (uniformBlock p.1.1.1) p.1.1.2
      (fun i => uniformSample (p.1.2 i) (p.2 i))}

theorem uniformGuess_meas [NeZero q] (W : Solver M k q m) :
    Measurable (uniformGuess (n := n) W) := by
  have hx : ∀ i : Fin m, Measurable fun w : Public M k q m n => w.1.1 i :=
    fun i => (measurable_pi_apply i).comp measurable_fst.fst
  exact guess_meas W (fun w : Public M k q m n => uniformBlock w.1.1) (fun w => w.1.2)
    (fun i => (hx i).fst)
    (fun i c => ((measurable_pi_apply c).comp (hx i).snd).fract) measurable_fst.snd

theorem uniform_shift_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : Ω → ℝ} (hb : HasLaw b unifI μ)
    {l : ℕ} (hl : 0 < l) (d : ℝ) :
    ∫ w, cos (2 * π * l * (d + b w)) ∂μ = 0 := by
  have h : (∫ w, cos (2 * π * l * (d + b w)) ∂μ) =
      ∫ x in Set.Icc (0 : ℝ) 1, cos (2 * π * l * (d + x)) :=
    hb.integral_comp (f := fun x : ℝ => cos (2 * π * l * (d + x))) (by fun_prop)
  have ht : (2 * π * l : ℝ) ≠ 0 := by positivity
  rw [h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun x => cos (2 * π * l * x)) d,
    intervalIntegral.integral_comp_mul_left (fun x => cos x) ht, integral_cos,
    add_zero, show 2 * π * l * (d + 1) = 2 * π * l * d + l * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, sub_self, smul_zero]

/-- Independent uniform vectors with an arbitrary measurable offset from the first factor. -/
theorem uniform_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {α δ : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (D : Ω → Fin (mpp δ) → Fin N → ℝ)
    (hD : ∀ i c, Measurable fun w => D w i c) :
    (μ.prod (unifModel δ N)).real {p | kappa0 α / 2 ≤
      (1 / (mpp δ : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => D p.1 i c + p.2 i c)} ≤ δ / 10 := by
  have hl : 0 < lOf α := by
    unfold lOf
    apply Nat.ceil_pos.2
    positivity
  have he : ∀ (i : Fin (mpp δ)) (c : Fin N),
      Measurable (fun y : Fin (mpp δ) → Fin N → ℝ => y i c) :=
    fun i c => (measurable_pi_apply c).comp (measurable_pi_apply i)
  have hu : ∀ (i : Fin (mpp δ)) (c : Fin N),
      HasLaw (fun y : Fin (mpp δ) → Fin N → ℝ => y i c) unifI (unifModel δ N) := by
    intro i c
    have h1 : MeasurePreserving (fun y : Fin (mpp δ) → Fin N → ℝ => y i) (unifModel δ N)
        (Measure.pi fun _ : Fin N => unifI) := measurePreserving_eval _ i
    have h2 : MeasurePreserving (fun z : Fin N → ℝ => z c) (Measure.pi fun _ : Fin N => unifI)
        unifI := measurePreserving_eval _ c
    exact (h2.comp h1).hasLaw
  refine lemma2b_core μ (unifModel δ N) (mpp_pos hd hd')
    (fun w i y => cosAvg (lOf α) (fun c => D w i c + y i c)) ?_
    (fun _ _ _ => cosAvg_abs_le _ hN _) (kappa0_pos α).le ?_ ?_
    (MlweConstants.hoeffding_lemma2 hd hd' (kappa0_ge' ha ha')).2 hd.le
  · intro i
    exact (cosAvg_measurable _).comp (measurable_pi_iff.2 fun c =>
      ((hD i c).comp measurable_fst).add ((he i c).comp measurable_snd))
  · intro w
    exact iIndepFun_pi (μ := fun _ : Fin (mpp δ) => Measure.pi fun _ : Fin N => unifI)
      (X := fun i (z : Fin N → ℝ) => cosAvg (lOf α) (fun c => D w i c + z c))
      (fun i => ((cosAvg_measurable _).comp (measurable_pi_iff.2 fun c =>
        measurable_const.add (measurable_pi_apply c))).aemeasurable)
  · intro w
    have hz : ∀ i, (∫ y, cosAvg (lOf α) (fun c => D w i c + y i c) ∂(unifModel δ N)) = 0 := by
      intro i
      rw [integral_cosAvg (unifModel δ N) _ (fun c y => D w i c + y i c)
        (fun c => measurable_const.add (he i c))]
      have hcoord : ∀ c : Fin N, (∫ y, cos (2 * π * lOf α * (D w i c + y i c))
          ∂(unifModel δ N)) = 0 :=
        fun c => uniform_shift_mean (hu i c) hl (D w i c)
      simp only [hcoord, Finset.sum_const_zero, mul_zero]
    simp only [hz, Finset.sum_const_zero, mul_zero]
    exact div_nonneg (kappa0_pos α).le (by norm_num)

theorem uniform_test [NeZero q] (W : Solver M k q m) (hM : 0 < M) {α δ : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    uniformAcceptance W α δ ≤ δ / 10 := by
  have hstat : uniformAcceptance W α δ =
      ((publicLaw M k q m (mpp δ)).prod (unifModel δ (2 * M))).real
        {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) * ∑ i, cosAvg (lOf α)
          (fun c => -phase (p.1.2 i) (uniformGuess W p.1) c + p.2 i c)} := by
    unfold uniformAcceptance TW
    refine congrArg ((publicLaw M k q m (mpp δ)).prod (unifModel δ (2 * M))).real
      (Set.ext fun p => ?_)
    exact iff_of_eq (congrArg (fun t => kappa0 α / 2 ≤ t)
      (statistic_uniform α (uniformGuess W p.1) p.1.2 p.2))
  rw [hstat]
  refine uniform_bound (publicLaw M k q m (mpp δ)) (by omega : 0 < 2 * M) ha ha' hd hd'
    (fun w i c => -phase (w.2 i) (uniformGuess W w) c) ?_
  intro i c
  have hrow : Measurable fun w : Public M k q m (mpp δ) => w.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact (phase_meas hrow (uniformGuess_meas (n := mpp δ) W) c).neg

end U11Z
