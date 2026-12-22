import Mathlib

/-!
# Normalized independent exponential variables: small coordinates and small partial sums
-/

open MeasureTheory ProbabilityTheory

namespace PermBarrier

/-- The law of `n` independent standard exponential variables. -/
noncomputable def expLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => ProbabilityTheory.expMeasure 1

/-- The smallest share of the sum over `s` that is carried by `u` elements of `s`. -/
noncomputable def ratioMin {n : ℕ} (s : Finset (Fin n)) (u : ℕ) (e : Fin n → ℝ) : ℝ :=
  ⨅ a : {a : Finset (Fin n) // a ⊆ s ∧ a.card = u}, (∑ i ∈ a.1, e i) / ∑ i ∈ s, e i


noncomputable abbrev μe : Measure ℝ := expMeasure 1

instance : IsProbabilityMeasure μe := isProbabilityMeasure_expMeasure one_pos

lemma real_Iic_μe (x : ℝ) : μe.real (Set.Iic x) = if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
  rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]; simp

lemma real_Ioi_μe {x : ℝ} (hx : 0 ≤ x) : μe.real (Set.Ioi x) = Real.exp (-x) := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, real_Iic_μe]; simp [hx]

lemma μe_Iio_zero : μe (Set.Iio 0) = 0 := by
  have : μe = volume.withDensity (exponentialPDF 1) := rfl
  rw [this, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

lemma ae_nonneg_μe : ∀ᵐ x ∂μe, 0 ≤ x := by
  rw [Filter.Eventually, mem_ae_iff]
  have : {x : ℝ | 0 ≤ x}ᶜ = Set.Iio 0 := by ext x; simp
  rw [this]; exact μe_Iio_zero

lemma μe_eq : μe = volume.withDensity (fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) := by
  have : μe = volume.withDensity (exponentialPDF 1) := rfl
  rw [this]; congr 1; ext x; simp [exponentialPDF_eq]

lemma meas_pdf : Measurable (fun x : ℝ => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) :=
  Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)

lemma integral_μe (g : ℝ → ℝ) :
    ∫ x, g x ∂μe = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * g x := by
  rw [μe_eq, integral_withDensity_eq_integral_toReal_smul meas_pdf (by simp)]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1; ext x
  by_cases hx : 0 ≤ x
  · simp [hx, Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), (Real.exp_pos _).le]
  · simp [hx, show x ∉ Set.Ici 0 from hx]

lemma integrable_μe_iff (g : ℝ → ℝ) :
    Integrable g μe ↔ IntegrableOn (fun x => Real.exp (-x) * g x) (Set.Ioi 0) := by
  rw [μe_eq, integrable_withDensity_iff_integrable_smul' meas_pdf (by simp)]
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integrable_indicator_iff measurableSet_Ici]
  apply integrable_congr
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : 0 ≤ x
  · simp [hx, Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), (Real.exp_pos _).le]
  · simp [hx, show x ∉ Set.Ici 0 from hx]

lemma integrable_id_μe : Integrable (fun x : ℝ => x) μe := by
  rw [integrable_μe_iff]
  have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]

lemma integral_id_μe : ∫ x, x ∂μe = 1 := by
  rw [integral_μe]
  have := Real.Gamma_eq_integral (s := 2) (by norm_num)
  rw [Real.Gamma_two] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]

lemma integrable_exp_μe : Integrable (fun x : ℝ => Real.exp (-x)) μe := by
  rw [integrable_μe_iff]
  have := exp_neg_integrableOn_Ioi 0 (b := 2) (by norm_num)
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [← Real.exp_add]; congr 1; ring

lemma integral_exp_μe : ∫ x, Real.exp (-x) ∂μe = 1/2 := by
  rw [integral_μe]
  have h := integral_exp_mul_Ioi (a := -2) (by norm_num) 0
  have : ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * Real.exp (-x) = ∫ x in Set.Ioi (0:ℝ), Real.exp (-2 * x) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
      simp only [← Real.exp_add]; congr 1; ring)
  rw [this, h]; norm_num


instance (n : ℕ) : IsProbabilityMeasure (expLaw n) := by unfold expLaw; infer_instance

lemma prod_aux {n : ℕ} (s : Finset (Fin n)) {g : ℝ → ℝ} (hg : Integrable g μe) :
    Integrable (fun e : Fin n → ℝ => ∏ l ∈ s, g (e l)) (expLaw n) ∧
    ∫ e, ∏ l ∈ s, g (e l) ∂(expLaw n) = (∫ x, g x ∂μe) ^ s.card := by
  classical
  let f : Fin n → ℝ → ℝ := fun i x => if i ∈ s then g x else 1
  have hf : ∀ e : Fin n → ℝ, ∏ i, f i (e i) = ∏ l ∈ s, g (e l) := by
    intro e
    simp only [f]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext; simp
  constructor
  · have : Integrable (fun e : Fin n → ℝ => ∏ i, f i (e i)) (expLaw n) := by
      apply Integrable.fintype_prod (μ := fun _ => μe)
      intro i; simp only [f]; split_ifs
      · exact hg
      · exact integrable_const _
    simpa [hf] using this
  · have := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μe) f
    simp only [hf] at this
    rw [show expLaw n = Measure.pi (fun _ : Fin n => μe) from rfl, this]
    simp only [f]
    have : ∀ i : Fin n, (∫ (x : ℝ), (if i ∈ s then g x else 1) ∂μe) = if i ∈ s then ∫ x, g x ∂μe else 1 := by
      intro i; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite]
    simp

lemma sum_small_aux {n : ℕ} (s : Finset (Fin n)) :
    (expLaw n).real {e | ∑ l ∈ s, e l < s.card / 4} ≤ (Real.exp (1/4) / 2) ^ s.card := by
  obtain ⟨hi, hint⟩ := prod_aux s integrable_exp_μe
  rw [integral_exp_μe] at hint
  have hmeas : MeasurableSet {e : Fin n → ℝ | ∑ l ∈ s, e l < s.card / 4} :=
    measurableSet_lt (by fun_prop) measurable_const
  calc (expLaw n).real {e | ∑ l ∈ s, e l < s.card / 4}
      = ∫ e, Set.indicator {e : Fin n → ℝ | ∑ l ∈ s, e l < s.card / 4} (fun _ => (1:ℝ)) e ∂(expLaw n) := by
        rw [integral_indicator_const _ hmeas]; simp
    _ ≤ ∫ e, Real.exp (s.card / 4) * ∏ l ∈ s, Real.exp (-(e l)) ∂(expLaw n) := by
        apply integral_mono
        · exact (integrable_const (1:ℝ)).indicator hmeas
        · exact hi.const_mul _
        · intro e
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          rw [← Real.exp_sum, ← Real.exp_add]
          split_ifs with h
          · rw [Real.one_le_exp_iff]; rw [Finset.sum_neg_distrib]; linarith
          · exact (Real.exp_pos _).le
    _ = (Real.exp (1/4) / 2) ^ s.card := by
        rw [integral_const_mul, hint]
        have : Real.exp (s.card / 4) = Real.exp (1/4) ^ s.card := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [this, ← mul_pow]; congr 1; ring

/-- The sum of standard exponential variables is rarely below a quarter of its mean. -/
theorem exp_sum_small : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : Finset (Fin n)), 1 ≤ s.card →
    (expLaw n).real {e | ∑ l ∈ s, e l < s.card / 4} ≤ C / (s.card : ℝ) ^ 2 := by
  set ρ : ℝ := Real.exp (1/4) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have : Real.exp (1/4) < 2 := by
      have h4 : Real.exp (1/4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9
      by_contra hcon
      push_neg at hcon
      have : (2:ℝ)^4 ≤ Real.exp (1/4) ^ 4 := by gcongr
      linarith
    rw [hρ]; linarith
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := ρ) (by rw [abs_of_nonneg hρ0]; exact hρ1)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n s hs => ?_⟩
  refine (sum_small_aux s).trans ?_
  have hk : (0:ℝ) < s.card := by exact_mod_cast hs
  have : ((s.card : ℕ) : ℝ) ^ 2 * ρ ^ s.card ≤ B := hB ⟨s.card, rfl⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [le_max_left B 1]

lemma μe_Iio_le (a : ℝ) : μe (Set.Iio a) ≤ ENNReal.ofReal a := by
  rcases le_or_gt a 0 with h | h
  · have : μe (Set.Iio a) ≤ μe (Set.Iio 0) := measure_mono (Set.Iio_subset_Iio h)
    rw [μe_Iio_zero] at this
    exact this.trans bot_le
  · calc μe (Set.Iio a) ≤ μe (Set.Iic a) := measure_mono Set.Iio_subset_Iic_self
      _ = ENNReal.ofReal (μe.real (Set.Iic a)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal a := by
        apply ENNReal.ofReal_le_ofReal
        rw [real_Iic_μe, if_pos h.le]
        linarith [Real.add_one_le_exp (-a)]

lemma prob_lt_mul {n : ℕ} (i : Fin n) (T : Finset (Fin n)) (hi : i ∉ T) {c : ℝ} (hc : 0 ≤ c) :
    (expLaw n).real {e | e i < c * ∑ l ∈ T, e l} ≤ c * T.card := by
  have hind : iIndepFun (fun (i : Fin n) (e : Fin n → ℝ) => e i) (expLaw n) :=
    iIndepFun_pi (μ := fun _ : Fin n => μe) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hY := hind.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi
  have hYm : Measurable (fun e : Fin n → ℝ => ∑ l ∈ T, e l) := by fun_prop
  have hXm : Measurable (fun e : Fin n → ℝ => e i) := measurable_pi_apply i
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hXm.aemeasurable).1
    (by simpa [Finset.sum_fn] using hY)
  have hXlaw : (expLaw n).map (fun e : Fin n → ℝ => e i) = μe :=
    (measurePreserving_eval (fun _ : Fin n => μe) i).map_eq
  rw [hXlaw] at hmap
  set A : Set (ℝ × ℝ) := {p | p.2 < c * p.1} with hA
  have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 : (expLaw n) {e | e i < c * ∑ l ∈ T, e l} =
      ((expLaw n).map (fun e : Fin n → ℝ => ∑ l ∈ T, e l)).prod μe A := by
    rw [← hmap, Measure.map_apply (hYm.prodMk hXm) hAm]; rfl
  have h2 : ((expLaw n).map (fun e : Fin n → ℝ => ∑ l ∈ T, e l)).prod μe A
      = ∫⁻ y, μe (Set.Iio (c * y)) ∂((expLaw n).map (fun e : Fin n → ℝ => ∑ l ∈ T, e l)) := by
    rw [Measure.prod_apply hAm]; rfl
  have h3 : ∫⁻ y, μe (Set.Iio (c * y)) ∂((expLaw n).map (fun e : Fin n → ℝ => ∑ l ∈ T, e l))
      ≤ ∫⁻ e, ENNReal.ofReal (c * ∑ l ∈ T, e l) ∂(expLaw n) := by
    have hmf : Measurable (fun y : ℝ => μe (Set.Iio (c * y))) :=
      measurable_measure_prodMk_left (ν := μe) hAm
    rw [lintegral_map hmf hYm]
    exact lintegral_mono (fun e => μe_Iio_le _)
  have hint : Integrable (fun e : Fin n → ℝ => c * ∑ l ∈ T, e l) (expLaw n) := by
    refine Integrable.const_mul (integrable_finsetSum _ (fun l _ => ?_)) _
    exact integrable_comp_eval (μ := fun _ : Fin n => μe) (i := l) (f := fun x => x) integrable_id_μe
  have hnn : 0 ≤ᵐ[expLaw n] fun e : Fin n → ℝ => c * ∑ l ∈ T, e l := by
    have : ∀ᵐ e ∂(expLaw n), ∀ l, 0 ≤ e l := by
      rw [ae_all_iff]; intro l
      exact (measurePreserving_eval (fun _ : Fin n => μe) l).quasiMeasurePreserving.ae ae_nonneg_μe
    filter_upwards [this] with e he
    exact mul_nonneg hc (Finset.sum_nonneg (fun l _ => he l))
  have h4 : ∫⁻ e, ENNReal.ofReal (c * ∑ l ∈ T, e l) ∂(expLaw n)
      = ENNReal.ofReal (c * T.card) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, integral_finsetSum]
    · have hmean : ∀ l : Fin n, ∫ a : Fin n → ℝ, a l ∂(expLaw n) = 1 := fun l =>
        (integral_eval (μ := fun _ : Fin n => μe)).trans integral_id_μe
      congr 2
      rw [Finset.sum_congr rfl (fun l _ => hmean l)]
      simp
    · intro l _
      exact integrable_comp_eval (μ := fun _ : Fin n => μe) (i := l) (f := fun x => x) integrable_id_μe
  have := h1.trans_le (h2.le.trans (h3.trans h4.le))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

lemma ae_nonneg_all (n : ℕ) : ∀ᵐ e ∂(expLaw n), ∀ l, 0 ≤ e l := by
  rw [ae_all_iff]; intro l
  exact (measurePreserving_eval (fun _ : Fin n => μe) l).quasiMeasurePreserving.ae ae_nonneg_μe

/-- A coordinate is a small share of the sum over `s` only with small probability. -/
theorem exp_small_share {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    (expLaw n).real {e | e i < t * ∑ l ∈ s, e l} ≤ 2 * t * s.card := by
  have hk : (1:ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  rcases le_or_gt (1/2) t with h | h
  · calc (expLaw n).real {e | e i < t * ∑ l ∈ s, e l} ≤ 1 := measureReal_le_one
      _ ≤ 2 * t * s.card := by nlinarith
  · have hT := prob_lt_mul i (s.erase i) (Finset.notMem_erase i s) (c := 2 * t) (by positivity)
    have hcard : ((s.erase i).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_erase_le
    refine le_trans ?_ (hT.trans (by nlinarith))
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    · filter_upwards [ae_nonneg_all n] with e he hmem
      have hmem' : e i < t * ∑ l ∈ s, e l := hmem
      show e i < 2 * t * ∑ l ∈ s.erase i, e l
      rw [← Finset.add_sum_erase s _ hi] at hmem'
      nlinarith [he i]

lemma μe_Ioi {x : ℝ} (hx : 0 ≤ x) : μe (Set.Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [← real_Ioi_μe hx, ofReal_measureReal (measure_ne_top _ _)]

lemma meas_all_gt {n b : ℕ} (g : Fin b → Fin n) (hg : Function.Injective g) {x : ℝ} (hx : 0 ≤ x) :
    expLaw n {e | ∀ r, x < e (g r)} = ENNReal.ofReal (Real.exp (-x)) ^ b := by
  classical
  have hset : {e : Fin n → ℝ | ∀ r, x < e (g r)} =
      Set.pi Set.univ (fun l => if l ∈ Finset.univ.image g then Set.Ioi x else Set.univ) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h l
      split_ifs with hl
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hl
        exact h r
      · trivial
    · intro h r
      have := h (g r)
      rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ r))] at this
      exact this
  rw [hset]
  show Measure.pi (fun _ : Fin n => μe) _ = _
  rw [Measure.pi_pi]
  have : ∀ l : Fin n, μe (if l ∈ Finset.univ.image g then Set.Ioi x else Set.univ)
      = if l ∈ Finset.univ.image g then ENNReal.ofReal (Real.exp (-x)) else 1 := by
    intro l; split_ifs
    · exact μe_Ioi hx
    · exact measure_univ
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_image_of_injective _ hg]
  simp

lemma measurable_blockMin {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) :
    Measurable (fun e : Fin n → ℝ => (Finset.univ : Finset (Fin b)).inf' ⟨⟨0,hb⟩, Finset.mem_univ _⟩
      (fun r => e (g r))) := by
  have key : Measurable ((Finset.univ : Finset (Fin b)).inf' ⟨⟨0,hb⟩, Finset.mem_univ _⟩
      (fun r => (fun e : Fin n → ℝ => e (g r)))) := by
    apply Finset.inf'_induction (p := fun f : (Fin n → ℝ) → ℝ => Measurable f)
    · intro f hf f' hf'
      show Measurable (fun a => min (f a) (f' a))
      exact hf.min hf'
    · exact fun r _ => measurable_pi_apply (g r)
  convert key using 1
  ext e
  exact (Finset.inf'_apply (s := (Finset.univ : Finset (Fin b))) (Finset.univ_nonempty_iff.2 ⟨⟨0,hb⟩⟩) (fun r (e : Fin n → ℝ) => e (g r)) e).symm

lemma lintegral_tail {b : ℕ} (hb : 0 < b) :
    ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) ^ b * ENNReal.ofReal (2 * t)
      = ENNReal.ofReal (2 / (b:ℝ) ^ 2) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hint : IntegrableOn (fun t : ℝ => t ^ (2 - 1 : ℝ) * Real.exp (-(b * t))) (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b) (by norm_num) one_pos hbr
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; norm_num
  have h1 : ∀ t ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) ^ b * ENNReal.ofReal (2 * t)
      = ENNReal.ofReal (2 * (t ^ (2 - 1 : ℝ) * Real.exp (-(b * t)))) := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.exp_nat_mul]
    simp only [Real.rpow_one, show (2:ℝ) - 1 = 1 by norm_num]
    rw [show (b:ℝ) * -t = -(b * t) by ring]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)]
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hbr]
    congr 1
    rw [Real.rpow_two, Real.Gamma_two]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0:ℝ) < t := ht
    positivity

/-- Minimum of the coordinates `e (g 0), ..., e (g (b-1))`. -/
noncomputable def blockMin {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (e : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin b)).inf'
    (⟨⟨0, hb⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin b)).Nonempty) (fun r => e (g r))

lemma blockMin_le {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (e : Fin n → ℝ) (r : Fin b) :
    blockMin hb g e ≤ e (g r) := Finset.inf'_le _ (Finset.mem_univ r)

lemma exists_blockMin_eq {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (e : Fin n → ℝ) :
    ∃ r, blockMin hb g e = e (g r) := by
  obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_inf' (⟨⟨0, hb⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin b)).Nonempty) (fun r => e (g r))
  exact ⟨r, h⟩

lemma lt_blockMin_iff {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (e : Fin n → ℝ) (x : ℝ) :
    x < blockMin hb g e ↔ ∀ r, x < e (g r) := by
  unfold blockMin
  exact (Finset.lt_inf'_iff _).trans (by simp)

lemma blockMin_nonneg {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (e : Fin n → ℝ) (he : ∀ l, 0 ≤ e l) :
    0 ≤ blockMin hb g e := by
  obtain ⟨r, hr⟩ := exists_blockMin_eq hb g e
  rw [hr]; exact he _

lemma measurable_blockMin' {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) :
    Measurable (blockMin hb g) := measurable_blockMin hb g

lemma blockMin_sq_lintegral {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (hg : Function.Injective g) :
    ∫⁻ e, ENNReal.ofReal (blockMin hb g e ^ 2) ∂(expLaw n) = ENNReal.ofReal (2 / (b:ℝ) ^ 2) := by
  have hnn : 0 ≤ᵐ[expLaw n] blockMin hb g := by
    filter_upwards [ae_nonneg_all n] with e he
    exact blockMin_nonneg hb g e he
  have key := lintegral_comp_eq_lintegral_meas_lt_mul (expLaw n) hnn (measurable_blockMin' hb g).aemeasurable
    (g := fun t : ℝ => 2 * t) (fun t _ => (by apply Continuous.intervalIntegrable; fun_prop))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have : (0:ℝ) < t := ht
        positivity)
  have hL : ∀ e, (∫ t in (0:ℝ)..blockMin hb g e, 2 * t) = blockMin hb g e ^ 2 := by
    intro e
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp_rw [hL] at key
  rw [key, ← lintegral_tail hb]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : (0:ℝ) ≤ t := le_of_lt ht
  congr 1
  have : {a : Fin n → ℝ | t < blockMin hb g a} = {e | ∀ r, t < e (g r)} := by
    ext e; exact lt_blockMin_iff hb g e t
  rw [this, meas_all_gt g hg ht']

lemma ratioMin_nonneg {n : ℕ} (s : Finset (Fin n)) (u : ℕ) (e : Fin n → ℝ) (he : ∀ l, 0 ≤ e l) :
    0 ≤ ratioMin s u e :=
  Real.iInf_nonneg (fun a => div_nonneg (Finset.sum_nonneg fun i _ => he i)
    (Finset.sum_nonneg fun i _ => he i))

lemma ratioMin_le {n : ℕ} (s : Finset (Fin n)) (u : ℕ) (e : Fin n → ℝ) (he : ∀ l, 0 ≤ e l)
    (a : Finset (Fin n)) (ha : a ⊆ s) (hc : a.card = u) :
    ratioMin s u e ≤ (∑ i ∈ a, e i) / ∑ i ∈ s, e i :=
  by
  have hbdd : BddBelow (Set.range fun a : {a : Finset (Fin n) // a ⊆ s ∧ a.card = u} =>
      (∑ i ∈ a.1, e i) / ∑ i ∈ s, e i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a', rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => he i) (Finset.sum_nonneg fun i _ => he i)
  exact ciInf_le hbdd (⟨a, ha, hc⟩ : {a : Finset (Fin n) // a ⊆ s ∧ a.card = u})

lemma ratioMin_zero {n : ℕ} (s : Finset (Fin n)) (e : Fin n → ℝ) : ratioMin s 0 e = 0 := by
  unfold ratioMin
  have : ∀ a : {a : Finset (Fin n) // a ⊆ s ∧ a.card = 0}, (∑ i ∈ a.1, e i) / ∑ i ∈ s, e i = 0 := by
    intro a
    rw [Finset.card_eq_zero.1 a.2.2]; simp
  simp_rw [this]
  simp

lemma ratioMin_sq_le {n b u : ℕ} (s : Finset (Fin n)) (hb : 0 < b) (hu : 0 < u)
    (φ : Fin u → Fin b → Fin n) (hφs : ∀ j r, φ j r ∈ s)
    (hφi : ∀ j j' r r', φ j r = φ j' r' → j = j')
    (e : Fin n → ℝ) (he : ∀ l, 0 ≤ e l) :
    ratioMin s u e ^ 2 ≤ (if ∑ l ∈ s, e l < s.card / 4 then (1:ℝ) else 0)
      + 16 * u / (s.card : ℝ) ^ 2 * ∑ j, blockMin hb (φ j) e ^ 2 := by
  classical
  choose r hr using fun j => exists_blockMin_eq hb (φ j) e
  set a : Finset (Fin n) := Finset.univ.image (fun j => φ j (r j)) with ha
  have hinj : Function.Injective (fun j => φ j (r j)) := fun j j' h => hφi _ _ _ _ h
  have hasub : a ⊆ s := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact hφs _ _
  have hcard : a.card = u := by
    rw [ha, Finset.card_image_of_injective _ hinj]; simp
  have hsum : ∑ i ∈ a, e i = ∑ j, blockMin hb (φ j) e := by
    rw [ha, Finset.sum_image (fun j _ j' _ h => hinj h)]
    exact Finset.sum_congr rfl (fun j _ => (hr j).symm)
  set S := ∑ l ∈ s, e l with hS
  set T := ∑ j, blockMin hb (φ j) e with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => he i
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => blockMin_nonneg hb _ e he
  have hTS : T ≤ S := by
    rw [← hsum]; exact Finset.sum_le_sum_of_subset_of_nonneg hasub (fun i _ _ => he i)
  have hle := ratioMin_le s u e he a hasub hcard
  rw [hsum] at hle
  have h0 := ratioMin_nonneg s u e he
  have hk : (0:ℝ) < s.card := by
    have : 0 < s.card := lt_of_lt_of_le (hcard ▸ hu) (Finset.card_le_card hasub)
    exact_mod_cast this
  have hcs : T ^ 2 ≤ u * ∑ j, blockMin hb (φ j) e ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin u))) (f := fun j => blockMin hb (φ j) e)
    simpa using this
  have hnn : 0 ≤ ∑ j, blockMin hb (φ j) e ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  split_ifs with hlt
  · have : ratioMin s u e ≤ 1 := hle.trans (div_le_one_of_le₀ hTS hS0)
    have : ratioMin s u e ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ 16 * (u:ℝ) / (s.card : ℝ) ^ 2 * ∑ j, blockMin hb (φ j) e ^ 2 := by positivity
    linarith
  · push Not at hlt
    have hSpos : 0 < S := by linarith
    have h1 : ratioMin s u e ≤ 4 * T / s.card := by
      refine hle.trans ?_
      rw [div_le_div_iff₀ hSpos hk]
      nlinarith
    have h2 : ratioMin s u e ^ 2 ≤ (4 * T / s.card) ^ 2 := by
      apply pow_le_pow_left₀ h0 h1
    refine h2.trans ?_
    rw [zero_add, div_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith

lemma blockMin_sq_integral {n b : ℕ} (hb : 0 < b) (g : Fin b → Fin n) (hg : Function.Injective g) :
    Integrable (fun e => blockMin hb g e ^ 2) (expLaw n) ∧
      ∫ e, blockMin hb g e ^ 2 ∂(expLaw n) = 2 / (b:ℝ) ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun e => blockMin hb g e ^ 2) (expLaw n) :=
    ((measurable_blockMin' hb g).pow_const 2).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[expLaw n] fun e => blockMin hb g e ^ 2 := Filter.Eventually.of_forall fun e => sq_nonneg _
  have hl := blockMin_sq_lintegral hb g hg
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable hmeas hnn, hl]; exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl]
    exact ENNReal.toReal_ofReal (by positivity)

lemma arith_aux (u k b : ℝ) (hu : 0 < u) (hk : 0 < k) (hb : 0 < b) (hkb : k ≤ 2 * u * b) :
    16 * u / k ^ 2 * (u * (2 / b ^ 2)) ≤ 128 * (u ^ 4 / k ^ 4) := by
  have hk2 : k ^ 2 ≤ 4 * u ^ 2 * b ^ 2 := by
    have := pow_le_pow_left₀ hk.le hkb 2
    calc k ^ 2 ≤ (2 * u * b) ^ 2 := this
      _ = 4 * u ^ 2 * b ^ 2 := by ring
  have e1 : 16 * u / k ^ 2 * (u * (2 / b ^ 2)) = 32 * u ^ 2 / (k ^ 2 * b ^ 2) := by
    field_simp; ring
  have e2 : 128 * (u ^ 4 / k ^ 4) = 128 * u ^ 4 / k ^ 4 := by ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hk2 (by positivity : (0:ℝ) ≤ 32 * u ^ 2 * k ^ 2)
  nlinarith [hm]

lemma final_aux (P Q X Y C₀ : ℝ) (hC : 0 ≤ C₀) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : P ≤ C₀ * Y)
    (hQ : Q ≤ 128 * X) : P + Q ≤ (128 + C₀) * (X + Y) := by
  nlinarith [mul_nonneg hC hX]

/-- Second moment of the smallest share of `u` among `k` coordinates. -/
theorem exp_ratioMin_sq : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : Finset (Fin n)) (u : ℕ), 1 ≤ s.card → u ≤ s.card →
    ∫ e, ratioMin s u e ^ 2 ∂(expLaw n) ≤ C * ((u : ℝ) ^ 4 / (s.card : ℝ) ^ 4 + 1 / (s.card : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exp_sum_small
  refine ⟨128 + C₀, by positivity, fun n s u hs hus => ?_⟩
  have hk : (0:ℝ) < s.card := by exact_mod_cast hs
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have h0 : ∀ e : Fin n → ℝ, ratioMin s 0 e ^ 2 = 0 := fun e => by simp [ratioMin_zero]
    simp_rw [h0]
    rw [integral_zero]
    apply mul_nonneg (by positivity)
    positivity
  set k := s.card with hkdef
  set b := k / u with hbdef
  have hb : 0 < b := Nat.div_pos hus hu
  have hub : u * b ≤ k := Nat.mul_div_le k u
  have hkb : k ≤ 2 * u * b := by
    have h1 := Nat.div_add_mod k u
    have h2 := Nat.mod_lt k hu
    have h3 : u ≤ u * b := Nat.le_mul_of_pos_right u hb
    nlinarith
  clear_value b
  -- the blocks
  obtain ⟨ψ⟩ : Nonempty (Fin u × Fin b ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hub)
  set φ : Fin u → Fin b → Fin n := fun j r => (ψ (j, r) : Fin n) with hφ
  have hφs : ∀ j r, φ j r ∈ s := fun j r => (ψ (j, r)).2
  have hφinj : ∀ j r j' r', φ j r = φ j' r' → j = j' ∧ r = r' := by
    intro j r j' r' h
    have := ψ.injective (Subtype.ext h)
    simpa using this
  have hφi : ∀ j j' r r', φ j r = φ j' r' → j = j' := fun j j' r r' h => (hφinj j r j' r' h).1
  have hφr : ∀ j, Function.Injective (φ j) := fun j r r' h => (hφinj j r j r' h).2
  have hmeasS : MeasurableSet {e : Fin n → ℝ | ∑ l ∈ s, e l < k / 4} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hint1 : Integrable (fun e : Fin n → ℝ => if ∑ l ∈ s, e l < k / 4 then (1:ℝ) else 0) (expLaw n) := by
    have : (fun e : Fin n → ℝ => if ∑ l ∈ s, e l < k / 4 then (1:ℝ) else 0) =
        Set.indicator {e : Fin n → ℝ | ∑ l ∈ s, e l < k / 4} (fun _ => (1:ℝ)) := by
      ext e; simp [Set.indicator_apply]
    rw [this]; exact (integrable_const (1:ℝ)).indicator hmeasS
  have hint2 : Integrable (fun e : Fin n → ℝ => 16 * u / (k : ℝ) ^ 2 * ∑ j, blockMin hb (φ j) e ^ 2) (expLaw n) :=
    (integrable_finsetSum _ (fun j _ => (blockMin_sq_integral hb (φ j) (hφr j)).1)).const_mul _
  have hmono : ∫ e, ratioMin s u e ^ 2 ∂(expLaw n) ≤ ∫ e, ((if ∑ l ∈ s, e l < k / 4 then (1:ℝ) else 0)
      + 16 * u / (k : ℝ) ^ 2 * ∑ j, blockMin hb (φ j) e ^ 2) ∂(expLaw n) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun e => sq_nonneg _) (hint1.add hint2)
    filter_upwards [ae_nonneg_all n] with e he
    exact ratioMin_sq_le s hb hu φ hφs hφi e he
  refine hmono.trans ?_
  rw [integral_add hint1 hint2, integral_const_mul]
  have hI1 : ∫ e, (if ∑ l ∈ s, e l < k / 4 then (1:ℝ) else 0) ∂(expLaw n)
      = (expLaw n).real {e | ∑ l ∈ s, e l < k / 4} := by
    have : (fun e : Fin n → ℝ => if ∑ l ∈ s, e l < k / 4 then (1:ℝ) else 0) =
        Set.indicator {e : Fin n → ℝ | ∑ l ∈ s, e l < k / 4} (fun _ => (1:ℝ)) := by
      ext e; simp [Set.indicator_apply]
    rw [this, integral_indicator_const _ hmeasS]; simp
  have hI2 : ∫ e, ∑ j, blockMin hb (φ j) e ^ 2 ∂(expLaw n) = u * (2 / (b:ℝ) ^ 2) := by
    rw [integral_finsetSum _ (fun j _ => (blockMin_sq_integral hb (φ j) (hφr j)).1)]
    rw [Finset.sum_congr rfl (fun j _ => (blockMin_sq_integral hb (φ j) (hφr j)).2)]
    simp
  rw [hI1, hI2]
  have hP := hC₀' n s hs
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hkb' : (k:ℝ) ≤ 2 * u * b := by exact_mod_cast hkb
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  -- 16 u / k² * u * 2/b² ≤ 128 u⁴/k⁴
  have h3 := arith_aux (u:ℝ) (k:ℝ) (b:ℝ) hu' hk hb' hkb'
  have h5 : (expLaw n).real {e | ∑ l ∈ s, e l < k / 4} ≤ C₀ * (1 / (k:ℝ) ^ 2) := by
    rw [mul_one_div]; exact hP
  have h6 : (0:ℝ) ≤ (u:ℝ) ^ 4 / (k:ℝ) ^ 4 :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
  have h7 : (0:ℝ) ≤ 1 / (k:ℝ) ^ 2 := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  exact final_aux _ _ _ _ C₀ hC₀.le h6 h7 h5 h3

end PermBarrier
