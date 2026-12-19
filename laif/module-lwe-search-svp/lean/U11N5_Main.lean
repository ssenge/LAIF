import Mathlib
import U11M3_SD
import U11N5_Iface

/-!
# Statistical distance toolkit for probability measures

Proofs of the four toolkit inequalities for `U11M3.sdM`:
pushforward under a measurable map (`sd_map`), subadditivity on finite product measures (`sd_pi`),
conditioning on a measurable event of positive mass (`sd_cond_eq` and `sd_cond`), and pushforward
through a measurable Markov kernel (`sd_bind` via `sd_integral_le`). Also includes event transfer,
finite-chain triangle inequality, and concrete examples illustrating each statement and its
sharpness.
-/

open MeasureTheory
open scoped ENNReal

namespace U11N5

/-! ### Helper bound, event transfer, and finite triangle inequality -/

/-- Upper bound on `U11M3.sdM μ ν` from a uniform bound over all measurable sets. -/
lemma sdM_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A : Set α, MeasurableSet A → |μ.real A - ν.real A| ≤ c) :
    U11M3.sdM μ ν ≤ c := by
  unfold U11M3.sdM
  exact Real.iSup_le (fun A => Real.iSup_le (fun hA => h A hA) hc) hc

/-- Event-probability difference bounded by statistical distance. -/
theorem sd_event {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ U11M3.sdM μ ν :=
  U11M3.abs_le_sdM μ ν hA

/-- Triangle inequality along a finite chain of probability measures. -/
theorem sdM_triangle_fin {α : Type*} [MeasurableSpace α] :
    ∀ (N : ℕ) (μ : Fin (N + 1) → Measure α) [∀ k, IsProbabilityMeasure (μ k)],
      U11M3.sdM (μ 0) (μ (Fin.last N)) ≤
        ∑ k : Fin N, U11M3.sdM (μ k.castSucc) (μ k.succ)
  | 0, μ, _ => by
      simp [U11M3.sdM_self]
  | N + 1, μ, _ => by
      have ih := sdM_triangle_fin N (fun k => μ k.castSucc)
      have htri := U11M3.sdM_triangle (μ 0) (μ (Fin.last N).castSucc) (μ (Fin.last (N + 1)))
      have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
      have h0 : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
      rw [h0] at ih
      calc U11M3.sdM (μ 0) (μ (Fin.last (N + 1)))
          ≤ U11M3.sdM (μ 0) (μ (Fin.last N).castSucc) +
              U11M3.sdM (μ (Fin.last N).castSucc) (μ (Fin.last (N + 1))) := htri
        _ ≤ (∑ k : Fin N, U11M3.sdM (μ k.castSucc.castSucc) (μ k.succ.castSucc)) +
              U11M3.sdM (μ (Fin.last N).castSucc) (μ (Fin.last N).succ) := by
            rw [hlast]
            exact add_le_add ih le_rfl
        _ = ∑ k : Fin (N + 1), U11M3.sdM (μ k.castSucc) (μ k.succ) := by
            rw [Fin.sum_univ_castSucc]
            congr 1

/-! ### Data processing for measurable maps -/

/-- Data-processing inequality: applying a measurable map cannot increase statistical distance. -/
theorem sd_map : I_sd_map := by
  intro α β _ _ f hf μ ν _ _
  refine sdM_le (U11M3.sdM_nonneg μ ν) fun B hB => ?_
  simpa [measureReal_def, Measure.map_apply hf hB] using U11M3.abs_le_sdM μ ν (hf hB)

/-- A measurable equivalence preserves statistical distance. -/
theorem sd_map_equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    U11M3.sdM (μ.map e) (ν.map e) = U11M3.sdM μ ν := by
  apply le_antisymm
  · exact sd_map e e.measurable μ ν
  · have hcomp : (e.symm : β → α) ∘ (e : α → β) = id := funext e.symm_apply_apply
    have hμ : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map e.symm.measurable e.measurable, hcomp, Measure.map_id]
    have hν : (ν.map e).map e.symm = ν := by
      rw [Measure.map_map e.symm.measurable e.measurable, hcomp, Measure.map_id]
    calc U11M3.sdM μ ν
        = U11M3.sdM ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
      _ ≤ U11M3.sdM (μ.map e) (ν.map e) :=
          sd_map e.symm e.symm.measurable (μ.map e) (ν.map e)

/-! ### Bounded measurable integrals and Markov kernels -/

/-- For any measurable function `f : α → [0, 1]`, the difference of expectations under `μ` and `ν`
is bounded by `U11M3.sdM μ ν`. -/
theorem sd_integral_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ U11M3.sdM μ ν := by
  have hbound : ∀ x, ‖f x‖ ≤ (1 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact h1 x
  have hfμ : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hbound)⟩
  have hfν : Integrable f ν :=
    ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hbound)⟩
  have hIμ : ∫ x, f x ∂μ = ∫ t in Set.Ioc (0 : ℝ) 1, μ.real {a : α | t ≤ f a} :=
    hfμ.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall h1)
  have hIν : ∫ x, f x ∂ν = ∫ t in Set.Ioc (0 : ℝ) 1, ν.real {a : α | t ≤ f a} :=
    hfν.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall h1)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hgμ_anti : Antitone (fun t : ℝ => μ.real {a : α | t ≤ f a}) :=
    fun _ _ hst => measureReal_mono (fun _ ha => le_trans hst ha) (measure_ne_top μ _)
  have hgν_anti : Antitone (fun t : ℝ => ν.real {a : α | t ≤ f a}) :=
    fun _ _ hst => measureReal_mono (fun _ ha => le_trans hst ha) (measure_ne_top ν _)
  have hgμ_int : Integrable (fun t : ℝ => μ.real {a : α | t ≤ f a})
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨hgμ_anti.measurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      simp
  have hgν_int : Integrable (fun t : ℝ => ν.real {a : α | t ≤ f a})
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨hgν_anti.measurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      simp
  rw [hIμ, hIν, ← integral_sub hgμ_int hgν_int]
  calc |∫ t in Set.Ioc (0 : ℝ) 1, (μ.real {a : α | t ≤ f a} - ν.real {a : α | t ≤ f a})|
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |μ.real {a : α | t ≤ f a} - ν.real {a : α | t ≤ f a}| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, U11M3.sdM μ ν := by
        refine integral_mono (hgμ_int.sub hgν_int).abs (integrable_const _) fun t => ?_
        have hmt : MeasurableSet {a : α | t ≤ f a} := hf measurableSet_Ici
        exact U11M3.abs_le_sdM μ ν hmt
    _ = U11M3.sdM μ ν := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        simp

/-- Data-processing inequality for measurable Markov kernels. -/
theorem sd_bind : I_sd_bind := by
  intro α β _ _ κ hκ hκp μ ν _ _
  refine sdM_le (U11M3.sdM_nonneg μ ν) fun B hB => ?_
  let f : α → ℝ := fun a => (κ a).real B
  have hf : Measurable f := ((Measure.measurable_coe hB).comp hκ).ennreal_toReal
  have hf0 : ∀ a, 0 ≤ f a := fun _ => measureReal_nonneg
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    have := hκp a
    simp [f]
  have hμB : (μ.bind κ).real B = ∫ a, f a ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hf.aestronglyMeasurable]
    rw [measureReal_def, Measure.bind_apply hB hκ.aemeasurable]
    congr 1
    refine lintegral_congr fun a => ?_
    have := hκp a
    exact (ofReal_measureReal (measure_ne_top (κ a) B)).symm
  have hνB : (ν.bind κ).real B = ∫ a, f a ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hf.aestronglyMeasurable]
    rw [measureReal_def, Measure.bind_apply hB hκ.aemeasurable]
    congr 1
    refine lintegral_congr fun a => ?_
    have := hκp a
    exact (ofReal_measureReal (measure_ne_top (κ a) B)).symm
  rw [hμB, hνB]
  exact sd_integral_le μ ν hf hf0 hf1

/-! ### Finite product measures -/

/-- Statistical distance between binary products sharing the second factor. -/
theorem sd_prod_left {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ρ] :
    U11M3.sdM (μ₁.prod ρ) (ν₁.prod ρ) ≤ U11M3.sdM μ₁ ν₁ := by
  rw [Measure.prod_eq_of_sfinite μ₁ ρ, Measure.prod_eq_of_sfinite ν₁ ρ]
  exact sd_bind (fun x : α => ρ.map (Prod.mk x)) Measurable.map_prodMk_left
    (fun _ => inferInstance) μ₁ ν₁

/-- Subadditivity of statistical distance for binary product probability measures. -/
theorem sd_prod {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    U11M3.sdM (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ U11M3.sdM μ₁ ν₁ + U11M3.sdM μ₂ ν₂ := by
  calc U11M3.sdM (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ U11M3.sdM (μ₁.prod μ₂) (ν₁.prod μ₂) + U11M3.sdM (ν₁.prod μ₂) (ν₁.prod ν₂) :=
        U11M3.sdM_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)
    _ ≤ U11M3.sdM μ₁ ν₁ + U11M3.sdM μ₂ ν₂ := by
        refine add_le_add (sd_prod_left μ₁ ν₁ μ₂) ?_
        rw [← Measure.prod_swap (μ := μ₂) (ν := ν₁), ← Measure.prod_swap (μ := ν₂) (ν := ν₁)]
        exact (sd_map Prod.swap measurable_swap (μ₂.prod ν₁) (ν₂.prod ν₁)).trans
          (sd_prod_left μ₂ ν₂ ν₁)

/-- Subadditivity of statistical distance on `Fin n`-indexed product probability measures. -/
theorem sd_pi_fin : ∀ (n : ℕ) {α : Fin n → Type} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    U11M3.sdM (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, U11M3.sdM (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν, U11M3.sdM_self]
      simp
  | n + 1, α, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hμ := (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hν := (measurePreserving_piFinSuccAbove ν 0).map_eq
      rw [← sd_map_equiv e (Measure.pi μ) (Measure.pi ν), hμ, hν]
      calc U11M3.sdM ((μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)))
              ((ν 0).prod (Measure.pi fun j => ν ((0 : Fin (n + 1)).succAbove j)))
          ≤ U11M3.sdM (μ 0) (ν 0) +
              U11M3.sdM (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j))
                (Measure.pi fun j => ν ((0 : Fin (n + 1)).succAbove j)) :=
            sd_prod (μ 0) (ν 0) _ _
        _ ≤ U11M3.sdM (μ 0) (ν 0) +
              ∑ j : Fin n, U11M3.sdM (μ ((0 : Fin (n + 1)).succAbove j))
                (ν ((0 : Fin (n + 1)).succAbove j)) := by
            gcongr
            exact sd_pi_fin n (fun j => μ ((0 : Fin (n + 1)).succAbove j))
              (fun j => ν ((0 : Fin (n + 1)).succAbove j))
        _ = ∑ i : Fin (n + 1), U11M3.sdM (μ i) (ν i) :=
            (Fin.sum_univ_succAbove (fun i => U11M3.sdM (μ i) (ν i)) 0).symm

/-- Subadditivity of statistical distance on arbitrary finite product probability measures. -/
theorem sd_pi : I_sd_pi := by
  intro ι _ α _ μ ν _ _
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hμ := Measure.pi_map_piCongrLeft e μ
  have hν := Measure.pi_map_piCongrLeft e ν
  rw [← hμ, ← hν]
  calc U11M3.sdM ((Measure.pi fun i => μ (e i)).map (MeasurableEquiv.piCongrLeft α e))
          ((Measure.pi fun i => ν (e i)).map (MeasurableEquiv.piCongrLeft α e))
      ≤ U11M3.sdM (Measure.pi fun i => μ (e i)) (Measure.pi fun i => ν (e i)) :=
        sd_map (MeasurableEquiv.piCongrLeft α e) (MeasurableEquiv.piCongrLeft α e).measurable _ _
    _ ≤ ∑ i : Fin (Fintype.card ι), U11M3.sdM (μ (e i)) (ν (e i)) :=
        sd_pi_fin (Fintype.card ι) (fun i => μ (e i)) (fun i => ν (e i))
    _ = ∑ i : ι, U11M3.sdM (μ i) (ν i) :=
        Equiv.sum_comp e (fun i => U11M3.sdM (μ i) (ν i))

/-- Subadditivity for `N`-fold i.i.d. product probability measures. -/
theorem sd_pi_const {α : Type} [MeasurableSpace α] (N : ℕ)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    U11M3.sdM (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin N => ν) ≤
      (N : ℝ) * U11M3.sdM μ ν := by
  simpa using sd_pi (ι := Fin N) (fun _ => μ) (fun _ => ν)

/-- Event-probability difference on a finite product space bounded by the sum of marginal
statistical distances. -/
theorem sd_event_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {A : Set (∀ i, α i)} (hA : MeasurableSet A) :
    |(Measure.pi μ).real A - (Measure.pi ν).real A| ≤ ∑ i, U11M3.sdM (μ i) (ν i) :=
  (sd_event (Measure.pi μ) (Measure.pi ν) hA).trans (sd_pi μ ν)

/-! ### Conditioning on a positive-measure event -/

/-- Conditioning a probability measure on a set of positive measure yields a probability measure. -/
lemma isProbabilityMeasure_cond {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hpos : 0 < μ A) :
    IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ A)

/-- Exact statistical distance between a probability measure `μ` and `μ` conditioned on a
measurable set `A` of positive measure: it equals `μ(Aᶜ)`. -/
theorem sd_cond_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α)
    (hA : MeasurableSet A) (hpos : 0 < μ A) :
    U11M3.sdM μ ((μ A)⁻¹ • μ.restrict A) = (μ Aᶜ).toReal := by
  let ν : Measure α := (μ A)⁻¹ • μ.restrict A
  have : IsProbabilityMeasure ν := isProbabilityMeasure_cond μ A hpos
  have hA_ne_zero : μ A ≠ 0 := hpos.ne'
  have hA_ne_top : μ A ≠ ⊤ := measure_ne_top μ A
  have hp_pos : 0 < μ.real A := ENNReal.toReal_pos hA_ne_zero hA_ne_top
  have hp_add : μ.real A + μ.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA, probReal_univ]
  have hAc_nonneg : 0 ≤ (μ Aᶜ).toReal := ENNReal.toReal_nonneg
  have hν_apply : ∀ {B : Set α}, MeasurableSet B → ν.real B = (μ.real A)⁻¹ * μ.real (B ∩ A) := by
    intro B hB
    simp only [ν, measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
  apply le_antisymm
  · refine sdM_le hAc_nonneg fun B hB => ?_
    rw [hν_apply hB]
    have hsplit : μ.real (B ∩ A) + μ.real (B \ A) = μ.real B :=
      measureReal_inter_add_sdiff hA (measure_ne_top μ B)
    have hx_nonneg : 0 ≤ μ.real (B ∩ A) := measureReal_nonneg
    have hx_le : μ.real (B ∩ A) ≤ μ.real A :=
      measureReal_mono Set.inter_subset_right (measure_ne_top μ A)
    have hy_nonneg : 0 ≤ μ.real (B \ A) := measureReal_nonneg
    have hy_le : μ.real (B \ A) ≤ μ.real Aᶜ :=
      measureReal_mono (fun _ hx => hx.2) (measure_ne_top μ Aᶜ)
    have hfrac_nonneg : 0 ≤ (μ.real A)⁻¹ * μ.real (B ∩ A) := by positivity
    have hfrac_le_one : (μ.real A)⁻¹ * μ.real (B ∩ A) ≤ 1 := by
      rw [inv_mul_le_iff₀ hp_pos, mul_one]
      exact hx_le
    have hmul : μ.real A * ((μ.real A)⁻¹ * μ.real (B ∩ A)) = μ.real (B ∩ A) := by
      rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
    have hdiff : μ.real B - (μ.real A)⁻¹ * μ.real (B ∩ A) =
        μ.real (B \ A) - (1 - μ.real A) * ((μ.real A)⁻¹ * μ.real (B ∩ A)) := by
      calc μ.real B - (μ.real A)⁻¹ * μ.real (B ∩ A)
          = μ.real (B ∩ A) + μ.real (B \ A) - (μ.real A)⁻¹ * μ.real (B ∩ A) := by rw [← hsplit]
        _ = μ.real A * ((μ.real A)⁻¹ * μ.real (B ∩ A)) + μ.real (B \ A) -
              (μ.real A)⁻¹ * μ.real (B ∩ A) := by rw [hmul]
        _ = μ.real (B \ A) - (1 - μ.real A) * ((μ.real A)⁻¹ * μ.real (B ∩ A)) := by ring
    rw [hdiff, abs_le]
    have h1mp : 1 - μ.real A = μ.real Aᶜ := by linarith
    have hterm_nonneg : 0 ≤ (1 - μ.real A) * ((μ.real A)⁻¹ * μ.real (B ∩ A)) := by
      rw [h1mp]
      exact mul_nonneg measureReal_nonneg hfrac_nonneg
    have hterm_le : (1 - μ.real A) * ((μ.real A)⁻¹ * μ.real (B ∩ A)) ≤ μ.real Aᶜ := by
      rw [h1mp]
      nlinarith [measureReal_nonneg (μ := μ) (s := Aᶜ)]
    rw [← measureReal_def]
    constructor <;> linarith
  · have hAt : |μ.real A - ν.real A| ≤ U11M3.sdM μ ν := U11M3.abs_le_sdM μ ν hA
    rw [hν_apply hA, Set.inter_self, inv_mul_cancel₀ hp_pos.ne'] at hAt
    have hval : |μ.real A - 1| = (μ Aᶜ).toReal := by
      rw [abs_of_nonpos (by linarith [measureReal_nonneg (μ := μ) (s := Aᶜ)])]
      rw [← measureReal_def]
      linarith
    linarith

/-- Statistical distance between a probability measure and its conditioning on a positive-measure
measurable set is at most the measure of the complement. -/
theorem sd_cond : I_sd_cond :=
  fun μ _ A hA hpos => le_of_eq (sd_cond_eq μ A hA hpos)

/-! ### Concrete instances and counterexamples -/

/-- The statistical distance between the Dirac measures at `0` and `1` on `ℝ` equals `1`. -/
theorem sdM_dirac_zero_one :
    U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  apply le_antisymm (U11M3.sdM_le_one _ _)
  have hle := U11M3.abs_le_sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))
    (measurableSet_singleton (0 : ℝ))
  have h0 : (Measure.dirac (0 : ℝ)).real {0} = 1 := by simp
  have h1 : (Measure.dirac (1 : ℝ)).real {0} = 0 := by simp
  rw [h0, h1] at hle
  norm_num at hle
  exact hle

/-- The statistical distance between `N`-fold product Dirac measures at `0` and `1` equals `1`
for every `N > 0`. -/
lemma sdM_pi_dirac_zero_one {N : ℕ} (hN : 0 < N) :
    U11M3.sdM (Measure.pi fun _ : Fin N => Measure.dirac (0 : ℝ))
      (Measure.pi fun _ : Fin N => Measure.dirac (1 : ℝ)) = 1 := by
  apply le_antisymm (U11M3.sdM_le_one _ _)
  let A : Set (Fin N → ℝ) := Set.univ.pi fun _ => ({0} : Set ℝ)
  have hA : MeasurableSet A :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_singleton (0 : ℝ)
  have hle := U11M3.abs_le_sdM (Measure.pi fun _ : Fin N => Measure.dirac (0 : ℝ))
    (Measure.pi fun _ : Fin N => Measure.dirac (1 : ℝ)) hA
  have h0 : (Measure.pi fun _ : Fin N => Measure.dirac (0 : ℝ)).real A = 1 := by
    rw [measureReal_def, Measure.pi_pi]
    simp
  have h1 : (Measure.pi fun _ : Fin N => Measure.dirac (1 : ℝ)).real A = 0 := by
    rw [measureReal_def, Measure.pi_pi]
    have hprod : (∏ _ : Fin N, Measure.dirac (1 : ℝ) ({0} : Set ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) ?_
      simp
    rw [hprod]
    simp
  rw [h0, h1] at hle
  norm_num at hle
  exact hle

/-- Concrete instance of `sd_map` where equality holds: the identity map on `ℝ` with Dirac
measures at `0` and `1`. -/
theorem sd_map_nonvac :
    Measurable (id : ℝ → ℝ) ∧
    U11M3.sdM ((Measure.dirac (0 : ℝ)).map id) ((Measure.dirac (1 : ℝ)).map id) = 1 ∧
    U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  refine ⟨measurable_id, ?_, sdM_dirac_zero_one⟩
  rw [Measure.map_id, Measure.map_id, sdM_dirac_zero_one]

/-- Strict inequality in `sd_map`: a constant map collapses `dirac 0` and `dirac 1` to
statistical distance `0 < 1`. -/
theorem sd_map_strict :
    Measurable (fun _ : ℝ => (0 : ℝ)) ∧
    U11M3.sdM ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ => (0 : ℝ)))
      ((Measure.dirac (1 : ℝ)).map (fun _ : ℝ => (0 : ℝ))) = 0 ∧
    U11M3.sdM ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ => (0 : ℝ)))
      ((Measure.dirac (1 : ℝ)).map (fun _ : ℝ => (0 : ℝ))) <
      U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
  have hm : Measurable (fun _ : ℝ => (0 : ℝ)) := measurable_const
  have heq : U11M3.sdM ((Measure.dirac (0 : ℝ)).map (fun _ : ℝ => (0 : ℝ)))
      ((Measure.dirac (1 : ℝ)).map (fun _ : ℝ => (0 : ℝ))) = 0 := by
    rw [Measure.map_dirac' hm, Measure.map_dirac' hm, U11M3.sdM_self]
  refine ⟨hm, heq, ?_⟩
  rw [heq, sdM_dirac_zero_one]
  norm_num

/-- Concrete instance of `sd_pi` at `N = 1` with Dirac measures at `0` and `1`, achieving
equality `1 = 1`. -/
theorem sd_pi_dirac_one :
    U11M3.sdM (Measure.pi fun _ : Fin 1 => Measure.dirac (0 : ℝ))
      (Measure.pi fun _ : Fin 1 => Measure.dirac (1 : ℝ)) = 1 ∧
    (∑ _ : Fin 1, U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))) = 1 := by
  refine ⟨sdM_pi_dirac_zero_one (by norm_num), ?_⟩
  simp [sdM_dirac_zero_one]

/-- Concrete instance of `sd_pi` at `N = 2` with Dirac measures at `0` and `1`, giving
`sdM = 1 ≤ 2`. -/
theorem sd_pi_dirac_two :
    U11M3.sdM (Measure.pi fun _ : Fin 2 => Measure.dirac (0 : ℝ))
      (Measure.pi fun _ : Fin 2 => Measure.dirac (1 : ℝ)) = 1 ∧
    (∑ _ : Fin 2, U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))) = 2 ∧
    U11M3.sdM (Measure.pi fun _ : Fin 2 => Measure.dirac (0 : ℝ))
      (Measure.pi fun _ : Fin 2 => Measure.dirac (1 : ℝ)) ≤
      ∑ _ : Fin 2, U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) := by
  have h1 := sdM_pi_dirac_zero_one (N := 2) (by norm_num)
  have h2 : (∑ _ : Fin 2, U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))) = 2 := by
    simp only [sdM_dirac_zero_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Concrete instance of `sd_bind`: the Dirac kernel on `ℝ` applied to `dirac 0` and `dirac 1`. -/
theorem sd_bind_nonvac :
    Measurable (Measure.dirac : ℝ → Measure ℝ) ∧
    (∀ x : ℝ, IsProbabilityMeasure (Measure.dirac x)) ∧
    U11M3.sdM ((Measure.dirac (0 : ℝ)).bind Measure.dirac)
      ((Measure.dirac (1 : ℝ)).bind Measure.dirac) = 1 ∧
    U11M3.sdM (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  refine ⟨Measure.measurable_dirac, fun _ => inferInstance, ?_, sdM_dirac_zero_one⟩
  rw [Measure.bind_dirac, Measure.bind_dirac, sdM_dirac_zero_one]

/-- The uniform probability measure on `Bool`. -/
noncomputable def unifBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance isProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool := by
  refine ⟨?_⟩
  simp [unifBool, ENNReal.inv_two_add_inv_two]

lemma unifBool_singleton_true : unifBool {true} = (2 : ℝ≥0∞)⁻¹ := by
  simp [unifBool]

lemma unifBool_singleton_false : unifBool {false} = (2 : ℝ≥0∞)⁻¹ := by
  simp [unifBool]

/-- Concrete instance of `sd_cond_eq` and `sd_cond`: conditioning the uniform probability
measure on `Bool` on `{true}` gives statistical distance `1/2`. -/
theorem sd_cond_bool :
    MeasurableSet ({true} : Set Bool) ∧
    0 < unifBool {true} ∧
    U11M3.sdM unifBool ((unifBool {true})⁻¹ • unifBool.restrict {true}) = 1 / 2 ∧
    (unifBool ({true} : Set Bool)ᶜ).toReal = 1 / 2 := by
  have hA : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
  have hpos : 0 < unifBool {true} := by
    rw [unifBool_singleton_true]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by
    ext b
    cases b <;> simp
  have hval : (unifBool ({true} : Set Bool)ᶜ).toReal = 1 / 2 := by
    rw [hcompl, unifBool_singleton_false, ENNReal.toReal_inv]
    norm_num
  refine ⟨hA, hpos, ?_, hval⟩
  rw [sd_cond_eq unifBool {true} hA hpos, hval]

/-- The perfectly correlated probability measure `(1/2)(δ(false, false) + δ(true, true))`
on `Bool × Bool`. -/
noncomputable def corrBool : Measure (Bool × Bool) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (false, false) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true, true)

/-- The uniform product probability measure on `Bool × Bool`. -/
noncomputable def prodBool : Measure (Bool × Bool) :=
  unifBool.prod unifBool

instance isProbabilityMeasure_corrBool : IsProbabilityMeasure corrBool := by
  refine ⟨?_⟩
  simp [corrBool, ENNReal.inv_two_add_inv_two]

instance isProbabilityMeasure_prodBool : IsProbabilityMeasure prodBool := by
  unfold prodBool
  infer_instance

lemma corrBool_map_fst : corrBool.map Prod.fst = unifBool := by
  unfold corrBool unifBool
  rw [Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]

lemma corrBool_map_snd : corrBool.map Prod.snd = unifBool := by
  unfold corrBool unifBool
  rw [Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]

lemma prodBool_map_fst : prodBool.map Prod.fst = unifBool := by
  unfold prodBool
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma prodBool_map_snd : prodBool.map Prod.snd = unifBool := by
  unfold prodBool
  rw [Measure.map_snd_prod, measure_univ, one_smul]

lemma corrBool_real_tt : corrBool.real {(true, true)} = 1 / 2 := by
  rw [measureReal_def]
  have h : corrBool {(true, true)} = (2 : ℝ≥0∞)⁻¹ := by simp [corrBool]
  rw [h, ENNReal.toReal_inv]
  norm_num

lemma corrBool_real_ff : corrBool.real {(false, false)} = 1 / 2 := by
  rw [measureReal_def]
  have h : corrBool {(false, false)} = (2 : ℝ≥0∞)⁻¹ := by simp [corrBool]
  rw [h, ENNReal.toReal_inv]
  norm_num

lemma corrBool_real_tf : corrBool.real {(true, false)} = 0 := by
  rw [measureReal_def]
  have h : corrBool {(true, false)} = 0 := by simp [corrBool]
  rw [h]
  simp

lemma corrBool_real_ft : corrBool.real {(false, true)} = 0 := by
  rw [measureReal_def]
  have h : corrBool {(false, true)} = 0 := by simp [corrBool]
  rw [h]
  simp

lemma prodBool_real_singleton (a b : Bool) : prodBool.real {(a, b)} = 1 / 4 := by
  rw [measureReal_def, prodBool, ← Set.singleton_prod_singleton, Measure.prod_prod]
  have h : unifBool {a} * unifBool {b} = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    cases a <;> cases b <;> simp [unifBool]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

open Classical in
lemma measureReal_boolProd (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    (A : Set (Bool × Bool)) :
    μ.real A =
      (if (true, true) ∈ A then μ.real {(true, true)} else 0) +
      (if (true, false) ∈ A then μ.real {(true, false)} else 0) +
      (if (false, true) ∈ A then μ.real {(false, true)} else 0) +
      (if (false, false) ∈ A then μ.real {(false, false)} else 0) := by
  let s : Finset (Bool × Bool) := Finset.univ.filter (· ∈ A)
  have hs : (s : Set (Bool × Bool)) = A := by
    ext x
    simp [s]
  have hμA : μ A = ∑ x ∈ s, μ {x} := by
    rw [← hs]
    exact sum_measure_singleton.symm
  rw [measureReal_def, hμA, ENNReal.toReal_sum fun x _ => measure_ne_top μ {x}]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def]
  ring

/-- Counterexample showing that the product hypothesis in `sd_pi` cannot be dropped:
on `Bool × Bool`, `corrBool` and `prodBool` have identical marginals (so the sum of marginal
statistical distances is `0`), yet their joint statistical distance equals `1/2`. -/
theorem sd_pi_needs_product :
    U11M3.sdM (corrBool.map Prod.fst) (prodBool.map Prod.fst) +
      U11M3.sdM (corrBool.map Prod.snd) (prodBool.map Prod.snd) = 0 ∧
    U11M3.sdM corrBool prodBool = 1 / 2 ∧
    ¬ (U11M3.sdM corrBool prodBool ≤
        U11M3.sdM (corrBool.map Prod.fst) (prodBool.map Prod.fst) +
          U11M3.sdM (corrBool.map Prod.snd) (prodBool.map Prod.snd)) := by
  have hmarg :
      U11M3.sdM (corrBool.map Prod.fst) (prodBool.map Prod.fst) +
        U11M3.sdM (corrBool.map Prod.snd) (prodBool.map Prod.snd) = 0 := by
    rw [corrBool_map_fst, prodBool_map_fst, corrBool_map_snd, prodBool_map_snd,
      U11M3.sdM_self, add_zero]
  have hsd : U11M3.sdM corrBool prodBool = 1 / 2 := by
    apply le_antisymm
    · refine sdM_le (by norm_num) fun A _ => ?_
      rw [measureReal_boolProd corrBool A, measureReal_boolProd prodBool A]
      simp only [corrBool_real_tt, corrBool_real_tf, corrBool_real_ft, corrBool_real_ff,
        prodBool_real_singleton]
      by_cases h1 : (true, true) ∈ A <;>
        by_cases h2 : (true, false) ∈ A <;>
        by_cases h3 : (false, true) ∈ A <;>
        by_cases h4 : (false, false) ∈ A <;>
        simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
        norm_num
    · let D : Set (Bool × Bool) := {(false, false)} ∪ {(true, true)}
      have hD : MeasurableSet D :=
        (measurableSet_singleton _).union (measurableSet_singleton _)
      have hle := U11M3.abs_le_sdM corrBool prodBool hD
      rw [measureReal_boolProd corrBool D, measureReal_boolProd prodBool D] at hle
      simp only [corrBool_real_tt, corrBool_real_tf, corrBool_real_ft, corrBool_real_ff,
        prodBool_real_singleton] at hle
      have h1 : (true, true) ∈ D := by simp [D]
      have h2 : (true, false) ∉ D := by simp [D]
      have h3 : (false, true) ∉ D := by simp [D]
      have h4 : (false, false) ∈ D := by simp [D]
      simp only [h1, h2, h3, h4, ite_true, ite_false] at hle
      norm_num at hle
      linarith
  refine ⟨hmarg, hsd, ?_⟩
  rw [hmarg, hsd]
  norm_num

end U11N5
