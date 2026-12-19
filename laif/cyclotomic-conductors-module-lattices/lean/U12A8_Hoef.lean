import Mathlib
import U12A8_Couple

/-!
# Independence of the squared coefficients of the half window and the transfer of the tail bound
-/

open MeasureTheory NumberField RingOfIntegers U12L13 ProbabilityTheory

namespace U12A8

open Classical

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}
variable (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)

theorem muA_prob : IsProbabilityMeasure (μA K q d m) := by
  unfold μA
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Finset.mem_univ, Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast Finset.card_ne_zero.2 Finset.univ_nonempty) (by simp)

/-- The marginal of the coupling space on the sample is the law of the sample. -/
theorem map_pi_Mhat [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)] :
    (Mhat c K q laws_s laws_e).map (fun p => (p.1.1, p.2)) = mu c K q d m laws_s laws_e := by
  haveI := muA_prob K q (d := d) (m := m)
  have h : (fun p : (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) × (Site d m (nn c K) → ZMod q)) ×
      ((Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ)) => (p.1.1, p.2)) =
      Prod.map Prod.fst id := rfl
  rw [h, Mhat, ← Measure.map_prod_map _ _ measurable_fst measurable_id]
  simp [mu]

/-- The variable of a site: `ω` times a coefficient of the secret (left), or the rounded error computed from the
coefficient `x` of `e'` and the window coordinate `y` of `A s` (right). -/
noncomputable def yfun (χ : ZMod q → ℤ) (ω : ℝ) : (Fin d ⊕ Fin m) → ℤ × ZMod q → ℝ
  | Sum.inl _, v => ω * ((v.1 : ℤ) : ℝ)
  | Sum.inr _, v => ((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ)

/-- The family of variables of the sites in the window `J`. -/
noncomputable def Yfam (χ : ZMod q → ℤ) (ω : ℝ) (J : Finset (Fin (nn c K))) :
    ((Fin d ⊕ Fin m) × J) → (Site d m (nn c K) → ℤ × ZMod q) → ℝ :=
  fun κ x => yfun q χ ω κ.1 (x (κ.1, κ.2.1))

theorem Yfam_indep [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (χ : ZMod q → ℤ) (ω : ℝ) (J : Finset (Fin (nn c K))) :
    iIndepFun (Yfam c K q χ ω J) (Mxc c K q laws_s laws_e) := by
  haveI : ∀ s : Site d m (nn c K), IsProbabilityMeasure ((lawR laws_s laws_e s.1 s.2).prod (uq q)) := by
    rintro ⟨r | r, j⟩ <;> simp only [lawR, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hI := iIndepFun_pi (μ := fun s : Site d m (nn c K) => (lawR laws_s laws_e s.1 s.2).prod (uq q))
    (X := fun s => yfun q χ ω s.1) (fun s => (measurable_of_countable _).aemeasurable)
  exact hI.precomp (g := fun κ : (Fin d ⊕ Fin m) × J => ((κ.1, κ.2.1) : Site d m (nn c K)))
    (fun κ κ' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2))

theorem translate (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    (μ.prod (uq q)).map (fun v : ℤ × ZMod q => (v.1, v.2 + ((v.1 : ℤ) : ZMod q))) = μ.prod (uq q) := by
  refine Measure.ext_of_singleton (fun v => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton v)]
  have h1 : (fun v : ℤ × ZMod q => (v.1, v.2 + ((v.1 : ℤ) : ZMod q))) ⁻¹' {v} =
      {(v.1, v.2 - ((v.1 : ℤ) : ZMod q))} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h1, ← h2]; ring⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, ← h1]; ring⟩
  rw [h1]
  have e1 : ∀ w : ℤ × ZMod q, ({w} : Set (ℤ × ZMod q)) = {w.1} ×ˢ {w.2} := fun w => by simp
  rw [e1, e1 v, Measure.prod_prod, Measure.prod_prod]
  simp [uq_singleton]

theorem integral_translate (μ : Measure ℤ) [IsProbabilityMeasure μ] (g : ℤ × ZMod q → ℝ) :
    ∫ v, g (v.1, v.2 + ((v.1 : ℤ) : ZMod q)) ∂(μ.prod (uq q)) = ∫ v, g v ∂(μ.prod (uq q)) := by
  conv_rhs => rw [← translate q μ]
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- The one-sided tail inequality for sums of squares of independent bounded variables: the squares lie in `[0, b]`,
and `∑ E Y² ≤ ES`, then `P(∑ Y² - ES ≥ t) ≤ exp(-2 t² / (N b²))` with `N` the number of variables. It is stated here for the
coefficient laws in the half window form, and used as an argument of the later theorems. -/
def SumsqTailP : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P] {ι : Type} [Fintype ι]
    (Y : ι → Ω' → ℝ) (ES t b : ℝ), iIndepFun Y P → (∀ κ, Measurable (Y κ)) → 0 < b → 0 ≤ t →
    (∀ κ, ∀ᵐ x ∂P, Y κ x ^ 2 ≤ b) → ∑ κ, ∫ x, Y κ x ^ 2 ∂P ≤ ES →
    P {x | t ≤ ∑ κ, Y κ x ^ 2 - ES} ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / ((Fintype.card ι : ℝ) * b ^ 2))))

theorem ae_sq_le_prod (μ : Measure ℤ) [IsProbabilityMeasure μ] (f : ℤ × ZMod q → ℝ) (N : Set ℤ) (hN : μ N = 0)
    (b : ℝ) (h : ∀ v : ℤ × ZMod q, v.1 ∉ N → f v ^ 2 ≤ b) : ∀ᵐ v ∂(μ.prod (uq q)), f v ^ 2 ≤ b := by
  rw [ae_iff]
  refine measure_mono_null (t := N ×ˢ Set.univ) (fun v hv => ?_) ?_
  · by_contra hn
    simp only [Set.mem_prod, Set.mem_univ, and_true, not_not] at hn
    exact hv (h v hn)
  · rw [Measure.prod_prod, hN, zero_mul]

theorem sum_Yfam_Phi (χ : ZMod q → ℤ) (ω : ℝ) (J : Finset (Fin (nn c K)))
    (p : (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) × (Site d m (nn c K) → ZMod q)) ×
      ((Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ)))
    (hnz : ∃ i j, p.2.1 i j ≠ 0) :
    ∑ κ, Yfam c K q χ ω J κ (Phi c K q J p) ^ 2 = SXJ c K q χ ω J (p.1.1, p.2) := by
  unfold SXJ
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Yfam, Phi, yfun]
  have e1 : ∑ i : Fin d, ∑ j : J, (ω * ((p.2.1 i j.1 : ℤ) : ℝ)) ^ 2 =
      ω ^ 2 * ∑ i, ∑ j ∈ J, ((p.2.1 i j : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i : Fin m, ∑ j : J, (((p.2.2 i j.1 + χ ((if (∃ i' j', p.2.1 i' j' ≠ 0) ∧ j.1 ∈ J then
      winOf c K q p.1.1 (fun l => ofCoef c K (p.2.1 l)) i j.1 else p.1.2 (Sum.inr i, j.1)) +
        ((p.2.2 i j.1 : ℤ) : ZMod q)) : ℤ) : ℝ)) ^ 2 =
      ∑ i, ∑ j ∈ J, ((eC c K q χ (p.1.1, p.2) i j : ℤ) : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eC_eq]
    simp only [hnz, j.2, and_self, if_true]
    rfl
  rw [e1, e2]

theorem integral_inr (μ : Measure ℤ) [IsProbabilityMeasure μ] (χ : ZMod q → ℤ) :
    ∫ v : ℤ × ZMod q, (((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ)) ^ 2 ∂(μ.prod (uq q)) =
      ∫ v : ℤ × ZMod q, (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2 ∂(μ.prod (uq q)) :=
  integral_translate q μ (fun v => (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2)

theorem integral_fst (μ : Measure ℤ) [IsProbabilityMeasure μ] (g : ℤ → ℝ) :
    ∫ v : ℤ × ZMod q, g v.1 ∂(μ.prod (uq q)) = ∫ x, g x ∂μ := by
  have h : (μ.prod (uq q)).map Prod.fst = μ := by
    rw [Measure.map_fst_prod]; simp
  conv_rhs => rw [← h]
  rw [integral_map measurable_fst.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- The tail bound for the sum of squares of the coefficients of the window `J` for the rounded sample, away from
the zero secret. -/
theorem half_tail [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (hT : SumsqTailP) (χ : ZMod q → ℤ) (ω σs σe B0 t : ℝ) (J : Finset (Fin (nn c K)))
    (hω : 0 ≤ ω) (hσs : 0 ≤ σs) (hB0 : 0 < B0) (hσe : 0 < σe) (ht : 0 ≤ t)
    (hs : ∀ i j, laws_s i j {x : ℤ | B0 * σs < |((x : ℤ) : ℝ)|} = 0) (hωσ : ω * σs ≤ σe)
    (hsmom : ∀ i j, ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hr1 : ∀ i j, ∫ v : ℤ × ZMod q, (((v.1 + χ v.2 : ℤ) : ℝ)) ^ 2 ∂((laws_e i j).prod (uq q)) ≤ σe ^ 2)
    (hr2 : ∀ i j, laws_e i j {x : ℤ | ∃ y : ZMod q, B0 * σe < |(((x + χ y : ℤ)) : ℝ)|} = 0)
    (hW : ∀ a : Fin d → Fin (nn c K) → ℤ, (Measure.pi fun i => Measure.pi fun j => laws_s i j) {a} ≠ 0 →
      (∃ i j, a i j ≠ 0) → ∀ w : Fin m → Fin (nn c K) → ZMod q,
        μA K q d m {A | ∀ i, ∀ j ∈ J, winOf c K q A (fun l => ofCoef c K (a l)) i j = w i j} =
          ((q : ENNReal)⁻¹) ^ (m * J.card)) :
    mu c K q d m laws_s laws_e {z | z ∉ Zero0 c K q ∧
        t ≤ SXJ c K q χ ω J z - (((d + m) * J.card : ℕ) : ℝ) * σe ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / ((((d + m) * J.card : ℕ) : ℝ) * (B0 ^ 2 * σe ^ 2) ^ 2)))) := by
  haveI hlaw : ∀ s : Site d m (nn c K), IsProbabilityMeasure ((lawR laws_s laws_e s.1 s.2).prod (uq q)) := by
    rintro ⟨r | r, j⟩ <;> simp only [lawR, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  haveI : IsProbabilityMeasure (Mxc c K q laws_s laws_e) := by unfold Mxc; infer_instance
  have hb : 0 < B0 ^ 2 * σe ^ 2 := by positivity
  have hae : ∀ κ : (Fin d ⊕ Fin m) × J, ∀ᵐ x ∂(Mxc c K q laws_s laws_e),
      Yfam c K q χ ω J κ x ^ 2 ≤ B0 ^ 2 * σe ^ 2 := by
    intro κ
    have hmp := measurePreserving_eval (fun s : Site d m (nn c K) => (lawR laws_s laws_e s.1 s.2).prod (uq q))
      (κ.1, κ.2.1)
    refine hmp.quasiMeasurePreserving.ae (p := fun v => (yfun q χ ω κ.1 v) ^ 2 ≤ B0 ^ 2 * σe ^ 2) ?_
    rcases κ with ⟨r | r, j⟩
    · simp only [lawR, Sum.elim_inl]
      refine ae_sq_le_prod q (laws_s r j.1) (fun v => ω * ((v.1 : ℤ) : ℝ)) _ (hs r j.1) _ ?_
      intro v hv
      simp only [Set.mem_setOf_eq, not_lt] at hv
      have h1 : |ω * ((v.1 : ℤ) : ℝ)| ≤ B0 * σe := by
        rw [abs_mul, abs_of_nonneg hω]
        calc ω * |((v.1 : ℤ) : ℝ)| ≤ ω * (B0 * σs) := mul_le_mul_of_nonneg_left hv hω
          _ = B0 * (ω * σs) := by ring
          _ ≤ B0 * σe := mul_le_mul_of_nonneg_left hωσ hB0.le
      calc (ω * ((v.1 : ℤ) : ℝ)) ^ 2 = |ω * ((v.1 : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (B0 * σe) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by ring
    · simp only [lawR, Sum.elim_inr]
      refine ae_sq_le_prod q (laws_e r j.1) (fun v => (((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ))) _
        (hr2 r j.1) _ ?_
      intro v hv
      have h1 : |(((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ))| ≤ B0 * σe := by
        by_contra hcon
        exact hv ⟨_, not_le.1 hcon⟩
      calc ((((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ))) ^ 2 =
          |(((v.1 + χ (v.2 + ((v.1 : ℤ) : ZMod q)) : ℤ) : ℝ))| ^ 2 := (sq_abs _).symm
        _ ≤ (B0 * σe) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by ring
  have hES : ∑ κ : (Fin d ⊕ Fin m) × J, ∫ x, Yfam c K q χ ω J κ x ^ 2 ∂(Mxc c K q laws_s laws_e) ≤
      (((d + m) * J.card : ℕ) : ℝ) * σe ^ 2 := by
    have h1 : ∀ κ : (Fin d ⊕ Fin m) × J, ∫ x, Yfam c K q χ ω J κ x ^ 2 ∂(Mxc c K q laws_s laws_e) ≤ σe ^ 2 := by
      intro κ
      have hev := integral_comp_eval (μ := fun s : Site d m (nn c K) => (lawR laws_s laws_e s.1 s.2).prod (uq q))
        (i := (κ.1, κ.2.1)) (f := fun v => (yfun q χ ω κ.1 v) ^ 2)
        (measurable_of_countable _).aestronglyMeasurable
      have hY : ∫ x, Yfam c K q χ ω J κ x ^ 2 ∂(Mxc c K q laws_s laws_e) =
          ∫ v, (yfun q χ ω κ.1 v) ^ 2 ∂((lawR laws_s laws_e κ.1 κ.2.1).prod (uq q)) := hev
      rw [hY]
      rcases κ with ⟨r | r, j⟩
      · simp only [lawR, Sum.elim_inl, yfun]
        have := integral_fst q (laws_s r j.1) (fun x => (ω * ((x : ℤ) : ℝ)) ^ 2)
        rw [this]
        have e : ∀ x : ℤ, (ω * ((x : ℤ) : ℝ)) ^ 2 = ω ^ 2 * ((x : ℤ) : ℝ) ^ 2 := fun x => by ring
        simp only [e]
        rw [integral_const_mul]
        calc ω ^ 2 * ∫ x : ℤ, ((x : ℤ) : ℝ) ^ 2 ∂laws_s r j.1 ≤ ω ^ 2 * σs ^ 2 :=
              mul_le_mul_of_nonneg_left (hsmom r j.1) (by positivity)
          _ = (ω * σs) ^ 2 := by ring
          _ ≤ σe ^ 2 := pow_le_pow_left₀ (mul_nonneg hω hσs) hωσ 2
      · simp only [lawR, Sum.elim_inr, yfun]
        rw [integral_inr q (laws_e r j.1) χ]
        exact hr1 r j.1
    calc _ ≤ ∑ _κ : (Fin d ⊕ Fin m) × J, σe ^ 2 := Finset.sum_le_sum fun κ _ => h1 κ
      _ = _ := by
        simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe]
  have hmain := hT (Mxc c K q laws_s laws_e) (Yfam c K q χ ω J) ((((d + m) * J.card : ℕ) : ℝ) * σe ^ 2) t
    (B0 ^ 2 * σe ^ 2) (Yfam_indep c K q laws_s laws_e χ ω J) (fun κ => measurable_of_countable _) hb ht hae hES
  have hcard : (Fintype.card ((Fin d ⊕ Fin m) × J) : ℝ) = (((d + m) * J.card : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe]
  rw [hcard] at hmain
  set S : Set (Omega c K q d m) := {z | z ∉ Zero0 c K q ∧
        t ≤ SXJ c K q χ ω J z - (((d + m) * J.card : ℕ) : ℝ) * σe ^ 2} with hS
  set T : Set (Site d m (nn c K) → ℤ × ZMod q) := {x | t ≤ ∑ κ, Yfam c K q χ ω J κ x ^ 2 -
    (((d + m) * J.card : ℕ) : ℝ) * σe ^ 2} with hT'
  calc mu c K q d m laws_s laws_e S = ((Mhat c K q laws_s laws_e).map (fun p => (p.1.1, p.2))) S := by
        rw [map_pi_Mhat]
    _ = Mhat c K q laws_s laws_e ((fun p => (p.1.1, p.2)) ⁻¹' S) :=
        Measure.map_apply (measurable_of_countable _) (measurableSet_all c K q S)
    _ ≤ Mhat c K q laws_s laws_e (Phi c K q J ⁻¹' T) := by
        refine measure_mono (fun p hp => ?_)
        obtain ⟨hz0, hle⟩ := hp
        have hnz : ∃ i j, p.2.1 i j ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hz0 hcon
        show t ≤ ∑ κ, Yfam c K q χ ω J κ (Phi c K q J p) ^ 2 - _
        rw [sum_Yfam_Phi c K q χ ω J p hnz]
        exact hle
    _ = ((Mhat c K q laws_s laws_e).map (Phi c K q J)) T :=
        (Measure.map_apply (measurable_of_countable _) (Set.to_countable T).measurableSet).symm
    _ = Mxc c K q laws_s laws_e T := by rw [law_Phi c K q laws_s laws_e J hW]
    _ ≤ _ := hmain

end U12A8
