import U11H3_Main

/-!
# Non-vacuity and failure cases

* A concrete instance (`n = N = 0`, lattice `{0}`, one sample space point) on which all
  non-named hypotheses of `prop209c_slot` hold; the conclusion is then a statement about
  concrete numbers.
* Beyond `ε' = 1/3` the bound `3 m ε'` fails: two laws on two points whose densities differ by
  the factor `(1+x)/(1-x)` with `x = 99/100` have acceptance probabilities `199/200` and
  `1/200`, with logarithms differing by `ln 199 > 3 x`.
-/

open MeasureTheory ProbabilityTheory ENNReal Real

namespace U11H3

/-- Offset data on the zero-dimensional spaces. -/
noncomputable def D00 : SlotData 0 0 where
  ip := 0
  T := 0
  m := fun i => i.elim0
  hadj := by intro p t; simp
  hslot := by intro t i; exact i.elim0
  hm := fun i => i.elim0

/-- The empty basis. -/
def b00 : Fin 0 → Vn 0 := fun i => i.elim0

theorem b00_li : LinearIndependent ℝ b00 := linearIndependent_empty_type

theorem smooth_b00 (s : ℝ) : Smooth (1 / 3) b00 s := by
  unfold Smooth dualMass
  have : IsEmpty {w : EuI (Fin 0) // w ∈ dualSet b00 ∧ w ≠ 0} :=
    ⟨fun w => w.2.2 (Subsingleton.elim _ _)⟩
  rw [tsum_empty]; exact zero_le

theorem expDens_00 : expDens D00 1 (fun i => i.elim0) b00 0 0 = 1 := by
  unfold expDens fiberMass
  rw [tsum_eq_single (fun i => i.elim0) (fun k hk => (hk (Subsingleton.elim _ _)).elim),
    tsum_eq_single (fun i => i.elim0) (fun k hk => (hk (Subsingleton.elim _ _)).elim)]
  have : ∀ v : EuI (Fin 0 ⊕ Fin 0), ‖v‖ = 0 := fun v => by
    rw [Subsingleton.elim v 0]; simp
  simp [this]

theorem noiseDens_00 : noiseDens D00 (fun i => i.elim0) 0 = 1 := by
  unfold noiseDens
  rw [tsum_eq_single (fun i => i.elim0) (fun k hk => (hk (Subsingleton.elim _ _)).elim)]
  simp

/-- The law of the experiment on the one-point sample space. -/
noncomputable def nvLawE : Measure Unit :=
  expLaw (Measure.dirac ()) 1 D00 1 (fun i => i.elim0) b00 (fun _ => 0) (fun _ => 0)

/-- The noise law on the one-point sample space. -/
noncomputable def nvLawN : Measure Unit :=
  noiseLaw (Measure.dirac ()) 1 D00 (fun i => i.elim0) (fun _ => 0)

instance : IsProbabilityMeasure nvLawE :=
  ⟨by
    unfold nvLawE expLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dirac]
    simp [expDens_00]⟩

instance : IsProbabilityMeasure nvLawN :=
  ⟨by
    unfold nvLawN noiseLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dirac]
    simp [noiseDens_00]⟩

/-- **Non-vacuity of (c).** On a concrete instance all hypotheses of `prop209c_slot` other than
the named classical facts hold, and the conclusion is the bound `|ln F - ln F₀| ≤ 1` for the
test with constant acceptance probability `1/2` on one sample. -/
theorem nonvac_c (hF : Fact23a) (hLI : LinearImages) :
    |Real.log (accProb nvLawE (fun _ : Fin 1 → Unit => (1 / 2 : ℝ))) -
        Real.log (accProb nvLawN (fun _ : Fin 1 → Unit => (1 / 2 : ℝ)))| ≤ 3 * (1 : ℕ) * (1 / 3) := by
  have hJ : ∀ p : Vn 0, ‖D00.J p‖ ≤ 1 * ‖p‖ := fun p => by
    rw [Subsingleton.elim (D00.J p) 0]; simp
  have := prop209c_slot hF hLI D00 (σ := 1) one_pos (χ := fun i => i.elim0)
    (fun j => j.elim0) b00_li (cb := 1) one_pos hJ (ε' := 1 / 3) (s := 1) (by norm_num)
    le_rfl one_pos (smooth_b00 1) (by norm_num) (Measure.dirac ()) (pa := fun _ => 0)
    (bt := fun _ => 0) measurable_const measurable_const (K := 1) (K0 := 1)
    (inferInstanceAs (IsProbabilityMeasure nvLawE))
    (inferInstanceAs (IsProbabilityMeasure nvLawN)) (m := 1)
    (φ := fun _ => (1 / 2 : ℝ)) measurable_const (fun _ => by norm_num) (fun _ => by norm_num)
  exact this.2.2.2

theorem volume_univ_zero : volume (Set.univ : Set (EuI (Fin 0))) = 1 := by
  have := (stdOrthonormalBasis ℝ (EuI (Fin 0))).volume_parallelepiped
  have h : parallelepiped (stdOrthonormalBasis ℝ (EuI (Fin 0))) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, mem_parallelepiped_iff]
    exact ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩, Subsingleton.elim _ _⟩
  rwa [h] at this

theorem latGauss_00 : (∑' z : Fin 0 → ℤ, rhoE 1 (latPt b00 z)) = 1 := by
  rw [tsum_eq_single (fun i => i.elim0) (fun k hk => (hk (Subsingleton.elim _ _)).elim)]
  have : ∀ v : EuI (Fin 0), ‖v‖ = 0 := fun v => by rw [Subsingleton.elim v 0]; simp
  simp [rhoE, this]

instance isProb_discGauss_00 : IsProbabilityMeasure (discGauss b00) :=
  ⟨by
    unfold discGauss
    rw [latGauss_00, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
    rw [tsum_eq_single (fun i => i.elim0) (fun k hk => (hk (Subsingleton.elim _ _)).elim)]
    have : ∀ v : EuI (Fin 0), ‖v‖ = 0 := fun v => by rw [Subsingleton.elim v 0]; simp
    simp [rhoE, this]⟩

instance isProb_contGauss_00 : IsProbabilityMeasure (contGauss 0) :=
  ⟨by
    unfold contGauss
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∀ v : EuI (Fin 0), ‖v‖ = 0 := fun v => by rw [Subsingleton.elim v 0]; simp
    simp [this, volume_univ_zero]⟩

instance isProb_gaussLaw_00 : IsProbabilityMeasure (gaussLaw b00 0) :=
  ⟨by
    unfold gaussLaw
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp⟩

/-- **Non-vacuity of (d).** One independent vector `g_1` with the Gaussian law on the zero
dimensional space, and the event of probability one: the conditional second moments are at
most `38 m (n+N)² = 0`. -/
theorem nonvac_d (hMom : Fact23c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g : Fin 1 → Ω → Vn 0 × Rn 0), (∀ i, Measurable (g i)) ∧ iIndepFun g μ ∧
        (∀ i, μ.map (g i) = gaussLaw b00 0) ∧
        (μ Set.univ).toReal⁻¹ * ∫ ω in Set.univ, frobSq μ g ω ∂μ ≤
          38 * (1 : ℕ) * (((0 : ℕ) : ℝ) + (0 : ℕ)) ^ 2 := by
  refine ⟨Vn 0 × Rn 0, inferInstance, gaussLaw b00 0, inferInstance, fun _ => id,
    fun _ => measurable_id, ?_, fun _ => Measure.map_id, ?_⟩
  · exact iIndepFun.of_subsingleton
  · have := (moments_d hMom (b00_li) (μ := gaussLaw b00 0) (g := fun _ : Fin 1 => (id : Vn 0 × Rn 0 → Vn 0 × Rn 0))
      (fun _ => measurable_id) (iIndepFun.of_subsingleton)
      (fun _ => Measure.map_id) (A := Set.univ) MeasurableSet.univ (by simp [measure_univ]; exact inv_le_one_of_one_le₀ (by norm_num))).2.1
    simpa using this

/-- **Failure beyond `1/3`.** Two laws on two points, with densities within the factor
`(1+x)/(1-x) = 199` of each other for `x = 99/100`, and the test `{0}`: the acceptance
probabilities are `199/200` and `1/200`, and `ln (199/200) - ln (1/200) = ln 199 > 3 x`. -/
theorem fails_beyond_third :
    (199 / 200 : ℝ) ≤ (1 + 99 / 100) / (1 - 99 / 100) * (1 / 200) ∧
    (1 / 200 : ℝ) ≤ (1 + 99 / 100) / (1 - 99 / 100) * (199 / 200) ∧
    (199 / 200 : ℝ) + 1 / 200 = 1 ∧
    3 * (1 : ℝ) * (99 / 100) < |Real.log (199 / 200) - Real.log (1 / 200)| := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h : Real.log (199 / 200) - Real.log (1 / 200) = Real.log 199 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h, abs_of_pos (Real.log_pos (by norm_num))]
  have := log_ratio_fails
  norm_num at this ⊢
  linarith

end U11H3
