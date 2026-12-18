import U11A_Laws

/-!
# Cell centres and null boundaries

An integral grid index determines a unique midpoint. Taking fractional
parts commutes with the midpoint map. Negation commutes with this map
away from the dyadic grid.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MlweConstants MlweA MlweM U11Z

namespace U11A

variable {M k q : ℕ}

def middle (p : ℕ) (b : ℝ) := floorP p b + 1 / 2 ^ (p + 1)

lemma middle_index (p : ℕ) (b : ℝ) : ⌊2 ^ p * middle p b⌋ = ⌊2 ^ p * b⌋ := by
  have he : (2 : ℝ) ^ p * middle p b = (⌊2 ^ p * b⌋ : ℝ) + 1 / 2 := by
    unfold middle floorP
    field_simp
    <;> ring
  rw [he, Int.floor_intCast_add, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num [Int.floor_eq_zero_iff],
    add_zero]

lemma middle_fract (p : ℕ) (b : ℝ) : middle p (Int.fract b) = Int.fract (middle p b) := by
  have hf (x : ℝ) : ⌊x⌋ = ⌊2 ^ p * x⌋ / (↑(2 ^ p : ℕ) : ℤ) := by
    rw [← Int.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ p ≠ 0)]
  have he : ⌊middle p b⌋ = ⌊b⌋ := by rw [hf (middle p b), middle_index, ← hf b]
  have ha := floorP_add_int p (Int.fract b) ⌊b⌋
  rw [Int.fract_add_floor] at ha
  change middle p (Int.fract b) = middle p b - (⌊middle p b⌋ : ℝ)
  rw [he]
  unfold middle
  linarith

def centres (p : ℕ) (y : Sample M k q) : Sample M k q :=
  (y.1, fun c => middle p (y.2 c))

lemma read_centres (p : ℕ) (y : Sample M k q) :
    readCells p (centres p y) = readCells p y :=
  Prod.ext rfl (funext fun _ => middle_index _ _)

def OffGrid (p : ℕ) (y : Sample M k q) : Prop :=
  ∀ c, ∀ z : ℤ, 2 ^ p * y.2 c ≠ (z : ℝ)

lemma offGrid_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Sample M k q} (hf : Measurable f) (p : ℕ)
    (h : ∀ᵐ w ∂μ, OffGrid p (f w)) : ∀ᵐ y ∂μ.map f, OffGrid p y := by
  unfold OffGrid at *
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun z => ?_
  have hm : Measurable fun y : Sample M k q => 2 ^ p * y.2 c :=
    ((measurable_pi_apply c).comp measurable_snd).const_mul _
  exact (ae_map_iff (p := fun y : Sample M k q => 2 ^ p * y.2 c ≠ (z : ℝ)) hf.aemeasurable
    (measurableSet_eq_fun hm (measurable_const (a := (z : ℝ)))).compl).mpr
      (h.mono fun w hw => hw c z)

lemma avoid_grid {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (h : ∀ t, ∀ᵐ w ∂μ, f w ≠ t) (p : ℕ) (d : ℝ) :
    ∀ᵐ w ∂μ, ∀ z : ℤ, 2 ^ p * Int.fract (d + f w) ≠ (z : ℝ) := by
  refine ae_all_iff.mpr fun z => ?_
  have ha : ∀ᵐ w ∂μ, ∀ n : ℤ, f w ≠ (z : ℝ) / 2 ^ p + n - d :=
    ae_all_iff.mpr fun _ => h _
  filter_upwards [ha] with w hw he
  apply hw ⌊d + f w⌋
  have he' : Int.fract (d + f w) = (z : ℝ) / 2 ^ p := by
    rw [eq_div_iff (by positivity)]
    rwa [mul_comm]
  linarith [Int.fract_add_floor (d + f w)]

section

variable [NeZero q]

theorem fromNoise_offGrid (s : Key M k q) (ν : Measure (Co (2 * M))) [IsProbabilityMeasure ν]
    (hν : ∀ c t, ∀ᵐ e ∂ν, e c ≠ t) (p : ℕ) :
    ∀ᵐ y ∂fromNoise s ν, OffGrid p y := by
  refine offGrid_map (μ := (keyLaw M k q).prod ν) (emit_meas s) p ?_
  have ha : ∀ᵐ e ∂ν, ∀ a : Key M k q, OffGrid p (emit s (a,e)) := by
    unfold OffGrid
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun c => ?_
    exact avoid_grid (f := fun e : Co (2 * M) => e c) (hν c) p (phase a s c)
  have hproj : MeasurePreserving Prod.snd ((keyLaw M k q).prod ν) ν := measurePreserving_snd
  exact (hproj.quasiMeasurePreserving.ae ha).mono fun w hw => hw w.1

theorem uniform_offGrid (p : ℕ) :
    ∀ᵐ y ∂uniformLaw M k q, OffGrid p y := by
  refine offGrid_map (μ := (keyLaw M k q).prod (cube M))
    (reduce_meas (M := M) (k := k) (q := q)) p ?_
  have hproj : MeasurePreserving Prod.snd ((keyLaw M k q).prod (cube M)) (cube M) :=
    measurePreserving_snd
  have ha : ∀ᵐ b ∂cube M, ∀ c, ∀ z : ℤ, 2 ^ p * Int.fract (b c) ≠ (z : ℝ) := by
    letI : NullSingletonClass unifI := by unfold unifI; infer_instance
    refine ae_all_iff.mpr fun c => ?_
    have h : ∀ t, ∀ᵐ b ∂cube M, b c ≠ t :=
      fun t => Measure.ae_eval_ne (fun _ => unifI) c t
    simpa only [zero_add] using avoid_grid (f := fun b : Coeff M => b c) h p 0
  exact hproj.quasiMeasurePreserving.ae ha

end

variable [NeZero M]

lemma density_nonatomic (r : Fin M → ℝ) (C : ℝ) (c : Fin (2 * M)) (t : ℝ) :
    ∀ᵐ e ∂volume.withDensity (density r C), e c ≠ t := by
  refine (withDensity_absolutelyContinuous volume (density r C)).ae_le ?_
  exact (PiLp.volume_preserving_ofLp (Fin (2 * M))).quasiMeasurePreserving.ae
    (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) c t)

lemma nuE_nonatomic (r : Fin M → ℝ) (hr : ∀ j, 0 < r j) (c : Fin (2 * M)) (t : ℝ) :
    ∀ᵐ e ∂nuE M r, e c ≠ t := by
  have hM := NeZero.pos M
  have hw : 0 < slotWidth M r := by
    unfold slotWidth
    exact mul_pos (by positivity) (Finset.sum_pos (fun i _ => pow_pos (hr i) _) Finset.univ_nonempty)
  have hv : gv (slotWidth M r) ≠ 0 := by
    unfold gv
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  letI := nullSingletonClass_gaussianReal (μ := 0) hv
  have h := ecoef_law M hM r c
  have hm : Measurable fun e : Co (2 * M) => e c :=
    (measurable_pi_apply c).comp (PiLp.continuous_ofLp 2 _).measurable
  unfold nuE
  refine (ae_map_iff (p := fun e : Co (2 * M) => e c ≠ t) (evec_meas M r).aemeasurable
    (measurableSet_eq_fun hm (measurable_const (a := t))).compl).mpr ?_
  change ∀ᵐ z ∂stdGaussian (Zs M), ecoef M r z c ≠ t
  refine ae_of_ae_map h.aemeasurable (p := fun b => b ≠ t) ?_
  rw [h.map_eq]
  exact Measure.ae_ne _ _

lemma rotate_centres (p : ℕ) (y : Sample M k q) (hy : OffGrid p y) :
    rotate (centres p y) = centres p (rotate y) := by
  refine Prod.ext rfl (funext fun c => ?_)
  simp only [rotate, centres, torusX]
  by_cases hc : c = 0
  · rw [ite_eq_left hc, ite_eq_left hc, middle_fract,
      show middle p (-y.2 (c - 1)) = -middle p (y.2 (c - 1)) from
      centre_neg p _ (hy _)]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem read_rotated (μ : Measure (Sample M k q)) (hμ : MeasurePreserving rotate μ μ)
    (p : ℕ) (hg : ∀ᵐ y ∂μ, OffGrid p y) (J : ℕ) :
    ∀ᵐ y ∂μ, readCells p (rotate^[J] (centres p y)) = readCells p (rotate^[J] y) := by
  have h : ∀ᵐ y ∂μ, rotate^[J] (centres p y) = centres p (rotate^[J] y) := by
    induction J with
    | zero => exact ae_of_all _ fun _ => rfl
    | succ J ih =>
      filter_upwards [hg, hμ.quasiMeasurePreserving.ae ih] with y hy hi
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rotate_centres p y hy]
      exact hi
  filter_upwards [h] with y hy
  rw [hy, read_centres]

end U11A
