import U11A_Rotation

/-!
# Laws on pairs

The public row and error are independent. The second coordinate is reduced
modulo one after addition of the phase. The uniform law is represented by
independent coordinates on the closed unit interval followed by reduction.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MlweA MlweM U11Z

namespace U11A

variable {M k q : ℕ} [NeZero q]

def emit (s : Key M k q) (w : Key M k q × Co (2 * M)) : Sample M k q :=
  sample w.1 s (fun c => w.2 c)

lemma emit_meas (s : Key M k q) : Measurable (emit s) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun c => ?_)
  exact ((phase_meas measurable_fst (measurable_const (a := s)) c).add
    (((measurable_pi_apply c).comp (PiLp.continuous_ofLp 2 _).measurable).comp
      measurable_snd)).fract

def fromNoise (s : Key M k q) (ν : Measure (Co (2 * M))) : Measure (Sample M k q) :=
  ((keyLaw M k q).prod ν).map (emit s)

instance fromNoise_prob (s : Key M k q) (ν : Measure (Co (2 * M))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (fromNoise s ν) := by
  unfold fromNoise
  infer_instance

abbrev mlwe (r : Fin M → ℝ) (s : Key M k q) := fromNoise s (nuE M r)

def cube (M : ℕ) : Measure (Coeff M) := Measure.pi fun _ => unifI

instance cube_prob (M : ℕ) : IsProbabilityMeasure (cube M) := by
  unfold cube
  infer_instance

def reducePair (y : Sample M k q) := uniformSample y.1 y.2

lemma reduce_meas : Measurable (reducePair (M := M) (k := k) (q := q)) := by
  exact measurable_fst.prodMk (measurable_pi_iff.mpr fun c =>
    ((measurable_pi_apply c).comp measurable_snd).fract)

def uniformLaw (M k q : ℕ) [NeZero q] : Measure (Sample M k q) :=
  ((keyLaw M k q).prod (cube M)).map reducePair

instance uniformLaw_prob (M k q : ℕ) [NeZero q] : IsProbabilityMeasure (uniformLaw M k q) := by
  unfold uniformLaw
  infer_instance

variable [NeZero M]

theorem fromNoise_rotation (s : Key M k q) (ν : Measure (Co (2 * M))) [SFinite ν]
    (hν : MeasurePreserving (xmul (2 * M)) ν ν) :
    MeasurePreserving rotate (fromNoise s ν) (fromNoise s ν) := by
  have h := (keyX_preserving (M := M) (k := k) (q := q)).prod hν
  have comm : rotate ∘ emit s = emit s ∘ Prod.map keyX (xmul (2 * M)) := by
    funext w
    exact rotate_sample w.1 s w.2
  refine ⟨rotate_meas, ?_⟩
  unfold fromNoise
  rw [Measure.map_map rotate_meas (emit_meas s), comm,
    ← Measure.map_map (emit_meas s) h.measurable, h.map_eq]

theorem mlwe_rotation (r : Fin M → ℝ) (s : Key M k q) :
    MeasurePreserving rotate (mlwe r s) (mlwe r s) :=
  fromNoise_rotation s _ ⟨(xmul _).continuous.measurable, nuE_xmul M r⟩

lemma reflect_preserving : MeasurePreserving (fun t : ℝ => 1 - t) unifI unifI := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have he : (fun t : ℝ => 1 - t) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith
  change MeasurePreserving (fun t : ℝ => 1 - t)
    (volume.restrict ((fun t : ℝ => 1 - t) ⁻¹' Set.Icc 0 1))
    (volume.restrict (Set.Icc 0 1)) at h
  rw [he] at h
  exact h

def cubeX (b : Coeff M) : Coeff M :=
  fun c => if c = 0 then 1 - b (c - 1) else b (c - 1)

lemma cubeX_preserving : MeasurePreserving cubeX (cube M) (cube M) := by
  let e := Equiv.subRight (1 : Fin (2 * M))
  have hshift : MeasurePreserving (fun b : Coeff M => fun c => b (c - 1)) (cube M) (cube M) := by
    have h := (measurePreserving_piCongrLeft (fun _ : Fin (2 * M) => unifI) e).symm
    have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm =
        fun b : Coeff M => fun c => b (c - 1) := by
      funext b c
      exact Equiv.piCongrLeft_symm_apply (fun _ => ℝ) e b c
    rw [he] at h
    exact h
  let f : Fin (2 * M) → ℝ → ℝ := fun c t => if c = 0 then 1 - t else t
  have hf : ∀ c, MeasurePreserving (f c) unifI unifI := by
    intro c
    by_cases hc : c = 0
    · simp only [f, ite_eq_left hc]
      exact reflect_preserving
    · simp only [f, ite_eq_right hc]
      exact MeasurePreserving.id unifI
  exact (measurePreserving_pi (fun _ => unifI) (fun _ => unifI) hf).comp hshift

theorem uniform_rotation :
    MeasurePreserving rotate (uniformLaw M k q) (uniformLaw M k q) := by
  have h := (keyX_preserving (M := M) (k := k) (q := q)).prod (cubeX_preserving (M := M))
  have comm : rotate ∘ (reducePair (M := M) (k := k) (q := q)) =
      reducePair ∘ Prod.map keyX cubeX := by
    funext y
    refine Prod.ext rfl (funext fun c => ?_)
    change (if c = 0 then Int.fract (-Int.fract (y.2 (c - 1))) else Int.fract (y.2 (c - 1))) =
      Int.fract (if c = 0 then 1 - y.2 (c - 1) else y.2 (c - 1))
    by_cases hc : c = 0
    · rw [ite_eq_left hc, ite_eq_left hc, fract_neg_fract, sub_eq_add_neg (1 : ℝ),
        Int.fract_one_add]
    · rw [ite_eq_right hc, ite_eq_right hc]
  refine ⟨rotate_meas, ?_⟩
  unfold uniformLaw
  have hr := reduce_meas (M := M) (k := k) (q := q)
  rw [Measure.map_map rotate_meas hr, comm,
    ← Measure.map_map hr h.measurable, h.map_eq]

/-- Integer exponents represented modulo 2N using x^N = −1. -/
def power (J : ℤ) : Sample M k q → Sample M k q :=
  rotate^[(J % (4 * (M : ℤ))).toNat]

theorem power_laws (J : ℤ) (r : Fin M → ℝ) (s : Key M k q) :
    MeasurePreserving (power J) (mlwe r s) (mlwe r s) ∧
    MeasurePreserving (power J) (uniformLaw M k q) (uniformLaw M k q) :=
  ⟨(mlwe_rotation r s).iterate _, uniform_rotation.iterate _⟩

end U11A
