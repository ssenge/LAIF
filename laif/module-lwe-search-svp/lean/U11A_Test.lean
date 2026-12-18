import U11A_Cells

/-!
# Shared rotation of independent pairs

One exponent is chosen uniformly for the entire block. In the finite
precision experiment the public rows are exact, and the torus coordinates
are replaced by cell centres before rotation and read again afterwards.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MlweA MlweM U11Z

namespace U11A

variable {M k q m : ℕ}

abbrev Batch (M k q m : ℕ) := Fin m → Sample M k q

def iid (m : ℕ) (μ : Measure (Sample M k q)) : Measure (Batch M k q m) :=
  Measure.pi fun _ => μ

instance iid_prob (m : ℕ) (μ : Measure (Sample M k q)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iid m μ) := by
  unfold iid
  infer_instance

/-- Independent public rows and slot Gaussians induce the product sample law. -/
lemma block_preserving [NeZero q] (m : ℕ) (r : Fin M → ℝ) (s : Key M k q) :
    MeasurePreserving (U11Z.block r s) (rows M k q m) (iid m (mlwe r s)) := by
  have he : MeasurePreserving (evec M r) (stdGaussian (Zs M)) (nuE M r) :=
    ⟨evec_meas M r, rfl⟩
  have hs : MeasurePreserving (emit s) ((keyLaw M k q).prod (nuE M r)) (mlwe r s) :=
    ⟨emit_meas s, rfl⟩
  have h := hs.comp ((MeasurePreserving.id (keyLaw M k q)).prod he)
  exact measurePreserving_pi (fun _ : Fin m => (keyLaw M k q).prod (stdGaussian (Zs M)))
    (fun _ => mlwe r s) (f := fun _ => emit s ∘ Prod.map id (evec M r)) (fun _ => h)

def observe (p : ℕ) (w : Batch M k q m) : Fin m → Cells M k q :=
  fun i => readCells p (w i)

lemma observe_meas (p : ℕ) : Measurable (observe (M := M) (k := k) (q := q) (m := m) p) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hi : Measurable fun w : Batch M k q m => w i := measurable_pi_apply i
  refine hi.fst.prodMk (measurable_pi_iff.mpr fun c => ?_)
  have hc : Measurable fun w : Batch M k q m => (w i).2 c :=
    (measurable_pi_apply c).comp hi.snd
  exact (hc.const_mul ((2 : ℝ) ^ p)).floor

variable [NeZero M]

def shared (J : Fin (4 * M)) (w : Batch M k q m) : Batch M k q m :=
  fun i => rotate^[J.val] (w i)

def Trot (T : Batch M k q m → ℝ) (w : Batch M k q m) : ℝ :=
  (1 / ((4 * M : ℕ) : ℝ)) * ∑ J : Fin (4 * M), T (shared J w)

def cellRot (p : ℕ) (T : (Fin m → Cells M k q) → ℝ) (w : Batch M k q m) : ℝ :=
  (1 / ((4 * M : ℕ) : ℝ)) * ∑ J : Fin (4 * M),
    T (observe p (shared J (fun i => centres p (w i))))

/-- Invariance for each power, for exact tests and for tests of dyadic observations. -/
structure RotationIdentity (m p : ℕ) (μ : Measure (Sample M k q)) : Prop where
  single : ∀ J : ℤ, MeasurePreserving (power J) μ μ
  joint : ∀ J : Fin (4 * M), MeasurePreserving (shared J) (iid m μ) (iid m μ)
  boundaries : ∀ᵐ w ∂iid m μ, ∀ J : Fin (4 * M),
    observe p (shared J (fun i => centres p (w i))) = observe p (shared J w)
  exactTest : ∀ T : Batch M k q m → ℝ, Measurable T → (∀ w, T w ∈ Set.Icc (0 : ℝ) 1) →
    (∫ w, Trot T w ∂iid m μ) = ∫ w, T w ∂iid m μ
  cellTest : ∀ T : (Fin m → Cells M k q) → ℝ, Measurable T →
    (∀ v, T v ∈ Set.Icc (0 : ℝ) 1) →
    (∫ w, cellRot p T w ∂iid m μ) = ∫ w, T (observe p w) ∂iid m μ

theorem rotation_identity (m p : ℕ) (μ : Measure (Sample M k q)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving rotate μ μ) (hg : ∀ᵐ y ∂μ, OffGrid p y) :
    RotationIdentity m p μ := by
  have hj : ∀ J : Fin (4 * M), MeasurePreserving (shared J) (iid m μ) (iid m μ) := by
    intro J
    exact measurePreserving_pi (fun _ : Fin m => μ) (fun _ => μ)
      (f := fun _ => rotate^[J.val]) (fun _ => hμ.iterate _)
  have hb : ∀ᵐ w ∂iid m μ, ∀ J : Fin (4 * M),
      observe p (shared J (fun i => centres p (w i))) = observe p (shared J w) := by
    refine ae_all_iff.mpr fun J => ?_
    have ha : ∀ᵐ w ∂iid m μ, ∀ i, readCells p (rotate^[J.val] (centres p (w i))) =
        readCells p (rotate^[J.val] (w i)) :=
      ae_all_iff.mpr fun i =>
        (measurePreserving_eval (fun _ : Fin m => μ) i).quasiMeasurePreserving.ae
          (read_rotated μ hμ p hg J.val)
    exact ha.mono fun _ hw => funext hw
  have ht : ∀ T : Batch M k q m → ℝ, Measurable T → (∀ w, T w ∈ Set.Icc (0 : ℝ) 1) →
      (∫ w, Trot T w ∂iid m μ) = ∫ w, T w ∂iid m μ := by
    intro T hT hbound
    exact lemma3a_uniform_samples (Nat.mul_pos (by decide : 0 < 4) (NeZero.pos M))
      (iid m μ) shared (fun J => (hj J).measurable) (fun J => (hj J).map_eq)
      T hT (fun w => by rw [abs_of_nonneg (hbound w).1]; exact (hbound w).2)
  refine ⟨fun _ => hμ.iterate _, hj, hb, ht, ?_⟩
  intro T hT hbound
  refine Eq.trans ?_ (ht (T ∘ observe p) (hT.comp (observe_meas p))
    (fun w => hbound (observe p w)))
  apply integral_congr_ae
  filter_upwards [hb] with w hw
  unfold cellRot Trot
  exact congrArg (fun x : ℝ => 1 / ((4 * M : ℕ) : ℝ) * x)
    (Finset.sum_congr rfl fun J _ => congrArg T (hw J))

variable [NeZero q]

/-- Every probability measure with the slot density gives the same invariances. -/
theorem density_identity (m p : ℕ) (r : Fin M → ℝ) (C : ℝ) (s : Key M k q)
    [IsProbabilityMeasure (volume.withDensity (density r C))] :
    RotationIdentity m p (fromNoise s (volume.withDensity (density r C))) :=
  rotation_identity m p _ (fromNoise_rotation s _ (gaussian_rotation r C))
    (fromNoise_offGrid s _ (density_nonatomic r C) p)

end U11A
