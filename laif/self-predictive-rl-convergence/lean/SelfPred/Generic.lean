import SelfPred.Inertia

/-!
# Linear self-predictive learning: almost every start

The law of a random frame is the image of the Haar probability measure on the orthogonal group under
`O ↦ first k columns of O`. For symmetric `T` of rank at least `k`:
* `Q_nonsing_ae`: the predictor of almost every frame is nonsingular;
* `unstable_eigenvalue`: an invariant frame with a pair `(i, v)`, `μᵢ (λ - μᵢ) > 0`, is linearly unstable;
* `centerStable_dim_needed`: without a common dimension of the charts the center-stable statement is false;
* `ae_limit_form_i`: for almost every start the limit of the flow is invariant, has no such pair, and its
  predictor carries the `p` largest and the `k - p` smallest eigenvalues of `T`.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace SelfPred

/-! ### The law of a random frame -/

/-- The orthogonal group `O(n)`. -/
abbrev On (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

instance (n : ℕ) : CompactSpace (On n) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) = {A | A * star A = 1} := by
      ext A; exact Matrix.mem_orthogonalGroup_iff (Fin n) ℝ
    rw [h]
    exact isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun A hA => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_iff zero_le_one).2 fun i j => entry_norm_bound_of_unitary hA i j

instance (n : ℕ) : MeasurableSpace (On n) := borel _
instance (n : ℕ) : BorelSpace (On n) := ⟨rfl⟩
instance (n k : ℕ) : MeasurableSpace (Matrix (Fin n) (Fin k) ℝ) := borel _
instance (n k : ℕ) : BorelSpace (Matrix (Fin n) (Fin k) ℝ) := ⟨rfl⟩

/-- The Haar probability measure on `O(n)`. -/
noncomputable def haarO (n : ℕ) : Measure (On n) := Measure.haarMeasure ⊤

instance (n : ℕ) : IsProbabilityMeasure (haarO n) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (On n)))
  simpa [haarO] using this⟩

instance (n : ℕ) : (haarO n).IsHaarMeasure := by unfold haarO; infer_instance

/-- The first `k` columns. -/
def frame {n k : ℕ} (hkn : k ≤ n) (O : On n) : Matrix (Fin n) (Fin k) ℝ :=
  (O : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn)

/-- The law of a random frame. -/
noncomputable def frameLaw {n k : ℕ} (hkn : k ≤ n) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  (haarO n).map (frame hkn)

lemma continuous_frame {n k : ℕ} (hkn : k ≤ n) : Continuous (frame hkn) :=
  (continuous_subtype_val).matrix_submatrix _ _

/-- The column selector. -/
def sel {n k : ℕ} (hkn : k ≤ n) : Matrix (Fin n) (Fin k) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn)

lemma frame_eq {n k : ℕ} (hkn : k ≤ n) (O : On n) : frame hkn O = (O : Matrix (Fin n) (Fin n) ℝ) * sel hkn := by
  ext i j; simp [frame, sel, Matrix.mul_apply, Matrix.one_apply]

lemma sel_orth {n k : ℕ} (hkn : k ≤ n) : (sel hkn)ᵀ * sel hkn = 1 := by
  rw [sel, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    submatrix_one _ (Fin.castLE_injective hkn)]

lemma On_tmul {n : ℕ} (O : On n) : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 O.2

lemma frame_orth {n k : ℕ} (hkn : k ≤ n) (O : On n) : (frame hkn O)ᵀ * frame hkn O = 1 := by
  rw [frame_eq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (sel hkn), On_tmul, Matrix.one_mul, sel_orth]

/-- Almost everywhere statements on frames follow from those on the orthogonal group. -/
lemma ae_frameLaw {n k : ℕ} (hkn : k ≤ n) {P : Matrix (Fin n) (Fin k) ℝ → Prop}
    (h : ∀ᵐ O ∂haarO n, P (frame hkn O)) : ∀ᵐ Φ ∂frameLaw hkn, P Φ := by
  obtain ⟨M, hsub, hM, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  obtain ⟨G, hGM, hG, hGae⟩ := hM.compl.nullMeasurableSet (μ := haarO n) |>.exists_measurable_subset_ae_eq
  obtain ⟨K, hK, hKae⟩ : ∃ K : Set (On n), IsSigmaCompact K ∧ K ⊆ Mᶜ ∧ haarO n Kᶜ = 0 := by
    have : ∀ m : ℕ, ∃ K ⊆ Mᶜ, IsCompact K ∧ haarO n (Mᶜ \ K) < (m + 1 : ENNReal)⁻¹ := fun m =>
      hM.compl.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
    choose K hKM hKc hKμ using this
    refine ⟨⋃ m, K m, isSigmaCompact_iUnion_of_isCompact _ hKc, iUnion_subset hKM, ?_⟩
    have h1 : haarO n (Mᶜ \ ⋃ m, K m) = 0 := by
      refine le_antisymm (le_of_forall_gt fun ε hε => ?_) zero_le
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      calc _ ≤ haarO n (Mᶜ \ K m) := measure_mono (sdiff_subset_sdiff_right (subset_iUnion K m))
        _ < (m + 1 : ENNReal)⁻¹ := hKμ m
        _ ≤ (m : ENNReal)⁻¹ := by gcongr; exact le_self_add
        _ < ε := hm
    refine le_antisymm ((measure_mono (show (⋃ m, K m)ᶜ ⊆ (Mᶜ \ ⋃ m, K m) ∪ M from fun x hx => ?_)).trans
      ((measure_union_le _ _).trans (by rw [h1, h0, add_zero]))) zero_le
    by_cases hxM : x ∈ M
    exacts [Or.inr hxM, Or.inl ⟨hxM, hx⟩]
  have himg : MeasurableSet (frame hkn '' K) := by
    obtain ⟨C, hC, rfl⟩ := hK
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun m => ((hC m).image (continuous_frame hkn)).measurableSet
  have hr : MeasurableSet (range (frame hkn)) := (isCompact_range (continuous_frame hkn)).measurableSet
  rw [frameLaw, ae_iff]
  have hsub' : {Φ | ¬P Φ} ⊆ (range (frame hkn) \ frame hkn '' K) ∪ (range (frame hkn))ᶜ := by
    intro Φ hΦ
    by_cases hm : Φ ∈ range (frame hkn)
    · refine Or.inl ⟨hm, ?_⟩
      rintro ⟨O, hO, rfl⟩
      exact hKae.1 hO (hsub hΦ)
    · exact Or.inr hm
  refine measure_mono_null hsub' ?_
  rw [Measure.map_apply (continuous_frame hkn).measurable ((hr.diff himg).union hr.compl)]
  refine measure_mono_null (fun O hO => ?_) hKae.2
  rcases hO with h | h
  · exact fun hOK => h.2 ⟨O, hOK, rfl⟩
  · exact absurd (mem_range_self O) h

/-! ### Target 1: the predictor of almost every frame is nonsingular -/

/-- A real polynomial in the matrix entries that does not vanish identically on a connected component of `O(n)`
has a Haar-null zero set there (basic property of real analytic functions; The zero set of a real analytic function,
Proposition 0). -/
def AnalyticZeroNull (n : ℕ) : Prop :=
  ∀ (P : MvPolynomial (Fin n × Fin n) ℝ) (O₀ : On n),
    (∃ O ∈ connectedComponent O₀, MvPolynomial.eval (fun ij => (O : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) P ≠ 0) →
    haarO n (connectedComponent O₀ ∩
      {O | MvPolynomial.eval (fun ij => (O : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) P = 0}) = 0

/-- The reflection `1 - 2 a aᵀ / (a ⬝ a)`. -/
noncomputable def refl {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - (2 / (a ⬝ᵥ a)) • vecMulVec a a

lemma refl_transpose {n : ℕ} (a : Fin n → ℝ) : (refl a)ᵀ = refl a := by
  simp [refl, transpose_vecMulVec]

lemma refl_mul_self {n : ℕ} (a : Fin n → ℝ) : refl a * refl a = 1 := by
  by_cases h : a ⬝ᵥ a = 0
  · simp [refl, h]
  have h2 : vecMulVec a a * vecMulVec a a = (a ⬝ᵥ a) • vecMulVec a a := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h3 : (2 / (a ⬝ᵥ a)) * (2 / (a ⬝ᵥ a)) * (a ⬝ᵥ a) = 2 * (2 / (a ⬝ᵥ a)) := by field_simp
  simp only [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h2, smul_smul]
  match_scalars
  · ring
  · field_simp
    ring

lemma refl_mem {n : ℕ} (a : Fin n → ℝ) : refl a ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show refl a * (refl a)ᵀ = 1
  rw [refl_transpose, refl_mul_self]

noncomputable def reflO {n : ℕ} (a : Fin n → ℝ) : On n := ⟨refl a, refl_mem a⟩

lemma refl_smul {n : ℕ} (a : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) : refl (c • a) = refl a := by
  unfold refl
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, smul_dotProduct, dotProduct_smul]
  congr 2
  simp only [smul_eq_mul]
  by_cases h : a ⬝ᵥ a = 0
  · simp [h]
  · field_simp

/-- Two reflections differ by an element of the identity component. -/
lemma reflO_joined {n : ℕ} {a b : Fin n → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reflO a * reflO b ∈ connectedComponent (1 : On n) := by
  have hbb : reflO b * reflO b = 1 := Subtype.ext (refl_mul_self b)
  by_cases hpar : ∃ c : ℝ, a = c • b
  · obtain ⟨c, rfl⟩ := hpar
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have : reflO (c • b) = reflO b := Subtype.ext (refl_smul b hc)
    rw [this, hbb]; exact mem_connectedComponent
  have hne : ∀ t : ℝ, (1 - t) • b + t • a ≠ 0 := by
    intro t ht
    by_cases h0 : t = 0
    · simp [h0] at ht; exact hb ht
    refine hpar ⟨-(t⁻¹ * (1 - t)), ?_⟩
    have := congrArg (t⁻¹ • ·) ht
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
  have hc : Continuous fun t : ℝ => reflO ((1 - t) • b + t • a) * reflO b := by
    refine Continuous.mul (Continuous.subtype_mk ?_ _) continuous_const
    have hv : Continuous fun t : ℝ => (1 - t) • b + t • a := by fun_prop
    unfold refl
    refine continuous_const.sub (Continuous.smul (continuous_const.div (hv.dotProduct hv) fun t h => ?_)
      (hv.matrix_vecMulVec hv))
    exact hne t (dotProduct_self_eq_zero.1 h)
  have := (isPreconnected_range hc).subset_connectedComponent (x := 1) ⟨0, by simp [hbb]⟩
  exact this ⟨1, by simp⟩

lemma det_refl {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) : (refl a).det = -1 := by
  have h : a ⬝ᵥ a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.1 h)
  have e : refl a = 1 + replicateCol (Fin 1) (-(2 / (a ⬝ᵥ a)) • a) * replicateRow (Fin 1) a := by
    ext i j
    simp [refl, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg, mul_assoc]
  have d := det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (-(2 / (a ⬝ᵥ a)) • a) a
  rw [e]
  refine d.trans ?_
  rw [dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- Every orthogonal matrix is a product of reflections. -/
lemma refl_induction {n : ℕ} (P : On n → Prop) (h1 : P 1)
    (hr : ∀ (a : Fin n → ℝ), a ≠ 0 → ∀ O, P O → P (reflO a * O)) (O : On n) : P O := by
  classical
  induction hm : (Finset.univ.filter fun i => (O : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 ≠ Pi.single i 1).card
    using Nat.strong_induction_on generalizing O with
  | _ m ih =>
  by_cases hall : ∀ i, (O : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1 = Pi.single i 1
  · have : O = 1 := Subtype.ext <| by
      ext i j
      have := congrFun (hall j) i
      rw [mulVec_single_one, col_apply] at this
      rw [this]; simp [Pi.single_apply, Matrix.one_apply]
    rw [this]; exact h1
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  set u : Fin n → ℝ := (O : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1 with hu
  set e : Fin n → ℝ := Pi.single j 1 with he
  set a := u - e with ha
  have ha0 : a ≠ 0 := sub_ne_zero.2 hj
  have hinner : ∀ x y : Fin n → ℝ, ((O : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ⬝ᵥ ((O : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)
      = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, On_tmul, one_mulVec]
  have huu : u ⬝ᵥ u = 1 := by rw [hu, hinner]; simp [he]
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have haa : a ⬝ᵥ a = 2 * (a ⬝ᵥ u) := by
    simp only [ha, sub_dotProduct, dotProduct_sub, huu, hee, dotProduct_comm e u]; ring
  have haa0 : a ⬝ᵥ a ≠ 0 := fun h => ha0 (dotProduct_self_eq_zero.1 h)
  have hrefl : ∀ x, refl a *ᵥ x = x - (2 / (a ⬝ᵥ a) * (a ⬝ᵥ x)) • a := fun x => by
    rw [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  have hfix : refl a *ᵥ u = e := by
    have : 2 / (a ⬝ᵥ a) * (a ⬝ᵥ u) = 1 := by
      rw [haa] at haa0 ⊢
      have : a ⬝ᵥ u ≠ 0 := fun h => haa0 (by rw [h, mul_zero])
      field_simp
    rw [hrefl, this, one_smul, ha, sub_sub_cancel]
  have hstep : P (reflO a * O) := by
    refine ih _ ?_ _ rfl
    rw [← hm]
    refine Finset.card_lt_card ?_
    have hcoe : ∀ x, ((reflO a * O : On n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x
        = refl a *ᵥ ((O : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := fun x => by
      rw [mulVec_mulVec]; rfl
    refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hfi
      apply hi
      have hij : i ≠ j := by rintro rfl; exact hj hfi
      have h0 : a ⬝ᵥ Pi.single i 1 = 0 := by
        have h2 : u ⬝ᵥ Pi.single i 1 = e ⬝ᵥ Pi.single i 1 := by
          conv_lhs => rw [← hfi]
          rw [hu, hinner]
        rw [ha, sub_dotProduct, h2, sub_self]
      rw [hcoe, hfi, hrefl, h0, mul_zero, zero_smul, sub_zero]
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [hcoe, ← he, ← hu, hfix]
  have := hr a ha0 _ hstep
  rwa [← mul_assoc, show reflO a * reflO a = 1 from Subtype.ext (refl_mul_self a), one_mul] at this

/-- Elements of `O(n)` with the same determinant lie in the same connected component. -/
lemma mem_component_of_det {n : ℕ} (A B : On n)
    (h : (A : Matrix (Fin n) (Fin n) ℝ).det = (B : Matrix (Fin n) (Fin n) ℝ).det) : B ∈ connectedComponent A := by
  set C := connectedComponent (1 : On n) with hC
  set H := Subgroup.connectedComponentOfOne (On n) with hH
  have hmem : ∀ x : On n, x ∈ H ↔ x ∈ C := fun x => Iff.rfl
  have hsq : ∀ O : On n, (O : Matrix (Fin n) (Fin n) ℝ).det * (O : Matrix (Fin n) (Fin n) ℝ).det = 1 := fun O => by
    have := congrArg det (On_tmul O)
    rwa [det_mul, det_transpose, det_one] at this
  have hdet1 : ∀ x ∈ C, (x : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    intro x hx
    by_contra hne
    have hx1 : (x : Matrix (Fin n) (Fin n) ℝ).det = -1 :=
      (mul_self_eq_one_iff.1 (hsq x)).resolve_left hne
    have hc : Continuous fun O : On n => (O : Matrix (Fin n) (Fin n) ℝ).det := continuous_subtype_val.matrix_det
    have hi := (isPreconnected_connectedComponent.image _ hc.continuousOn).ordConnected.out
      (show (-1 : ℝ) ∈ (fun O : On n => (O : Matrix (Fin n) (Fin n) ℝ).det) '' C from ⟨x, hx, hx1⟩)
      (show (1 : ℝ) ∈ (fun O : On n => (O : Matrix (Fin n) (Fin n) ℝ).det) '' C from
        ⟨1, mem_connectedComponent, by simp⟩)
    obtain ⟨y, -, hy⟩ := hi (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    have := hsq y
    simp only [] at hy
    rw [hy] at this; simp at this
  have hall : ∀ O : On n, (O : Matrix (Fin n) (Fin n) ℝ).det = 1 → O ∈ C := by
    have key : ∀ O : On n, O ∈ H ∨ ∃ a : Fin n → ℝ, a ≠ 0 ∧ reflO a * O ∈ H := by
      intro O
      refine refl_induction (fun O => O ∈ H ∨ ∃ a : Fin n → ℝ, a ≠ 0 ∧ reflO a * O ∈ H) (Or.inl H.one_mem)
        (fun a ha O hO => ?_) O
      have haa : reflO a * reflO a = 1 := Subtype.ext (refl_mul_self a)
      rcases hO with hO | ⟨b, hb, hO⟩
      · refine Or.inr ⟨a, ha, ?_⟩
        rwa [← mul_assoc, haa, one_mul]
      · refine Or.inl ?_
        have hbb : reflO b * reflO b = 1 := Subtype.ext (refl_mul_self b)
        have := H.mul_mem ((hmem _).2 (reflO_joined ha hb)) hO
        rwa [mul_assoc, ← mul_assoc (reflO b), hbb, one_mul] at this
    intro O hO
    rcases key O with h | ⟨a, ha, h⟩
    · exact h
    · have := hdet1 _ ((hmem _).1 h)
      rw [show ((reflO a * O : On n) : Matrix (Fin n) (Fin n) ℝ) = refl a * (O : Matrix (Fin n) (Fin n) ℝ) from rfl,
        det_mul, det_refl ha, hO] at this
      norm_num at this
  have hAA : A * A⁻¹ = 1 := mul_inv_cancel A
  have h1 : ((A⁻¹ * B : On n) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have hinv : ((A⁻¹ : On n) : Matrix (Fin n) (Fin n) ℝ).det * (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      rw [← det_mul, show ((A⁻¹ : On n) : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ) = 1 from
        congrArg Subtype.val (inv_mul_cancel A), det_one]
    rw [show ((A⁻¹ * B : On n) : Matrix (Fin n) (Fin n) ℝ) = ((A⁻¹ : On n) : Matrix (Fin n) (Fin n) ℝ) * B from rfl,
      det_mul, ← h, hinv]
  have h2 := (continuous_const_mul A).image_connectedComponent_subset (1 : On n)
  rw [mul_one] at h2
  exact h2 ⟨_, hall _ h1, mul_inv_cancel_left A B⟩

/-- A symmetric `T` of rank at least `k` has an orthonormal `k`-frame of eigenvectors with nonzero eigenvalues,
extended to an orthogonal matrix of either determinant. -/
lemma exists_nonsing {n k : ℕ} (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)
    (hr : k ≤ T.rank) (O₀ : On n) :
    ∃ O ∈ connectedComponent O₀, (Qm T (frame hkn O)).det ≠ 0 := by
  classical
  have hcard : k ≤ Fintype.card {i // hT.eigenvalues i ≠ 0} := by
    rwa [← hT.rank_eq_card_non_zero_eigs]
  obtain ⟨ι⟩ : Nonempty (Fin k ↪ {i // hT.eigenvalues i ≠ 0}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ (Fin.castLE hkn i) = (ι i).1 :=
    Equiv.Perm.exists_extending_pair (Fin.castLE hkn) (fun i => (ι i).1) (Fin.castLE_injective hkn)
      (Subtype.val_injective.comp ι.injective)
  set R : Matrix (Fin n) (Fin n) ℝ := (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hR
  set W := R.submatrix id σ with hW
  have hRorth : Rᵀ * R = 1 := by
    have := Unitary.coe_star_mul_self hT.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hWorth : Wᵀ * W = 1 := by
    rw [hW, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hRorth, submatrix_one_equiv]
  have hTW : Wᵀ * T * W = diagonal (hT.eigenvalues ∘ σ) := by
    have hd : Rᵀ * T * R = diagonal hT.eigenvalues := by
      have := hT.conjStarAlgAut_star_eigenvectorUnitary
      simp only [Unitary.conjStarAlgAut_star_apply] at this
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
      simpa [hR, Function.comp_def] using this
    have : Wᵀ * T * W = (Rᵀ * T * R).submatrix σ σ := by
      rw [hW, transpose_submatrix]
      conv_lhs => rw [show T = T.submatrix id id from (submatrix_id_id T).symm]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [this, hd, submatrix_diagonal_equiv]
  have hdetW : ∀ O : On n, ∀ d : Fin n → ℝ, (∀ i, d i * d i = 1) →
      (O : Matrix (Fin n) (Fin n) ℝ) = W * diagonal d → (Qm T (frame hkn O)).det ≠ 0 := by
    intro O d hd hO
    have h1 : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * T * O = diagonal (fun i => d i * hT.eigenvalues (σ i) * d i) := by
      rw [hO, transpose_mul, diagonal_transpose]
      rw [show diagonal d * Wᵀ * T * (W * diagonal d) = diagonal d * (Wᵀ * T * W) * diagonal d by
        simp only [Matrix.mul_assoc], hTW, diagonal_mul_diagonal, diagonal_mul_diagonal]
      rfl
    have h2 : Qm T (frame hkn O) = ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * T * O).submatrix (Fin.castLE hkn)
        (Fin.castLE hkn) := by
      unfold Qm frame
      rw [transpose_submatrix]
      conv_lhs => rw [show T = T.submatrix id id from (submatrix_id_id T).symm]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [h2, h1, submatrix_diagonal _ _ (Fin.castLE_injective hkn), det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hdn : d (Fin.castLE hkn i) ≠ 0 := fun h => by simpa [h] using hd (Fin.castLE hkn i)
    simp only [Function.comp_apply, hσ]
    exact mul_ne_zero (mul_ne_zero hdn (ι i).2) hdn
  have hmemW : ∀ d : Fin n → ℝ, (∀ i, d i * d i = 1) → W * diagonal d ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro d hd
    rw [Matrix.mem_orthogonalGroup_iff']
    show (W * diagonal d)ᵀ * (W * diagonal d) = 1
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWorth, Matrix.one_mul,
      diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hd)
  have hWdet : W.det * W.det = 1 := by
    have := congrArg det hWorth
    rwa [det_mul, det_transpose, det_one] at this
  obtain ⟨d, hd, hdet⟩ : ∃ d : Fin n → ℝ, (∀ i, d i * d i = 1) ∧
      (O₀ : Matrix (Fin n) (Fin n) ℝ).det = (W * diagonal d).det := by
    by_cases heq : (O₀ : Matrix (Fin n) (Fin n) ℝ).det = W.det
    · exact ⟨fun _ => 1, by simp, by rw [det_mul, det_diagonal]; simp [heq]⟩
    have hO0 : (O₀ : Matrix (Fin n) (Fin n) ℝ).det * (O₀ : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      have := congrArg det (On_tmul O₀)
      rwa [det_mul, det_transpose, det_one] at this
    have hneg : (O₀ : Matrix (Fin n) (Fin n) ℝ).det = -W.det :=
      (mul_self_eq_mul_self_iff.1 (hO0.trans hWdet.symm)).resolve_left heq
    have : Nonempty (Fin n) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at heq
      · exact ⟨⟨0, h0⟩⟩
    obtain ⟨i₀⟩ := this
    refine ⟨Function.update (fun _ => 1) i₀ (-1), fun i => ?_, ?_⟩
    · by_cases h : i = i₀ <;> simp [h, Function.update_of_ne]
    · rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp [hneg]
  exact ⟨⟨_, hmemW d hd⟩, mem_component_of_det O₀ _ hdet, hdetW _ d hd rfl⟩

/-- The determinant of the predictor of the first `k` columns, as a polynomial in the entries. -/
noncomputable def detPoly {n k : ℕ} (hkn : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n × Fin n) ℝ :=
  let C : ℝ →+* MvPolynomial (Fin n × Fin n) ℝ := MvPolynomial.C
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  ((X * (sel hkn).map C)ᵀ * T.map C * (X * (sel hkn).map C)).det

lemma eval_detPoly {n k : ℕ} (hkn : k ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) (O : On n) :
    MvPolynomial.eval (fun ij => (O : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) (detPoly hkn T)
      = (Qm T (frame hkn O)).det := by
  rw [detPoly, RingHom.map_det, frame_eq, Qm]
  congr 1
  have hC : ∀ {a b : Type} (M : Matrix a b ℝ), (M.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n × Fin n) ℝ)).map
      (MvPolynomial.eval fun ij : Fin n × Fin n => (O : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) = M := by
    intro a b M; ext i j; simp
  have hX : (Matrix.of fun i j : Fin n => (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℝ)).map
      (MvPolynomial.eval fun ij : Fin n × Fin n => (O : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2)
      = (O : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hC, hX]

/-- **Target 1.** For symmetric `T` of rank at least `k`, the predictor of almost every frame is nonsingular. -/
theorem Q_nonsing_ae {n k : ℕ} (hA : AnalyticZeroNull n) (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) (hr : k ≤ T.rank) : ∀ᵐ Φ ∂frameLaw hkn, (Qm T Φ).det ≠ 0 := by
  refine ae_frameLaw hkn (ae_iff.2 ?_)
  have hcomp : ∀ O₀ : On n, haarO n (connectedComponent O₀ ∩ {O | ¬(Qm T (frame hkn O)).det ≠ 0}) = 0 := by
    intro O₀
    have := hA (detPoly hkn T) O₀ (by
      obtain ⟨O, hO, h⟩ := exists_nonsing hkn hT hr O₀
      exact ⟨O, hO, by rwa [eval_detPoly]⟩)
    simpa only [eval_detPoly, not_not] using this
  obtain ⟨A, B, hcover⟩ : ∃ A B : On n, ∀ O : On n, O ∈ connectedComponent A ∨ O ∈ connectedComponent B := by
    by_cases h : ∃ B : On n, (B : Matrix (Fin n) (Fin n) ℝ).det ≠ 1
    · obtain ⟨B, hB⟩ := h
      refine ⟨1, B, fun O => ?_⟩
      have hsq : ∀ O : On n, (O : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (O : Matrix (Fin n) (Fin n) ℝ).det = -1 :=
        fun O => mul_self_eq_one_iff.1 (by
          have := congrArg det (On_tmul O)
          rwa [det_mul, det_transpose, det_one] at this)
      rcases hsq O with h | h
      · exact Or.inl (mem_component_of_det _ _ (by simp [h]))
      · exact Or.inr (mem_component_of_det _ _ (by rw [h, (hsq B).resolve_left hB]))
    · push Not at h
      exact ⟨1, 1, fun O => Or.inl (mem_component_of_det _ _ (by simp [h O]))⟩
  refine measure_mono_null (fun O hO => ?_) (measure_union_null (hcomp A) (hcomp B))
  rcases hcover O with h | h
  exacts [Or.inl ⟨h, hO⟩, Or.inr ⟨h, hO⟩]

/-! ### Target 2: the linearization at an invariant frame -/

lemma contDiff_entry {E m l : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype l]
    {N : WithTop ℕ∞} {f : E → Matrix m l ℝ} : ContDiff ℝ N f ↔ ∀ i j, ContDiff ℝ N fun x => f x i j := by
  constructor
  · intro h i j; exact contDiff_pi.1 (contDiff_pi.1 h i) j
  · intro h; exact contDiff_pi.2 fun i => contDiff_pi.2 (h i)

section Smooth

variable {E m l p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype l] [Fintype p]
  {N : WithTop ℕ∞}

lemma _root_.ContDiff.matMul {f : E → Matrix m l ℝ} {g : E → Matrix l p ℝ} (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) :
    ContDiff ℝ N fun x => f x * g x := by
  refine contDiff_entry.2 fun i j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun r _ => (contDiff_entry.1 hf i r).mul (contDiff_entry.1 hg r j)

lemma _root_.ContDiff.matTranspose {f : E → Matrix m l ℝ} (hf : ContDiff ℝ N f) : ContDiff ℝ N fun x => (f x)ᵀ :=
  contDiff_entry.2 fun i j => contDiff_entry.1 hf j i

lemma contDiffAt_entry {N : WithTop ℕ∞} {f : E → Matrix m l ℝ} {x : E} :
    ContDiffAt ℝ N f x ↔ ∀ i j, ContDiffAt ℝ N (fun y => f y i j) x := by
  constructor
  · intro h i j; exact contDiffAt_pi.1 (contDiffAt_pi.1 h i) j
  · intro h; exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 (h i)

lemma _root_.ContDiffAt.matMul {f : E → Matrix m l ℝ} {g : E → Matrix l p ℝ} {x : E} (hf : ContDiffAt ℝ N f x)
    (hg : ContDiffAt ℝ N g x) : ContDiffAt ℝ N (fun x => f x * g x) x := by
  refine contDiffAt_entry.2 fun i j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ => (contDiffAt_entry.1 hf i r).mul (contDiffAt_entry.1 hg r j)

end Smooth

lemma contDiff_vf {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) {N : WithTop ℕ∞} :
    ContDiff ℝ N fun Φ : Matrix (Fin n) (Fin k) ℝ => vf T Φ := by
  have hid : ContDiff ℝ N fun Φ : Matrix (Fin n) (Fin k) ℝ => Φ := contDiff_id
  unfold vf Pm Qm
  exact (((contDiff_const.sub (hid.matMul hid.matTranspose)).matMul contDiff_const).matMul hid).matMul
    ((hid.matTranspose.matMul contDiff_const).matMul hid)

/-- A derivative along lines, read from the derivative. -/
lemma hasMatDeriv_line {E m l : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype l]
    {f : E → Matrix m l ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (h : E) :
    HasMatDeriv (fun s : ℝ => f (x + s • h)) (fderiv ℝ f x h) 0 := by
  have := (hf.hasFDerivAt.hasLineDerivAt h)
  intro i j
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 this i) j

lemma fderiv_eq_of_line {E m l : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype l]
    {f : E → Matrix m l ℝ} {x h : E} (hf : DifferentiableAt ℝ f x) {D : Matrix m l ℝ}
    (hD : HasMatDeriv (fun s : ℝ => f (x + s • h)) D 0) : fderiv ℝ f x h = D := by
  ext i j
  exact ((hasMatDeriv_line hf h) i j).unique (hD i j)

lemma hasMatDeriv_affine {m l : Type*} [Fintype m] [Fintype l] (A B : Matrix m l ℝ) (t : ℝ) :
    HasMatDeriv (fun s : ℝ => A + s • B) B t := fun i j => by
  simpa using ((hasDerivAt_id t).mul_const (B i j)).const_add (A i j)

/-- The linearization of `vf T` at an invariant frame `U`, on a direction `v aᵀ` with `v` an eigenvector of `T`
orthogonal to the span. -/
lemma fderiv_vf {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = T) {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) (hTU : T * U = U * Qm T U) {v : Fin n → ℝ} (hv : Uᵀ *ᵥ v = 0) {lam μ : ℝ}
    (hTv : T *ᵥ v = lam • v) {a : Fin k → ℝ} (ha : Qm T U *ᵥ a = μ • a) :
    fderiv ℝ (fun Φ => vf T Φ) U (vecMulVec v a) = (μ * (lam - μ)) • vecMulVec v a := by
  set H := vecMulVec v a with hH
  refine fderiv_eq_of_line ((contDiff_vf T (N := 1)).differentiable one_ne_zero _) ?_
  have hΦ := hasMatDeriv_affine U H 0
  have hP : HasMatDeriv (fun s : ℝ => Pm (U + s • H)) (-(H * Uᵀ + U * Hᵀ)) 0 := by
    have h := hΦ.mul hΦ.transpose
    intro i j
    have := (h i j).const_sub ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    simp only [zero_smul, add_zero] at this
    exact this
  have hQ := (hΦ.transpose.mul (hasMatDeriv_const T 0)).mul hΦ
  have hV := ((hP.mul (hasMatDeriv_const T 0)).mul hΦ).mul hQ
  refine hV.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero]
  have hPTU : Pm U * T * U = 0 := by
    rw [Matrix.mul_assoc, hTU, ← Matrix.mul_assoc, Pm_mul_self hU, Matrix.zero_mul]
  have hHU : Hᵀ * U = 0 := by
    have : vecMul v U = 0 := by rw [← mulVec_transpose]; exact hv
    rw [hH, transpose_vecMulVec, vecMulVec_mul, this]
    ext i j; simp [vecMulVec_apply]
  have hUH : Uᵀ * H = 0 := by
    have := congrArg transpose hHU
    simpa [transpose_mul] using this
  have hPH : Pm U * (T * H) = lam • H := by
    have h1 : T * H = lam • H := by rw [hH, mul_vecMulVec, hTv, smul_vecMulVec]
    have h2 : Pm U * H = H := by
      rw [Pm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUH, Matrix.mul_zero, sub_zero]
    rw [h1, Matrix.mul_smul, h2]
  have hQs : (Qm T U)ᵀ = Qm T U := Qm_transpose hT U
  have hHQ : H * Qm T U = μ • H := by
    have : vecMul a (Qm T U) = μ • a := by rw [← hQs, vecMul_transpose, ha]
    rw [hH, vecMulVec_mul, this, vecMulVec_smul]
  have hd : -(H * Uᵀ + U * Hᵀ) * T * U + Pm U * T * H = lam • H - H * Qm T U := by
    have e1 : (H * Uᵀ + U * Hᵀ) * T * U = H * Qm T U := by
      rw [Matrix.mul_assoc, hTU, Matrix.add_mul, Matrix.mul_assoc H, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
        Matrix.mul_assoc U, ← Matrix.mul_assoc Hᵀ, hHU, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.neg_mul, Matrix.neg_mul, e1, Matrix.mul_assoc (Pm U), hPH, sub_eq_neg_add]
  rw [hPTU, Matrix.zero_mul, add_zero]
  change (-(H * Uᵀ + U * Hᵀ) * T * U + Pm U * T * H) * Qm T U = _
  rw [hd, hHQ, ← sub_smul, Matrix.smul_mul, hHQ, smul_smul, mul_comm]

/-- **Target 2.** At an orthonormal frame `U` with `T U = U diag(m)`, a pair `(i, v)` with `v ≠ 0` orthogonal to the
span, `T v = λ v` and `mᵢ (λ - mᵢ) > 0` gives the eigenvector `v eᵢᵀ` of the linearization of `vf T` at `U`, with
the positive eigenvalue `mᵢ (λ - mᵢ)`. The direction is tangent to the manifold of orthonormal frames. -/
theorem unstable_eigenvalue {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = T) {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) {m : Fin k → ℝ} (hTU : T * U = U * diagonal m) (i : Fin k) {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (hv : Uᵀ *ᵥ v = 0) {lam : ℝ} (hTv : T *ᵥ v = lam • v) (hpos : 0 < m i * (lam - m i)) :
    DifferentiableAt ℝ (fun Φ => vf T Φ) U ∧ vecMulVec v (Pi.single i 1) ≠ 0 ∧
      Uᵀ * vecMulVec v (Pi.single i 1) + (vecMulVec v (Pi.single i 1))ᵀ * U = 0 ∧
      fderiv ℝ (fun Φ => vf T Φ) U (vecMulVec v (Pi.single i 1))
        = (m i * (lam - m i)) • vecMulVec v (Pi.single i 1) ∧ 0 < m i * (lam - m i) := by
  have hQ : Qm T U = diagonal m := by rw [Qm, Matrix.mul_assoc, hTU, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h1 : Uᵀ * vecMulVec v (Pi.single i (1 : ℝ)) = 0 := by
    rw [mul_vecMulVec, hv]; ext a b; simp [vecMulVec_apply]
  refine ⟨(contDiff_vf T (N := 1)).differentiable one_ne_zero _, ?_, ?_, ?_, hpos⟩
  · intro h
    refine hv0 (funext fun a => ?_)
    simpa [vecMulVec_apply] using congrFun (congrFun h a) i
  · have h2 := congrArg transpose h1
    rw [transpose_mul, transpose_transpose, transpose_zero] at h2
    rw [h1, h2, add_zero]
  · refine fderiv_vf hT hU (by rw [hTU, hQ]) hv hTv ?_
    rw [hQ]
    ext a
    rw [mulVec_diagonal]
    by_cases h : a = i
    · subst h; simp
    · simp [h]

/-! ### The classical center-stable theorem -/

/-- A `C¹` parametrization of a relatively open piece of `S ⊆ E`: a `C¹` map `φ` from an open set of `ℝ^d` onto
`S ∩ W`, with `W` open, whose inverse is the restriction of a `C¹` map `ψ` on `W`. -/
structure C1Chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) where
  d : ℕ
  U : Set (Fin d → ℝ)
  W : Set E
  φ : (Fin d → ℝ) → E
  ψ : E → (Fin d → ℝ)
  isOpen_U : IsOpen U
  isOpen_W : IsOpen W
  contDiffOn_φ : ContDiffOn ℝ 1 φ U
  contDiffOn_ψ : ContDiffOn ℝ 1 ψ W
  mapsTo_φ : MapsTo φ U (S ∩ W)
  mapsTo_ψ : MapsTo ψ (S ∩ W) U
  left_inv : ∀ u ∈ U, ψ (φ u) = u
  right_inv : ∀ y ∈ S ∩ W, φ (ψ y) = y

/-- The tangent vector of the chart `c` at `p` with coordinates `w`. -/
noncomputable def C1Chart.tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (c : C1Chart S)
    (p : E) (w : Fin c.d → ℝ) : E := fderiv ℝ c.φ (c.ψ p) w

/-- The center-stable theorem for maps with non-isolated fixed points (Gradient descent only converges to minimizers:
non-isolated critical points and invariant regions, Theorem 2 and its corollary; on manifolds: First-order methods
almost always avoid strict saddle points, Theorem 2): for a `C¹` map `g` of a manifold into itself with everywhere
invertible derivative, the set of starting points whose orbit converges to a fixed point at which `Dg` has an
eigenvalue of modulus larger than `1` has measure zero. It is stated for a compact `C¹` submanifold `S` of a
finite-dimensional space, all of whose points have charts of one and the same dimension `d`, for real eigenvalues;
measure zero means Lebesgue measure zero in every chart. -/
def CenterStableNull : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E),
    IsCompact S → ∀ (d : ℕ), (∀ p ∈ S, ∃ c : C1Chart S, c.d = d ∧ p ∈ c.W) →
    ∀ (g : E → E) (V : Set E), IsOpen V → S ⊆ V → ContDiffOn ℝ 1 g V → MapsTo g S S →
    (∀ p ∈ S, ∀ c : C1Chart S, p ∈ c.W → ∀ w, fderiv ℝ g p (c.tangent p w) = 0 → w = 0) →
    ∀ c : C1Chart S, volume {u ∈ c.U | ∃ p ∈ S, Tendsto (fun m => g^[m] (c.φ u)) atTop (𝓝 p) ∧ g p = p ∧
      ∃ c' : C1Chart S, p ∈ c'.W ∧ ∃ w : Fin c'.d → ℝ, w ≠ 0 ∧ ∃ ν : ℝ, 1 < |ν| ∧
        fderiv ℝ g p (c'.tangent p w) = ν • c'.tangent p w} = 0

/-- The variant of `CenterStableNull` in which the dimension of the charts may differ between the points of `S`.
It is false, see `centerStable_dim_needed`. -/
def CenterStableNullMixed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E),
    IsCompact S → (∀ p ∈ S, ∃ c : C1Chart S, p ∈ c.W) →
    ∀ (g : E → E) (V : Set E), IsOpen V → S ⊆ V → ContDiffOn ℝ 1 g V → MapsTo g S S →
    (∀ p ∈ S, ∀ c : C1Chart S, p ∈ c.W → ∀ w, fderiv ℝ g p (c.tangent p w) = 0 → w = 0) →
    ∀ c : C1Chart S, volume {u ∈ c.U | ∃ p ∈ S, Tendsto (fun m => g^[m] (c.φ u)) atTop (𝓝 p) ∧ g p = p ∧
      ∃ c' : C1Chart S, p ∈ c'.W ∧ ∃ w : Fin c'.d → ℝ, w ≠ 0 ∧ ∃ ν : ℝ, 1 < |ν| ∧
        fderiv ℝ g p (c'.tangent p w) = ν • c'.tangent p w} = 0

/-! ### Charts of the manifold of orthonormal frames -/

/-- The manifold of orthonormal `k`-frames. -/
def stiefelSet (n k : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) := {Φ | Φᵀ * Φ = 1}

lemma norm_le_one_of_orth {n k : ℕ} {Φ : Matrix (Fin n) (Fin k) ℝ} (h : Φ ∈ stiefelSet n k) : ‖Φ‖ ≤ 1 := by
  refine (norm_le_iff zero_le_one).2 fun i j => ?_
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, one_apply_eq] at h1
  have h2 := Finset.single_le_sum (f := fun r => Φᵀ j r * Φ r j) (fun r _ => mul_self_nonneg (Φ r j))
    (Finset.mem_univ i)
  rw [h1] at h2
  rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
  exact h2

lemma isCompact_stiefel (n k : ℕ) : IsCompact (stiefelSet n k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun Φ hΦ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_one_of_orth hΦ

section Inv

variable {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [DecidableEq m] {N : WithTop ℕ∞}

lemma contDiff_det {f : E → Matrix m m ℝ} (hf : ContDiff ℝ N f) : ContDiff ℝ N fun x => (f x).det := by
  simp only [det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => contDiff_entry.1 hf (σ i) i).const_smul _

lemma contDiffAt_matInv {f : E → Matrix m m ℝ} (hf : ContDiff ℝ N f) {x : E} (h : (f x).det ≠ 0) :
    ContDiffAt ℝ N (fun y => (f y)⁻¹) x := by
  have hadj : ContDiff ℝ N fun y => (f y).adjugate := by
    refine contDiff_entry.2 fun i j => ?_
    simp only [adjugate_apply]
    refine contDiff_det (contDiff_entry.2 fun a b => ?_)
    simp only [updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_entry.1 hf a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact ((contDiff_det hf).contDiffAt.inv h).smul hadj.contDiffAt

end Inv

section Cayley

variable {n : ℕ}

/-- The Cayley transform `(1 - A)⁻¹ (1 + A)`. -/
noncomputable def cay (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (1 - A)⁻¹ * (1 + A)

lemma det_one_sub_skew {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : (1 - A).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hx
  have h1 : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : x ⬝ᵥ x = x ⬝ᵥ (A *ᵥ x) := by rw [← hx]
  exact hx0 (dotProduct_self_eq_zero.1 (by linarith))

lemma inv_mul_skew {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : (1 - A)⁻¹ * (1 - A) = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_one_sub_skew hA))

lemma mul_inv_skew {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : (1 - A) * (1 - A)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_one_sub_skew hA))

lemma cay_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : cay A = (2 : ℝ) • (1 - A)⁻¹ - 1 := by
  have h : 1 + A = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - A) := by
    rw [two_smul]; abel
  rw [cay, h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, inv_mul_skew hA]

/-- `(1 + A) (1 - A)⁻¹ = cay A`. -/
lemma one_add_mul_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : (1 + A) * (1 - A)⁻¹ = cay A := by
  have h : 1 + A = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - A) := by
    rw [two_smul]; abel
  rw [cay_eq hA, h, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, mul_inv_skew hA]

lemma cay_mem {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) : cay A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  show (cay A)ᵀ * cay A = 1
  have h1 : (1 - A)ᵀ = 1 + A := by rw [transpose_sub, transpose_one, hA, sub_neg_eq_add]
  have h2 : (1 + A)ᵀ = 1 - A := by rw [transpose_add, transpose_one, hA, ← sub_eq_add_neg]
  have ht : (cay A)ᵀ = (1 - A) * (1 + A)⁻¹ := by
    rw [cay, transpose_mul, transpose_nonsing_inv, h1, h2]
  have hd : (1 + A).det ≠ 0 := by
    rw [← h1, det_transpose]; exact det_one_sub_skew hA
  have hc : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by noncomm_ring
  have hi : (1 + A)⁻¹ * (1 - A)⁻¹ = (1 - A)⁻¹ * (1 + A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hc]
  rw [ht, cay, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + A)⁻¹, hi, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_skew hA, Matrix.one_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)]

lemma cay_mul_orth {k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) {p : Matrix (Fin n) (Fin k) ℝ}
    (hp : p ∈ stiefelSet n k) : cay A * p ∈ stiefelSet n k := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (cay_mem hA)
  change (cay A)ᵀ * cay A = 1 at h
  show (cay A * p)ᵀ * (cay A * p) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (cay A), h, Matrix.one_mul]
  exact hp

end Cayley

section Chart

variable {n k : ℕ}

/-- The tangent space `{X : pᵀ X + Xᵀ p = 0}` of the manifold of orthonormal frames at `p`. -/
def tang (p : Matrix (Fin n) (Fin k) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin k) ℝ) where
  carrier := {X | pᵀ * X + Xᵀ * p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_setOf_eq] at ha hb ⊢
    rw [Matrix.mul_add, transpose_add, Matrix.add_mul, add_add_add_comm, ha, hb, add_zero]
  smul_mem' := by
    intro c a ha
    simp only [mem_setOf_eq] at ha ⊢
    rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, ← smul_add, ha, smul_zero]

/-- The dimension of the tangent space does not depend on the frame: `tang p` is the kernel of
`X ↦ pᵀ X + Xᵀ p`, whose range is the space of symmetric matrices for every orthonormal frame `p`. -/
lemma finrank_tang_eq {p q : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (hq : q ∈ stiefelSet n k) :
    Module.finrank ℝ (tang p) = Module.finrank ℝ (tang q) := by
  let L : Matrix (Fin n) (Fin k) ℝ → (Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ) := fun r =>
    { toFun := fun X => rᵀ * X + Xᵀ * r
      map_add' := fun a b => by
        simp only [Matrix.mul_add, transpose_add, Matrix.add_mul]; abel
      map_smul' := fun c a => by
        simp only [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hker : ∀ r, LinearMap.ker (L r) = tang r := fun r => rfl
  have hrange : ∀ r s : Matrix (Fin n) (Fin k) ℝ, s ∈ stiefelSet n k →
      LinearMap.range (L r) ≤ LinearMap.range (L s) := by
    rintro r s hs _ ⟨X, rfl⟩
    refine ⟨(2 : ℝ)⁻¹ • (s * L r X), ?_⟩
    have hs' : sᵀ * s = 1 := hs
    have hsym : (L r X)ᵀ = L r X := by
      change (rᵀ * X + Xᵀ * r)ᵀ = rᵀ * X + Xᵀ * r
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]
    change sᵀ * ((2 : ℝ)⁻¹ • (s * L r X)) + ((2 : ℝ)⁻¹ • (s * L r X))ᵀ * s = L r X
    rw [transpose_smul, transpose_mul, hsym, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (L r X), hs', Matrix.one_mul, Matrix.mul_one, ← add_smul]
    norm_num
  have h1 := LinearMap.finrank_range_add_finrank_ker (L p)
  have h2 := LinearMap.finrank_range_add_finrank_ker (L q)
  rw [le_antisymm (hrange p q hq) (hrange q p hp), hker] at h1
  rw [hker] at h2
  omega

/-- The skew matrix that moves `p` in the direction `X`. -/
def Aof (p X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ := X * pᵀ - p * Xᵀ - p * (pᵀ * X) * pᵀ

lemma Aof_skew {p X : Matrix (Fin n) (Fin k) ℝ} (hX : X ∈ tang p) : (Aof p X)ᵀ = -Aof p X := by
  have h : Xᵀ * p = -(pᵀ * X) := eq_neg_of_add_eq_zero_right hX
  simp only [Aof, transpose_sub, transpose_mul, transpose_transpose, h, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc]
  abel

lemma Aof_mul {p X : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (hX : X ∈ tang p) : Aof p X * p = X := by
  have h : Xᵀ * p = -(pᵀ * X) := eq_neg_of_add_eq_zero_right hX
  have hp' : pᵀ * p = 1 := hp
  simp only [Aof, Matrix.sub_mul, Matrix.mul_assoc, hp', Matrix.mul_one, h, Matrix.mul_neg]
  abel

noncomputable def tangEquiv (p : Matrix (Fin n) (Fin k) ℝ) :
    tang p ≃L[ℝ] (Fin (Module.finrank ℝ (tang p)) → ℝ) :=
  (Module.finBasis ℝ (tang p)).equivFun.toContinuousLinearEquiv

noncomputable def tangProj (p : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ →L[ℝ] tang p :=
  LinearMap.toContinuousLinearMap (Classical.choose
    (LinearMap.exists_leftInverse_of_injective (tang p).subtype (Submodule.ker_subtype _)))

lemma tangProj_coe (p : Matrix (Fin n) (Fin k) ℝ) (X : tang p) : tangProj p X = X := by
  have := Classical.choose_spec
    (LinearMap.exists_leftInverse_of_injective (tang p).subtype (Submodule.ker_subtype _))
  exact LinearMap.congr_fun this X

/-- The inverse of the Cayley parametrization at `p`. -/
noncomputable def psi0 (p Y : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  p * (((pᵀ * Y + 1)⁻¹)ᵀ * (pᵀ * Y - (pᵀ * Y)ᵀ) * (pᵀ * Y + 1)⁻¹) + (Y - p * (pᵀ * Y)) * (pᵀ * Y + 1)⁻¹

lemma psi0_parts {p : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (Y : Matrix (Fin n) (Fin k) ℝ) :
    pᵀ * psi0 p Y = ((pᵀ * Y + 1)⁻¹)ᵀ * (pᵀ * Y - (pᵀ * Y)ᵀ) * (pᵀ * Y + 1)⁻¹ := by
  have hp' : pᵀ * p = 1 := hp
  have h0 : pᵀ * (Y - p * (pᵀ * Y)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc pᵀ p, hp', Matrix.one_mul, sub_self]
  rw [psi0, Matrix.mul_add, ← Matrix.mul_assoc pᵀ p, hp', Matrix.one_mul, ← Matrix.mul_assoc pᵀ (Y - _), h0,
    Matrix.zero_mul, add_zero]

lemma psi0_mem {p : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (Y : Matrix (Fin n) (Fin k) ℝ) :
    psi0 p Y ∈ tang p := by
  show pᵀ * psi0 p Y + (psi0 p Y)ᵀ * p = 0
  have h : (psi0 p Y)ᵀ * p = (pᵀ * psi0 p Y)ᵀ := by rw [transpose_mul, transpose_transpose]
  rw [h, psi0_parts hp]
  simp only [transpose_mul, transpose_sub, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The algebra of the inversion: with `N = pᵀ Y`, `M = N + 1`, `Z = (Y - p N) M⁻¹` and `Y` orthonormal. -/
lemma psi0_key {p Y : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (hY : Y ∈ stiefelSet n k) :
    ((Y - p * (pᵀ * Y)) * (pᵀ * Y + 1)⁻¹)ᵀ * Y = ((pᵀ * Y + 1)⁻¹)ᵀ * (1 - (pᵀ * Y)ᵀ * (pᵀ * Y)) := by
  have hY' : Yᵀ * Y = 1 := hY
  rw [transpose_mul, Matrix.mul_assoc, transpose_sub, Matrix.sub_mul, hY', transpose_mul, Matrix.mul_assoc]

lemma psi0_apply {p Y : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (hY : Y ∈ stiefelSet n k)
    (hM : (pᵀ * Y + 1).det ≠ 0) : Aof p (psi0 p Y) * (Y + p) = Y - p := by
  have hp' : pᵀ * p = 1 := hp
  set N := pᵀ * Y with hN
  set M := N + 1 with hMdef
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have h1 : M⁻¹ * M = 1 := nonsing_inv_mul _ hMu
  have h2 : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hMu, transpose_one]
  set K := (M⁻¹)ᵀ * (N - Nᵀ) * M⁻¹ with hK
  set Z := (Y - p * N) * M⁻¹ with hZ
  set X := psi0 p Y with hX
  have hXKZ : X = p * K + Z := rfl
  have hpX : pᵀ * X = K := psi0_parts hp Y
  have hsum : pᵀ * (Y + p) = M := by rw [Matrix.mul_add, hp']
  have hZM : Z * M = Y - p * N := by rw [hZ, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hZp : Zᵀ * p = 0 := by
    have : pᵀ * (Y - p * N) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hp', Matrix.one_mul, sub_self]
    have h3 : pᵀ * Z = 0 := by rw [hZ, ← Matrix.mul_assoc, this, Matrix.zero_mul]
    simpa [transpose_mul] using congrArg transpose h3
  have hKt : Kᵀ = -K := by
    rw [hK]
    simp only [transpose_mul, transpose_sub, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hZY : Zᵀ * Y = (M⁻¹)ᵀ * (1 - Nᵀ * N) := psi0_key hp hY
  have hKM : K * M = (M⁻¹)ᵀ * (N - Nᵀ) := by rw [hK, Matrix.mul_assoc _ M⁻¹, h1, Matrix.mul_one]
  have hXt : Xᵀ * (Y + p) = 1 - N := by
    have hKp : (p * K)ᵀ * (Y + p) = -(K * M) := by
      rw [transpose_mul, Matrix.mul_assoc, hsum, hKt, Matrix.neg_mul]
    have hfac : (M⁻¹)ᵀ * (1 - Nᵀ * N) - (M⁻¹)ᵀ * (N - Nᵀ) = (M⁻¹)ᵀ * (Mᵀ * (1 - N)) := by
      rw [← Matrix.mul_sub]
      congr 1
      rw [hMdef, transpose_add, transpose_one]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hXKZ, transpose_add, Matrix.add_mul, hKp, Matrix.mul_add Zᵀ, hZp, add_zero, hZY, hKM, neg_add_eq_sub,
      hfac, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hA : Aof p X * (Y + p) = X * M - p * (Xᵀ * (Y + p)) - p * (K * M) := by
    simp only [Aof, Matrix.sub_mul, Matrix.mul_assoc, hpX, hsum]
  rw [hA, hXt, hXKZ, Matrix.add_mul, hZM, Matrix.mul_assoc p K M]
  simp only [Matrix.mul_sub, Matrix.mul_one]
  abel

lemma psi0_unique {p Y X : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) (hY : Y ∈ stiefelSet n k)
    (hX : X ∈ tang p) (hM : (pᵀ * Y + 1).det ≠ 0) (he : Aof p X * (Y + p) = Y - p) : psi0 p Y = X := by
  have hp' : pᵀ * p = 1 := hp
  set N := pᵀ * Y with hN
  set M := N + 1 with hMdef
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hMu
  have h2 : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  set K := pᵀ * X with hK
  set Z := X - p * K with hZ
  have hXp : Xᵀ * p = -K := eq_neg_of_add_eq_zero_right hX
  have hKt : Kᵀ = -K := by rw [hK, transpose_mul, transpose_transpose, hXp]
  have hsum : pᵀ * (Y + p) = M := by rw [Matrix.mul_add, hp']
  have hpZ : pᵀ * Z = 0 := by rw [hZ, Matrix.mul_sub, ← Matrix.mul_assoc pᵀ p, hp', Matrix.one_mul, sub_self]
  have hZp : Zᵀ * p = 0 := by simpa [transpose_mul] using congrArg transpose hpZ
  have hA : Aof p X * (Y + p) = Z * M - p * (Xᵀ * (Y + p)) := by
    have : Aof p X * (Y + p) = X * M - p * (Xᵀ * (Y + p)) - p * (K * M) := by
      simp only [Aof, Matrix.sub_mul, Matrix.mul_assoc, ← hK, hsum]
    rw [this, hZ, Matrix.sub_mul X, Matrix.mul_assoc p K M]
    abel
  rw [hA] at he
  have hXt : Xᵀ * (Y + p) = 1 - N := by
    have := congrArg (fun W => pᵀ * W) he
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc pᵀ Z, hpZ, Matrix.zero_mul, ← Matrix.mul_assoc pᵀ p, hp',
      Matrix.one_mul, zero_sub, ← hN] at this
    rw [← neg_sub, ← this, neg_neg]
  have hZM : Z * M = Y - p * N := by
    rw [hXt] at he
    have := eq_add_of_sub_eq he
    rw [this, Matrix.mul_sub, Matrix.mul_one]; abel
  have hZe : Z = (Y - p * N) * M⁻¹ := by rw [← hZM, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hXsum : X = p * K + Z := by rw [hZ]; abel
  have hZY : Zᵀ * Y = (M⁻¹)ᵀ * (1 - Nᵀ * N) := by rw [hZe]; exact psi0_key hp hY
  have hKM : K * M = N - 1 + Zᵀ * Y := by
    have h3 : Xᵀ * (Y + p) = -(K * M) + Zᵀ * Y := by
      have hKp : (p * K)ᵀ * (Y + p) = -(K * M) := by
        rw [transpose_mul, Matrix.mul_assoc, hsum, hKt, Matrix.neg_mul]
      conv_lhs => rw [hXsum]
      rw [transpose_add, Matrix.add_mul, hKp, Matrix.mul_add Zᵀ, hZp, add_zero]
    have h4 : 1 - N = -(K * M) + Zᵀ * Y := hXt.symm.trans h3
    have h5 : K * M = Zᵀ * Y - (1 - N) := by rw [h4]; abel
    rw [h5]; abel
  have hMKM : Mᵀ * (K * M) = N - Nᵀ := by
    have h3 : Mᵀ * (M⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hMu, transpose_one]
    rw [hKM, hZY, Matrix.mul_add, ← Matrix.mul_assoc Mᵀ, h3, Matrix.one_mul, hMdef, transpose_add, transpose_one]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hKe : (M⁻¹)ᵀ * (N - Nᵀ) * M⁻¹ = K := by
    rw [← hMKM, ← Matrix.mul_assoc (M⁻¹)ᵀ, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  show p * ((M⁻¹)ᵀ * (N - Nᵀ) * M⁻¹) + (Y - p * N) * M⁻¹ = X
  rw [hKe, ← hZe, ← hXsum]

lemma det_M_cay {p : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) : (pᵀ * (cay A * p) + 1).det ≠ 0 := by
  have hp' : pᵀ * p = 1 := hp
  have e : pᵀ * (cay A * p) + 1 = (2 : ℝ) • (pᵀ * ((1 - A)⁻¹ * p)) := by
    rw [cay_eq hA, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hp', sub_add_cancel, Matrix.smul_mul,
      Matrix.mul_smul]
  rw [e, det_smul]
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) fun h => ?_
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  set w := (1 - A)⁻¹ *ᵥ (p *ᵥ x) with hw
  have h1 : (1 - A) *ᵥ w = p *ᵥ x := by rw [hw, mulVec_mulVec, mul_inv_skew hA, one_mulVec]
  have h2 : (p *ᵥ x) ⬝ᵥ w = 0 := by
    have : pᵀ *ᵥ w = 0 := by rw [hw, mulVec_mulVec, mulVec_mulVec]; simpa [Matrix.mul_assoc] using hx
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, this, zero_dotProduct]
  have h3 : w ⬝ᵥ (A *ᵥ w) = -(w ⬝ᵥ (A *ᵥ w)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [← h1, sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_comm (A *ᵥ w)] at h2
  have hw0 : w = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have h4 : p *ᵥ x = 0 := by rw [← h1, hw0, mulVec_zero]
  have h5 := congrArg (fun z => pᵀ *ᵥ z) h4
  simp only [mulVec_mulVec, hp', one_mulVec, mulVec_zero] at h5
  exact hx0 h5

lemma contDiff_Aof (p : Matrix (Fin n) (Fin k) ℝ) {N : WithTop ℕ∞} : ContDiff ℝ N fun X => Aof p X := by
  have hid : ContDiff ℝ N fun X : Matrix (Fin n) (Fin k) ℝ => X := contDiff_id
  unfold Aof
  exact ((hid.matMul contDiff_const).sub (contDiff_const.matMul hid.matTranspose)).sub
    ((contDiff_const.matMul (contDiff_const.matMul hid)).matMul contDiff_const)

/-- The Cayley chart of the manifold of orthonormal frames at `p`. -/
noncomputable def cayChart (p : Matrix (Fin n) (Fin k) ℝ) (hp : p ∈ stiefelSet n k) : C1Chart (stiefelSet n k) where
  d := Module.finrank ℝ (tang p)
  U := univ
  W := {Y : Matrix (Fin n) (Fin k) ℝ | Matrix.det (pᵀ * Y + 1) ≠ (0 : ℝ)}
  φ u := cay (Aof p ((tangEquiv p).symm u : Matrix (Fin n) (Fin k) ℝ)) * p
  ψ Y := tangEquiv p (tangProj p (psi0 p Y))
  isOpen_U := isOpen_univ
  isOpen_W := isOpen_ne.preimage ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  contDiffOn_φ := by
    refine ContDiff.contDiffOn (contDiff_iff_contDiffAt.2 fun u => ?_)
    have hA : ContDiff ℝ 1 fun u => Aof p ((tangEquiv p).symm u : Matrix (Fin n) (Fin k) ℝ) :=
      (contDiff_Aof p).comp ((tang p).subtypeL.contDiff.comp (tangEquiv p).symm.contDiff)
    have h1 := contDiffAt_matInv (contDiff_const.sub hA) (x := u)
      (det_one_sub_skew (Aof_skew ((tangEquiv p).symm u).2))
    exact (h1.matMul (contDiff_const.add hA).contDiffAt).matMul contDiffAt_const
  contDiffOn_ψ := by
    intro Y hY
    refine ContDiffAt.contDiffWithinAt ?_
    have hM : ContDiff ℝ 1 fun Y : Matrix (Fin n) (Fin k) ℝ => pᵀ * Y := contDiff_const.matMul contDiff_id
    have hi := contDiffAt_matInv (hM.add contDiff_const) (x := Y) hY
    have h0 : ContDiffAt ℝ 1 (fun Y => psi0 p Y) Y := by
      have hMt := hM.matTranspose
      have hit : ContDiffAt ℝ 1 (fun Y : Matrix (Fin n) (Fin k) ℝ => ((pᵀ * Y + 1)⁻¹)ᵀ) Y :=
        contDiffAt_entry.2 fun i j => contDiffAt_entry.1 hi j i
      exact (contDiffAt_const.matMul ((hit.matMul (hM.sub hMt).contDiffAt).matMul hi)).add
        (((contDiff_id.sub (contDiff_const.matMul hM)).contDiffAt).matMul hi)
    exact ((tangEquiv p).contDiff.comp (tangProj p).contDiff).contDiffAt.comp Y h0
  mapsTo_φ u _ :=
    have hA := Aof_skew ((tangEquiv p).symm u).2
    ⟨cay_mul_orth hA hp, det_M_cay hp hA⟩
  mapsTo_ψ _ _ := mem_univ _
  left_inv u _ := by
    set X := (tangEquiv p).symm u with hX
    have hA := Aof_skew X.2
    set Y := cay (Aof p X) * p with hY
    have h1 : (1 - Aof p X) * Y = (1 + Aof p X) * p := by
      rw [hY, cay, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Aof p X), mul_inv_skew hA, Matrix.one_mul]
    have he : Aof p X * (Y + p) = Y - p := by
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h1
      rw [Matrix.mul_add]
      conv_rhs => rw [h1]
      abel
    rw [psi0_unique hp (cay_mul_orth hA hp) X.2 (det_M_cay hp hA) he, tangProj_coe, hX,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv Y hY := by
    have h0 := psi0_mem hp Y
    have e : ((tangEquiv p).symm (tangEquiv p (tangProj p (psi0 p Y))) : Matrix (Fin n) (Fin k) ℝ) = psi0 p Y := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val (tangProj_coe p ⟨_, h0⟩)
    have he := psi0_apply hp hY.1 hY.2
    rw [e]
    have h1 : (1 + Aof p (psi0 p Y)) * p = (1 - Aof p (psi0 p Y)) * Y := by
      rw [Matrix.mul_add] at he
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, eq_sub_iff_add_eq]
      refine Eq.trans ?_ (eq_sub_iff_add_eq.1 he)
      abel
    rw [cay, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, inv_mul_skew (Aof_skew h0), Matrix.one_mul]

lemma mem_cayChart_W {p : Matrix (Fin n) (Fin k) ℝ} (hp : p ∈ stiefelSet n k) : p ∈ (cayChart p hp).W := by
  show (pᵀ * p + 1).det ≠ 0
  rw [show pᵀ * p = 1 from hp, ← two_smul ℝ, det_smul, det_one, mul_one]
  exact pow_ne_zero _ two_ne_zero

end Chart

/-! ### Preimages of null sets under submersions -/

lemma null_preimage_submersion {K V : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [ν.IsAddHaarMeasure] {F : K → V} {D : Set K} (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hsur : ∀ x ∈ D, Function.Surjective (fderiv ℝ F x)) {N : Set V} (hN : ν N = 0) :
    μ (D ∩ F ⁻¹' N) = 0 := by
  refine measure_null_of_locally_null _ fun a ha => ?_
  have haD : a ∈ D := ha.1
  have hFa : ContDiffAt ℝ 1 F a := hF.contDiffAt (hD.mem_nhds haD)
  set F' := fderiv ℝ F a with hF'
  set W := LinearMap.ker (F' : K →ₗ[ℝ] V) with hW
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype _)
  set π : K →L[ℝ] W := LinearMap.toContinuousLinearMap π₀ with hπ
  have hπW : ∀ w : W, π w = w := fun w => LinearMap.congr_fun hπ₀ w
  set Φ : K → V × W := fun x => (F x, π x) with hΦ
  have hΦa : ContDiffAt ℝ 1 Φ a := hFa.prodMk π.contDiff.contDiffAt
  set D' : K →L[ℝ] V × W := F'.prod π with hD'
  have hinj : Function.Injective D' := by
    refine (injective_iff_map_eq_zero D').2 fun x hx => ?_
    rw [hD', ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hx
    have hxW : x ∈ W := hx.1
    have := hπW ⟨x, hxW⟩
    rw [hx.2] at this
    exact congrArg Subtype.val this.symm
  have hdim : Module.finrank ℝ K = Module.finrank ℝ (V × W) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (F' : K →ₗ[ℝ] V)
    rw [LinearMap.range_eq_top.2 (hsur a haD), finrank_top] at h1
    rw [Module.finrank_prod, ← h1]
  set e : K ≃L[ℝ] V × W :=
    (LinearEquiv.ofInjectiveOfFinrankEq (D' : K →ₗ[ℝ] V × W) hinj hdim).toContinuousLinearEquiv with he
  have heD : (e : K →L[ℝ] V × W) = D' := ContinuousLinearMap.ext fun x => rfl
  have hfd : HasFDerivAt Φ (e : K →L[ℝ] V × W) a := by
    rw [heD]; exact (hFa.differentiableAt one_ne_zero).hasFDerivAt.prodMk π.hasFDerivAt
  set h := hΦa.toOpenPartialHomeomorph Φ hfd one_ne_zero with hh
  have hcoe : (h : K → V × W) = Φ := hΦa.toOpenPartialHomeomorph_coe hfd one_ne_zero
  have hasrc : a ∈ h.source := hΦa.mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hsymm : ContDiffAt ℝ 1 h.symm (Φ a) := hΦa.to_localInverse hfd one_ne_zero
  obtain ⟨T, hTsub, hTo, hTa⟩ := mem_nhds_iff.1 (hsymm.eventually (by simp))
  have hΦc : ContinuousAt Φ a := hΦa.continuousAt
  set u := D ∩ h.source ∩ Φ ⁻¹' T with hu
  have hunhds : u ∈ 𝓝 a := inter_mem (inter_mem (hD.mem_nhds haD) (h.open_source.mem_nhds hasrc))
    (hΦc.preimage_mem_nhds (hTo.mem_nhds hTa))
  refine ⟨(D ∩ F ⁻¹' N) ∩ u, inter_mem_nhdsWithin _ hunhds, ?_⟩
  set Z : Set (V × W) := T ∩ N ×ˢ univ with hZ
  have hsub : (D ∩ F ⁻¹' N) ∩ u ⊆ h.symm '' Z := by
    rintro x ⟨⟨-, hxN⟩, ⟨-, hxs⟩, hxT⟩
    refine ⟨Φ x, ⟨hxT, hxN, mem_univ _⟩, ?_⟩
    rw [← hcoe]; exact h.left_inv hxs
  refine measure_mono_null hsub ?_
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  set L := e.symm with hL
  have himg : h.symm '' Z = (fun y => h.symm (L.symm y)) '' (L '' Z) := by
    rw [image_image]; simp
  rw [himg]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ ?_ ?_
  · rintro y ⟨z, hz, rfl⟩
    have hzT : ContDiffAt ℝ 1 h.symm z := hTsub hz.1
    have : DifferentiableAt ℝ h.symm (L.symm (L z)) := by
      rw [L.symm_apply_apply]; exact hzT.differentiableAt one_ne_zero
    exact (this.comp (L z) L.symm.differentiableAt).differentiableWithinAt
  · have hZ0 : (ν.prod (Measure.addHaar : Measure W)) (N ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, hN, zero_mul]
    have hac : Measure.map L.symm μ ≪ ν.prod (Measure.addHaar : Measure W) := by
      have : (Measure.map L.symm μ).IsAddHaarMeasure := L.symm.isAddHaarMeasure_map μ
      exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
    have h1 := hac hZ0
    have h2 : Measure.map L.symm μ (N ×ˢ univ) = μ (L.symm ⁻¹' (N ×ˢ univ)) :=
      L.symm.toHomeomorph.toMeasurableEquiv.map_apply _
    rw [h2] at h1
    refine measure_mono_null ?_ h1
    rintro y ⟨z, hz, rfl⟩
    simpa using hz.2

/-! ### Chart-null sets of frames are null for the law of a random frame -/

section AbsCont

variable {n k : ℕ}

/-- The space of skew matrices. -/
def skewSp (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_setOf_eq] at ha hb ⊢
    rw [transpose_add, ha, hb, neg_add]
  smul_mem' := by
    intro c a ha
    simp only [mem_setOf_eq] at ha ⊢
    rw [transpose_smul, ha, smul_neg]

noncomputable def skewEquiv (n : ℕ) : skewSp n ≃L[ℝ] (Fin (Module.finrank ℝ (skewSp n)) → ℝ) :=
  (Module.finBasis ℝ (skewSp n)).equivFun.toContinuousLinearEquiv

noncomputable def skewM (u : Fin (Module.finrank ℝ (skewSp n)) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((skewEquiv n).symm u : Matrix (Fin n) (Fin n) ℝ)

lemma skewM_skew (u : Fin (Module.finrank ℝ (skewSp n)) → ℝ) : (skewM u)ᵀ = -skewM u := ((skewEquiv n).symm u).2

lemma contDiff_skewM {N : WithTop ℕ∞} : ContDiff ℝ N (skewM (n := n)) :=
  (skewSp n).subtypeL.contDiff.comp (skewEquiv n).symm.contDiff

lemma contDiff_cay_skew : ContDiff ℝ 1 fun u => cay (skewM (n := n) u) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  have h1 := contDiffAt_matInv (contDiff_const.sub (contDiff_skewM (n := n) (N := 1))) (x := u)
    (det_one_sub_skew (skewM_skew u))
  exact h1.matMul (contDiff_const.add contDiff_skewM).contDiffAt

/-- The derivative of `u ↦ cay(A(u)) q` reaches every `2 K r` with `K` skew and `r = cay(A(u)) q`. -/
lemma fderiv_cay_mul (u : Fin (Module.finrank ℝ (skewSp n)) → ℝ) (q : Matrix (Fin n) (Fin k) ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    ∃ h, fderiv ℝ (fun u => cay (skewM u) * q) u h = (2 : ℝ) • (K * (cay (skewM u) * q)) := by
  set A := skewM u with hA
  have hAs : Aᵀ = -A := skewM_skew u
  set H := (1 - A) * K * (1 + A) with hH
  have h1 : (1 - A)ᵀ = 1 + A := by rw [transpose_sub, transpose_one, hAs, sub_neg_eq_add]
  have h2 : (1 + A)ᵀ = 1 - A := by rw [transpose_add, transpose_one, hAs, ← sub_eq_add_neg]
  have hHs : H ∈ skewSp n := by
    show Hᵀ = -H
    rw [hH, transpose_mul, transpose_mul, h1, h2, hK]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  set h := skewEquiv n ⟨H, hHs⟩ with hh
  have hsh : skewM h = H := by
    unfold skewM; rw [hh, ContinuousLinearEquiv.symm_apply_apply]
  have hline : ∀ s : ℝ, skewM (u + s • h) = A + s • H := fun s => by
    have : skewM (u + s • h) = skewM u + s • skewM h := by
      unfold skewM; rw [map_add, map_smul]; rfl
    rw [this, hsh]
  refine ⟨h, ?_⟩
  set B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (1 - skewM (u + s • h))⁻¹ with hB
  have hBd : DifferentiableAt ℝ (fun v => (1 - skewM (n := n) v)⁻¹) u :=
    (contDiffAt_matInv (contDiff_const.sub (contDiff_skewM (n := n) (N := 1))) (x := u)
      (det_one_sub_skew (skewM_skew u))).differentiableAt one_ne_zero
  have hB' := hasMatDeriv_line hBd h
  set B' := fderiv ℝ (fun v => (1 - skewM (n := n) v)⁻¹) u h with hB'def
  have hB0 : B 0 = (1 - A)⁻¹ := by simp [hB, hA]
  have hM : HasMatDeriv (fun s : ℝ => 1 - skewM (n := n) (u + s • h)) (-H) 0 := by
    intro i j
    have := (hasMatDeriv_affine A H 0 i j).const_sub ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    simpa only [hline, Matrix.sub_apply, Matrix.neg_apply] using this
  have hprod := hM.mul hB'
  have hone : (fun s : ℝ => (1 - skewM (n := n) (u + s • h)) * (1 - skewM (n := n) (u + s • h))⁻¹) = fun _ => 1 :=
    funext fun s => mul_inv_skew (skewM_skew _)
  rw [hone] at hprod
  have h0 : -H * (1 - A)⁻¹ + (1 - A) * B' = 0 := by
    have : -H * (1 - skewM (n := n) (u + (0 : ℝ) • h))⁻¹ + (1 - skewM (n := n) (u + (0 : ℝ) • h)) * B' = 0 := by
      ext i j
      exact (hprod i j).unique (hasDerivAt_const _ _)
    simpa [hA] using this
  have hBv : B' = (1 - A)⁻¹ * H * (1 - A)⁻¹ := by
    have h3 : (1 - A) * B' = H * (1 - A)⁻¹ := by
      rw [Matrix.neg_mul, neg_add_eq_zero] at h0; exact h0.symm
    calc B' = ((1 - A)⁻¹ * (1 - A)) * B' := by rw [inv_mul_skew hAs, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc (1 - A)⁻¹, h3, ← Matrix.mul_assoc]
  refine fderiv_eq_of_line ((contDiff_cay_skew.matMul contDiff_const).differentiable one_ne_zero _) ?_
  have hcay : (fun s : ℝ => cay (skewM (n := n) (u + s • h)) * q) = fun s => ((2 : ℝ) • B s - 1) * q :=
    funext fun s => by rw [cay_eq (skewM_skew _)]
  rw [hcay]
  have h2B : HasMatDeriv (fun s : ℝ => (2 : ℝ) • B s - 1) ((2 : ℝ) • B') 0 := fun i j =>
    ((hB' i j).const_mul 2).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  refine (h2B.mul (hasMatDeriv_const q 0)).congr_deriv ?_
  have e1 : B' = K * (cay A) := by
    rw [hBv, ← one_add_mul_inv hAs, hH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - A)⁻¹ (1 - A), inv_mul_skew hAs, Matrix.one_mul]
  rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, e1, Matrix.mul_assoc]

/-- A set of frames that is Lebesgue null in the coordinates of a Cayley chart is null for the law of a random
frame. -/
lemma chart_null (hkn : k ≤ n) (c : C1Chart (stiefelSet n k)) {M : Set (Fin c.d → ℝ)} (hMm : MeasurableSet M)
    (hM : volume M = 0) : haarO n {O | frame hkn O ∈ c.W ∧ c.ψ (frame hkn O) ∈ M} = 0 := by
  set Z := {O | frame hkn O ∈ c.W ∧ c.ψ (frame hkn O) ∈ M} with hZ
  have hZm : MeasurableSet Z := by
    have hW : IsOpen (frame hkn ⁻¹' c.W) := c.isOpen_W.preimage (continuous_frame hkn)
    have hcont : ContinuousOn (fun O => c.ψ (frame hkn O)) (frame hkn ⁻¹' c.W) :=
      c.contDiffOn_ψ.continuousOn.comp (continuous_frame hkn).continuousOn (mapsTo_preimage _ _)
    have h1 := hcont.restrict.measurable hMm
    have h2 := (MeasurableEmbedding.subtype_coe hW.measurableSet).measurableSet_image.2 h1
    convert h2 using 1
    ext O
    simp [hZ, and_comm]
  have hcm : ∀ u : Fin (Module.finrank ℝ (skewSp n)) → ℝ, cay (skewM u) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    fun u => cay_mem (skewM_skew u)
  set R : (Fin (Module.finrank ℝ (skewSp n)) → ℝ) → On n := fun u => ⟨cay (skewM u), hcm u⟩ with hR
  have hRc : Continuous R := contDiff_cay_skew.continuous.subtype_mk _
  set B : Set (Fin (Module.finrank ℝ (skewSp n)) → ℝ) := Metric.ball 0 1 with hB
  have hframe : ∀ u O, frame hkn (R u * O) = cay (skewM u) * frame hkn O := fun u O => by
    rw [frame_eq, frame_eq, ← Matrix.mul_assoc]; rfl
  have hzero : ∀ O : On n, volume {u | R u * O ∈ Z} = 0 := by
    intro O
    set q := frame hkn O with hq
    have hqS : q ∈ stiefelSet n k := frame_orth hkn O
    set G : (Fin (Module.finrank ℝ (skewSp n)) → ℝ) → Matrix (Fin n) (Fin k) ℝ := fun u => cay (skewM u) * q with hG
    have hGc : ContDiff ℝ 1 G := contDiff_cay_skew.matMul contDiff_const
    have hGS : ∀ u, G u ∈ stiefelSet n k := fun u => cay_mul_orth (skewM_skew u) hqS
    set D := G ⁻¹' c.W with hD
    have hDo : IsOpen D := c.isOpen_W.preimage hGc.continuous
    have hFc : ContDiffOn ℝ 1 (fun u => c.ψ (G u)) D := c.contDiffOn_ψ.comp hGc.contDiffOn (mapsTo_preimage _ _)
    have hsur : ∀ u ∈ D, Function.Surjective (fderiv ℝ (fun u => c.ψ (G u)) u) := by
      intro u hu w
      set r := G u with hr
      have hrS : r ∈ stiefelSet n k := hGS u
      have hrW : r ∈ c.W := hu
      have hψr : c.ψ r ∈ c.U := c.mapsTo_ψ ⟨hrS, hrW⟩
      have hφ : DifferentiableAt ℝ c.φ (c.ψ r) :=
        (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds hψr)).differentiableAt one_ne_zero
      have hφr : c.φ (c.ψ r) = r := c.right_inv r ⟨hrS, hrW⟩
      have hψd : DifferentiableAt ℝ c.ψ r :=
        (c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds hrW)).differentiableAt one_ne_zero
      set X := fderiv ℝ c.φ (c.ψ r) w with hX
      have hXw : fderiv ℝ c.ψ r X = w := by
        have h1 : (fun v => c.ψ (c.φ v)) =ᶠ[𝓝 (c.ψ r)] id :=
          Filter.Eventually.mono (c.isOpen_U.mem_nhds hψr) fun v hv => c.left_inv v hv
        have h2 := h1.fderiv_eq (𝕜 := ℝ)
        have h3 := fderiv_comp (𝕜 := ℝ) (g := c.ψ) (f := c.φ) (c.ψ r) (by rwa [hφr]) hφ
        rw [fderiv_id, show (fun v => c.ψ (c.φ v)) = c.ψ ∘ c.φ from rfl, h3, hφr] at h2
        exact DFunLike.congr_fun h2 w
      have hXt : X ∈ tang r := by
        show rᵀ * X + Xᵀ * r = 0
        have hl := hasMatDeriv_line hφ w
        have h1 := hl.transpose.mul hl
        have h2 : (fun s : ℝ => (c.φ (c.ψ r + s • w))ᵀ * c.φ (c.ψ r + s • w)) =ᶠ[𝓝 0] fun _ => 1 := by
          have hcont : Continuous fun s : ℝ => c.ψ r + s • w := by fun_prop
          have : ∀ᶠ s in 𝓝 (0 : ℝ), c.ψ r + s • w ∈ c.U :=
            hcont.continuousAt.preimage_mem_nhds (c.isOpen_U.mem_nhds (by simpa using hψr))
          exact this.mono fun s hs => (c.mapsTo_φ hs).1
        simp only [zero_smul, add_zero, hφr, ← hX] at h1
        rw [add_comm]
        ext i j
        have h3 : (fun s : ℝ => ((c.φ (c.ψ r + s • w))ᵀ * c.φ (c.ψ r + s • w)) i j)
            =ᶠ[𝓝 0] fun _ => (1 : Matrix (Fin k) (Fin k) ℝ) i j :=
          h2.mono fun s hs => congrFun (congrFun hs i) j
        exact (h1 i j).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h3)
      have hKs : ((2 : ℝ)⁻¹ • Aof r X)ᵀ = -((2 : ℝ)⁻¹ • Aof r X) := by
        rw [transpose_smul, Aof_skew hXt, smul_neg]
      obtain ⟨h, hh⟩ := fderiv_cay_mul u q hKs
      refine ⟨h, ?_⟩
      have hGd : DifferentiableAt ℝ G u := hGc.differentiable one_ne_zero u
      have h3 := fderiv_comp (𝕜 := ℝ) (g := c.ψ) (f := G) u hψd hGd
      rw [show (fun u => c.ψ (G u)) = c.ψ ∘ G from rfl, h3, ContinuousLinearMap.comp_apply, ← hr]
      have h4 : fderiv ℝ G u h = X := by
        rw [hh]
        change (2 : ℝ) • (((2 : ℝ)⁻¹ • Aof r X) * r) = X
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, Aof_mul hrS hXt]
      exact (congrArg (fderiv ℝ c.ψ r) h4).trans hXw
    refine measure_mono_null (fun u hu => ?_) (null_preimage_submersion volume volume hDo hFc hsur hM)
    have h1 : frame hkn (R u * O) = G u := hframe u O
    exact ⟨show G u ∈ c.W from h1 ▸ hu.1, show c.ψ (G u) ∈ M from h1 ▸ hu.2⟩
  set P : Set ((Fin (Module.finrank ℝ (skewSp n)) → ℝ) × On n) := (fun z => R z.1 * z.2) ⁻¹' Z with hP
  have hPm : MeasurableSet P :=
    (show Continuous fun z : (Fin (Module.finrank ℝ (skewSp n)) → ℝ) × On n => R z.1 * z.2 from
      (hRc.comp continuous_fst).mul continuous_snd).measurable hZm
  have h1 : ((volume.restrict B).prod (haarO n)) P = volume B * haarO n Z := by
    rw [Measure.prod_apply hPm]
    have : ∀ u, haarO n (Prod.mk u ⁻¹' P) = haarO n Z := fun u => measure_preimage_mul (haarO n) (R u) Z
    simp only [this]
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have h2 : ((volume.restrict B).prod (haarO n)) P = 0 := by
    rw [Measure.prod_apply_symm hPm]
    have : ∀ O, volume.restrict B ((fun u => (u, O)) ⁻¹' P) = 0 := fun O =>
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hzero O)) zero_le
    simp only [this, lintegral_zero]
  rw [h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (Metric.measure_ball_pos volume _ one_pos).ne'

end AbsCont

/-! ### The time-`τ` map of a compactly supported `C²` vector field -/

section TimeMap

private lemma mul_le_mul_of_nonneg' {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {x : X} {y : Y} {a b : ℝ} (h1 : ‖x‖ ≤ a) (h2 : ‖y‖ ≤ b) : ‖x‖ * ‖y‖ ≤ a * b :=
  mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bounded Lipschitz vector field has a solution through every point, on all of `ℝ`. -/
lemma exists_global_solution {f : E → E} {L : NNReal} (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (x : E) : ∃ y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (f (y t)) t := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hloc : ∀ N : ℕ, ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Ioo (-(N + 1 : ℝ)) (N + 1), HasDerivAt α (f (α t)) t := by
    intro N
    have hN : (0 : ℝ) ∈ Icc (-(N + 1 : ℝ)) (N + 1) := by
      constructor <;> linarith [N.cast_nonneg (α := ℝ)]
    have hpl : IsPicardLindelof (fun _ : ℝ => f) (⟨0, hN⟩ : Icc (-(N + 1 : ℝ)) (N + 1)) x
        (B.toNNReal * (N + 1)) 0 B.toNNReal L :=
      { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ y _ => (hB y).trans (Real.le_coe_toNNReal B)
        mul_max_le := by
          simp [Real.coe_toNNReal B hB0] }
    obtain ⟨α, h0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using hloc
  have heq : ∀ M N : ℕ, M ≤ N → EqOn (α M) (α N) (Ioo (-(M + 1 : ℝ)) (M + 1)) := by
    intro M N h
    have h' : (M : ℝ) ≤ N := by exact_mod_cast h
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := L) (t₀ := 0)
      (fun _ _ => hL.lipschitzOnWith) ⟨by linarith [M.cast_nonneg (α := ℝ)], by positivity⟩
      (fun t ht => ⟨hα M t ht, mem_univ _⟩)
      (fun t ht => ⟨hα N t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩)
      (by rw [hα0, hα0])
  have hmem : ∀ t : ℝ, t ∈ Ioo (-(⌈|t|⌉₊ + 1 : ℝ)) (⌈|t|⌉₊ + 1) := fun t => by
    have := Nat.le_ceil |t|
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  refine ⟨fun t => α ⌈|t|⌉₊ t, hα0 _, fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1 with hN
  have hNt : t ∈ Ioo (-(N + 1 : ℝ)) (N + 1) := by
    have := hmem t
    have h : (⌈|t|⌉₊ : ℝ) ≤ N := by exact_mod_cast Nat.le_succ _
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hev : (fun u => α ⌈|u|⌉₊ u) =ᶠ[𝓝 t] α N := by
    have h1 : ∀ᶠ u in 𝓝 t, |u| < |t| + 1 :=
      continuous_abs.continuousAt.eventually_lt_const (by linarith)
    refine h1.mono fun u hu => ?_
    have hle : ⌈|u|⌉₊ ≤ N := by
      refine Nat.ceil_le.2 ?_
      have := Nat.le_ceil |t|
      rw [hN]; push_cast; linarith
    exact heq _ _ hle (hmem u)
  have hval : α ⌈|t|⌉₊ t = α N t := hev.eq_of_nhds
  rw [show (fun u => α ⌈|u|⌉₊ u) t = α N t from hval]
  exact (hα N t hNt).congr_of_eventuallyEq hev

/-- A compactly supported `C²` vector field has a time `τ > 0` for which the time-`τ` map is `C¹` with injective
derivative, and at a zero `p` of the field an eigenvalue `a` of the linearization gives the eigenvalue `exp (a τ)`. -/
lemma exists_timeMap {f : E → E} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ g : E → E, ContDiff ℝ 1 g ∧ (∀ x v, fderiv ℝ g x v = 0 → v = 0) ∧
      (∀ x, ∃ y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (f (y t)) t) ∧
      (∀ y : ℝ → E, (∀ t ∈ Icc 0 τ, HasDerivAt y (f (y t)) t) → y τ = g (y 0)) ∧
      (∀ p v : E, ∀ a : ℝ, f p = 0 → fderiv ℝ f p v = a • v → fderiv ℝ g p v = Real.exp (a * τ) • v) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hDf : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hDfu : UniformContinuous (fderiv ℝ f) := (hc.fderiv ℝ).uniformContinuous_of_continuous hDf
  obtain ⟨L₀, hL₀⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hDf
  set L : ℝ := max L₀ 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLb : ∀ x, ‖fderiv ℝ f x‖ ≤ L := fun x => (hL₀ x).trans (le_max_left _ _)
  have hlip : LipschitzWith L.toNNReal f := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hf1.differentiable one_ne_zero) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal L hL0]; exact hLb x
  have hfl : ∀ a b, ‖f a - f b‖ ≤ L * ‖a - b‖ := fun a b => by
    have := hlip.dist_le_mul a b
    rwa [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm] at this
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  set τ : ℝ := 1 / (4 * (L + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτL : τ * L ≤ 1 / 4 := by
    rw [hτdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set I := Icc (0 : ℝ) τ with hI
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have hτI : τ ∈ I := ⟨hτ.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, hτ.le⟩
  let Z := C(I, E)
  set ext : Z → ℝ → E := fun w s => w (projIcc 0 τ hτ.le s) with hext
  have hextc : ∀ w : Z, Continuous (ext w) := fun w => w.continuous.comp continuous_projIcc
  have hextI : ∀ (w : Z) (s : ℝ) (hs : s ∈ I), ext w s = w ⟨s, hs⟩ := fun w s hs => by
    simp only [hext]; rw [projIcc_of_mem hτ.le hs]
  have hint : ∀ (w : Z) (a b : ℝ), IntervalIntegrable (ext w) volume a b := fun w a b =>
    (hextc w).intervalIntegrable _ _
  let Jl : Z →ₗ[ℝ] Z :=
    { toFun := fun w => ⟨fun t => ∫ s in (0 : ℝ)..t.1, ext w s,
        (intervalIntegral.continuous_primitive (hint w) 0).comp continuous_subtype_val⟩
      map_add' := fun a b => by
        ext t
        show (∫ s in (0 : ℝ)..t.1, ext (a + b) s) = (∫ s in (0 : ℝ)..t.1, ext a s) + ∫ s in (0 : ℝ)..t.1, ext b s
        rw [← intervalIntegral.integral_add (hint a _ _) (hint b _ _)]; rfl
      map_smul' := fun c a => by
        ext t
        show (∫ s in (0 : ℝ)..t.1, ext (c • a) s) = c • ∫ s in (0 : ℝ)..t.1, ext a s
        rw [← intervalIntegral.integral_smul]; rfl }
  have hJb : ∀ w : Z, ‖Jl w‖ ≤ τ * ‖w‖ := fun w => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1) (f := ext w)
      (C := ‖w‖) fun s _ => w.norm_coe_le_norm _
    refine h.trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
    exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
  set J : Z →L[ℝ] Z := Jl.mkContinuous τ hJb with hJ
  have hJapp : ∀ (w : Z) (t : I), J w t = ∫ s in (0 : ℝ)..t.1, ext w s := fun _ _ => rfl
  have hJn : ∀ w : Z, ‖J w‖ ≤ τ * ‖w‖ := hJb
  set N : Z → Z := fun z => (⟨f, hf.continuous⟩ : C(E, E)).comp z with hN
  have hNl : ∀ a b : Z, ‖N a - N b‖ ≤ L * ‖a - b‖ := fun a b => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    exact (hfl (a t) (b t)).trans (mul_le_mul_of_nonneg_left ((a - b).norm_coe_le_norm t) hL0)
  set H : Z → Z := fun z => z - J (N z) with hH
  have hJN : ∀ a b : Z, ‖J (N a) - J (N b)‖ ≤ 1 / 4 * ‖a - b‖ := fun a b => by
    rw [← map_sub]
    calc _ ≤ τ * ‖N a - N b‖ := hJn _
      _ ≤ τ * (L * ‖a - b‖) := mul_le_mul_of_nonneg_left (hNl a b) hτ.le
      _ = (τ * L) * ‖a - b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hτL (norm_nonneg _)
  have hHlow : ∀ a b : Z, ‖a - b‖ ≤ 2 * ‖H a - H b‖ := fun a b => by
    have h1 : a - b = (H a - H b) + (J (N a) - J (N b)) := by simp only [hH]; abel
    have h2 : ‖a - b‖ ≤ ‖H a - H b‖ + ‖J (N a) - J (N b)‖ := by
      conv_lhs => rw [h1]
      exact norm_add_le _ _
    linarith [hJN a b, norm_nonneg (a - b)]
  have hHsur : Function.Surjective H := by
    intro w
    have hcon : ContractingWith (1 / 4 : NNReal) fun z : Z => w + J (N z) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
      simpa using hJN a b
    refine ⟨ContractingWith.fixedPoint _ hcon, ?_⟩
    have := hcon.fixedPoint_isFixedPt
    rw [hH]; exact sub_eq_of_eq_add this.symm
  have hHinj : Function.Injective H := fun a b h => by
    have := hHlow a b
    rw [h, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  set eH := Equiv.ofBijective H ⟨hHinj, hHsur⟩ with heH
  have hHinvc : Continuous eH.symm := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ?_).continuous
    have := hHlow (eH.symm a) (eH.symm b)
    have e1 : ∀ c, H (eH.symm c) = c := fun c => eH.apply_symm_apply c
    rw [e1, e1] at this
    simpa [dist_eq_norm] using this
  have hHc : Continuous H := continuous_id.sub (J.continuous.comp (ContinuousMap.continuous_postcomp _))
  set hom : Z ≃ₜ Z := { eH with continuous_toFun := hHc, continuous_invFun := hHinvc } with hhom
  -- the derivative of the composition operator
  set Mu : C(I, E →L[ℝ] E) → Z →L[ℝ] Z := fun A =>
    LinearMap.mkContinuous
      { toFun := fun h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩
        map_add' := fun a b => ContinuousMap.ext fun t => (A t).map_add (a t) (b t)
        map_smul' := fun c a => ContinuousMap.ext fun t => (A t).map_smul c (a t) } ‖A‖
      (fun h => (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg' (A.norm_coe_le_norm t) (h.norm_coe_le_norm t))) with hMu
  have hMuapp : ∀ A h t, Mu A h t = A t (h t) := fun _ _ _ => rfl
  set A : Z → C(I, E →L[ℝ] E) := fun z => (⟨fderiv ℝ f, hDf⟩ : C(E, E →L[ℝ] E)).comp z with hA
  have hNd : ∀ z : Z, HasFDerivAt N (Mu (A z)) z := by
    intro z
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 hDfu ε hε
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    have key : ‖f (z t + h t) - f (z t) - fderiv ℝ f (z t) (h t)‖ ≤ ε * ‖h t‖ := by
      have := (convex_closedBall (z t) ‖h t‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
        (φ := fderiv ℝ f (z t)) (C := ε) (x := z t) (y := z t + h t)
        (fun x _ => (hf1.differentiable one_ne_zero) x)
        (fun x hx => by
          rw [Metric.mem_closedBall] at hx
          have hxd : dist x (z t) < δ := hx.trans_lt ((h.norm_coe_le_norm t).trans_lt hh)
          exact (dist_eq_norm (fderiv ℝ f x) _ ▸ hu hxd).le)
        (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall, dist_self_add_left])
      simpa using this
    exact key.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)
  have hMuc : Continuous fun z => Mu (A z) := by
    have hAc : Continuous A := ContinuousMap.continuous_postcomp _
    have hMul : LipschitzWith 1 Mu := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm (Mu a), dist_eq_norm a]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a - b)) fun h => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
      rw [ContinuousLinearMap.sub_apply, ContinuousMap.sub_apply, hMuapp, hMuapp,
        ← ContinuousLinearMap.sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg' ((a - b).norm_coe_le_norm t) (h.norm_coe_le_norm t))
    exact hMul.continuous.comp hAc
  set H' : Z → Z →L[ℝ] Z := fun z => ContinuousLinearMap.id ℝ Z - J.comp (Mu (A z)) with hH'
  have hHd : ∀ z, HasFDerivAt H (H' z) z := fun z => (hasFDerivAt_id z).sub (J.hasFDerivAt.comp z (hNd z))
  have hMun : ∀ z (h : Z), ‖J (Mu (A z) h)‖ ≤ 1 / 4 * ‖h‖ := fun z h => by
    have h1 : ‖Mu (A z) h‖ ≤ L * ‖h‖ := (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hLb _) (h.norm_coe_le_norm t) (norm_nonneg _) hL0)
    calc _ ≤ τ * ‖Mu (A z) h‖ := hJn _
      _ ≤ τ * (L * ‖h‖) := mul_le_mul_of_nonneg_left h1 hτ.le
      _ = (τ * L) * ‖h‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hτL (norm_nonneg _)
  have hunit : ∀ z, ∃ e : Z ≃L[ℝ] Z, (e : Z →L[ℝ] Z) = H' z := by
    intro z
    have hn : ‖J.comp (Mu (A z))‖ < 1 :=
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (hMun z)).trans_lt (by norm_num)
    exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub _ hn), rfl⟩
  choose e he using hunit
  have hHC : ContDiff ℝ 1 H := by
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (hHd z).differentiableAt, ?_⟩
    rw [show fderiv ℝ H = H' from funext fun z => (hHd z).fderiv]
    exact continuous_const.sub (continuous_const.clm_comp hMuc)
  have hinvC : ContDiff ℝ 1 hom.symm :=
    hom.contDiff_symm (f₀' := e) (fun z => by rw [he]; exact hHd z) hHC
  set cst : E →L[ℝ] Z := ContinuousLinearMap.const ℝ I with hcst
  set ev : Z →L[ℝ] E := ContinuousMap.evalCLM ℝ (⟨τ, hτI⟩ : I) with hev
  set g : E → E := fun x => ev (hom.symm (cst x)) with hg
  -- solutions on `[0, τ]` are the preimages of constants
  have hsol : ∀ y : ℝ → E, (∀ t ∈ I, HasDerivAt y (f (y t)) t) → ∀ z : Z, (∀ t : I, z t = y t) →
      H z = cst (y 0) := by
    intro y hy z hz
    ext t
    show z t - J (N z) t = y 0
    have hcont : ContinuousOn (fun s => f (y s)) (uIcc 0 t.1) := by
      rw [uIcc_of_le t.2.1]
      exact hf.continuous.comp_continuousOn fun s hs =>
        (hy s ⟨hs.1, hs.2.trans t.2.2⟩).continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t.1) (f := y)
      (f' := fun s => f (y s)) (fun s hs => by
        rw [uIcc_of_le t.2.1] at hs
        exact hy s ⟨hs.1, hs.2.trans t.2.2⟩) hcont.intervalIntegrable
    have hJe : J (N z) t = ∫ s in (0 : ℝ)..t.1, f (y s) := by
      rw [hJapp]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.2.1] at hs
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [hextI _ s hsI]
      show f (z ⟨s, hsI⟩) = f (y s)
      rw [hz]
    rw [hJe, hFTC, hz, sub_sub_cancel]
  have hsymm : ∀ z w : Z, H z = w → hom.symm w = z := fun z w h => by
    rw [← h]; exact hom.symm_apply_apply z
  refine ⟨τ, hτ, g, (ev.contDiff.comp hinvC).comp cst.contDiff, ?_, ?_, ?_, ?_⟩
  · -- the derivative is injective
    intro x v hv
    set z := hom.symm (cst x) with hz
    have hHz : H z = cst x := hom.apply_symm_apply _
    have hinvd : HasFDerivAt hom.symm ((e z).symm : Z →L[ℝ] Z) (cst x) := by
      have := hom.toOpenPartialHomeomorph.hasFDerivAt_symm (f' := e z) (a := cst x) (mem_univ _)
        (by rw [he]; exact hHd z)
      exact this
    have hgd : HasFDerivAt g (ev.comp (((e z).symm : Z →L[ℝ] Z).comp cst)) x :=
      ev.hasFDerivAt.comp x (hinvd.comp x cst.hasFDerivAt)
    rw [hgd.fderiv] at hv
    set h := (e z).symm (cst v) with hh
    have hhτ : h ⟨τ, hτI⟩ = 0 := hv
    have heq : h - J (Mu (A z) h) = cst v := by
      have h1 : (e z : Z →L[ℝ] Z) h = cst v := (e z).apply_symm_apply _
      rw [he] at h1; exact h1
    have h1 : h ⟨τ, hτI⟩ - J (Mu (A z) h) ⟨τ, hτI⟩ = v := congrArg (fun w : Z => w ⟨τ, hτI⟩) heq
    rw [hhτ, zero_sub] at h1
    have h2 : ‖v‖ ≤ 1 / 4 * ‖h‖ := by
      have h3 : J (Mu (A z) h) ⟨τ, hτI⟩ = -v := by
        have : -(J (Mu (A z) h) ⟨τ, hτI⟩) = v := h1
        rw [← this, neg_neg]
      have := (J (Mu (A z) h)).norm_coe_le_norm ⟨τ, hτI⟩
      rw [h3, norm_neg] at this
      exact this.trans (hMun z h)
    have h4 : ‖h‖ ≤ ‖v‖ + 1 / 4 * ‖h‖ := by
      have h5 : h = cst v + J (Mu (A z) h) := by rw [← heq]; abel
      have h6 : ‖cst v‖ ≤ ‖v‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
      calc ‖h‖ = ‖cst v + J (Mu (A z) h)‖ := congrArg _ h5
        _ ≤ ‖cst v‖ + ‖J (Mu (A z) h)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h6 (hMun z h)
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg h])
  · exact fun x => exists_global_solution hlip hB x
  · intro y hy
    let z : Z := ⟨fun t => y t.1, continuous_iff_continuousAt.2 fun t =>
      (hy t.1 t.2).continuousAt.comp continuous_subtype_val.continuousAt⟩
    have := hsol y hy z fun _ => rfl
    show y τ = ev (hom.symm (cst (y 0)))
    rw [hsymm z _ this]; rfl
  · intro p v a hp hv
    set z : Z := cst p with hz
    have hHz : H z = cst p := by
      have := hsol (fun _ => p) (fun t _ => by rw [hp]; exact hasDerivAt_const t p) z fun _ => rfl
      exact this
    have hzz : hom.symm (cst p) = z := hsymm _ _ hHz
    have hinvd : HasFDerivAt hom.symm ((e z).symm : Z →L[ℝ] Z) (cst p) := by
      have := hom.toOpenPartialHomeomorph.hasFDerivAt_symm (f' := e z) (a := cst p) (mem_univ _)
        (by
          have h1 : hom.toOpenPartialHomeomorph.symm (cst p) = z := hzz
          rw [h1, he]; exact hHd z)
      exact this
    have hgd : HasFDerivAt g (ev.comp (((e z).symm : Z →L[ℝ] Z).comp cst)) p :=
      ev.hasFDerivAt.comp p (hinvd.comp p cst.hasFDerivAt)
    rw [hgd.fderiv]
    set h : Z := ⟨fun t => Real.exp (a * t.1) • v, by fun_prop⟩ with hh
    have heq : (e z : Z →L[ℝ] Z) h = cst v := by
      rw [he]
      ext t
      show h t - J (Mu (A z) h) t = v
      have hJe : J (Mu (A z) h) t = ∫ s in (0 : ℝ)..t.1, (a * Real.exp (a * s)) • v := by
        rw [hJapp]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le t.2.1] at hs
        have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [hextI _ s hsI]
        show fderiv ℝ f p (Real.exp (a * s) • v) = _
        rw [map_smul, hv, smul_smul, mul_comm]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t.1)
        (f := fun s => Real.exp (a * s) • v) (f' := fun s => (a * Real.exp (a * s)) • v) (fun s _ => by
          have := (((hasDerivAt_id s).const_mul a).exp).smul_const v
          simpa [mul_comm] using this) (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hJe, hFTC]
      show Real.exp (a * t.1) • v - (Real.exp (a * t.1) • v - Real.exp (a * 0) • v) = v
      rw [mul_zero, Real.exp_zero, one_smul, sub_sub_cancel]
    have : (e z).symm (cst v) = h := by rw [← heq, ContinuousLinearEquiv.coe_coe, (e z).symm_apply_apply]
    show ev ((e z).symm (cst v)) = _
    rw [this]; rfl

end TimeMap

/-! ### The sorted eigenvalues of an invariant frame without unstable pair -/

/-- A pair `(w, v)` that makes an invariant frame `U` unstable: `U w` is an eigenvector of `T` in the span with
eigenvalue `μ`, `v` an eigenvector with eigenvalue `λ` orthogonal to the span, and `μ (λ - μ) > 0`. -/
def UnstablePair {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∃ (w : Fin k → ℝ) (v : Fin n → ℝ) (μ lam : ℝ), w ≠ 0 ∧ Qm T U *ᵥ w = μ • w ∧ v ≠ 0 ∧ Uᵀ *ᵥ v = 0 ∧
    T *ᵥ v = lam • v ∧ 0 < μ * (lam - μ)

lemma ofFn_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (List.ofFn hA.eigenvalues₀ : Multiset ℝ) = A.charpoly.roots := by
  have h : (List.ofFn hA.eigenvalues₀ : Multiset ℝ) = Finset.univ.val.map hA.eigenvalues := by
    rw [← Fin.univ_val_map]
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) with he
    have h1 : hA.eigenvalues = hA.eigenvalues₀ ∘ e.symm := rfl
    rw [h1, ← Multiset.map_map]
    congr 1
    exact (Multiset.map_univ_val_equiv e.symm).symm
  rw [h, hA.roots_charpoly_eq_eigenvalues]
  rfl

/-- The sorted eigenvalues are the entries of any sorted list of the roots of the characteristic polynomial. -/
lemma sortedEig_eq_getElem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {l : List ℝ}
    (hl : l.Pairwise (· ≥ ·)) (hr : (l : Multiset ℝ) = A.charpoly.roots) :
    l.length = n ∧ ∀ (i : ℕ) (h : i < l.length), sortedEig hA i = l[i] := by
  have h1 : (List.ofFn hA.eigenvalues₀).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.2 fun i j hij => hA.eigenvalues₀_antitone hij.le
  have he : List.ofFn hA.eigenvalues₀ = l :=
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) h1 hl
      (Multiset.coe_eq_coe.1 ((ofFn_eigenvalues₀ hA).trans hr.symm))
  subst he
  refine ⟨by simp, fun i h => ?_⟩
  rw [List.length_ofFn] at h
  rw [sortedEig_of_lt hA h, List.getElem_ofFn]

/-- `det (A - U C) det B = det A det (B - C U)` when `A U = U B`. -/
lemma det_intertwine {R a b : Type*} [CommRing R] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a R) (U : Matrix a b R) (C : Matrix b a R) (B : Matrix b b R) (h : A * U = U * B) :
    (A - U * C).det * B.det = A.det * (B - C * U).det := by
  have h1 : (fromBlocks A U C 1).det = (A - U * C).det := det_fromBlocks_one₂₂ A U C
  have h2 : fromBlocks A U C 1 * fromBlocks 1 (-U) 0 B = fromBlocks A 0 C (B - C * U) := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, h, neg_add_cancel]
    · rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, Matrix.one_mul, neg_add_eq_sub]
  have h3 := congrArg det h2
  rwa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, h1, det_one, one_mul] at h3

lemma charpoly_split {n k : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin k) (Fin k) ℝ) (hM : M = T + U * C) (hTU : T * U = U * Q) (hS : Q + C * U = S) :
    M.charpoly * Q.charpoly = T.charpoly * S.charpoly := by
  set R : ℝ →+* Polynomial ℝ := Polynomial.C with hR
  have e1 : M.charmatrix = T.charmatrix - U.map R * C.map R := by
    have h : (T + U * C).map R = T.map R + U.map R * C.map R := by
      rw [← Matrix.map_mul]; exact Matrix.map_add R (map_add R) _ _
    simp only [charmatrix, RingHom.mapMatrix_apply, ← hR, hM, h]
    abel
  have e2 : T.charmatrix * U.map R = U.map R * Q.charmatrix := by
    have hs : Matrix.scalar (Fin n) (Polynomial.X : Polynomial ℝ) * U.map R
        = U.map R * Matrix.scalar (Fin k) Polynomial.X := by
      ext i j : 1
      refine (Matrix.diagonal_mul (fun _ : Fin n => (Polynomial.X : Polynomial ℝ)) (U.map R) i j).trans ?_
      exact (mul_comm _ _).trans (Matrix.mul_diagonal (fun _ : Fin k => (Polynomial.X : Polynomial ℝ)) (U.map R) i j).symm
    have hm : T.map R * U.map R = U.map R * Q.map R := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hTU]
    simp only [charmatrix, RingHom.mapMatrix_apply, ← hR, Matrix.sub_mul, Matrix.mul_sub, hs, hm]
    try rfl
  have e3 : Q.charmatrix - C.map R * U.map R = S.charmatrix := by
    have h : S.map R = Q.map R + C.map R * U.map R := by
      rw [← hS, ← Matrix.map_mul]; exact Matrix.map_add R (map_add R) _ _
    simp only [charmatrix, RingHom.mapMatrix_apply, ← hR, h]
    abel
  have := det_intertwine T.charmatrix (U.map R) (C.map R) Q.charmatrix e2
  rwa [← e1, e3] at this

/-- The characteristic polynomial of `T` splits along an invariant orthonormal frame `U` and an orthonormal basis of
eigenvectors of the orthogonal complement. -/
lemma roots_split {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) (hTt : Tᵀ = T)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hTU : T * U = U * Qm T U) :
    ∃ l : List ℝ, T.charpoly.roots = (Qm T U).charpoly.roots + (l : Multiset ℝ) ∧ l.Pairwise (· ≥ ·) ∧
      ∀ x ∈ l, ∃ v : Fin n → ℝ, v ≠ 0 ∧ Uᵀ *ᵥ v = 0 ∧ T *ᵥ v = x • v := by
  classical
  set P : Matrix (Fin n) (Fin n) ℝ := 1 - U * Uᵀ with hP
  have hPt : Pᵀ = P := by rw [hP, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have hPU : P * U = 0 := Pm_mul_self hU
  have hUP : Uᵀ * P = 0 := transpose_mul_Pm hU
  have hPP : P * P = P := Pm_idem hU
  have hQt : (Qm T U)ᵀ = Qm T U := Qm_transpose hTt U
  have hUT : Uᵀ * T = Qm T U * Uᵀ := by
    have := congrArg transpose hTU
    rwa [transpose_mul, transpose_mul, hTt, hQt] at this
  have hTP : T * P = P * T := by
    rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc T, hTU,
      Matrix.mul_assoc U Uᵀ T, hUT, Matrix.mul_assoc]
  -- `M` acts as `T` on the complement and as `c` on the span, with `c` above the spectrum of `T`
  set c : ℝ := 1 + ∑ i, |hT.eigenvalues i| with hc
  set M := P * T * P + c • (U * Uᵀ) with hM
  have hMh : M.IsHermitian := by
    show Mᴴ = M
    rw [conjTranspose_eq_transpose_of_trivial, hM, transpose_add, transpose_smul, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, hPt, hTt, Matrix.mul_assoc]
  set b := hMh.eigenvectorBasis with hb
  set z : Fin n → Fin n → ℝ := fun j => (b j).ofLp with hz
  have hz0 : ∀ j, z j ≠ 0 := fun j h => by
    have h1 := b.orthonormal.ne_zero j
    exact h1 (by ext i; exact congrFun h i)
  have hMz : ∀ j, M *ᵥ z j = hMh.eigenvalues j • z j := hMh.mulVec_eigenvectorBasis
  have hUM : Uᵀ * M = c • Uᵀ := by
    rw [hM, Matrix.mul_add, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hUP, Matrix.zero_mul, Matrix.zero_mul,
      zero_add, Matrix.mul_smul, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hkey : ∀ j, hMh.eigenvalues j ≠ c → Uᵀ *ᵥ z j = 0 ∧ T *ᵥ z j = hMh.eigenvalues j • z j := by
    intro j hj
    have h1 : Uᵀ *ᵥ (M *ᵥ z j) = hMh.eigenvalues j • (Uᵀ *ᵥ z j) := by rw [hMz, mulVec_smul]
    rw [mulVec_mulVec, hUM, smul_mulVec] at h1
    have h2 : Uᵀ *ᵥ z j = 0 := by
      have : (c - hMh.eigenvalues j) • (Uᵀ *ᵥ z j) = 0 := by rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hj.symm)
    refine ⟨h2, ?_⟩
    have h3 : P *ᵥ z j = z j := by
      rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, h2, mulVec_zero, sub_zero]
    have h4 : M *ᵥ z j = T *ᵥ z j := by
      rw [hM, add_mulVec, smul_mulVec, ← mulVec_mulVec (v := z j) U, h2, mulVec_zero, smul_zero, add_zero,
        ← mulVec_mulVec, h3, ← hTP, ← mulVec_mulVec, h3]
    rw [← h4, hMz]
  set J : Finset (Fin n) := Finset.univ.filter fun j => hMh.eigenvalues j ≠ c with hJ
  set l : List ℝ := (J.val.map hMh.eigenvalues).sort (· ≥ ·) with hl
  have hlc : (l : Multiset ℝ) = J.val.map hMh.eigenvalues := Multiset.sort_eq _ _
  refine ⟨l, ?_, Multiset.pairwise_sort _ _, fun x hx => ?_⟩
  swap
  · have : x ∈ J.val.map hMh.eigenvalues := by rw [← hlc]; exact hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 this
    have hjJ : j ∈ J := hj
    have hj' : hMh.eigenvalues j ≠ c := (Finset.mem_filter.1 hjJ).2
    exact ⟨z j, hz0 j, hkey j hj'⟩
  -- the characteristic polynomial
  set Q := Qm T U with hQ
  have hsplit : M.charpoly * Q.charpoly = T.charpoly * (c • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly := by
    have hMT : M = T + U * (c • Uᵀ - Q * Uᵀ) := by
      have h1 : P * T * P = T - U * (Q * Uᵀ) := by
        rw [← hTP, Matrix.mul_assoc, hPP, hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hTU,
          Matrix.mul_assoc]
      rw [hM, h1, Matrix.mul_sub, Matrix.mul_smul]; abel
    have hCU : (c • Uᵀ - Q * Uᵀ) * U = c • 1 - Q := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    exact charpoly_split T U (c • Uᵀ - Q * Uᵀ) Q M (c • 1) hMT hTU (by rw [hCU]; abel)
  have hcr : (c • (1 : Matrix (Fin k) (Fin k) ℝ)).charpoly.roots = Multiset.replicate k c := by
    rw [smul_one_eq_diagonal, charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have hroots : M.charpoly.roots + Q.charpoly.roots = T.charpoly.roots + Multiset.replicate k c := by
    rw [← hcr, ← Polynomial.roots_mul, ← Polynomial.roots_mul, hsplit]
    · exact mul_ne_zero T.charpoly_monic.ne_zero (charpoly_monic _).ne_zero
    · exact mul_ne_zero M.charpoly_monic.ne_zero Q.charpoly_monic.ne_zero
  have hMr : M.charpoly.roots = Finset.univ.val.map hMh.eigenvalues := by
    rw [hMh.roots_charpoly_eq_eigenvalues]; rfl
  have hTc : Multiset.count c T.charpoly.roots = 0 := by
    refine Multiset.count_eq_zero.2 fun h => ?_
    rw [hT.roots_charpoly_eq_eigenvalues] at h
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
    have h1 : |hT.eigenvalues i| ≤ ∑ i, |hT.eigenvalues i| :=
      Finset.single_le_sum (f := fun i => |hT.eigenvalues i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : hT.eigenvalues i = c := hi
    linarith [le_abs_self (hT.eigenvalues i)]
  have hQc : Multiset.count c Q.charpoly.roots = 0 := by
    refine Multiset.count_eq_zero.2 fun h => ?_
    have hQh : Q.IsHermitian := Qm_isHermitian hTt U
    rw [hQh.roots_charpoly_eq_eigenvalues] at h
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
    have hi' : hQh.eigenvalues i = c := hi
    set w : Fin k → ℝ := (hQh.eigenvectorBasis i).ofLp with hw
    have hw0 : w ≠ 0 := fun h => hQh.eigenvectorBasis.orthonormal.ne_zero i (by ext a; exact congrFun h a)
    have hQw : Q *ᵥ w = c • w := by rw [hw, hQh.mulVec_eigenvectorBasis, hi']
    have hUw : T *ᵥ (U *ᵥ w) = c • (U *ᵥ w) := by
      rw [mulVec_mulVec, hTU, ← mulVec_mulVec, hQw, mulVec_smul]
    have hUw0 : U *ᵥ w ≠ 0 := fun h => by
      have := congrArg (fun y => Uᵀ *ᵥ y) h
      simp only [mulVec_mulVec, hU, one_mulVec, mulVec_zero] at this
      exact hw0 this
    have hdet : (T - c • 1).det = 0 := exists_mulVec_eq_zero_iff.1
      ⟨U *ᵥ w, hUw0, by rw [sub_mulVec, smul_mulVec, one_mulVec, hUw, sub_self]⟩
    have hroot : Polynomial.IsRoot T.charpoly c := by
      have h7 : Matrix.scalar (Fin n) c - T = -(T - c • 1) := by
        rw [neg_sub, smul_one_eq_diagonal]; rfl
      rw [Polynomial.IsRoot, eval_charpoly, h7, det_neg, hdet, mul_zero]
    exact Multiset.count_eq_zero.1 hTc ((Polynomial.mem_roots T.charpoly_monic.ne_zero).2 hroot)
  have hJr : M.charpoly.roots = J.val.map hMh.eigenvalues + Multiset.replicate (M.charpoly.roots.count c) c := by
    have h1 := Multiset.filter_add_not (fun x => x ≠ c) M.charpoly.roots
    have h2 : M.charpoly.roots.filter (fun x => x ≠ c) = J.val.map hMh.eigenvalues := by
      rw [hMr, Multiset.filter_map]; rfl
    have h3 : M.charpoly.roots.filter (fun x => ¬x ≠ c)
        = Multiset.replicate (M.charpoly.roots.count c) c := by
      simp only [not_not]
      exact Multiset.filter_eq' _ _
    rw [h2, h3] at h1; exact h1.symm
  have hcount : M.charpoly.roots.count c = k := by
    have := congrArg (Multiset.count c) hroots
    rwa [Multiset.count_add, Multiset.count_add, hTc, hQc, Multiset.count_replicate_self, add_zero,
      zero_add] at this
  rw [hcount] at hJr
  rw [hlc]
  rw [hJr, add_right_comm, add_comm (J.val.map hMh.eigenvalues) Q.charpoly.roots] at hroots
  exact (add_right_cancel hroots).symm

/-- An invariant orthonormal frame with nonsingular predictor and no unstable pair carries the `p` largest and the
`k - p` smallest eigenvalues of `T`, where `p` is the number of positive eigenvalues of the predictor. -/
lemma sorted_of_no_pair {n k : ℕ} (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) (hTt : Tᵀ = T)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hTU : T * U = U * Qm T U) (hdet : (Qm T U).det ≠ 0)
    (hno : ¬UnstablePair T U) (p : ℕ)
    (hp : p = (Finset.univ.filter fun i => 0 < (Qm_isHermitian hTt U).eigenvalues i).card) :
    (∀ i < p, sortedEig (Qm_isHermitian hTt U) i = sortedEig hT i ∧ 0 < sortedEig hT i) ∧
    (∀ i, p ≤ i → i < k → sortedEig (Qm_isHermitian hTt U) i = sortedEig hT (n - k + i) ∧
      sortedEig hT (n - k + i) < 0) := by
  classical
  set hQ := Qm_isHermitian hTt U with hhQ
  set q := List.ofFn (fun i : Fin k => hQ.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i)) with hq
  have hqlen : q.length = k := by simp [hq]
  have hqs : q.Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.2 fun i j hij => hQ.eigenvalues₀_antitone (by exact_mod_cast hij.le)
  have hqe : q = List.ofFn hQ.eigenvalues₀ := by
    rw [hq]
    exact (List.ofFn_congr (Fintype.card_fin k) _).symm
  have hqr : (q : Multiset ℝ) = (Qm T U).charpoly.roots := by rw [hqe]; exact ofFn_eigenvalues₀ hQ
  obtain ⟨-, hqg⟩ := sortedEig_eq_getElem hQ hqs hqr
  obtain ⟨l, hroots, hls, hlv⟩ := roots_split hT hTt hU hTU
  -- eigenvalues of the predictor are nonzero and satisfy the no-pair bounds
  have hqmem : ∀ a ∈ q, ∃ w : Fin k → ℝ, w ≠ 0 ∧ Qm T U *ᵥ w = a • w ∧ a ≠ 0 := by
    intro a ha
    have ha' : a ∈ (Qm T U).charpoly.roots := by rw [← hqr]; exact ha
    rw [hQ.roots_charpoly_eq_eigenvalues] at ha'
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ha'
    have hi' : hQ.eigenvalues i = a := hi
    refine ⟨(hQ.eigenvectorBasis i).ofLp, fun h => hQ.eigenvectorBasis.orthonormal.ne_zero i
      (by ext b; exact congrFun h b), by rw [hQ.mulVec_eigenvectorBasis, hi'], fun h0 => hdet ?_⟩
    rw [hQ.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi', h0])
  have hbound : ∀ a ∈ q, ∀ x ∈ l, (0 < a → x ≤ a) ∧ (a < 0 → a ≤ x) := by
    intro a ha x hx
    obtain ⟨w, hw0, hw, -⟩ := hqmem a ha
    obtain ⟨v, hv0, hv, hTv⟩ := hlv x hx
    have h : ¬0 < a * (x - a) := fun h => hno ⟨w, v, a, x, hw0, hw, hv0, hv, hTv, h⟩
    exact ⟨fun hpos => not_lt.1 fun hc => h (mul_pos hpos (sub_pos.2 hc)),
      fun hneg => not_lt.1 fun hc => h (mul_pos_of_neg_of_neg hneg (sub_neg.2 hc))⟩
  set qp := q.filter (fun a => 0 < a) with hqp
  set qn := q.filter (fun a => !decide (0 < a)) with hqn
  have hsplit : q = qp ++ qn := by
    have h1 : (qp ++ qn).Perm q := by
      have := List.filter_append_perm (fun a : ℝ => decide (0 < a)) q
      exact this
    refine (List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) ?_ hqs h1).symm
    refine List.pairwise_append.2 ⟨hqs.filter _, hqs.filter _, fun a ha b hb => ?_⟩
    have ha' := (List.mem_filter.1 ha).2
    have hb' := (List.mem_filter.1 hb).2
    simp at ha' hb'
    exact hb'.trans ha'.le
  have hqplen : qp.length = p := by
    have h1 : (qp.length) = Multiset.card (Multiset.filter (fun a => 0 < a) (q : Multiset ℝ)) := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    rw [h1, hqr, hQ.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map, hp]
    rfl
  have hqnlen : qn.length = k - p := by
    have := congrArg List.length hsplit
    rw [List.length_append, hqlen, hqplen] at this
    omega
  have hpk : p ≤ k := by
    have := congrArg List.length hsplit
    rw [List.length_append, hqlen, hqplen] at this
    omega
  have hqppos : ∀ a ∈ qp, a ∈ q ∧ 0 < a := fun a ha => by
    have := List.mem_filter.1 ha
    exact ⟨this.1, by simpa using this.2⟩
  have hqnneg : ∀ a ∈ qn, a ∈ q ∧ a < 0 := fun a ha => by
    have := List.mem_filter.1 ha
    have h1 : a ≤ 0 := by simpa using this.2
    obtain ⟨-, -, -, h0⟩ := hqmem a this.1
    exact ⟨this.1, lt_of_le_of_ne h1 h0⟩
  set t := qp ++ (l ++ qn) with ht
  have hts : t.Pairwise (· ≥ ·) := by
    refine List.pairwise_append.2 ⟨hqs.filter _, List.pairwise_append.2 ⟨hls, hqs.filter _, fun x hx b hb => ?_⟩,
      fun a ha y hy => ?_⟩
    · exact (hbound b (hqnneg b hb).1 x hx).2 (hqnneg b hb).2
    · rcases List.mem_append.1 hy with hy | hy
      · exact (hbound a (hqppos a ha).1 y hy).1 (hqppos a ha).2
      · exact ((hqnneg y hy).2.trans (hqppos a ha).2).le
  have htr : (t : Multiset ℝ) = T.charpoly.roots := by
    rw [hroots, ← hqr]
    conv_rhs => rw [hsplit]
    rw [ht]
    simp only [← Multiset.coe_add]
    abel
  obtain ⟨htlen, htg⟩ := sortedEig_eq_getElem hT hts htr
  have hllen : l.length = n - k := by
    rw [ht, List.length_append, List.length_append, hqplen, hqnlen] at htlen
    omega
  refine ⟨fun i hi => ?_, fun i hpi hik => ?_⟩
  · have h1 : i < qp.length := by omega
    have h2 : i < q.length := by omega
    have h3 : i < t.length := by omega
    have e1 : q[i] = qp[i] := by
      conv_lhs => rw [List.getElem_of_eq hsplit]
      rw [List.getElem_append_left h1]
    have e2 : t[i] = qp[i] := List.getElem_append_left h1
    rw [hqg i h2, htg i h3, e1, e2]
    exact ⟨rfl, (hqppos _ (List.getElem_mem h1)).2⟩
  · have h2 : i < q.length := by omega
    have h3 : n - k + i < t.length := by omega
    have h4 : i - p < qn.length := by omega
    have e1 : q[i] = qn[i - p] := by
      conv_lhs => rw [List.getElem_of_eq hsplit]
      rw [List.getElem_append_right (by omega)]
      simp only [hqplen]
    have e2 : t[n - k + i] = qn[i - p] := by
      simp only [ht]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [hqplen, hllen]
      congr 1; omega
    rw [hqg i h2, htg _ h3, e1, e2]
    exact ⟨rfl, (hqnneg _ (List.getElem_mem h4)).2⟩

/-! ### Target 3: almost every start -/

/-- **Target 3.** Let `T` be symmetric of rank at least `k`. For almost every start `Φ₀`, the predictor is
nonsingular, a solution through `Φ₀` exists, and the limit of every solution through `Φ₀` that converges to a
critical point is an orthonormal `T`-invariant frame without unstable pair; with `p` the number of positive
eigenvalues of the predictor at the start, its predictor carries the `p` largest eigenvalues of `T`, all positive,
and the `k - p` smallest, all negative. -/
theorem ae_limit_form_i (hCS : CenterStableNull) {n k : ℕ} (hA : AnalyticZeroNull n)
    (hlin : LinearODEGlobal (Fin k)) (host : OstrowskiCongruence (Fin k)) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian) (hTt : Tᵀ = T) (hr : k ≤ T.rank) :
    ∀ᵐ Φ₀ ∂frameLaw hkn, (Qm T Φ₀).det ≠ 0 ∧ (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ → LojasiewiczLimit T Φ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          T * Φinf = Φinf * Qm T Φinf ∧ ¬UnstablePair T Φinf ∧
          ∀ p, p = (Finset.univ.filter fun i => 0 < (Qm_isHermitian hTt Φ₀).eigenvalues i).card →
            (∀ i < p, sortedEig (Qm_isHermitian hTt Φinf) i = sortedEig hT i ∧ 0 < sortedEig hT i) ∧
            (∀ i, p ≤ i → i < k → sortedEig (Qm_isHermitian hTt Φinf) i = sortedEig hT (n - k + i) ∧
              sortedEig hT (n - k + i) < 0) := by
  classical
  -- the vector field cut off outside a neighbourhood of the manifold of frames
  let β : ContDiffBump (0 : Matrix (Fin n) (Fin k) ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  set f : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ := fun Φ => β Φ • vf T Φ with hf
  have hfC : ContDiff ℝ 2 f := β.contDiff.smul (contDiff_vf T)
  have hfc : HasCompactSupport f := β.hasCompactSupport.smul_right
  have hfS : ∀ Φ ∈ stiefelSet n k, f =ᶠ[𝓝 Φ] fun Φ => vf T Φ := by
    intro Φ hΦ
    have h1 : Metric.ball (0 : Matrix (Fin n) (Fin k) ℝ) 2 ∈ 𝓝 Φ := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_le_one_of_orth hΦ).trans_lt one_lt_two
    refine Filter.Eventually.mono h1 fun x hx => ?_
    have : β x = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [hf, this, one_smul]
  have hfS' : ∀ Φ ∈ stiefelSet n k, f Φ = vf T Φ := fun Φ hΦ => (hfS Φ hΦ).eq_of_nhds
  obtain ⟨τ, hτ, g, hgC, hginj, hex, hgsol, hgfix⟩ := exists_timeMap hfC hfc
  -- solutions of the cut-off field starting on the manifold stay there
  have hstay : ∀ y : ℝ → Matrix (Fin n) (Fin k) ℝ, (∀ t, HasDerivAt y (f (y t)) t) → y 0 ∈ stiefelSet n k →
      ∀ t, y t ∈ stiefelSet n k := by
    intro y hy h0 t
    have hyd : ∀ u, HasMatDeriv y (f (y u)) u := fun u i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hy u) i) j
    have hyc : Continuous y := continuous_of_hasMatDeriv hyd
    set A : ℝ → Matrix (Fin k) (Fin k) ℝ := fun u => β (y u) • -(Qm T (y u) * Qm T (y u)) with hAdef
    have hAc : Continuous A :=
      (β.continuous.comp hyc).smul (((continuous_Qm T).comp hyc).matrix_mul ((continuous_Qm T).comp hyc)).neg
    have hE : ∀ u, HasMatDeriv (fun r => (y r)ᵀ * y r - 1)
        (A u * ((y u)ᵀ * y u - 1) + ((y u)ᵀ * y u - 1) * (A u)ᵀ) u := by
      intro u
      refine (((hyd u).transpose.mul (hyd u)).sub_const 1).congr_deriv ?_
      have h1 := stiefel_dot hTt (y u)
      simp only [hf, hAdef, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h1]
    obtain ⟨W, -, -, hrep⟩ := conj_repr hlin hAc hE 0
    have h1 := hrep t
    rw [show (y 0)ᵀ * y 0 - 1 = 0 from sub_eq_zero.2 h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    exact sub_eq_zero.1 h1
  have hgS : MapsTo g (stiefelSet n k) (stiefelSet n k) := by
    intro x hx
    obtain ⟨y, hy0, hy⟩ := hex x
    rw [← hy0, ← hgsol y fun t _ => hy t]
    exact hstay y hy (hy0 ▸ hx) τ
  have hbad := fun c : C1Chart (stiefelSet n k) =>
    hCS (Matrix (Fin n) (Fin k) ℝ) (stiefelSet n k) (isCompact_stiefel n k)
      (Module.finrank ℝ (tang (sel hkn)))
      (fun p hp => ⟨cayChart p hp, finrank_tang_eq hp (sel_orth hkn), mem_cayChart_W hp⟩)
      g univ isOpen_univ (subset_univ _) hgC.contDiffOn hgS
      (fun p _ c' _ w hw => by
        have h0 : c'.tangent p w = 0 := hginj _ _ hw
        -- the chart has an immersed parametrization
        have hr : c'.ψ p ∈ c'.U := c'.mapsTo_ψ ⟨‹p ∈ stiefelSet n k›, ‹p ∈ c'.W›⟩
        have hφ : DifferentiableAt ℝ c'.φ (c'.ψ p) :=
          (c'.contDiffOn_φ.contDiffAt (c'.isOpen_U.mem_nhds hr)).differentiableAt one_ne_zero
        have hφr : c'.φ (c'.ψ p) = p := c'.right_inv p ⟨‹p ∈ stiefelSet n k›, ‹p ∈ c'.W›⟩
        have hψd : DifferentiableAt ℝ c'.ψ (c'.φ (c'.ψ p)) := by
          rw [hφr]
          exact (c'.contDiffOn_ψ.contDiffAt (c'.isOpen_W.mem_nhds ‹p ∈ c'.W›)).differentiableAt one_ne_zero
        have h1 : (c'.ψ ∘ c'.φ) =ᶠ[𝓝 (c'.ψ p)] id :=
          Filter.Eventually.mono (c'.isOpen_U.mem_nhds hr) fun v hv => c'.left_inv v hv
        have h2 := h1.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_id, fderiv_comp _ hψd hφ] at h2
        have h3 := DFunLike.congr_fun h2 w
        have h4 : fderiv ℝ c'.φ (c'.ψ p) w = 0 := h0
        exact h3.symm.trans ((congrArg (fderiv ℝ c'.ψ (c'.φ (c'.ψ p))) h4).trans (map_zero _))) c
  -- a finite family of Cayley charts covers the manifold
  obtain ⟨s, hs⟩ := (isCompact_stiefel n k).elim_finite_subcover
    (fun p : stiefelSet n k => (cayChart p.1 p.2).W) (fun p => (cayChart p.1 p.2).isOpen_W)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_cayChart_W hp⟩)
  set Bad : Matrix (Fin n) (Fin k) ℝ → Prop := fun x => ∃ p ∈ stiefelSet n k,
    Tendsto (fun m => g^[m] x) atTop (𝓝 p) ∧ g p = p ∧ ∃ c' : C1Chart (stiefelSet n k), p ∈ c'.W ∧
      ∃ w : Fin c'.d → ℝ, w ≠ 0 ∧ ∃ ν : ℝ, 1 < |ν| ∧ fderiv ℝ g p (c'.tangent p w) = ν • c'.tangent p w with hBad
  have hnotbad : ∀ᵐ O ∂haarO n, ¬Bad (frame hkn O) := by
    have h1 : ∀ p : stiefelSet n k, ∀ᵐ O ∂haarO n, frame hkn O ∈ (cayChart p.1 p.2).W → ¬Bad (frame hkn O) := by
      intro p
      set c := cayChart p.1 p.2 with hc
      obtain ⟨M, hsub, hMm, hM0⟩ := exists_measurable_superset_of_null (hbad c)
      have h2 := chart_null hkn c hMm hM0
      refine ae_iff.2 (measure_mono_null (fun O hO => ?_) h2)
      simp only [mem_setOf_eq, Classical.not_imp, not_not] at hO
      refine ⟨hO.1, hsub ⟨c.mapsTo_ψ ⟨frame_orth hkn O, hO.1⟩, ?_⟩⟩
      rw [c.right_inv _ ⟨frame_orth hkn O, hO.1⟩]
      exact hO.2
    have h3 : ∀ᵐ O ∂haarO n, ∀ p ∈ s, frame hkn O ∈ (cayChart p.1 p.2).W → ¬Bad (frame hkn O) :=
      (ae_ball_iff s.countable_toSet).2 fun p _ => h1 p
    refine h3.mono fun O hO => ?_
    obtain ⟨p, hp, hpW⟩ := mem_iUnion₂.1 (hs (frame_orth hkn O))
    exact hO p hp hpW
  have hQns := Q_nonsing_ae hA hkn hT hr
  have hQns' : ∀ᵐ O ∂haarO n, (Qm T (frame hkn O)).det ≠ 0 :=
    ae_of_ae_map (continuous_frame hkn).measurable.aemeasurable hQns
  refine ae_frameLaw hkn ?_
  filter_upwards [hnotbad, hQns'] with O hnb hdet
  set Φ₀ := frame hkn O with hΦ₀
  have h0 : Φ₀ ∈ stiefelSet n k := frame_orth hkn O
  refine ⟨hdet, ?_, fun Φ hΦ hΦ0 hloj => ?_⟩
  · obtain ⟨y, hy0, hy⟩ := hex Φ₀
    refine ⟨y, fun t i j => ?_, hy0⟩
    have h1 := hy t
    rw [hfS' _ (hstay y hy (hy0 ▸ h0) t)] at h1
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 i) j
  have hs0 : (Φ 0)ᵀ * Φ 0 = 1 := by rw [hΦ0]; exact h0
  have hst : ∀ t, Φ t ∈ stiefelSet n k := fun t => stiefel hlin hTt hΦ hs0 t
  have hΦd : ∀ t, HasDerivAt Φ (f (Φ t)) t := fun t => by
    rw [hfS' _ (hst t)]
    exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hΦ t i j
  have horbit : ∀ m : ℕ, g^[m] Φ₀ = Φ (m * τ) := by
    intro m
    induction m with
    | zero => simp [hΦ0]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      have h1 := hgsol (fun t => Φ (t + m * τ)) fun t _ => (hΦd (t + m * τ)).comp_add_const _ _
      rw [zero_add] at h1
      rw [← h1]; congr 1; push_cast; ring
  obtain ⟨Φinf, hlim, hinv⟩ := limit_of_flow hlin host hTt hΦ hloj hs0 (by rw [hΦ0]; exact hdet) |>.imp
    fun _ h => And.intro h.1 h.2
  have hcrit : vf T Φinf = 0 := by
    obtain ⟨Φ', hlim', hc⟩ := hloj
    rwa [tendsto_nhds_unique hlim hlim']
  have hSinf : Φinf ∈ stiefelSet n k :=
    (isCompact_stiefel n k).isClosed.mem_of_tendsto hlim (Eventually.of_forall hst)
  have hgp : g Φinf = Φinf := by
    have h1 := hgsol (fun _ => Φinf) fun t _ => by
      rw [hfS' _ hSinf, hcrit]; exact hasDerivAt_const t Φinf
    exact h1.symm
  have horb : Tendsto (fun m => g^[m] Φ₀) atTop (𝓝 Φinf) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) * τ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hτ
    exact (hlim.comp h1).congr fun m => (horbit m).symm
  have hno : ¬UnstablePair T Φinf := by
    rintro ⟨w, v, μ, lam, hw0, hw, hv0, hv, hTv, hpos⟩
    apply hnb
    set H := vecMulVec v w with hH
    have hHt : H ∈ tang Φinf := by
      show Φinfᵀ * H + Hᵀ * Φinf = 0
      have h1 : Φinfᵀ * H = 0 := by
        rw [hH, mul_vecMulVec, hv]; ext a b; simp [vecMulVec_apply]
      have h2 := congrArg transpose h1
      rw [transpose_mul, transpose_transpose, transpose_zero] at h2
      rw [h1, h2, add_zero]
    have hH0 : H ≠ 0 := by
      intro h
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hw0
      have := congrFun (congrFun h a) b
      rw [hH, vecMulVec_apply] at this
      exact mul_ne_zero ha hb this
    have hfH : fderiv ℝ f Φinf H = (μ * (lam - μ)) • H := by
      rw [(hfS _ hSinf).fderiv_eq]
      exact fderiv_vf hTt hSinf hinv.2 hv hTv hw
    have hf0 : f Φinf = 0 := by rw [hfS' _ hSinf, hcrit]
    have hgH := hgfix Φinf H _ hf0 hfH
    -- the direction is a tangent vector of the Cayley chart at the limit
    set c := cayChart Φinf hSinf with hc
    have hψ : c.ψ Φinf ∈ c.U := c.mapsTo_ψ ⟨hSinf, mem_cayChart_W hSinf⟩
    have hφr : c.φ (c.ψ Φinf) = Φinf := c.right_inv _ ⟨hSinf, mem_cayChart_W hSinf⟩
    have hφd : DifferentiableAt ℝ c.φ (c.ψ Φinf) :=
      (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds hψ)).differentiableAt one_ne_zero
    obtain ⟨w', hw'⟩ : ∃ w' : Fin c.d → ℝ, c.tangent Φinf w' = H := by
      have hψd : DifferentiableAt ℝ c.ψ Φinf :=
        (c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds (mem_cayChart_W hSinf))).differentiableAt one_ne_zero
      -- the derivative of the parametrization is injective into the tangent space, of the same dimension
      have hinj : ∀ a, c.tangent Φinf a = 0 → a = 0 := by
        intro a ha
        have h1 : (c.ψ ∘ c.φ) =ᶠ[𝓝 (c.ψ Φinf)] id :=
          Filter.Eventually.mono (c.isOpen_U.mem_nhds hψ) fun v hv => c.left_inv v hv
        have h2 := h1.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_id, fderiv_comp _ (by rwa [hφr]) hφd, hφr] at h2
        have h3 := DFunLike.congr_fun h2 a
        have h4 : fderiv ℝ c.φ (c.ψ Φinf) a = 0 := ha
        exact h3.symm.trans ((congrArg (fderiv ℝ c.ψ Φinf) h4).trans (map_zero _))
      have hmem : ∀ a, c.tangent Φinf a ∈ tang Φinf := by
        intro a
        have hl := hasMatDeriv_line hφd a
        have h1 := hl.transpose.mul hl
        have hcont : Continuous fun s : ℝ => c.ψ Φinf + s • a := by fun_prop
        have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), c.ψ Φinf + s • a ∈ c.U :=
          hcont.continuousAt.preimage_mem_nhds (c.isOpen_U.mem_nhds (by simpa using hψ))
        simp only [zero_smul, add_zero, hφr] at h1
        show Φinfᵀ * c.tangent Φinf a + (c.tangent Φinf a)ᵀ * Φinf = 0
        rw [add_comm]
        ext i j
        have h3 : (fun s : ℝ => ((c.φ (c.ψ Φinf + s • a))ᵀ * c.φ (c.ψ Φinf + s • a)) i j)
            =ᶠ[𝓝 0] fun _ => (1 : Matrix (Fin k) (Fin k) ℝ) i j :=
          h2.mono fun s hs => congrFun (congrFun (c.mapsTo_φ hs).1 i) j
        exact (h1 i j).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h3)
      let D : (Fin c.d → ℝ) →ₗ[ℝ] tang Φinf :=
        LinearMap.codRestrict (tang Φinf) (fderiv ℝ c.φ (c.ψ Φinf) : (Fin c.d → ℝ) →ₗ[ℝ] _) hmem
      have hDinj : Function.Injective D := by
        refine (injective_iff_map_eq_zero D).2 fun a ha => hinj a ?_
        exact congrArg Subtype.val ha
      have hdim : Module.finrank ℝ (Fin c.d → ℝ) = Module.finrank ℝ (tang Φinf) := by
        rw [Module.finrank_fin_fun]; rfl
      obtain ⟨w', hw'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hDinj ⟨H, hHt⟩
      exact ⟨w', congrArg Subtype.val hw'⟩
    refine ⟨Φinf, hSinf, horb, hgp, c, mem_cayChart_W hSinf, w', ?_, Real.exp (μ * (lam - μ) * τ), ?_, ?_⟩
    · rintro rfl
      apply hH0
      rw [← hw']
      exact map_zero (fderiv ℝ c.φ (c.ψ Φinf))
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_lt_exp_iff.2 (mul_pos hpos hτ)
    · rw [hw']; exact hgH
  have horth : Φinfᵀ * Φinf = 1 := hSinf
  refine ⟨Φinf, hlim, horth, hinv.2, hno, fun p hp => ?_⟩
  refine sorted_of_no_pair hkn hT hTt horth hinv.2 hinv.1 hno p ?_
  obtain ⟨Φ', hlim', -, hcount, -⟩ := limit_counts hlin host hTt hΦ hloj hs0 (by rw [hΦ0]; exact hdet)
  obtain rfl := tendsto_nhds_unique hlim' hlim
  have hcongr : ∀ X (_ : X = Φ₀), (Finset.univ.filter fun i => 0 < (Qm_isHermitian hTt X).eigenvalues i).card
      = (Finset.univ.filter fun i => 0 < (Qm_isHermitian hTt Φ₀).eigenvalues i).card := by
    intro X h; subst h; rfl
  rw [hp, hcount]
  exact (hcongr _ hΦ0).symm

/-! ### One dimension is needed -/

section Mixed

/-- The unit circle together with its centre. -/
private def mixS : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 = 1} ∪ {0}

/-- `y ↦ M y / |M y|` with `M = diag(1, 2)` away from the origin, and the point `(1, 0)` near the origin. -/
private noncomputable def mixg (y : ℝ × ℝ) : ℝ × ℝ :=
  if y.1 ^ 2 + y.2 ^ 2 < 1 / 3 then (1, 0)
  else ((Real.sqrt (y.1 ^ 2 + 4 * y.2 ^ 2))⁻¹ * y.1, (Real.sqrt (y.1 ^ 2 + 4 * y.2 ^ 2))⁻¹ * (2 * y.2))

/-- The chart of dimension zero at the isolated point. -/
private noncomputable def mixPoint : C1Chart mixS where
  d := 0
  U := univ
  W := {y | y.1 ^ 2 + y.2 ^ 2 < 1 / 4}
  φ _ := 0
  ψ _ := 0
  isOpen_U := isOpen_univ
  isOpen_W := isOpen_lt (by fun_prop) continuous_const
  contDiffOn_φ := contDiffOn_const
  contDiffOn_ψ := contDiffOn_const
  mapsTo_φ _ _ := ⟨Or.inr rfl, by norm_num⟩
  mapsTo_ψ _ _ := mem_univ _
  left_inv _ _ := Subsingleton.elim _ _
  right_inv y hy := by
    rcases hy.1 with h | h
    · have h2 : y.1 ^ 2 + y.2 ^ 2 < 1 / 4 := hy.2
      rw [show y.1 ^ 2 + y.2 ^ 2 = 1 from h] at h2
      norm_num at h2
    · exact h.symm

/-- The rational chart of the circle centred at `(a, b)`. -/
private noncomputable def mixArc (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : C1Chart mixS where
  d := 1
  U := {u | u 0 ^ 2 < 1}
  W := {y | 0 < a * y.1 + b * y.2}
  φ u := (a * ((1 - u 0 ^ 2) / (1 + u 0 ^ 2)) - b * (2 * u 0 / (1 + u 0 ^ 2)),
    b * ((1 - u 0 ^ 2) / (1 + u 0 ^ 2)) + a * (2 * u 0 / (1 + u 0 ^ 2)))
  ψ y := fun _ => (a * y.2 - b * y.1) / (1 + (a * y.1 + b * y.2))
  isOpen_U := isOpen_lt (by fun_prop) continuous_const
  isOpen_W := isOpen_lt continuous_const (by fun_prop)
  contDiffOn_φ := by
    have h0 : ContDiff ℝ 1 fun u : Fin 1 → ℝ => u 0 := contDiff_pi.1 contDiff_id (0 : Fin 1)
    have hd : ∀ u : Fin 1 → ℝ, 1 + u 0 ^ 2 ≠ 0 := fun u => by positivity
    have h1 : ContDiff ℝ 1 fun u : Fin 1 → ℝ => (1 - u 0 ^ 2) / (1 + u 0 ^ 2) :=
      (contDiff_const.sub (h0.pow 2)).div (contDiff_const.add (h0.pow 2)) hd
    have h2 : ContDiff ℝ 1 fun u : Fin 1 → ℝ => 2 * u 0 / (1 + u 0 ^ 2) :=
      (contDiff_const.mul h0).div (contDiff_const.add (h0.pow 2)) hd
    exact (((contDiff_const.mul h1).sub (contDiff_const.mul h2)).prodMk
      ((contDiff_const.mul h1).add (contDiff_const.mul h2))).contDiffOn
  contDiffOn_ψ := by
    refine contDiffOn_pi.2 fun _ => ContDiffOn.div ?_ ?_ fun y hy => ?_
    · exact ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).contDiffOn
    · exact (contDiff_const.add ((contDiff_const.mul contDiff_fst).add
        (contDiff_const.mul contDiff_snd))).contDiffOn
    · have : 0 < a * y.1 + b * y.2 := hy
      positivity
  mapsTo_φ u hu := by
    have hu' : u 0 ^ 2 < 1 := hu
    have hd : 1 + u 0 ^ 2 ≠ 0 := by positivity
    refine ⟨Or.inl ?_, ?_⟩
    · show _ ^ 2 + _ ^ 2 = 1
      field_simp
      linear_combination (1 + u 0 ^ 2) ^ 2 * h
    · show 0 < a * _ + b * _
      have e : ∀ C S : ℝ, a * (a * C - b * S) + b * (b * C + a * S) = C := fun C S => by
        linear_combination C * h
      rw [e]
      exact div_pos (by linarith) (by positivity)
  mapsTo_ψ y hy := by
    have hpos : 0 < a * y.1 + b * y.2 := hy.2
    have hy1 : y.1 ^ 2 + y.2 ^ 2 = 1 := by
      rcases hy.1 with h' | h'
      · exact h'
      · rw [show y = 0 from h'] at hpos
        simp at hpos
    show ((a * y.2 - b * y.1) / (1 + (a * y.1 + b * y.2))) ^ 2 < 1
    have hsq : (a * y.2 - b * y.1) ^ 2 + (a * y.1 + b * y.2) ^ 2 = 1 := by
      linear_combination (y.1 ^ 2 + y.2 ^ 2) * h + hy1
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith
  left_inv u _ := by
    have hd : 1 + u 0 ^ 2 ≠ 0 := by positivity
    funext i
    rw [Subsingleton.elim i 0]
    have e1 : ∀ C S : ℝ, a * (b * C + a * S) - b * (a * C - b * S) = S := fun C S => by
      linear_combination S * h
    have e2 : ∀ C S : ℝ, a * (a * C - b * S) + b * (b * C + a * S) = C := fun C S => by
      linear_combination C * h
    have e3 : 1 + (1 - u 0 ^ 2) / (1 + u 0 ^ 2) = 2 / (1 + u 0 ^ 2) := by
      field_simp
      ring
    simp only [e1, e2, e3]
    field_simp
  right_inv y hy := by
    have hpos : 0 < a * y.1 + b * y.2 := hy.2
    have hy1 : y.1 ^ 2 + y.2 ^ 2 = 1 := by
      rcases hy.1 with h' | h'
      · exact h'
      · rw [show y = 0 from h'] at hpos
        simp at hpos
    set C := a * y.1 + b * y.2 with hC
    set S := a * y.2 - b * y.1 with hS
    have hsq : S ^ 2 + C ^ 2 = 1 := by
      rw [hS, hC]; linear_combination (y.1 ^ 2 + y.2 ^ 2) * h + hy1
    have hC1 : 1 + C ≠ 0 := by positivity
    have hden : 1 + (S / (1 + C)) ^ 2 = 2 / (1 + C) := by
      field_simp
      linear_combination hsq
    have h1 : (1 - (S / (1 + C)) ^ 2) / (1 + (S / (1 + C)) ^ 2) = C := by
      rw [hden]
      field_simp
      linear_combination -hsq
    have h2 : 2 * (S / (1 + C)) / (1 + (S / (1 + C)) ^ 2) = S := by
      rw [hden]
      field_simp
    simp only [h1, h2]
    refine Prod.ext ?_ ?_
    · show a * C - b * S = y.1
      rw [hC, hS]; linear_combination y.1 * h
    · show b * C + a * S = y.2
      rw [hC, hS]; linear_combination y.2 * h

/-- The derivative of a parametrization of a chart is injective. -/
private lemma C1Chart.tangent_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (c : C1Chart S) {p : E} (hp : p ∈ S) (hpW : p ∈ c.W) {w : Fin c.d → ℝ} (hw : c.tangent p w = 0) : w = 0 := by
  have hr : c.ψ p ∈ c.U := c.mapsTo_ψ ⟨hp, hpW⟩
  have hφ : DifferentiableAt ℝ c.φ (c.ψ p) :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds hr)).differentiableAt one_ne_zero
  have hφr : c.φ (c.ψ p) = p := c.right_inv p ⟨hp, hpW⟩
  have hψd : DifferentiableAt ℝ c.ψ (c.φ (c.ψ p)) := by
    rw [hφr]
    exact (c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds hpW)).differentiableAt one_ne_zero
  have h1 : (c.ψ ∘ c.φ) =ᶠ[𝓝 (c.ψ p)] id :=
    Filter.Eventually.mono (c.isOpen_U.mem_nhds hr) fun v hv => c.left_inv v hv
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ hψd hφ] at h2
  have h3 := DFunLike.congr_fun h2 w
  have h4 : fderiv ℝ c.φ (c.ψ p) w = 0 := hw
  exact h3.symm.trans ((congrArg (fderiv ℝ c.ψ (c.φ (c.ψ p))) h4).trans (map_zero _))

private lemma mixg_eventually {p : ℝ × ℝ} (hp : 1 / 3 < p.1 ^ 2 + p.2 ^ 2) :
    mixg =ᶠ[𝓝 p] fun y => ((Real.sqrt (y.1 ^ 2 + 4 * y.2 ^ 2))⁻¹ * y.1,
      (Real.sqrt (y.1 ^ 2 + 4 * y.2 ^ 2))⁻¹ * (2 * y.2)) := by
  have h : IsOpen {y : ℝ × ℝ | 1 / 3 < y.1 ^ 2 + y.2 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  refine Filter.Eventually.mono (h.mem_nhds hp) fun y hy => ?_
  exact ite_eq_right (not_lt.2 (le_of_lt hy))

private lemma mix_pos {p : ℝ × ℝ} (hp : 1 / 3 < p.1 ^ 2 + p.2 ^ 2) : 0 < p.1 ^ 2 + 4 * p.2 ^ 2 := by
  nlinarith [sq_nonneg p.2]

private lemma mix_third {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) : 1 / 3 < p.1 ^ 2 + p.2 ^ 2 := by
  rw [hp]; norm_num

private lemma mixg_contDiffAt {p : ℝ × ℝ} (hp : 1 / 3 < p.1 ^ 2 + p.2 ^ 2) : ContDiffAt ℝ 1 mixg p := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (mixg_eventually hp)
  have hq : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => y.1 ^ 2 + 4 * y.2 ^ 2) p :=
    ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffAt
  have hi := (hq.sqrt (mix_pos hp).ne').inv (Real.sqrt_ne_zero'.2 (mix_pos hp))
  exact (hi.mul contDiffAt_fst).prodMk (hi.mul (contDiffAt_const.mul contDiffAt_snd))

/-- The derivative of `mixg` at a point of the circle, in the direction `X`. -/
private lemma mixg_fderiv {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) (X : ℝ × ℝ) :
    ∃ l : ℝ, fderiv ℝ mixg p X =
      ((Real.sqrt (p.1 ^ 2 + 4 * p.2 ^ 2))⁻¹ * (X.1 - l * p.1),
        (Real.sqrt (p.1 ^ 2 + 4 * p.2 ^ 2))⁻¹ * (2 * (X.2 - l * p.2))) ∧
      l * (p.1 ^ 2 + 4 * p.2 ^ 2) = p.1 * X.1 + 4 * (p.2 * X.2) := by
  set N := p.1 ^ 2 + 4 * p.2 ^ 2 with hN
  have hNp : 0 < N := mix_pos (mix_third hp)
  refine ⟨(p.1 * X.1 + 4 * (p.2 * X.2)) / N, ?_, div_mul_cancel₀ _ hNp.ne'⟩
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s * X.1) X.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X.1).const_add p.1
  have h2 : HasDerivAt (fun s : ℝ => p.2 + s * X.2) X.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X.2).const_add p.2
  have hq := (h1.pow 2).add ((h2.pow 2).const_mul 4)
  have hq0 : (p.1 + 0 * X.1) ^ 2 + 4 * (p.2 + 0 * X.2) ^ 2 = N := by rw [hN]; ring
  have hsq : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.2 hNp
  have hi := (hq.sqrt (by simp only [Pi.add_apply, Pi.pow_apply]; rw [hq0]; exact hNp.ne')).inv
    (by simp only [Pi.add_apply, Pi.pow_apply]; rw [hq0]; exact hsq)
  have hG := (hi.mul h1).prodMk (hi.mul (h2.const_mul 2))
  have hF : HasFDerivAt mixg (fderiv ℝ mixg p) (p + (0 : ℝ) • X) := by
    rw [zero_smul, add_zero]
    exact ((mixg_contDiffAt (mix_third hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add p
  have hc := hF.comp_hasDerivAt (0 : ℝ) hline
  have he : (mixg ∘ fun s : ℝ => p + s • X) =ᶠ[𝓝 0] fun s =>
      ((Real.sqrt ((p.1 + s * X.1) ^ 2 + 4 * (p.2 + s * X.2) ^ 2))⁻¹ * (p.1 + s * X.1),
        (Real.sqrt ((p.1 + s * X.1) ^ 2 + 4 * (p.2 + s * X.2) ^ 2))⁻¹ * (2 * (p.2 + s * X.2))) := by
    have ht : Tendsto (fun s : ℝ => p + s • X) (𝓝 0) (𝓝 p) := by
      simpa using hline.continuousAt.tendsto
    exact (mixg_eventually (mix_third hp)).comp_tendsto ht
  have hu := (hc.congr_of_eventuallyEq he.symm).unique hG
  rw [hu]
  simp only [Pi.inv_apply, Pi.add_apply, Pi.pow_apply, hq0]
  have hss : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNp.le
  refine Prod.ext ?_ ?_ <;> · dsimp only; rw [hss]; field_simp; ring

/-- With charts of different dimensions the center-stable statement is false: on the unit circle together with its
centre, the map `mixg` has injective derivative on tangent vectors, sends the centre to the repelling fixed point
`(1, 0)`, and the centre has measure one in its chart of dimension zero. -/
theorem centerStable_dim_needed : ¬CenterStableNullMixed := by
  intro hCS
  have hcirc : IsClosed {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 = 1} := isClosed_eq (by fun_prop) continuous_const
  have hScpt : IsCompact mixS := by
    refine IsCompact.union (Metric.isCompact_of_isClosed_isBounded hcirc ?_) isCompact_singleton
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun y hy => ?_
    have h : y.1 ^ 2 + y.2 ^ 2 = 1 := hy
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y.2]),
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y.1])⟩
  have hchart : ∀ p ∈ mixS, ∃ c : C1Chart mixS, p ∈ c.W := by
    rintro p (hp | hp)
    · have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      refine ⟨mixArc p.1 p.2 h, ?_⟩
      show 0 < p.1 * p.1 + p.2 * p.2
      nlinarith
    · refine ⟨mixPoint, ?_⟩
      rw [show p = 0 from hp]
      show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 / 4
      norm_num
  set V : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 < 1 / 4} ∪ {y | 1 / 2 < y.1 ^ 2 + y.2 ^ 2} with hV
  have hVo : IsOpen V := (isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt continuous_const (by fun_prop))
  have hSV : mixS ⊆ V := by
    rintro y (hy | hy)
    · refine Or.inr ?_
      show 1 / 2 < y.1 ^ 2 + y.2 ^ 2
      rw [show y.1 ^ 2 + y.2 ^ 2 = 1 from hy]; norm_num
    · refine Or.inl ?_
      rw [show y = 0 from hy]
      show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 / 4
      norm_num
  have hg : ContDiffOn ℝ 1 mixg V := by
    rintro y (hy | hy)
    · refine (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ)))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      have h : IsOpen {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1 / 3} := isOpen_lt (by fun_prop) continuous_const
      have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 / 4 := hy
      exact Filter.Eventually.mono (h.mem_nhds (show y.1 ^ 2 + y.2 ^ 2 < 1 / 3 by linarith)) fun z hz => ite_eq_left hz
    · have hy' : 1 / 2 < y.1 ^ 2 + y.2 ^ 2 := hy
      exact (mixg_contDiffAt (by linarith)).contDiffWithinAt
  have hg0 : mixg 0 = (1, 0) := ite_eq_left (by norm_num)
  have h10 : ((1 : ℝ), (0 : ℝ)).1 ^ 2 + ((1 : ℝ), (0 : ℝ)).2 ^ 2 = 1 := by norm_num
  have hfix : mixg (1, 0) = (1, 0) := by
    rw [(mixg_eventually (mix_third h10)).eq_of_nhds]; simp
  have hmaps : MapsTo mixg mixS mixS := by
    rintro y (hy | hy)
    · have h : y.1 ^ 2 + y.2 ^ 2 = 1 := hy
      refine Or.inl ?_
      rw [(mixg_eventually (mix_third h)).eq_of_nhds]
      show (_ * y.1) ^ 2 + (_ * (2 * y.2)) ^ 2 = 1
      have h4 := mix_pos (mix_third h)
      rw [mul_pow, mul_pow, ← mul_add, inv_pow, Real.sq_sqrt h4.le,
        show y.1 ^ 2 + (2 * y.2) ^ 2 = y.1 ^ 2 + 4 * y.2 ^ 2 by ring, inv_mul_cancel₀ h4.ne']
    · rw [show y = 0 from hy, hg0]; exact Or.inl h10
  have hinj : ∀ p ∈ mixS, ∀ c : C1Chart mixS, p ∈ c.W → ∀ w, fderiv ℝ mixg p (c.tangent p w) = 0 → w = 0 := by
    intro p hp c hpW w hw
    refine C1Chart.tangent_eq_zero c hp hpW ?_
    have hr : c.ψ p ∈ c.U := c.mapsTo_ψ ⟨hp, hpW⟩
    have hφ : DifferentiableAt ℝ c.φ (c.ψ p) :=
      (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds hr)).differentiableAt one_ne_zero
    have hφr : c.φ (c.ψ p) = p := c.right_inv p ⟨hp, hpW⟩
    have hφt : Tendsto c.φ (𝓝 (c.ψ p)) (𝓝 p) := by
      have := hφ.continuousAt.tendsto; rwa [hφr] at this
    have hmem : ∀ᶠ v in 𝓝 (c.ψ p), c.φ v ∈ mixS :=
      Filter.Eventually.mono (c.isOpen_U.mem_nhds hr) fun v hv => (c.mapsTo_φ hv).1
    rcases hp with hp | hp
    · have h : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
      set X := c.tangent p w with hX
      have htan : p.1 * X.1 + p.2 * X.2 = 0 := by
        have h1 : ∀ᶠ v in 𝓝 (c.ψ p), (c.φ v).1 ^ 2 + (c.φ v).2 ^ 2 = 1 := by
          have h0 : ∀ᶠ v in 𝓝 (c.ψ p), c.φ v ≠ 0 := by
            refine hφt.eventually_ne ?_
            intro h0
            rw [h0] at h
            norm_num at h
          filter_upwards [hmem, h0] with v hv hv0
          rcases hv with hv | hv
          · exact hv
          · exact absurd hv hv0
        have hline : HasDerivAt (fun s : ℝ => c.ψ p + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c.ψ p)
        have hF : HasFDerivAt c.φ (fderiv ℝ c.φ (c.ψ p)) (c.ψ p + (0 : ℝ) • w) := by
          rw [zero_smul, add_zero]; exact hφ.hasFDerivAt
        have hd : HasDerivAt (fun s : ℝ => c.φ (c.ψ p + s • w)) X 0 := hF.comp_hasDerivAt (0 : ℝ) hline
        have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
        have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
        have hsum := (hd1.pow 2).add (hd2.pow 2)
        have ht : Tendsto (fun s : ℝ => c.ψ p + s • w) (𝓝 0) (𝓝 (c.ψ p)) := by
          simpa using hline.continuousAt.tendsto
        have hc1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (ht.eventually h1)
        have hu := hsum.unique hc1
        simp [hφr] at hu
        linarith
      obtain ⟨l, hl, -⟩ := mixg_fderiv h X
      rw [hl, Prod.mk_eq_zero] at hw
      have hi : (Real.sqrt (p.1 ^ 2 + 4 * p.2 ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (mix_pos (mix_third h)))
      have e1 : X.1 = l * p.1 := sub_eq_zero.1 ((mul_eq_zero.1 hw.1).resolve_left hi)
      have e2 : X.2 = l * p.2 :=
        sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hw.2).resolve_left hi)).resolve_left two_ne_zero)
      have hl0 : l = 0 := by
        rw [e1, e2] at htan
        linear_combination htan - l * h
      exact Prod.ext (by rw [e1, hl0, zero_mul]; rfl) (by rw [e2, hl0, zero_mul]; rfl)
    · have hp0 : p = 0 := hp
      have h1 : c.φ =ᶠ[𝓝 (c.ψ p)] fun _ => (0 : ℝ × ℝ) := by
        have h0 : ∀ᶠ y in 𝓝 p, y.1 ^ 2 + y.2 ^ 2 < 1 := by
          have h : IsOpen {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
          refine h.mem_nhds ?_
          rw [hp0]
          show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1
          norm_num
        filter_upwards [hmem, hφt.eventually h0] with v hv hv1
        rcases hv with hv | hv
        · rw [show (c.φ v).1 ^ 2 + (c.φ v).2 ^ 2 = 1 from hv] at hv1
          exact absurd hv1 (lt_irrefl _)
        · exact hv
      show fderiv ℝ c.φ (c.ψ p) w = 0
      rw [h1.fderiv_eq, fderiv_const_apply]
      rfl
  have hnull := hCS (ℝ × ℝ) mixS hScpt hchart mixg V hVo hSV hg hmaps hinj mixPoint
  -- the whole chart of the centre belongs to the exceptional set
  have h1S : ((1 : ℝ), (0 : ℝ)) ∈ mixS := Or.inl h10
  set c' := mixArc 1 0 (by norm_num) with hc'
  have h1W : ((1 : ℝ), (0 : ℝ)) ∈ c'.W := by
    show (0 : ℝ) < 1 * 1 + 0 * 0
    norm_num
  obtain ⟨w, hw⟩ : ∃ w : Fin c'.d → ℝ, c'.tangent (1, 0) w = (0, 1) := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    have hψ : c'.ψ (1, 0) = 0 := by
      funext i
      show (1 * (0 : ℝ) - 0 * 1) / (1 + (1 * 1 + 0 * 0)) = 0
      norm_num
    have hφ : DifferentiableAt ℝ c'.φ (c'.ψ (1, 0)) :=
      (c'.contDiffOn_φ.contDiffAt (c'.isOpen_U.mem_nhds (c'.mapsTo_ψ ⟨h1S, h1W⟩))).differentiableAt one_ne_zero
    set w : Fin c'.d → ℝ := fun _ => 1 / 2 with hw
    have hline : HasDerivAt (fun s : ℝ => c'.ψ (1, 0) + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c'.ψ (1, 0))
    have hF : HasFDerivAt c'.φ (fderiv ℝ c'.φ (c'.ψ (1, 0))) (c'.ψ (1, 0) + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact hφ.hasFDerivAt
    have hd := hF.comp_hasDerivAt (0 : ℝ) hline
    have he : (c'.φ ∘ fun s : ℝ => c'.ψ (1, 0) + s • w) = fun s : ℝ =>
        ((1 - (s / 2) ^ 2) / (1 + (s / 2) ^ 2), 2 * (s / 2) / (1 + (s / 2) ^ 2)) := by
      funext s
      have e : c'.ψ (1, 0) + s • w = (fun _ => s / 2 : Fin 1 → ℝ) := by
        funext i
        rw [hψ]
        show (0 : ℝ) + s * (1 / 2) = s / 2
        ring
      show c'.φ (c'.ψ (1, 0) + s • w) = _
      rw [e]
      show (1 * ((1 - (s / 2) ^ 2) / (1 + (s / 2) ^ 2)) - 0 * (2 * (s / 2) / (1 + (s / 2) ^ 2)),
        0 * ((1 - (s / 2) ^ 2) / (1 + (s / 2) ^ 2)) + 1 * (2 * (s / 2) / (1 + (s / 2) ^ 2))) = _
      simp only [one_mul, zero_mul, sub_zero, zero_add]
    rw [he] at hd
    have hs : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    have hden := (hs.pow 2).const_add 1
    have hG := (((hs.pow 2).const_sub 1).div hden (by simp)).prodMk ((hs.const_mul 2).div hden (by simp))
    have hu := hd.unique hG
    show fderiv ℝ c'.φ (c'.ψ (1, 0)) w = (0, 1)
    rw [hu]
    refine Prod.ext ?_ ?_ <;> norm_num
  have heig : fderiv ℝ mixg (1, 0) (c'.tangent (1, 0) w) = (2 : ℝ) • c'.tangent (1, 0) w := by
    rw [hw]
    obtain ⟨l, hl, hl'⟩ := mixg_fderiv h10 (0, 1)
    have hl0 : l = 0 := by simpa using hl'
    rw [hl, hl0]
    refine Prod.ext ?_ ?_ <;> simp
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    have h2 : fderiv ℝ c'.φ (c'.ψ (1, 0)) 0 = (0, 1) := hw
    rw [map_zero] at h2
    exact zero_ne_one (congrArg Prod.snd h2)
  have horb : Tendsto (fun m => mixg^[m] 0) atTop (𝓝 (1, 0)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun m hm => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_succ_apply, hg0, Function.iterate_fixed hfix]
  have hall : {u ∈ mixPoint.U | ∃ p ∈ mixS, Tendsto (fun m => mixg^[m] (mixPoint.φ u)) atTop (𝓝 p) ∧ mixg p = p ∧
      ∃ c' : C1Chart mixS, p ∈ c'.W ∧ ∃ w : Fin c'.d → ℝ, w ≠ 0 ∧ ∃ ν : ℝ, 1 < |ν| ∧
        fderiv ℝ mixg p (c'.tangent p w) = ν • c'.tangent p w} = univ := by
    refine eq_univ_of_forall fun u => ⟨mem_univ _, (1, 0), h1S, horb, hfix, c', h1W, w, hw0, 2, by norm_num, heig⟩
  rw [hall] at hnull
  have h1 : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
    rw [← Set.pi_univ univ, volume_pi_pi]
    simp
  exact one_ne_zero (h1.symm.trans hnull)

end Mixed

/-! ### Non-vacuity -/

instance {n k : ℕ} (hkn : k ≤ n) : IsProbabilityMeasure (frameLaw hkn) :=
  ⟨by rw [frameLaw, Measure.map_apply (continuous_frame hkn).measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `diag(1, 2)`. -/
def exS : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

lemma exS_transpose : exSᵀ = exS := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exS]

lemma exS_herm : exS.IsHermitian := by
  show exSᴴ = exS
  rw [conjTranspose_eq_transpose_of_trivial, exS_transpose]

lemma exS_rank : 1 ≤ exS.rank := by
  have h : exS.det ≠ 0 := by simp [exS, det_fin_two]
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))]
  simp

lemma exS_inv : exS * exΦ = exΦ * diagonal ![(1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exS, exΦ, Matrix.mul_apply, Fin.sum_univ_two]

lemma exS_Q : Qm exS exΦ = diagonal ![(1 : ℝ)] := by
  rw [Qm, Matrix.mul_assoc, exS_inv, ← Matrix.mul_assoc, exΦ_orth, Matrix.one_mul]

/-- The hypotheses on `T` in `Q_nonsing_ae` and `ae_limit_form_i` hold for `T = diag(1, 2)` and `k = 1`. -/
theorem generic_hyps : exS.IsHermitian ∧ exSᵀ = exS ∧ 1 ≤ exS.rank := ⟨exS_herm, exS_transpose, exS_rank⟩

/-- Without the rank hypothesis the conclusion of `Q_nonsing_ae` fails: for `T = 0` no frame has a nonsingular
predictor. -/
theorem Q_nonsing_needs_rank :
    ¬∀ᵐ Φ ∂frameLaw (one_le_two : 1 ≤ 2), (Qm (0 : Matrix (Fin 2) (Fin 2) ℝ) Φ).det ≠ 0 := by
  intro h
  obtain ⟨Φ, hΦ⟩ := h.exists
  exact hΦ (by simp [Qm])

/-- All hypotheses of `unstable_eigenvalue` hold for `T = diag(1, 2)`, `U = e₁`, `v = e₂`. -/
theorem unstable_hyps : exSᵀ = exS ∧ exΦᵀ * exΦ = 1 ∧ exS * exΦ = exΦ * diagonal ![(1 : ℝ)] ∧
    (![0, 1] : Fin 2 → ℝ) ≠ 0 ∧ exΦᵀ *ᵥ ![0, 1] = 0 ∧ exS *ᵥ ![0, 1] = (2 : ℝ) • ![0, 1] ∧
    0 < ![(1 : ℝ)] 0 * (2 - ![(1 : ℝ)] 0) := by
  refine ⟨exS_transpose, exΦ_orth, exS_inv, ?_, ?_, ?_, by norm_num⟩
  · intro h; simpa using congrFun h 1
  · ext i; fin_cases i; simp [exΦ, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [exS, mulVec, dotProduct, Fin.sum_univ_two]

/-- "Almost every" in `ae_limit_form_i` cannot be replaced by "every": for `T = diag(1, 2)` the constant solution at
`e₁` has a nonsingular predictor and converges to a critical point, which has an unstable pair. -/
theorem unstable_start : IsFlow exS (fun _ => exΦ) ∧ LojasiewiczLimit exS (fun _ => exΦ) ∧ exΦᵀ * exΦ = 1 ∧
    (Qm exS exΦ).det ≠ 0 ∧ UnstablePair exS exΦ := by
  obtain ⟨-, -, -, hv0, hv, hTv, -⟩ := unstable_hyps
  have hvf : vf exS exΦ = 0 := by
    unfold vf
    rw [Matrix.mul_assoc (Pm exΦ), exS_inv, ← Matrix.mul_assoc (Pm exΦ), Pm_mul_self exΦ_orth,
      Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨fun t => ?_, ⟨exΦ, tendsto_const_nhds, hvf⟩, exΦ_orth, by rw [exS_Q]; simp,
    ![1], ![0, 1], 1, 2, ?_, ?_, hv0, hv, hTv, by norm_num⟩
  · rw [hvf]; exact hasMatDeriv_const _ _
  · intro h; simpa using congrFun h 0
  · rw [exS_Q]; ext i; fin_cases i; simp [mulVec_diagonal]

end SelfPred
