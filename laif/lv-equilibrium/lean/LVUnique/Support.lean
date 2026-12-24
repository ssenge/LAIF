import LVUnique.Homog
import LVUnique.Port.Multivariate

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

/-- The matrix I - K G restricted to A. -/
noncomputable def subM {S : ℕ} (K : ℝ) (A : Finset (Fin S)) (G : Fin S → Fin S → ℝ) : Matrix A A ℝ :=
  1 - K • (Matrix.of G).submatrix Subtype.val Subtype.val

/-- The candidate equilibrium with support A. -/
noncomputable def xA {S : ℕ} (K : ℝ) (A : Finset (Fin S)) (G : Fin S → Fin S → ℝ) : A → ℝ :=
  (subM K A G)⁻¹.mulVec 1

/-- G has an uninvadable equilibrium with support A and negative determinant. -/
def BadAt {S : ℕ} (K : ℝ) (A : Finset (Fin S)) (G : Fin S → Fin S → ℝ) : Prop :=
  ∃ x : Fin S → ℝ, IsSol K (Matrix.of G) x ∧ (∀ i, 0 < x i ↔ i ∈ A) ∧ (subM K A G).det < 0

noncomputable section

namespace SupportProof

private abbrev Row (S : ℕ) := Fin S → ℝ
private abbrev ArrayS (S : ℕ) := Fin S → Row S
private abbrev entry (S : ℕ) := gaussianReal 0 (1 / (S : NNReal))
private abbrev rows (S : ℕ) : Measure (Row S) := Measure.pi fun _ => entry S

private instance (S : ℕ) : IsProbabilityMeasure (gaussMat S) := by
  unfold gaussMat
  infer_instance

variable {S : ℕ} {K : ℝ} {A : Finset (Fin S)}

private def active (K : ℝ) (A : Finset (Fin S)) : Set (ArrayS S) :=
  {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}

private def cut (K : ℝ) (A : Finset (Fin S)) (y : A → ℝ) : Set (Row S) :=
  {r | (∑ j : A, r j * y j) ≤ -1 / K}

private def test (K : ℝ) (A : Finset (Fin S)) : Set (ArrayS S) :=
  {G | G ∈ active K A ∧ ∀ i ∉ A, G i ∈ cut K A (xA K A G)}

private lemma bad_subset (hK : 0 < K) (A : Finset (Fin S)) :
    {G | BadAt K A G} ⊆ test K A := by
  rintro G ⟨x, hx, ha, hd⟩
  have hz (i) (hi : i ∉ A) : x i = 0 :=
    le_antisymm (le_of_not_gt (mt (ha i).mp hi)) ((le_max_left _ _).trans_eq (hx i).symm)
  have hs (i : Fin S) : (∑ j : A, G i j * x j) = (Matrix.of G *ᵥ x) i := by
    calc
      _ = ∑ j ∈ A, G i j * x j := Finset.sum_attach A (fun j => G i j * x j)
      _ = _ := Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by rw [hz j hj, mul_zero]
  have hm : subM K A G *ᵥ (fun j : A => x j) = 1 := by
    rw [subM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext i
    change x i - K * (∑ j : A, G i j * x j) = 1
    rw [hs]
    have hi := (ha i).mpr i.property
    rcases max_choice 0 (1 + K * (Matrix.of G *ᵥ x) i) with h | h
    · exact (hi.ne' ((hx i).trans h)).elim
    · exact sub_eq_iff_eq_add.mpr ((hx i).trans h)
  have he : xA K A G = fun j : A => x j := by
    unfold xA
    rw [← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne),
      Matrix.one_mulVec]
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · rw [he]
    exact fun i => (ha i).mpr i.property
  · intro i hi
    rw [he]
    change (∑ j : A, G i j * x j) ≤ -1 / K
    rw [hs, le_div_iff₀ hK, mul_comm]
    have h : 1 + K * (Matrix.of G *ᵥ x) i ≤ 0 :=
      (le_max_right _ _).trans_eq ((hx i).symm.trans (hz i hi))
    linarith

private lemma test_meas (K : ℝ) (A : Finset (Fin S)) : MeasurableSet (test K A) := by
  have hm : Continuous (subM K A) := by
    apply continuous_matrix
    intro i j
    change Continuous fun G : ArrayS S => (1 : Matrix A A ℝ) i j - K * G i j
    fun_prop
  have hy (i : A) : Measurable fun G => xA K A G i := by
    have hc : Continuous fun G => (subM K A G).adjugate *ᵥ (1 : A → ℝ) :=
      hm.matrix_adjugate.matrix_mulVec continuous_const
    simp only [xA, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
    exact hm.matrix_det.measurable.inv.mul ((continuous_apply i).comp hc).measurable
  unfold test active cut
  simp only [mem_setOf_eq, Set.ofPred_and, Set.ofPred_forall]
  refine ((measurableSet_lt hm.matrix_det.measurable measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hy i))).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have hc : Continuous (fun G : ArrayS S => G i j) := by fun_prop
  exact hc.measurable.mul (hy j)

/-- Restriction to A and scaling by √S give standard Gaussian coordinates. -/
private lemma std_row (hS : 0 < S) (A : Finset (Fin S)) :
    MeasurePreserving (fun r : Row S => WithLp.toLp 2 (fun j : A => √(S : ℝ) * r j))
      (rows S) (stdGaussian (EuclideanSpace ℝ A)) := by
  have hr : MeasurePreserving (fun r : Row S => fun j : A => r j)
      (rows S) (Measure.pi fun _ : A => entry S) := by
    refine ⟨by fun_prop, ?_⟩
    have h : iIndepFun (fun i (r : Row S) => r i) (rows S) :=
      iIndepFun_pi (μ := fun _ : Fin S => entry S) (X := fun _ => id)
        (fun _ => aemeasurable_id)
    have inj : Function.Injective (Subtype.val : A → Fin S) := Subtype.val_injective
    have he := (h.precomp inj).map_fun_eq_pi_map
      (fun i => (measurable_pi_apply i.val).aemeasurable)
    refine he.trans ?_
    exact congrArg Measure.pi (funext fun i =>
      (measurePreserving_eval (fun _ : Fin S => entry S) i.val).map_eq)
  have hc : MeasurePreserving (fun z : ℝ => √(S : ℝ) * z) (entry S) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    unfold entry
    rw [gaussianReal_map_const_mul, mul_zero]
    have hs : (S : NNReal) ≠ 0 := by positivity
    have hsq : NNReal.mk ((√(S : ℝ)) ^ 2) (sq_nonneg _) = S := by
      apply NNReal.eq
      simpa using Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S)
    rw [hsq, one_div, mul_inv_cancel₀ hs]
  exact (measurePreserving_toLp_pi_gaussianReal A).comp
    ((measurePreserving_pi (fun _ : A => entry S) (fun _ => gaussianReal 0 1)
      (f := fun _ z => √(S : ℝ) * z) (fun _ => hc)).comp hr)

set_option maxHeartbeats 800000 in
private lemma cut_prob (hS : 0 < S) (hK : 0 < K) (hA : A.Nonempty)
    (y : A → ℝ) (hy : ∀ i, 0 < y i) :
    (rows S).real (cut K A y) = Phi (-(√S / (K * √(∑ i, y i ^ 2)))) := by
  let v : EuclideanSpace ℝ A := WithLp.toLp 2 y
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    obtain ⟨i, hi⟩ := hA
    intro hz
    exact (hy ⟨i, hi⟩).ne' (congrArg (fun z : EuclideanSpace ℝ A => z ⟨i, hi⟩) hz)
  have hn : √(∑ i, y i ^ 2) = ‖v‖ := by
    rw [← show ‖v‖ ^ 2 = ∑ i, y i ^ 2 from EuclideanSpace.real_norm_sq_eq v,
      Real.sqrt_sq hv.le]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  have hp : MeasurePreserving (fun z : EuclideanSpace ℝ A => ⟪u, z⟫)
      (stdGaussian (EuclideanSpace ℝ A)) (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit hu⟩
  let f := fun r : Row S => ⟪u, WithLp.toLp 2 (fun j : A => √(S : ℝ) * r j)⟫
  have hf : MeasurePreserving f (rows S) (gaussianReal 0 1) := hp.comp (std_row hS A)
  have he (r : Row S) : f r = (√(S : ℝ) / ‖v‖) * ∑ j : A, r j * y j := by
    unfold f u
    rw [real_inner_smul_left, PiLp.inner_apply, div_eq_inv_mul, mul_assoc,
      Finset.mul_sum _ _ (√(S : ℝ))]
    apply congrArg (fun t : ℝ => ‖v‖⁻¹ * t)
    apply Finset.sum_congr rfl
    intro j _
    change ⟪y j, √(S : ℝ) * r j⟫ = √(S : ℝ) * (r j * y j)
    simp [RCLike.inner_apply, mul_assoc]
  rw [hn, Phi, ← hf.measureReal_preimage measurableSet_Iic.nullMeasurableSet]
  apply congrArg (rows S).real
  ext r
  change (∑ j : A, r j * y j) ≤ -1 / K ↔ f r ≤ -(√(S : ℝ) / (K * ‖v‖))
  have hs : 0 < √(S : ℝ) := by positivity
  have ht : -(√(S : ℝ) / (K * ‖v‖)) = √(S : ℝ) / ‖v‖ * (-1 / K) := by
    field_simp <;> ring
  rw [he, ht, mul_le_mul_iff_right₀ (div_pos hs hv)]

/-- The two independent matrices supply the rows in A and outside A respectively. -/
private def splice (A : Finset (Fin S)) (z : ArrayS S × ArrayS S) : ArrayS S :=
  fun i => if i ∈ A then z.1 i else z.2 i

private lemma splice_law (A : Finset (Fin S)) :
    MeasurePreserving (splice A) ((gaussMat S).prod (gaussMat S)) (gaussMat S) := by
  let μ := rows S
  let r := fun (i : Fin S) (z : Row S × Row S) => if i ∈ A then z.1 else z.2
  have hr : ∀ i, MeasurePreserving (r i) (μ.prod μ) μ := by
    intro i
    by_cases hi : i ∈ A
    · simpa [r, hi] using (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst)
    · simpa [r, hi] using (show MeasurePreserving Prod.snd (μ.prod μ) μ from measurePreserving_snd)
  exact (measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) (f := r) hr).comp
    (measurePreserving_arrowProdEquivProdArrow (Row S) (Row S) (Fin S)
      (fun _ => μ) (fun _ => μ)).symm

private lemma splice_test (K : ℝ) (A : Finset (Fin S)) (G H : ArrayS S) :
    splice A (G, H) ∈ test K A ↔ G ∈ active K A ∧ ∀ i ∉ A, H i ∈ cut K A (xA K A G) := by
  have hm : subM K A (splice A (G, H)) = subM K A G := by
    ext i j
    simp [subM, splice, i.property]
  have hx : xA K A (splice A (G, H)) = xA K A G := by simp only [xA, hm]
  simp only [test, active, mem_setOf_eq, hm, hx]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i hi
    simpa only [splice, if_neg hi] using h i hi
  · intro h i hi
    simpa only [splice, if_neg hi] using h i hi

private lemma section_prob (hS : 0 < S) (hK : 0 < K) (hA : A.Nonempty) (G : ArrayS S) :
    (gaussMat S).real (Prod.mk G ⁻¹' (splice A ⁻¹' test K A)) =
      (active K A).indicator
        (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G := by
  by_cases hg : G ∈ active K A
  · rw [Set.indicator_of_mem hg]
    have he : Prod.mk G ⁻¹' (splice A ⁻¹' test K A) =
        (↑(Aᶜ : Finset (Fin S)) : Set (Fin S)).pi (fun _ => cut K A (xA K A G)) := by
      ext H
      simp only [mem_preimage, splice_test, hg, true_and, Set.mem_pi, Finset.mem_coe,
        Finset.mem_compl]
    rw [he, measureReal_def, gaussMat, Measure.pi_pi_finset, Finset.prod_const,
      Finset.card_compl, Fintype.card_fin, ENNReal.toReal_pow]
    exact congrArg (fun p : ℝ => p ^ (S - A.card)) (cut_prob hS hK hA (xA K A G) hg.2)
  · rw [Set.indicator_of_notMem hg]
    have he : Prod.mk G ⁻¹' (splice A ⁻¹' test K A) = ∅ := by
      ext H
      simp [splice_test, hg]
    rw [he, measureReal_empty]

private lemma det_support_eq (K : ℝ) (G : ArrayS S) (x : Row S) (A : Finset (Fin S))
    (ha : ∀ i, 0 < x i ↔ i ∈ A) :
    detSupp K (Matrix.of G) x = (subM K A G).det := by
  let e : A ≃ {i // 0 < x i} := Equiv.subtypeEquivRight fun i => (ha i).symm
  unfold detSupp
  rw [← Matrix.det_submatrix_equiv_self e]
  change ((1 : Matrix {i // 0 < x i} {i // 0 < x i} ℝ).submatrix e e -
    K • (Matrix.of G).submatrix (Subtype.val : A → Fin S) Subtype.val).det = _
  rw [Matrix.submatrix_one_equiv] <;> rfl

private lemma bad_union (hS : 0 < S) (K : ℝ) :
    {G : ArrayS S | ∃ x, IsSol K (Matrix.of G) x ∧ detSupp K (Matrix.of G) x < 0} ⊆
      ⋃ A ∈ (Finset.univ : Finset (Finset (Fin S))).filter Finset.Nonempty, {G | BadAt K A G} := by
  rintro G ⟨x, hx, hd⟩
  let A := Finset.univ.filter fun i => 0 < x i
  have ha (i) : 0 < x i ↔ i ∈ A := by simp [A]
  have hA : A.Nonempty := by
    by_contra hn
    have hz : x = 0 := by
      funext i
      have hi : ¬ 0 < x i := fun h => hn ⟨i, (ha i).mp h⟩
      exact le_antisymm (le_of_not_gt hi) ((le_max_left _ _).trans_eq (hx i).symm)
    have h := hx ⟨0, hS⟩
    simp only [hz, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero,
      max_eq_right zero_le_one] at h
    exact zero_ne_one h
  rw [det_support_eq K G x A ha] at hd
  exact mem_iUnion.mpr ⟨A, mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, x, hx, ha, hd⟩⟩

private lemma det_univ (K : ℝ) (G : ArrayS S) :
    (subM K Finset.univ G).det = (1 - K • Matrix.of G).det := by
  let e : (Finset.univ : Finset (Fin S)) ≃ Fin S :=
    Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i
  rw [← Matrix.det_submatrix_equiv_self e]
  change _ = ((1 : Matrix (Fin S) (Fin S) ℝ).submatrix e e - K •
    (Matrix.of G).submatrix e e).det
  rw [Matrix.submatrix_one_equiv] <;> rfl

end SupportProof

open SupportProof

theorem support_prob {S : ℕ} (hS : 0 < S) {K : ℝ} (hK : 0 < K) (A : Finset (Fin S)) (hA : A.Nonempty) :
    (gaussMat S).real {G | BadAt K A G} ≤
      ∫ G, Set.indicator {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}
        (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G ∂(gaussMat S) := by
  let μ := gaussMat S
  let E := splice A ⁻¹' test K A
  have hm : MeasurableSet E := (test_meas K A).preimage (splice_law A).measurable
  have hi : Integrable (E.indicator (1 : ArrayS S × ArrayS S → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hm
  calc
    _ ≤ μ.real (test K A) := measureReal_mono (bad_subset hK A)
    _ = (μ.prod μ).real E :=
      ((splice_law A).measureReal_preimage (test_meas K A).nullMeasurableSet).symm
    _ = ∫ z, E.indicator (1 : ArrayS S × ArrayS S → ℝ) z ∂(μ.prod μ) :=
      (integral_indicator_one hm).symm
    _ = _ := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards with G
      have hG : MeasurableSet (Prod.mk G ⁻¹' E) := hm.preimage measurable_prodMk_left
      exact (integral_indicator_one (μ := μ) hG).trans (section_prob hS hK hA G)

theorem bad_prob {S : ℕ} (hS : 0 < S) {K : ℝ} (hK : 0 < K) :
    (gaussMat S).real {G | ∃ x, IsSol K (Matrix.of G) x ∧ detSupp K (Matrix.of G) x < 0} ≤
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin S))).filter Finset.Nonempty,
        ∫ G, Set.indicator {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}
          (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G ∂(gaussMat S) := by
  refine (measureReal_mono (bad_union hS K) (measure_ne_top (gaussMat S) _)).trans ?_
  refine (measureReal_biUnion_finset_le _ (fun A => {G | BadAt K A G})).trans ?_
  exact Finset.sum_le_sum fun A h => support_prob hS hK A (Finset.mem_filter.mp h).2

theorem support_nonvacuous : (∃ G : Fin 2 → Fin 2 → ℝ, BadAt 1 Finset.univ G) ∧ ∃ G : Fin 2 → Fin 2 → ℝ, ¬ BadAt 1 Finset.univ G := by
  constructor
  · let G : Fin 2 → Fin 2 → ℝ := ![![2, -2], ![-2, 2]]
    refine ⟨G, fun _ => 1, ?_, by simp, ?_⟩
    · intro i
      fin_cases i <;> norm_num [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, max_def]
    · rw [det_univ, Matrix.det_fin_two]
      norm_num [G, Matrix.one_apply]
  · refine ⟨fun _ _ => 0, ?_⟩
    rintro ⟨x, _, _, hd⟩
    rw [det_univ, Matrix.det_fin_two] at hd
    norm_num [Matrix.one_apply] at hd

end

end LVUnique
