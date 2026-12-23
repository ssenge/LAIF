import LVUnique.Defs

namespace LVUnique

open Matrix Set Filter
open scoped Topology

noncomputable section

variable {n : ℕ}

private def homotopy (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - max 0 (1 + s * K * (G *ᵥ x) i)

private lemma homotopy_zero_iff (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (x : Fin n → ℝ) :
    homotopy K G s x = 0 ↔ ∀ i, x i = max 0 (1 + s * K * (G *ᵥ x) i) := by
  simp only [funext_iff, homotopy, Pi.zero_apply, sub_eq_zero]

private lemma endpoint_iff (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    homotopy K G 1 x = 0 ↔ IsSol K G x := by
  simp only [homotopy_zero_iff, one_mul, IsSol]

/-- Normalizing a zero of norm at least one gives a unit vector and a parameter
`t = 1 / ‖x‖`. Compactness and the homogeneous condition bound `t` away from zero. -/
private lemma zeros_bounded (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hH : ¬ Homog K G) :
    ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, homotopy K G s x = 0 → ‖x‖ ≤ R := by
  let C : Set (ℝ × ℝ × (Fin n → ℝ)) :=
    (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Metric.sphere 0 1)) ∩
      {p | p.2.2 = fun i => max 0 (p.1 + p.2.1 * K * (G *ᵥ p.2.2) i)}
  have hc : IsCompact C := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))).inter_right ?_
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have normalize (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Fin n → ℝ)
      (hx : homotopy K G s x = 0) (hn : 1 ≤ ‖x‖) :
      (1 / ‖x‖, s, (1 / ‖x‖) • x) ∈ C := by
    have hp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hn
    have ht : 0 < 1 / ‖x‖ := one_div_pos.mpr hp
    refine ⟨⟨⟨ht.le, (div_le_iff₀ hp).mpr (by simpa using hn)⟩, hs, ?_⟩, ?_⟩
    · change (1 / ‖x‖) • x ∈ Metric.sphere (0 : Fin n → ℝ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        div_mul_cancel₀ _ hp.ne']
    · funext i
      change ((1 / ‖x‖) • x) i = max 0 (1 / ‖x‖ + s * K * (G *ᵥ ((1 / ‖x‖) • x)) i)
      rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        (homotopy_zero_iff K G s x).mp hx i, mul_max_of_nonneg _ _ ht.le, mul_zero]
      congr 1
      ring
  by_contra! h
  have ne : C.Nonempty := by
    obtain ⟨s, hs, x, hx, hn⟩ := h 1
    exact ⟨_, normalize s hs x hx hn.le⟩
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ne continuous_fst.continuousOn
  have pos : 0 < p.1 := by
    refine lt_of_le_of_ne hp.1.1.1 ?_
    intro he
    apply hH
    refine ⟨p.2.1, hp.1.2.1, p.2.2, ?_, ?_⟩
    · have hnorm : p.2.2 ∈ Metric.sphere (0 : Fin n → ℝ) 1 := hp.1.2.2
      intro hz
      rw [Metric.mem_sphere, dist_zero_right, hz, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · intro i
      simpa only [← he, zero_add] using congrFun hp.2 i
  obtain ⟨s, hs, x, hx, hn⟩ := h (max 1 (1 / p.1))
  have hx1 := (lt_of_le_of_lt (le_max_left _ _) hn)
  have ht : 1 / ‖x‖ < p.1 := by
    rw [div_lt_iff₀ (lt_trans zero_lt_one hx1), mul_comm]
    exact (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  exact ht.not_ge (isMinOn_iff.mp hmin _ (normalize s hs x hx hx1.le))

open scoped Classical

private def activeRows (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => if i ∈ A then (1 - K • G) i else (1 : Matrix (Fin n) (Fin n) ℝ) i

private def offset (A : Set (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ A then 1 else 0

/-- The inactive rows form an identity block with zero entries in the active columns. -/
private lemma activeRows_det (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (activeRows K G {i | 0 < x i}).det = detSupp K G x := by
  let M := activeRows K G {i | 0 < x i}
  have h₁ : M.toSquareBlockProp (fun i => 0 < x i) =
      (1 : Matrix {i // 0 < x i} {i // 0 < x i} ℝ) - K • G.submatrix Subtype.val Subtype.val := by
    ext i j
    simp [M, toSquareBlockProp, activeRows, i.property, Matrix.one_apply, Subtype.ext_iff]
  have h₂ : M.toSquareBlockProp (fun i => ¬ 0 < x i) = 1 := by
    ext i j
    simp [M, toSquareBlockProp, activeRows, i.property, Matrix.one_apply, Subtype.ext_iff]
  have hz : ∀ i, ¬ 0 < x i → ∀ j, 0 < x j → M i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [M, activeRows, hi, hij]
  change M.det = detSupp K G x
  unfold detSupp
  rw [M.twoBlockTriangular_det (fun i => 0 < x i) hz, h₁, h₂, det_one, mul_one]

private lemma active_iff {K : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : IsSol K G x) (i : Fin n) : 0 < x i ↔ 0 < 1 + K * (G *ᵥ x) i := by
  rw [hx i]
  simp [lt_max_iff]

private lemma endpoint_affine (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n))
    (y : Fin n → ℝ) (hy : ∀ i, i ∈ A ↔ 0 < 1 + K * (G *ᵥ y) i) :
    homotopy K G 1 y = activeRows K G A *ᵥ y - offset A := by
  funext i
  rw [homotopy, one_mul, Pi.sub_apply]
  by_cases hi : i ∈ A
  · have row : (activeRows K G A *ᵥ y) i = ((1 - K • G) *ᵥ y) i := by
      rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
      simp [activeRows, hi]
    rw [row, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      max_eq_right ((hy i).mp hi).le]
    simp only [offset, ite_eq_left hi]
    ring
  · have row : (activeRows K G A *ᵥ y) i = ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i := by
      rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
      simp [activeRows, hi]
    rw [row, one_mulVec, max_eq_left (le_of_not_gt (mt (hy i).mpr hi))]
    simp [offset, hi]

private lemma solutions_finite (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hdet : ∀ x, IsSol K G x → detSupp K G x ≠ 0) : {x | IsSol K G x}.Finite := by
  let A := fun x : Fin n → ℝ => {i | 0 < x i}
  have system (x : Fin n → ℝ) (hx : IsSol K G x) :
      activeRows K G (A x) *ᵥ x = offset (A x) := by
    apply sub_eq_zero.mp
    rw [← endpoint_affine K G (A x) x (active_iff hx)]
    exact (endpoint_iff K G x).mpr hx
  refine Set.Finite.of_finite_image (f := A) (Set.toFinite _) ?_
  intro x hx y hy he
  have hd : (activeRows K G (A x)).det ≠ 0 := by
    change (activeRows K G {i | 0 < x i}).det ≠ 0
    rw [activeRows_det]
    exact hdet x hx
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [system x hx, he, system y hy]

/-- At a regular zero the signs of all coordinates of the affine input are locally constant. -/
private lemma endpoint_derivative (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : IsSol K G x) (hr : ∀ i, 1 + K * (G *ᵥ x) i ≠ 0) :
    DifferentiableAt ℝ (homotopy K G 1) x ∧
      (fderiv ℝ (homotopy K G 1) x).det = detSupp K G x := by
  let A := {i | 0 < x i}
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' (activeRows K G A))
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i, i ∈ A ↔ 0 < 1 + K * (G *ᵥ y) i := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun y => 1 + K * (G *ᵥ y) i) := by fun_prop
    rcases (hr i).lt_or_gt with hn | hp
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with y hy
      exact (active_iff hx i).trans (iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge (le_of_lt hy)))
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy
      exact (active_iff hx i).trans (iff_of_true hp hy)
  have hd : HasFDerivAt (homotopy K G 1) L x := by
    apply (L.hasFDerivAt.sub_const (offset A)).congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact endpoint_affine K G A y hy
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  change (LinearMap.toContinuousLinearMap (Matrix.toLin' (activeRows K G A))).det = _
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
  exact activeRows_det K G x

private lemma initial_derivative (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (homotopy K G 0) x ∧ (fderiv ℝ (homotopy K G 0) x).det = 1 := by
  have he : homotopy K G 0 = fun y => y - (1 : Fin n → ℝ) := by
    funext y i
    simp [homotopy]
  have hd : HasFDerivAt (homotopy K G 0) (ContinuousLinearMap.id ℝ _) x := by
    rw [he]
    exact hasFDerivAt_sub_const _
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  change LinearMap.det (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1
  exact LinearMap.det_id

theorem count_solutions (hdeg : DegreeInvariance n) (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hH : ¬ Homog K G)
    (hdet : ∀ x, IsSol K G x → detSupp K G x ≠ 0) (hreg : ∀ x, IsSol K G x → ∀ i, 1 + K * (G.mulVec x) i ≠ 0) :
    {x | IsSol K G x}.Finite ∧
      {x | IsSol K G x}.ncard = 1 + 2 * {x | IsSol K G x ∧ detSupp K G x < 0}.ncard := by
  have hf := solutions_finite K G hdet
  refine ⟨hf, ?_⟩
  have hc : Continuous (Function.uncurry (homotopy K G)) := by
    unfold Function.uncurry homotopy
    fun_prop
  have deg := hdeg (homotopy K G) hc (zeros_bounded K G hH)
    (fun x _ => ⟨(initial_derivative K G x).1, by rw [(initial_derivative K G x).2]; exact one_ne_zero⟩)
    (fun x hx => by
      have hs := (endpoint_iff K G x).mp hx
      obtain ⟨hd, he⟩ := endpoint_derivative K G x hs (hreg x hs)
      exact ⟨hd, by rw [he]; exact hdet x hs⟩)
  have hz : {x | homotopy K G 0 x = 0} = {(1 : Fin n → ℝ)} := by
    ext x
    rw [Set.mem_ofPred_eq, homotopy_zero_iff, Set.mem_singleton_iff]
    simp [funext_iff]
  have hs : {x | homotopy K G 1 x = 0} = {x | IsSol K G x} :=
    Set.ext fun x => endpoint_iff K G x
  rw [hz, finsum_mem_singleton, (initial_derivative K G 1).2, sign_pos zero_lt_one,
    SignType.coe_one, hs, finsum_mem_eq_finite_toFinset_sum _ hf] at deg
  have count : (1 : ℤ) = ∑ x ∈ hf.toFinset, (1 - if detSupp K G x < 0 then 2 else 0 : ℤ) := by
    refine deg.trans (Finset.sum_congr rfl ?_)
    intro x hx
    have sol : IsSol K G x := hf.mem_toFinset.mp hx
    rw [(endpoint_derivative K G x sol (hreg x sol)).2]
    rcases (hdet x sol).lt_or_gt with hn | hp
    · norm_num [sign_neg hn, hn]
    · rw [sign_pos hp, SignType.coe_one, ite_eq_right hp.not_gt, sub_zero]
  have hfneg : {x | IsSol K G x ∧ detSupp K G x < 0}.Finite :=
    hf.subset fun _ hx => hx.1
  have hfilter : hfneg.toFinset = hf.toFinset.filter (fun x => detSupp K G x < 0) := by
    ext x
    simp
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_filter (fun x => detSupp K G x < 0) (fun _ => (2 : ℤ)), ← hfilter] at count
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at count
  rw [Set.ncard_eq_toFinset_card _ hf, Set.ncard_eq_toFinset_card _ hfneg]
  omega

theorem existsUnique_solution (hdeg : DegreeInvariance n) (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hH : ¬ Homog K G)
    (hdet : ∀ x, IsSol K G x → 0 < detSupp K G x) (hreg : ∀ x, IsSol K G x → ∀ i, 1 + K * (G.mulVec x) i ≠ 0) :
    ∃! x, IsSol K G x := by
  have hc := (count_solutions hdeg K G hH (fun x hx => (hdet x hx).ne') hreg).2
  have he : {x | IsSol K G x ∧ detSupp K G x < 0} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (hdet x hx.1).not_gt hx.2
  rw [he, Set.ncard_empty, mul_zero, add_zero] at hc
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc
  refine ⟨x, ?_, ?_⟩
  · change x ∈ {y | IsSol K G y}
    exact hx.symm ▸ Set.mem_singleton x
  · intro y hy
    apply Set.mem_singleton_iff.mp
    rw [← hx]
    exact hy

theorem count_nonvacuous : ¬ Homog (1 : ℝ) (!![0, 1/2; -1/2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∃ x, IsSol 1 (!![0, 1/2; -1/2, 0] : Matrix (Fin 2) (Fin 2) ℝ) x) ∧
    (∀ x, IsSol 1 (!![0, 1/2; -1/2, 0] : Matrix (Fin 2) (Fin 2) ℝ) x → 0 < detSupp 1 !![0, 1/2; -1/2, 0] x ∧
      ∀ i, 1 + 1 * (Matrix.mulVec !![0, 1/2; -1/2, 0] x) i ≠ 0) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1/2; -1/2, 0]
  have m₀ (x : Fin 2 → ℝ) : (G *ᵥ x) 0 = 1/2 * x 1 := by
    simp [G, mulVec, dotProduct, Fin.sum_univ_two]
  have m₁ (x : Fin 2 → ℝ) : (G *ᵥ x) 1 = -1/2 * x 0 := by
    simp [G, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Homog 1 G
    rintro ⟨s, hs, x, hn, hx⟩
    have h₀ : 0 ≤ x 0 := by rw [hx 0]; exact le_max_left _ _
    have h₁ : x 1 = 0 := by
      rw [hx 1, m₁, mul_one]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs.1
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h₀))
    apply hn
    funext i
    fin_cases i
    · simpa [m₀, h₁] using hx 0
    · exact h₁
  · refine ⟨![6/5, 2/5], ?_⟩
    intro i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, max_def]
  · intro x hx
    change IsSol 1 G x at hx
    have ha := hx 0
    have hb := hx 1
    rw [m₀, one_mul] at ha
    rw [m₁, one_mul] at hb
    have h₀ : 0 ≤ x 0 := by rw [ha]; exact le_max_left _ _
    have h₁ : 0 ≤ x 1 := by rw [hb]; exact le_max_left _ _
    have hle : x 1 ≤ 1 := by
      rw [hb]
      exact max_le zero_le_one (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ 1 + 1/2 * x 1)] at ha
    have hp : ∀ i, 0 < 1 + 1 * (G *ᵥ x) i := by
      intro i
      fin_cases i
      · change 0 < 1 + 1 * (G *ᵥ x) 0
        rw [m₀]
        linarith
      · change 0 < 1 + 1 * (G *ᵥ x) 1
        rw [m₁]
        linarith
    refine ⟨?_, fun i => (hp i).ne'⟩
    have pos (i : Fin 2) : 0 < x i := (active_iff hx i).mpr (hp i)
    have hM : activeRows 1 G {i | 0 < x i} = 1 - G := by
      ext i j
      simp [activeRows, pos]
    change 0 < detSupp 1 G x
    rw [← activeRows_det, hM, Matrix.det_fin_two]
    norm_num [G, Matrix.one_apply]

end

end LVUnique
