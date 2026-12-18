import U11G_Model

/-!
# Slot segments: parts (b), (d), (e) of step 5
-/

noncomputable section

open Real MeasureTheory Set

namespace U11G

section Frob
variable {n N : ℕ}

/-! ### Frobenius norm -/

theorem frob_sq (W : ES n N →L[ℝ] VS n) :
    frob W ^ 2 = ∑ i : Fin n, ‖ContinuousLinearMap.adjoint W ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖ ^ 2 := by
  unfold frob
  rw [Real.sq_sqrt]
  · rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  · rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_nonneg (fun i _ => ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    positivity

theorem frob_nonneg (W : ES n N →L[ℝ] VS n) : 0 ≤ frob W := Real.sqrt_nonneg _

theorem norm_le_frob (W : ES n N →L[ℝ] VS n) (y : ES n N) : ‖W y‖ ≤ frob W * ‖y‖ := by
  have h1 : ‖W y‖ ^ 2 = ∑ i : Fin n, ‖inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i) (W y)‖ ^ 2 :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_right (W y)).symm
  have h2 : ‖W y‖ ^ 2 ≤ (frob W * ‖y‖) ^ 2 := by
    rw [h1, mul_pow, frob_sq, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← ContinuousLinearMap.adjoint_inner_left, Real.norm_eq_abs, sq_abs, ← mul_pow]
    exact sq_le_sq.2 ((abs_real_inner_le_norm _ y).trans (le_abs_self _))
  exact le_of_sq_le_sq (by simpa using h2) (by have := frob_nonneg W; positivity) |> fun h => by
    simpa using h

theorem frob_le (W : ES n N →L[ℝ] VS n) {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ (y : ES n N) (w : VS n), |inner ℝ (W y) w| ≤ c * ‖y‖ * ‖w‖) :
    frob W ≤ Real.sqrt n * c := by
  have hb : ∀ i : Fin n, ‖ContinuousLinearMap.adjoint W ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖ ≤ c := by
    intro i
    set v := ContinuousLinearMap.adjoint W ((EuclideanSpace.basisFun (Fin n) ℝ) i) with hv
    have h1 : ‖v‖ ^ 2 ≤ c * ‖v‖ := by
      have := hW v ((EuclideanSpace.basisFun (Fin n) ℝ) i)
      have e : inner ℝ (W v) ((EuclideanSpace.basisFun (Fin n) ℝ) i) = ‖v‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← hv, real_inner_self_eq_norm_sq]
      rw [e] at this
      simp at this
      linarith
    by_cases h0 : ‖v‖ = 0
    · rw [h0]; exact hc
    · have : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have : frob W ^ 2 ≤ (Real.sqrt n * c) ^ 2 := by
    rw [frob_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin n, ‖ContinuousLinearMap.adjoint W ((EuclideanSpace.basisFun (Fin n) ℝ) i)‖ ^ 2
        ≤ ∑ _i : Fin n, c ^ 2 := Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
      _ = n * c ^ 2 := by simp
  exact le_of_sq_le_sq this (by positivity)

end Frob
namespace SlotModel

variable {n N : ℕ} (M : SlotModel n N)

theorem hh_pos (hN : 2 ≤ N) : 0 < hh N := by
  have := (MlweConstants.h_facts (N := (N : ℝ)) (α := 0) (by exact_mod_cast (by omega : 1 ≤ N))
    le_rfl).1
  unfold hh; linarith

theorem uIcc_hh (hN : 2 ≤ N) : uIcc 0 (hh N) = Icc 0 (hh N) :=
  uIcc_of_le (hh_pos hN).le

theorem trE_cont : Continuous (fun T : ES n N →L[ℝ] ES n N => trE T) := by
  let b := stdOrthonormalBasis ℝ (ES n N)
  have : ∀ T : ES n N →L[ℝ] ES n N, trE T = ∑ i, inner ℝ (b i) (T (b i)) := by
    intro T; exact LinearMap.trace_eq_sum_inner T.toLinearMap b
  simp_rw [this]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact continuous_const.inner ((ContinuousLinearMap.apply ℝ (ES n N) (b i)).continuous)

theorem t_cont : ContinuousOn M.t (Icc 0 (hh N)) := by
  have h1 : ContinuousOn (fun μ => M.Ei ∘L M.Γ μ) (Icc 0 (hh N)) :=
    continuousOn_const.clm_comp M.Γ_cont
  have h2 := trE_cont.comp_continuousOn h1
  refine h2.congr ?_
  intro μ _
  simp [Function.comp, M.t_def]

theorem adj_cont : Continuous (fun T : VS n →L[ℝ] ES n N => ContinuousLinearMap.adjoint T) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := VS n) (F := ES n N)).continuous

theorem JG_cont : ContinuousOn (fun μ => ContinuousLinearMap.adjoint (M.J μ) ∘L M.Γ μ)
    (Icc 0 (hh N)) :=
  (adj_cont.comp_continuousOn M.J_cont).clm_comp M.Γ_cont


theorem Jint (hN : 2 ≤ N) :
    IntervalIntegrable (fun μ => (M.t μ * Real.exp μ) •
      (ContinuousLinearMap.adjoint (M.J μ) ∘L M.Γ μ)) volume 0 (hh N) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_hh hN]
  exact ((M.t_cont).mul Real.continuous_exp.continuousOn).smul (M.JG_cont)

theorem Jint_apply (hN : 2 ≤ N) (y : ES n N) :
    IntervalIntegrable (fun μ => (M.t μ * Real.exp μ) •
      (ContinuousLinearMap.adjoint (M.J μ) (M.Γ μ y))) volume 0 (hh N) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_hh hN]
  have h2 : ContinuousOn (fun μ => ContinuousLinearMap.adjoint (M.J μ) (M.Γ μ y))
      (Icc 0 (hh N)) := by
    have := (ContinuousLinearMap.apply ℝ (VS n) y).continuous.comp_continuousOn M.JG_cont
    simpa [Function.comp_def] using this
  exact ((M.t_cont).mul Real.continuous_exp.continuousOn).smul h2

theorem t2int (hN : 2 ≤ N) :
    IntervalIntegrable (fun μ => M.t μ ^ 2) volume 0 (hh N) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_hh hN]
  exact (M.t_cont).pow 2

theorem A_eq (hN : 2 ≤ N) :
    M.A = ((1 / 2 : ℝ) * M.Θ) • M.Pi M.u0 + M.W M.e0 := by
  have hpos := hh_pos hN
  have h1 : (∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) •
      ContinuousLinearMap.adjoint M.K (M.Γ μ M.e0)) =
      ∫ μ in (0 : ℝ)..hh N, (((1 / 2 : ℝ) * M.t μ ^ 2) • M.Pi M.u0 +
        (M.t μ * Real.exp μ) • ContinuousLinearMap.adjoint (M.J μ) (M.Γ μ M.e0)) := by
    apply intervalIntegral.integral_congr
    intro μ hμ
    rw [uIcc_hh hN] at hμ
    simp only [e0]
    rw [M.KG μ hμ]
    simp only [smul_add, smul_smul]
    congr 2
    have : Real.exp μ * Real.exp (-μ) = 1 := by rw [← Real.exp_add]; simp
    calc M.t μ * Real.exp μ * (1 / 2 * M.t μ * Real.exp (-μ))
        = 1 / 2 * M.t μ ^ 2 * (Real.exp μ * Real.exp (-μ)) := by ring
      _ = 1 / 2 * M.t μ ^ 2 := by rw [this]; ring
  have hi1 : IntervalIntegrable (fun μ => (((1 / 2 : ℝ) * M.t μ ^ 2) • M.Pi M.u0)) volume 0
      (hh N) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_hh hN]
    exact (continuousOn_const.mul (M.t_cont.pow 2)).smul continuousOn_const
  rw [A, h1, intervalIntegral.integral_add hi1 (M.Jint_apply hN M.e0),
    intervalIntegral.integral_smul_const, W]
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply (M.Jint hN)]
  rw [intervalIntegral.integral_const_mul, Θ]
  simp only [smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    smul_add, smul_smul]
  congr 1
  · congr 1; ring


theorem Θ_nonneg (hN : 2 ≤ N) : 0 ≤ M.Θ := by
  unfold Θ
  have := hh_pos hN
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg this.le (fun μ _ => sq_nonneg _))

theorem abs_t_int (hN : 2 ≤ N) :
    IntervalIntegrable (fun μ => |M.t μ|) volume 0 (hh N) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_hh hN]
  exact M.t_cont.abs

/-- Second moment bound: `(1/h) ∫ |t_i| ≤ Θ_i^{1/2}`. -/
theorem avg_abs_t_le (hN : 2 ≤ N) :
    (1 / hh N) * ∫ μ in (0 : ℝ)..hh N, |M.t μ| ≤ Real.sqrt M.Θ := by
  have hpos := hh_pos hN
  have hΘ := M.Θ_nonneg hN
  have key : ∀ s : ℝ, 0 < s → (1 / hh N) * ∫ μ in (0 : ℝ)..hh N, |M.t μ| ≤ (M.Θ / s + s) / 2 := by
    intro s hs
    have h1 : (∫ μ in (0 : ℝ)..hh N, |M.t μ|) ≤
        ∫ μ in (0 : ℝ)..hh N, ((M.t μ ^ 2 / s + s) / 2) := by
      apply intervalIntegral.integral_mono_on hpos.le (M.abs_t_int hN)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_hh hN]
        exact (((M.t_cont.pow 2).div_const s).add continuousOn_const).div_const 2
      · intro μ _
        have : 0 ≤ (|M.t μ| - s) ^ 2 := sq_nonneg _
        have e : M.t μ ^ 2 = |M.t μ| ^ 2 := (sq_abs _).symm
        rw [e, div_add' _ _ _ hs.ne', div_div, le_div_iff₀ (by positivity)]
        nlinarith
    have h2 : (∫ μ in (0 : ℝ)..hh N, ((M.t μ ^ 2 / s + s) / 2)) =
        ((∫ μ in (0 : ℝ)..hh N, M.t μ ^ 2) / s + hh N * s) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((M.t2int hN).div_const s) intervalIntegrable_const, intervalIntegral.integral_div]
      simp
    have h3 : (1 / hh N) * ((∫ μ in (0 : ℝ)..hh N, M.t μ ^ 2) / s + hh N * s) / 2 =
        (M.Θ / s + s) / 2 := by
      unfold Θ; field_simp
    calc (1 / hh N) * ∫ μ in (0 : ℝ)..hh N, |M.t μ|
        ≤ (1 / hh N) * ((∫ μ in (0 : ℝ)..hh N, M.t μ ^ 2) / s + hh N * s) / 2 := by
          rw [mul_div_assoc, ← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (M.Θ / s + s) / 2 := h3
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  have hs : 0 < Real.sqrt M.Θ + η := by positivity
  refine (key _ hs).trans ?_
  have hle : M.Θ / (Real.sqrt M.Θ + η) ≤ Real.sqrt M.Θ := by
    rw [div_le_iff₀ hs]
    nlinarith [Real.sq_sqrt hΘ, Real.sqrt_nonneg M.Θ]
  linarith


theorem sqrt2_21 : 21 * Real.sqrt 2 ≤ 30 := by
  have : Real.sqrt 2 ≤ 10 / 7 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

theorem exp_le_exp_h {μ : ℝ} (hμ : μ ∈ Icc 0 (hh N)) : Real.exp μ ≤ Real.exp (hh N) :=
  Real.exp_le_exp.2 hμ.2

/-- Step 5(d). -/
theorem lemma5d (hN : 2 ≤ N) {m' ε' : ℝ} (hmε : 0 ≤ m' * ε') (hb : M.Prop209b m' ε')
    (y : ES n N) {w : VS n} (hw : w ∈ M.spanX) :
    |inner ℝ (M.W y) w| ≤ 30 * m' * ε' * Real.exp (hh N) * Real.sqrt M.Θ * ‖y‖ * ‖w‖ := by
  have hpos := hh_pos hN
  set D : ℝ := 21 * m' * ε' * Real.sqrt 2 * ‖w‖ * ‖y‖ with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ m' * ε' := hmε
    rw [hD]; have := Real.sqrt_nonneg 2
    have h21 : 21 * m' * ε' = 21 * (m' * ε') := by ring
    rw [h21]; positivity
  -- the inner product as an average
  have hinner : inner ℝ (M.W y) w = (1 / hh N) * ∫ μ in (0 : ℝ)..hh N,
      (M.t μ * Real.exp μ) * inner ℝ (M.Γ μ (M.J μ w)) y := by
    have e1 : M.W y = (1 / hh N) • ∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) •
        ContinuousLinearMap.adjoint (M.J μ) (M.Γ μ y) := by
      rw [W, smul_apply, ContinuousLinearMap.intervalIntegral_apply (M.Jint hN)]
      simp
    have e2 : inner ℝ w (∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) •
        ContinuousLinearMap.adjoint (M.J μ) (M.Γ μ y)) =
        ∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) * inner ℝ (M.Γ μ (M.J μ w)) y := by
      have := (innerSL ℝ w).intervalIntegral_comp_comm (M.Jint_apply hN y)
      simp only [innerSL_apply_apply] at this
      rw [← this]
      refine intervalIntegral.integral_congr (fun μ _ => ?_)
      rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
      congr 1
      exact ((M.Γ_sa μ).isSymmetric (M.J μ w) y).symm
    rw [e1, real_inner_smul_left, real_inner_comm, e2]
  have hpt : ∀ μ ∈ Ioc (0 : ℝ) (hh N), ‖(M.t μ * Real.exp μ) * inner ℝ (M.Γ μ (M.J μ w)) y‖ ≤
      |M.t μ| * (Real.exp (hh N) * D) := by
    intro μ hμ
    have hμ' : μ ∈ Icc 0 (hh N) := ⟨hμ.1.le, hμ.2⟩
    have h1 : |inner ℝ (M.Γ μ (M.J μ w)) y| ≤ D := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := hb μ hμ' w hw
      rw [hD]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos μ)]
    calc |M.t μ| * Real.exp μ * |inner ℝ (M.Γ μ (M.J μ w)) y|
        ≤ |M.t μ| * Real.exp (hh N) * D := by
          have := exp_le_exp_h hμ'
          gcongr
      _ = |M.t μ| * (Real.exp (hh N) * D) := by ring
  have hint' : |∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) * inner ℝ (M.Γ μ (M.J μ w)) y| ≤
      (∫ μ in (0 : ℝ)..hh N, |M.t μ|) * (Real.exp (hh N) * D) := by
    have := intervalIntegral.norm_integral_le_of_norm_le hpos.le (Filter.Eventually.of_forall hpt)
      ((M.abs_t_int hN).mul_const _)
    rw [intervalIntegral.integral_mul_const] at this
    simpa using this
  rw [hinner, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / hh N)]
  have hcs := M.avg_abs_t_le hN
  have hexpD : 0 ≤ Real.exp (hh N) * D := by positivity
  calc 1 / hh N * |∫ μ in (0 : ℝ)..hh N, (M.t μ * Real.exp μ) * inner ℝ (M.Γ μ (M.J μ w)) y|
      ≤ 1 / hh N * ((∫ μ in (0 : ℝ)..hh N, |M.t μ|) * (Real.exp (hh N) * D)) := by gcongr
    _ = ((1 / hh N) * ∫ μ in (0 : ℝ)..hh N, |M.t μ|) * (Real.exp (hh N) * D) := by ring
    _ ≤ Real.sqrt M.Θ * (Real.exp (hh N) * D) := by gcongr
    _ ≤ Real.sqrt M.Θ * (Real.exp (hh N) * (30 * m' * ε' * ‖w‖ * ‖y‖)) := by
        gcongr
        rw [hD]
        have := sqrt2_21
        have h0 : 0 ≤ m' * ε' * ‖w‖ * ‖y‖ := by positivity
        nlinarith
    _ = 30 * m' * ε' * Real.exp (hh N) * Real.sqrt M.Θ * ‖y‖ * ‖w‖ := by ring


theorem Pi_norm_le (x : VS n) : ‖M.Pi x‖ ≤ ‖x‖ := by
  have h1 : ‖M.Pi x‖ ^ 2 ≤ ‖x‖ * ‖M.Pi x‖ := by
    have e : inner ℝ (M.Pi x) (M.Pi x) = inner ℝ x (M.Pi x) := by
      have h3 : inner ℝ (M.Pi (M.Pi x)) x = inner ℝ (M.Pi x) (M.Pi x) :=
        M.Pi_sa.isSymmetric (M.Pi x) x
      have h2 : M.Pi (M.Pi x) = M.Pi x := by
        have := congrArg (fun T : VS n →L[ℝ] VS n => T x) M.Pi_idem
        simpa using this
      rw [h2] at h3
      rw [← h3, real_inner_comm]
    rw [← real_inner_self_eq_norm_sq, e]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases h0 : ‖M.Pi x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have : 0 < ‖M.Pi x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem norm_e0 : ‖M.e0‖ = ‖M.e‖ := by
  simp [e0, WithLp.prod_norm_eq_of_L2]

theorem slotNorm_le (hN : 2 ≤ N) (hΘ : 0 < M.Θ) :
    M.slotNorm ((2 / M.Θ) • M.A - M.Pi M.u0) ≤ (2 / M.Θ) * frob M.W := by
  have e : (2 / M.Θ) • M.A - M.Pi M.u0 = (2 / M.Θ) • M.W M.e0 := by
    rw [M.A_eq hN, smul_add, smul_smul]
    have : 2 / M.Θ * (1 / 2 * M.Θ) = 1 := by field_simp
    rw [this, one_smul]; abel
  have hfr := norm_le_frob M.W M.e0
  rw [slotNorm, e, norm_e0] at *
  have hP := M.Pi_norm_le ((2 / M.Θ) • M.W M.e0)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hP
  have hs := Real.sqrt_nonneg ((N : ℝ) / 2)
  calc Real.sqrt ((N : ℝ) / 2) * ‖M.Pi ((2 / M.Θ) • M.W M.e0)‖
      ≤ Real.sqrt ((N : ℝ) / 2) * (2 / M.Θ * ‖M.W M.e0‖) := by gcongr
    _ ≤ Real.sqrt ((N : ℝ) / 2) * (2 / M.Θ * (frob M.W * ‖M.e‖)) := by gcongr
    _ = (2 / M.Θ) * frob M.W * (Real.sqrt ((N : ℝ) / 2) * ‖M.e‖) := by ring
    _ = (2 / M.Θ) * frob M.W := by rw [M.e_norm, mul_one]

/-- Step 5(b): the segment is decodable, or `Θ_i < θ₀`, or `‖W_i‖_F > Θ_i/16`. -/
theorem lemma5b (hN : 2 ≤ N) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    M.Decodable ϖ ∨ M.Θ < theta0 N ϖ ∨ M.Θ / 16 < frob M.W := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hθ : 0 < theta0 N ϖ := by
    unfold theta0; have := hh_pos hN; positivity
  have hΘ : 0 < M.Θ := lt_of_lt_of_le hθ h2
  refine h1 ⟨by linarith, ?_⟩
  refine (M.slotNorm_le hN hΘ).trans ?_
  calc 2 / M.Θ * frob M.W ≤ 2 / M.Θ * (M.Θ / 16) := by gcongr
    _ = 1 / 8 := by field_simp; norm_num

/-- The change of `ln F` along the segment is at most `h Θ^{1/2}`. -/
theorem lnF_change (hN : 2 ≤ N) : |M.lnF (hh N) - M.lnF 0| ≤ hh N * Real.sqrt M.Θ := by
  have hpos := hh_pos hN
  have hcont : ContinuousOn M.lnF (Icc 0 (hh N)) := fun μ hμ =>
    (M.lnF_deriv μ hμ).continuousWithinAt
  have hder : ∀ x ∈ Ioo (0 : ℝ) (hh N), HasDerivWithinAt M.lnF (M.t x) (Ioi x) x := by
    intro x hx
    have := (M.lnF_deriv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact this.hasDerivWithinAt
  have hti : IntervalIntegrable M.t volume 0 (hh N) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_hh hN]; exact M.t_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpos.le hcont hder hti
  rw [← hftc]
  have h1 := intervalIntegral.abs_integral_le_integral_abs hpos.le (f := M.t) (μ := volume)
  have h2 := M.avg_abs_t_le hN
  have h3 : (∫ μ in (0 : ℝ)..hh N, |M.t μ|) ≤ hh N * Real.sqrt M.Θ := by
    have := mul_le_mul_of_nonneg_left h2 hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at this
    exact this
  exact h1.trans h3

theorem gap_small {ϖ C m' ε' : ℝ} {n : ℕ} (hn : 16 ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC : 12 ≤ C)
    (hm' : 0 < m') (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * hh N)) :
    m' * ε' * (C * n ^ 3 * hh N) ≤ ϖ := by
  have hpos := hh_pos hN
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < C * (n : ℝ) ^ 3 * m' * hh N := by positivity
  have := (le_div_iff₀ hd).1 hε'
  nlinarith

/-- Step 5(e), first part: smooth implies `Θ_i ≥ θ₀`. -/
theorem theta_ge {ϖ C m' ε' : ℝ} (hn : 16 ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC : 12 ≤ C)
    (hm' : 0 < m') (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * hh N)) (hc : M.Prop209c m' ε')
    (hsm : M.Smooth) (hgap : ϖ ≤ |M.lnF0 (hh N) - M.lnF0 0|) :
    theta0 N ϖ ≤ M.Θ := by
  have hpos := hh_pos hN
  by_contra hlt
  push Not at hlt
  have h5c := MlweConstants.step5c hpos hϖ hlt
  have hend := MlweConstants.endpoint (a0 := M.lnF 0) (a1 := M.lnF (hh N)) (b0 := M.lnF0 0)
    (b1 := M.lnF0 (hh N)) (ϖ := ϖ) (lt_of_le_of_lt (M.lnF_change hN) h5c) hgap
  have hgs := gap_small (N := N) hn hN hϖ hC hm' hε'
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hh1 : 1 ≤ hh N := (MlweConstants.h_facts (N := (N : ℝ)) (α := 0)
    (by exact_mod_cast (by omega : 1 ≤ N)) le_rfl).1
  have hsmall : 3 * m' * ε' < ϖ / 4 := by
    have h4 : (4096 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hn' 3
      norm_num at this; linarith
    have hK : (4096 : ℝ) ≤ C * (n : ℝ) ^ 3 * hh N := by
      have : (12 : ℝ) * 4096 ≤ C * (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    rcases le_or_gt (m' * ε') 0 with hle | hgt
    · linarith
    · nlinarith
  have e0 := hc hsm 0 ⟨le_rfl, hpos.le⟩
  have eh := hc hsm (hh N) ⟨hpos.le, le_rfl⟩
  rcases hend with h | h
  · linarith
  · linarith

/-- Step 5(e), second part: `‖W_i‖_F ≤ Θ_i/16` under smoothness. -/
theorem frob_small {ϖ C m' ε' : ℝ} (hn : 16 ≤ n) (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ)
    (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε') (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * hh N))
    (hb : M.Prop209b m' ε') (hspan : M.spanX = ⊤) (hθ : theta0 N ϖ ≤ M.Θ) :
    frob M.W ≤ M.Θ / 16 := by
  have hpos := hh_pos hN
  have hgs := gap_small (N := N) hn hN hϖ hC hm' hε'
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hmε : 0 ≤ m' * ε' := by positivity
  set c : ℝ := 30 * m' * ε' * Real.exp (hh N) * Real.sqrt M.Θ with hc
  have hΘ0 : 0 ≤ M.Θ := M.Θ_nonneg hN
  have hc0 : 0 ≤ c := by
    have h' : 30 * m' * ε' = 30 * (m' * ε') := by ring
    rw [hc, h']; positivity
  have hF : frob M.W ≤ Real.sqrt n * c := by
    refine frob_le M.W hc0 (fun y w => ?_)
    have := M.lemma5d hN hmε hb y (hspan ▸ Submodule.mem_top : w ∈ M.spanX)
    rw [hc]
    calc |inner ℝ (M.W y) w|
        ≤ 30 * m' * ε' * Real.exp (hh N) * Real.sqrt M.Θ * ‖y‖ * ‖w‖ := this
      _ = _ := by ring
  refine hF.trans ?_
  have hexp := (MlweConstants.h_facts (N := (N : ℝ)) (α := 0)
    (by exact_mod_cast (by omega : 1 ≤ N)) le_rfl).2.1
  have hsN : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ n))
  have hexp' : Real.exp (hh N) ≤ 3 * Real.sqrt n := by unfold hh; linarith
  set s := Real.sqrt M.Θ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hΘs : M.Θ = s ^ 2 := (Real.sq_sqrt hΘ0).symm
  have hsθ : ϖ / (2 * hh N) ≤ s := by
    have : Real.sqrt (theta0 N ϖ) ≤ s := Real.sqrt_le_sqrt hθ
    have e : Real.sqrt (theta0 N ϖ) = ϖ / (2 * hh N) := by
      unfold theta0; exact Real.sqrt_sq (by positivity)
    linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hK : 16 * (Real.sqrt n * (30 * m' * ε' * Real.exp (hh N))) ≤ ϖ / (2 * hh N) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt n * (30 * m' * ε' * Real.exp (hh N)) ≤
        Real.sqrt n * (30 * m' * ε' * (3 * Real.sqrt n)) := by gcongr
    have h2 : Real.sqrt n * (30 * m' * ε' * (3 * Real.sqrt n)) = 90 * n * (m' * ε') := by
      linear_combination (90 * m' * ε') * hsq
    have hn3 : (2880 : ℝ) ≤ C * n ^ 2 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n * (m' * ε') * hh N := by positivity
    nlinarith
  have hfin : 16 * (Real.sqrt n * (30 * m' * ε' * Real.exp (hh N))) ≤ s := hK.trans hsθ
  rw [hΘs]
  calc Real.sqrt n * c = (Real.sqrt n * (30 * m' * ε' * Real.exp (hh N))) * s := by rw [hc]; ring
    _ ≤ (s / 16) * s := by gcongr; linarith
    _ = s ^ 2 / 16 := by ring

/-- Step 5(e). If `X` is `σ₀/2`-smooth and `span X(σ₀/2) = V`, then the slot segment is
decodable. -/
theorem lemma5e {ϖ C m' ε' : ℝ} (hn : 16 ≤ n) (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ)
    (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε') (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * hh N))
    (hb : M.Prop209b m' ε') (hc : M.Prop209c m' ε') (hsm : M.Smooth) (hspan : M.spanX = ⊤)
    (hgap : ϖ ≤ |M.lnF0 (hh N) - M.lnF0 0|) :
    M.Decodable ϖ := by
  have hθ := M.theta_ge hn hN hϖ hC hm' hε' hc hsm hgap
  have hF := M.frob_small hn h2N hN hϖ hC hm' hε0 hε' hb hspan hθ
  rcases M.lemma5b hN hϖ with h | h | h
  · exact h
  · linarith
  · linarith

end SlotModel

end U11G
