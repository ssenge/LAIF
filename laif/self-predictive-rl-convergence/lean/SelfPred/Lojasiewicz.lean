import SelfPred.Generic2
import SelfPred.Inertia

/-!
# Linear self-predictive learning: convergence from the gradient inequality

* `linearODEGlobal`: global solutions of linear matrix differential equations with continuous coefficients;
* `GradientInequality`: the gradient inequality for real-analytic functions;
* `lojasiewicz_limit_of_flow`: every solution from an orthonormal frame converges to a point where the field vanishes;
* primed versions of the convergence theorems, with `GradientInequality` in place of convergence of the flow.

The analytic function used is `g(X) = tr(M S⁻¹ M S⁻¹) / 4` with `M = Xᵀ T X` and `S = Xᵀ X`, defined where `S`
is invertible. Its gradient at an orthonormal frame is the vector field of the dynamics.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace

namespace SelfPred

/-! ### Global solutions of linear differential equations -/

section LinearODE

open scoped Matrix.Norms.Operator

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The iterated integrals of the Picard series. -/
private noncomputable def picard (A : ℝ → Matrix k k ℝ) (s : ℝ) : ℕ → ℝ → Matrix k k ℝ
  | 0 => fun _ => 1
  | m + 1 => fun t => ∫ u in s..t, A u * picard A s m u

private lemma picard_cont {A : ℝ → Matrix k k ℝ} (hA : Continuous A) (s : ℝ) (m : ℕ) :
    Continuous (picard A s m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact intervalIntegral.continuous_primitive (fun a b => (hA.mul ih).intervalIntegrable a b) s

private lemma picard_deriv {A : ℝ → Matrix k k ℝ} (hA : Continuous A) (s : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (picard A s (m + 1)) (A t * picard A s m t) t :=
  ((hA.mul (picard_cont hA s m)).integral_hasStrictDerivAt s t).hasDerivAt

private lemma abs_integral_pow (s t : ℝ) (m : ℕ) :
    |∫ u in s..t, |u - s| ^ m| = |t - s| ^ (m + 1) / (m + 1) := by
  have h0 : ∫ u in s..t, |u - s| ^ m = ∫ v in (0:ℝ)..(t - s), |v| ^ m := by
    rw [intervalIntegral.integral_comp_sub_right (fun v => |v| ^ m), sub_self]
  rw [h0]
  have key : ∀ d : ℝ, 0 ≤ d → ∫ v in (0:ℝ)..d, |v| ^ m = d ^ (m + 1) / (m + 1) := by
    intro d hd
    rw [intervalIntegral.integral_congr (g := fun v => v ^ m), integral_pow]
    · simp
    · intro v hv
      rw [Set.uIcc_of_le hd] at hv
      simp only [abs_of_nonneg hv.1]
  have hnn : ∀ d : ℝ, 0 ≤ d → (0:ℝ) ≤ d ^ (m + 1) / (m + 1) := fun d hd => by positivity
  rcases le_total 0 (t - s) with h | h
  · rw [key _ h, abs_of_nonneg (hnn _ h), abs_of_nonneg h]
  · have h' : 0 ≤ -(t - s) := by linarith
    have h2 : ∫ v in (0:ℝ)..(t - s), |v| ^ m = -∫ v in (0:ℝ)..(-(t - s)), |v| ^ m := by
      have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := -(t - s)) (fun v : ℝ => |v| ^ m)
      simp only [abs_neg, neg_neg, neg_zero] at h3
      rw [h3, intervalIntegral.integral_symm]
    rw [h2, abs_neg, key _ h', abs_of_nonneg (hnn _ h'), abs_of_nonpos h]

private lemma picard_bound {A : ℝ → Matrix k k ℝ} (hA : Continuous A) (s R M : ℝ)
    (hM : ∀ u, |u - s| ≤ R → ‖A u‖ ≤ M) (m : ℕ) :
    ∀ t, |t - s| ≤ R → ‖picard A s m t‖ ≤ ‖(1 : Matrix k k ℝ)‖ * (M * |t - s|) ^ m / m.factorial := by
  induction m with
  | zero => intro t _; simp [picard]
  | succ m ih =>
    intro t ht
    have hR : 0 ≤ R := (abs_nonneg _).trans ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s (by simpa using hR))
    set c := M * (‖(1 : Matrix k k ℝ)‖ * M ^ m / m.factorial) with hc
    have hb : ∀ᵐ u, u ∈ Set.uIoc s t → ‖A u * picard A s m u‖ ≤ c * |u - s| ^ m := by
      refine Eventually.of_forall fun u hu => ?_
      have hu' : |u - s| ≤ R :=
        (Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)).trans ht
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hM u hu') (ih u hu') (norm_nonneg _) hM0).trans (le_of_eq ?_)
      rw [hc, mul_pow]; ring
    have h := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume)
      ((ae_restrict_iff' measurableSet_uIoc).2 hb)
      ((continuous_const.mul ((continuous_id.sub continuous_const).abs.pow m)).intervalIntegrable s t)
    refine h.trans (le_of_eq ?_)
    have hc0 : 0 ≤ c := by positivity
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc0, abs_integral_pow, hc,
      Nat.factorial_succ, mul_pow]
    push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Global existence for linear matrix differential equations with continuous coefficients. -/
theorem linearODEGlobal : LinearODEGlobal k := by
  intro A hA s
  have key : ∀ t, HasDerivAt (fun t => 1 + ∑' m, picard A s (m + 1) t)
      (A t * (1 + ∑' m, picard A s (m + 1) t)) t ∧ (t = s → ∑' m, picard A s (m + 1) t = 0) := by
    intro t
    set R := |t - s| + 1 with hR
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := s - R) (b := s + R)).exists_bound_of_continuousOn hA.continuousOn
    have hM' : ∀ u, |u - s| ≤ R → ‖A u‖ ≤ M := fun u hu =>
      hM u ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
    have hR0 : 0 ≤ R := by positivity
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' s (by simpa using hR0))
    set v : ℕ → ℝ := fun m => ‖(1 : Matrix k k ℝ)‖ * ((M * R) ^ m / m.factorial) with hv
    have hvs : Summable v := (Real.summable_pow_div_factorial (M * R)).mul_left _
    have hb : ∀ m u, |u - s| ≤ R → ‖picard A s m u‖ ≤ v m := by
      intro m u hu
      refine (picard_bound hA s R M hM' m u hu).trans ?_
      show _ ≤ ‖(1 : Matrix k k ℝ)‖ * ((M * R) ^ m / m.factorial)
      rw [mul_div_assoc]
      gcongr
    have hmem : ∀ u ∈ Set.Ioo (s - R) (s + R), |u - s| ≤ R := fun u hu =>
      abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsum : ∀ u, |u - s| ≤ R → Summable fun m => picard A s m u := fun u hu =>
      Summable.of_norm_bounded hvs fun m => hb m u hu
    have hts : t ∈ Set.Ioo (s - R) (s + R) := by
      have h := abs_lt.1 (show |t - s| < R by rw [hR]; linarith)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hss : s ∈ Set.Ioo (s - R) (s + R) := by
      have : 0 < R := by positivity
      exact ⟨by linarith, by linarith⟩
    have h0 : ∀ m, picard A s (m + 1) s = 0 := fun m => by simp [picard]
    have hd := hasDerivAt_tsum_of_isPreconnected (u := fun m => M * v m)
      (g := fun m => picard A s (m + 1)) (g' := fun m u => A u * picard A s m u)
      (hvs.mul_left M) isOpen_Ioo isPreconnected_Ioo (fun m u _ => picard_deriv hA s m u)
      (fun m u hu => (norm_mul_le _ _).trans
        (mul_le_mul (hM' u (hmem u hu)) (hb m u (hmem u hu)) (norm_nonneg _) hM0))
      hss (by simp only [h0]; exact summable_zero) hts
    have htR := hmem t hts
    have hsplit : ∑' m, picard A s m t = 1 + ∑' m, picard A s (m + 1) t := (hsum t htR).tsum_eq_zero_add
    refine ⟨?_, fun h => by simp [h, h0]⟩
    rw [← hsplit, ← (hsum t htR).tsum_mul_left]
    exact hd.const_add 1
  refine ⟨fun t => 1 + ∑' m, picard A s (m + 1) t, ?_, fun t i j => ?_⟩
  · show 1 + ∑' m, picard A s (m + 1) s = 1
    rw [(key s).2 rfl, add_zero]
  · exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t (key t).1

end LinearODE

/-! ### The gradient inequality -/

/-- The gradient inequality for real-analytic functions (S. Łojasiewicz, Sur les trajectoires du gradient d'une
fonction analytique, Seminari di Geometria, Bologna, 1984; also Ensembles semi-analytiques, IHES, 1965): for every
real-analytic `g` on an open set `U` of `ℝ^d` and every critical point `a ∈ U` there are a neighbourhood `V` of `a`,
a constant `C > 0` and an exponent `θ ∈ [1/2, 1)` with `|g x - g a| ^ θ ≤ C ‖∇g x‖` on `V`. -/
def GradientInequality : Prop :=
  ∀ (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))), IsOpen U → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
    AnalyticOnNhd ℝ g U → ∀ a ∈ U, ∇ g a = 0 →
      ∃ V ∈ 𝓝 a, ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ V, |g x - g a| ^ θ ≤ C * ‖∇ g x‖

/-- A solution of `x' = ∇g(x)` that stays in a compact subset of the domain of analyticity converges to a critical
point. -/
theorem gradient_flow_tendsto (hgrad : GradientInequality) {d : ℕ} {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AnalyticOnNhd ℝ g U) (hK : IsCompact K)
    (hKU : K ⊆ U) {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ t, HasDerivAt x (∇ g (x t)) t)
    (hxK : ∀ t, x t ∈ K) : ∃ a ∈ K, Tendsto x atTop (𝓝 a) ∧ ∇ g a = 0 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hgc : ContinuousOn (∇ g) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hg.fderiv.continuousOn
  set h : ℝ → ℝ := fun t => g (x t) with hh
  have hhd : ∀ t, HasDerivAt h (‖∇ g (x t)‖ ^ 2) t := by
    intro t
    have h1 := (hg (x t) (hKU (hxK t))).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hx t)
    refine h1.congr_deriv ?_
    rw [← real_inner_self_eq_norm_sq]
    exact (InnerProductSpace.toDual_symm_apply (x := ∇ g (x t)) (y := fderiv ℝ g (x t))).symm
  have hmono : Monotone h := monotone_of_deriv_nonneg (fun t => (hhd t).differentiableAt)
    fun t => by rw [(hhd t).deriv]; positivity
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun m : ℕ => x m) fun m => hxK _
  set τ : ℕ → ℝ := fun m => (φ m : ℝ) with hτ
  have hτt : Tendsto τ atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hxτ : Tendsto (fun m => x (τ m)) atTop (𝓝 a) := hlim
  have haU := hKU haK
  have hhτ : Tendsto (fun m => h (τ m)) atTop (𝓝 (g a)) := (hg a haU).continuousAt.tendsto.comp hxτ
  have hle : ∀ t, h t ≤ g a := fun t =>
    ge_of_tendsto hhτ ((hτt.eventually (eventually_ge_atTop t)).mono fun m hm => hmono hm)
  have hhlim : Tendsto h atTop (𝓝 (g a)) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun t => (hle t).trans_lt hb⟩
    obtain ⟨m, hm⟩ := (hhτ.eventually (lt_mem_nhds hb)).exists
    exact (eventually_ge_atTop (τ m)).mono fun t ht => hm.trans_le (hmono ht)
  -- the limit point is critical
  have hcrit : ∇ g a = 0 := by
    by_contra hne
    set c := ‖∇ g a‖ with hc
    have hc0 : 0 < c := norm_pos_iff.2 hne
    have hca : ContinuousAt (fun y => ‖∇ g y‖) a := (hgc.continuousAt (hU.mem_nhds haU)).norm
    have hev : ∀ᶠ y in 𝓝 a, c / 2 < ‖∇ g y‖ ∧ ‖∇ g y‖ < 2 * c :=
      (hca.eventually (lt_mem_nhds (show c / 2 < c by linarith))).and
        (hca.eventually (gt_mem_nhds (show c < 2 * c by linarith)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set δ := r / (8 * c) with hδ
    have hδ0 : 0 < δ := by positivity
    have hstep : ∀ t, dist (x t) a < r / 2 → h t + c ^ 2 / 4 * δ ≤ g a := by
      intro t ht
      have hstay : ∀ u ∈ Set.Icc t (t + δ), x u ∈ Metric.ball a r := by
        intro u hu
        by_contra hout
        set B := Set.Icc t u ∩ x ⁻¹' (Metric.ball a r)ᶜ with hB
        have hBc : IsClosed B := isClosed_Icc.inter (Metric.isOpen_ball.isClosed_compl.preimage hxc)
        have hBb : BddBelow B := ⟨t, fun w hw => hw.1.1⟩
        have hBn : B.Nonempty := ⟨u, ⟨hu.1, le_rfl⟩, hout⟩
        have h1 := hBc.csInf_mem hBn hBb
        set t1 := sInf B with ht1
        have hin : ∀ w ∈ Set.Ico t t1, x w ∈ Metric.ball a r := by
          intro w hw
          by_contra hw'
          have : w ∈ B := ⟨⟨hw.1, hw.2.le.trans h1.1.2⟩, hw'⟩
          exact absurd (csInf_le hBb this) (not_le.2 hw.2)
        have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := x) (C := 2 * c) (a := t) (b := t1)
          (fun w _ => (hx w).hasDerivWithinAt) (fun w hw => (hball _ (hin w hw)).2.le) t1 ⟨h1.1.1, le_rfl⟩
        have h3 : 2 * c * (t1 - t) ≤ r / 4 := by
          have : t1 - t ≤ δ := by linarith [h1.1.2, hu.2]
          refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
          rw [hδ]; field_simp; ring
        apply h1.2
        rw [Metric.mem_ball]
        have h4 := dist_triangle (x t1) (x t) a
        rw [dist_eq_norm (x t1) (x t)] at h4
        linarith
      have h5 : c ^ 2 / 4 * ((t + δ) - t) ≤ h (t + δ) - h t := by
        refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t (t + δ))
          (fun w _ => (hhd w).continuousAt.continuousWithinAt)
          (fun w _ => (hhd w).differentiableAt.differentiableWithinAt) (fun w hw => ?_)
          t ⟨le_rfl, by linarith⟩ (t + δ) ⟨by linarith, le_rfl⟩ (by linarith)
        rw [(hhd w).deriv]
        have h6 := (hball _ (hstay w (interior_subset hw))).1
        nlinarith
      have h7 : (t + δ) - t = δ := by ring
      rw [h7] at h5
      linarith [hle (t + δ)]
    have hpos : 0 < c ^ 2 / 4 * δ := by positivity
    obtain ⟨m, hm1, hm2⟩ := ((hxτ.eventually (Metric.ball_mem_nhds a (half_pos hr))).and
      (hhτ.eventually (lt_mem_nhds (show g a - c ^ 2 / 4 * δ < g a by linarith)))).exists
    have := hstep (τ m) hm1
    linarith
  refine ⟨a, haK, ?_, hcrit⟩
  -- the length estimate
  by_cases hcase : ∃ t0, h t0 = g a
  · obtain ⟨t0, ht0⟩ := hcase
    have hconst : ∀ t, t0 ≤ t → h t = g a := fun t ht => le_antisymm (hle t) (ht0 ▸ hmono ht)
    have hv : ∀ t, t0 < t → ∇ g (x t) = 0 := by
      intro t ht
      have h1 : h =ᶠ[𝓝 t] fun _ => g a := (eventually_gt_nhds ht).mono fun u hu => hconst u hu.le
      have h2 := (hhd t).unique ((hasDerivAt_const t (g a)).congr_of_eventuallyEq h1)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    have hxconst : ∀ t, t0 + 1 ≤ t → x t = x (t0 + 1) := by
      intro t ht
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := x) (C := 0) (a := t0 + 1) (b := t)
        (fun w _ => (hx w).hasDerivWithinAt)
        (fun w hw => by rw [hv w (by linarith [hw.1]), norm_zero]) t ⟨ht, le_rfl⟩
      rw [zero_mul] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    have heq : x (t0 + 1) = a := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hxτ
      exact (hτt.eventually (eventually_ge_atTop (t0 + 1))).mono fun m hm => (hxconst _ hm).symm
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop (t0 + 1)).mono fun t ht => by rw [hxconst t ht, heq]
  · have hlt : ∀ t, h t < g a := fun t => lt_of_le_of_ne (hle t) fun e => hcase ⟨t, e⟩
    obtain ⟨V, hV, C, hC, θ, hθ, hθ1, hineq⟩ := hgrad d U hU g hg a haU hcrit
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
    have h1θ : 0 < 1 - θ := by linarith
    set L := C / (1 - θ) with hL
    have hL0 : 0 < L := by positivity
    set ψ : ℝ → ℝ := fun t => L * (g a - h t) ^ (1 - θ) with hψ
    set ψ' : ℝ → ℝ := fun t => L * (-(‖∇ g (x t)‖ ^ 2) * (1 - θ) * (g a - h t) ^ (1 - θ - 1)) with hψ'
    have hψd : ∀ t, HasDerivAt ψ (ψ' t) t := fun t =>
      (((hhd t).const_sub (g a)).rpow_const (Or.inl (sub_pos.2 (hlt t)).ne')).const_mul L
    have hψ0 : ∀ t, 0 ≤ ψ t := fun t =>
      mul_nonneg hL0.le (Real.rpow_nonneg (sub_pos.2 (hlt t)).le _)
    have hψlim : Tendsto ψ atTop (𝓝 0) := by
      have h2 : Tendsto (fun t => g a - h t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := g a)).sub hhlim
      have h3 := (h2.rpow_const (p := 1 - θ) (Or.inr h1θ.le)).const_mul L
      rwa [Real.zero_rpow h1θ.ne', mul_zero] at h3
    have hspeed : ∀ t, x t ∈ Metric.ball a r → ‖∇ g (x t)‖ ≤ -ψ' t := by
      intro t ht
      have h2 := hineq _ (hball ht)
      have hu : 0 < g a - h t := sub_pos.2 (hlt t)
      rw [abs_sub_comm, abs_of_pos hu] at h2
      have hp : 0 < (g a - h t) ^ θ := Real.rpow_pos_of_pos hu _
      have he : -ψ' t = C * ‖∇ g (x t)‖ ^ 2 / (g a - h t) ^ θ := by
        have e1 : (g a - h t) ^ (1 - θ - 1) = ((g a - h t) ^ θ)⁻¹ := by
          rw [show 1 - θ - 1 = -θ by ring, Real.rpow_neg hu.le]
        simp only [hψ', hL, e1]
        field_simp
      rw [he, le_div_iff₀ hp]
      have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (∇ g (x t)))
      nlinarith
    have htrap : ∀ t1, dist (x t1) a + ψ t1 < r → ∀ t, t1 ≤ t → dist (x t) a ≤ dist (x t1) a + ψ t1 := by
      intro t1 ht1
      have hbound : ∀ u, t1 ≤ u → (∀ w ∈ Set.Ico t1 u, x w ∈ Metric.ball a r) →
          dist (x u) a ≤ dist (x t1) a + ψ t1 := by
        intro u hu hin
        have h2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun w => x w - x t1)
          (f' := fun w => ∇ g (x w)) (a := t1) (b := u) (B := fun w => ψ t1 - ψ w) (B' := fun w => -ψ' w)
          (hxc.sub continuous_const).continuousOn (fun w _ => ((hx w).sub_const _).hasDerivWithinAt)
          (by simp) (fun w => (hψd w).const_sub _) (fun w hw => hspeed w (hin w hw))
          (x := u) ⟨hu, le_rfl⟩
        have h3 := dist_triangle (x u) (x t1) a
        rw [dist_eq_norm (x u) (x t1)] at h3
        linarith [hψ0 u]
      intro t ht
      refine hbound t ht fun w hw => ?_
      by_contra hout
      set B := Set.Icc t1 w ∩ x ⁻¹' (Metric.ball a r)ᶜ with hB
      have hBc : IsClosed B := isClosed_Icc.inter (Metric.isOpen_ball.isClosed_compl.preimage hxc)
      have hBb : BddBelow B := ⟨t1, fun z hz => hz.1.1⟩
      have hBn : B.Nonempty := ⟨w, ⟨hw.1, le_rfl⟩, hout⟩
      have h1 := hBc.csInf_mem hBn hBb
      have h2 := hbound (sInf B) h1.1.1 fun z hz => by
        by_contra hz'
        have : z ∈ B := ⟨⟨hz.1, hz.2.le.trans h1.1.2⟩, hz'⟩
        exact absurd (csInf_le hBb this) (not_le.2 hz.2)
      exact h1.2 (Metric.mem_ball.2 (h2.trans_lt ht1))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hsmall : Tendsto (fun m => dist (x (τ m)) a + ψ (τ m)) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hxτ).add (hψlim.comp hτt)
      rwa [add_zero] at this
    obtain ⟨m, hm⟩ := (hsmall.eventually (gt_mem_nhds (lt_min hr hε))).exists
    exact (eventually_ge_atTop (τ m)).mono fun t ht =>
      (htrap (τ m) (hm.trans_le (min_le_left _ _)) t ht).trans_lt (hm.trans_le (min_le_right _ _))

/-! ### The analytic function behind the flow -/

/-- All entries of a matrix-valued function are analytic at a point. -/
def AnEnt {E m l : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → Matrix m l ℝ) (x : E) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun y => F y i j) x

section AnEnt

variable {E m l p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype l] [Fintype p]
  [DecidableEq m] {x : E}

lemma AnEnt.mul {F : E → Matrix m l ℝ} {G : E → Matrix l p ℝ} (hF : AnEnt F x) (hG : AnEnt G x) :
    AnEnt (fun y => F y * G y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun r _ => (hF i r).mul (hG r j)

lemma AnEnt.transpose {F : E → Matrix m l ℝ} (hF : AnEnt F x) : AnEnt (fun y => (F y)ᵀ) x :=
  fun i j => hF j i

lemma AnEnt.det {F : E → Matrix m m ℝ} (hF : AnEnt F x) : AnalyticAt ℝ (fun y => (F y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hF _ _)

lemma AnEnt.inv {F : E → Matrix m m ℝ} (hF : AnEnt F x) (h : (F x).det ≠ 0) :
    AnEnt (fun y => (F y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine (hF.det.inv h).mul (AnEnt.det (F := fun y => (F y).updateRow j (Pi.single i 1)) fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]; exact hF a b

end AnEnt

section Ambient

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The matrix with the coordinates of a vector of `ℝ^(n k)`. -/
noncomputable def toM (x : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) : Matrix n k ℝ :=
  Matrix.of fun i j => x (Fintype.equivFin (n × k) (i, j))

/-- The coordinates of a matrix as a vector of `ℝ^(n k)`. -/
noncomputable def toE (A : Matrix n k ℝ) : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) :=
  WithLp.toLp 2 fun m => A ((Fintype.equivFin (n × k)).symm m).1 ((Fintype.equivFin (n × k)).symm m).2

lemma toM_toE (A : Matrix n k ℝ) : toM (toE A) = A := by
  ext i j; simp [toM, toE]

lemma toE_toM (x : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) : toE (toM x : Matrix n k ℝ) = x := by
  ext m; simp [toM, toE]

lemma inner_toE (A : Matrix n k ℝ) (h : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) :
    ⟪toE A, h⟫ = trace ((toM h : Matrix n k ℝ)ᵀ * A) := by
  rw [PiLp.inner_apply, ← (Fintype.equivFin (n × k)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [trace, diag, Matrix.mul_apply, transpose_apply, toE, toM, of_apply, Equiv.symm_apply_apply,
    RCLike.inner_apply, conj_trivial]

lemma continuous_toM : Continuous (toM : _ → Matrix n k ℝ) :=
  continuous_matrix fun _ _ => (PiLp.continuous_apply 2 _ _)

lemma anEnt_toM (x : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) :
    AnEnt (toM : _ → Matrix n k ℝ) x := fun i j =>
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (Fintype.card (n × k)) => ℝ)
    (Fintype.equivFin (n × k) (i, j))).analyticAt x

/-- `g(X) = tr(M S⁻¹ M S⁻¹) / 4` with `M = Xᵀ T X` and `S = Xᵀ X`. -/
noncomputable def gAmb (T : Matrix n n ℝ) (x : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) : ℝ :=
  trace ((Qm T (toM x : Matrix n k ℝ) * ((toM x : Matrix n k ℝ)ᵀ * toM x)⁻¹) *
    (Qm T (toM x : Matrix n k ℝ) * ((toM x : Matrix n k ℝ)ᵀ * toM x)⁻¹)) / 4

/-- The open set where `Xᵀ X` is invertible. -/
def Ureg : Set (EuclideanSpace ℝ (Fin (Fintype.card (n × k)))) :=
  {x | ((toM x : Matrix n k ℝ)ᵀ * toM x).det ≠ 0}

lemma isOpen_Ureg : IsOpen (Ureg (n := n) (k := k)) :=
  isOpen_ne.preimage (continuous_toM.matrix_transpose.matrix_mul continuous_toM).matrix_det

lemma analytic_gAmb (T : Matrix n n ℝ) : AnalyticOnNhd ℝ (gAmb (k := k) T) Ureg := by
  intro x hx
  have hX := anEnt_toM (n := n) (k := k) x
  have hT : AnEnt (fun _ : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) => T) x :=
    fun _ _ => analyticAt_const
  have hN := ((hX.transpose.mul hT).mul hX).mul ((hX.transpose.mul hX).inv hx)
  have h := hN.mul hN
  unfold gAmb Qm
  exact (Finset.analyticAt_fun_sum Finset.univ fun i _ => h i i).div_const

lemma hasMatDeriv_trace {X : ℝ → Matrix k k ℝ} {X' : Matrix k k ℝ} {t : ℝ} (h : HasMatDeriv X X' t) :
    HasDerivAt (fun s => trace (X s)) (trace X') t :=
  HasDerivAt.fun_sum fun i _ => h i i

/-- At an orthonormal frame the gradient of `g` is the vector field of the dynamics. -/
lemma gradient_gAmb {T : Matrix n n ℝ} (hT : Tᵀ = T) {a : EuclideanSpace ℝ (Fin (Fintype.card (n × k)))}
    (ha : (toM a : Matrix n k ℝ)ᵀ * toM a = 1) : ∇ (gAmb (k := k) T) a = toE (vf T (toM a)) := by
  have haU : a ∈ Ureg (n := n) (k := k) := by
    show ((toM a : Matrix n k ℝ)ᵀ * toM a).det ≠ 0
    rw [ha, det_one]; exact one_ne_zero
  have hd := ((analytic_gAmb (k := k) T) a haU).differentiableAt
  refine ext_inner_right ℝ fun h => ?_
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, inner_toE, ← hd.lineDeriv_eq_fderiv]
  refine HasDerivAt.deriv ?_
  set A : Matrix n k ℝ := toM a with hA
  set H : Matrix n k ℝ := toM h with hH
  set X : ℝ → Matrix n k ℝ := fun s => toM (a + s • h) with hXdef
  have hX0 : X 0 = A := by simp [hXdef, hA]
  have hX : HasMatDeriv X H 0 := fun i j => by
    have e : (fun s => X s i j) = fun s => A i j + s * H i j := by
      funext s; simp [hXdef, hA, hH, toM]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add (A i j)
  have hM : HasMatDeriv (fun s => Qm T (X s)) (Hᵀ * T * A + Aᵀ * T * H) 0 :=
    ((hX.transpose.mul (hasMatDeriv_const T 0)).mul hX).congr_deriv (by rw [hX0, Matrix.mul_zero, add_zero])
  have hS : HasMatDeriv (fun s => (X s)ᵀ * X s) (Hᵀ * A + Aᵀ * H) 0 :=
    (hX.transpose.mul hX).congr_deriv (by rw [hX0])
  set V : ℝ → Matrix k k ℝ := fun s => ((X s)ᵀ * X s)⁻¹ with hVdef
  have hV0 : V 0 = 1 := by simp [hVdef, hX0, ha]
  have han : AnEnt (fun y : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) =>
      ((toM y : Matrix n k ℝ)ᵀ * toM y)⁻¹) a :=
    ((anEnt_toM a).transpose.mul (anEnt_toM a)).inv haU
  have hline : DifferentiableAt ℝ (fun s : ℝ => a + s • h) 0 := by fun_prop
  have hVd : ∀ i j, DifferentiableAt ℝ (fun s => V s i j) 0 := fun i j => by
    have h1 := (han i j).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) =>
        ((toM y : Matrix n k ℝ)ᵀ * toM y)⁻¹ i j) (a + (0 : ℝ) • h) := by simpa using h1
    exact h2.comp (0 : ℝ) hline
  set D : Matrix k k ℝ := Matrix.of fun i j => deriv (fun s => V s i j) 0 with hD
  have hV : HasMatDeriv V D 0 := fun i j => (hVd i j).hasDerivAt
  have hDS : D = -(Hᵀ * A + Aᵀ * H) := by
    have h1 := hV.mul hS
    rw [hV0, hX0, ha, Matrix.mul_one, Matrix.one_mul] at h1
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), V s * ((X s)ᵀ * X s) = 1 := by
      have hc : ContinuousAt (fun s : ℝ => a + s • h) 0 := hline.continuousAt
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), a + s • h ∈ Ureg (n := n) (k := k) :=
        hc.preimage_mem_nhds (isOpen_Ureg.mem_nhds (by simpa using haU))
      exact h2.mono fun s hs => nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hs)
    have h3 : D + (Hᵀ * A + Aᵀ * H) = 0 := by
      ext i j
      refine (h1 i j).unique ((hasDerivAt_const (0 : ℝ) ((1 : Matrix k k ℝ) i j)).congr_of_eventuallyEq ?_)
      exact hev.mono fun s hs => congrFun (congrFun hs i) j
    exact eq_neg_of_add_eq_zero_left h3
  set Q := Qm T A with hQ
  set M' := Hᵀ * T * A + Aᵀ * T * H with hM'
  set S' := Hᵀ * A + Aᵀ * H with hS'
  have hN : HasMatDeriv (fun s => Qm T (X s) * V s) (M' - Q * S') 0 :=
    (hM.mul hV).congr_deriv (by rw [hV0, hX0, hDS, Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg])
  have htr := (hasMatDeriv_trace (hN.mul hN)).div_const 4
  refine htr.congr_deriv ?_
  have hQt : Qᵀ = Q := Qm_transpose hT A
  simp only [hV0, hX0, Matrix.mul_one, ← hQ]
  rw [trace_add, trace_mul_comm Q (M' - Q * S')]
  have e1 : trace (M' * Q) = 2 * trace (Hᵀ * (T * A * Q)) := by
    have h1 : trace (Aᵀ * T * H * Q) = trace (Hᵀ * (T * A * Q)) := by
      rw [← trace_transpose]
      simp only [transpose_mul, transpose_transpose, hQt, hT]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hM', Matrix.add_mul, trace_add, h1]
    simp only [Matrix.mul_assoc]; ring
  have e2 : trace (Q * S' * Q) = 2 * trace (Hᵀ * (A * Q * Q)) := by
    have h1 : trace (Q * (Hᵀ * A) * Q) = trace (Hᵀ * (A * Q * Q)) := by
      rw [Matrix.mul_assoc Q, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h2 : trace (Q * (Aᵀ * H) * Q) = trace (Q * (Hᵀ * A) * Q) := by
      rw [← trace_transpose]
      simp only [transpose_mul, transpose_transpose, hQt, Matrix.mul_assoc]
    rw [hS', Matrix.mul_add, Matrix.add_mul, trace_add, h2, h1]
    ring
  have evf : vf T A = T * A * Q - A * Q * Q := by
    simp only [vf, Pm, hQ, Qm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [Matrix.sub_mul, trace_sub, e1, e2, evf, Matrix.mul_sub, trace_sub]
  ring

/-- The orthonormal frames in coordinates form a compact set. -/
lemma isCompact_frames : IsCompact {x : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) |
    (toM x : Matrix n k ℝ)ᵀ * toM x = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_toM.matrix_transpose.matrix_mul continuous_toM) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := Real.sqrt (Fintype.card k))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
  have h := inner_toE (toM x : Matrix n k ℝ) x
  rw [toE_toM, show (toM x : Matrix n k ℝ)ᵀ * toM x = 1 from hx, trace_one, real_inner_self_eq_norm_sq] at h
  exact h

/-- **Convergence of the flow.** Every solution from an orthonormal frame converges as `t → ∞` to a point where the
field vanishes. -/
theorem lojasiewicz_limit_of_flow (hgrad : GradientInequality) {T : Matrix n n ℝ} (hT : Tᵀ = T)
    {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (h0 : (Φ 0)ᵀ * Φ 0 = 1) : LojasiewiczLimit T Φ := by
  have hst : ∀ t, (Φ t)ᵀ * Φ t = 1 := stiefel linearODEGlobal hT hΦ h0
  set x : ℝ → EuclideanSpace ℝ (Fin (Fintype.card (n × k))) := fun t => toE (Φ t) with hxdef
  have hxM : ∀ t, (toM (x t) : Matrix n k ℝ) = Φ t := fun t => toM_toE _
  have hxK : ∀ t, x t ∈ {y : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) |
      (toM y : Matrix n k ℝ)ᵀ * toM y = 1} := fun t => by
    show (toM (x t) : Matrix n k ℝ)ᵀ * toM (x t) = 1
    rw [hxM]; exact hst t
  have hx : ∀ t, HasDerivAt x (∇ (gAmb (k := k) T) (x t)) t := by
    intro t
    rw [gradient_gAmb hT (hxK t), hxM]
    have h1 : HasDerivAt (fun s (m : Fin (Fintype.card (n × k))) =>
        Φ s ((Fintype.equivFin (n × k)).symm m).1 ((Fintype.equivFin (n × k)).symm m).2)
        (fun m => vf T (Φ t) ((Fintype.equivFin (n × k)).symm m).1 ((Fintype.equivFin (n × k)).symm m).2) t :=
      hasDerivAt_pi.2 fun m => hΦ t _ _
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (Fintype.card (n × k)) => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      t h1
  have hKU : {y : EuclideanSpace ℝ (Fin (Fintype.card (n × k))) |
      (toM y : Matrix n k ℝ)ᵀ * toM y = 1} ⊆ Ureg (n := n) (k := k) := fun y hy => by
    show ((toM y : Matrix n k ℝ)ᵀ * toM y).det ≠ 0
    rw [show (toM y : Matrix n k ℝ)ᵀ * toM y = 1 from hy, det_one]; exact one_ne_zero
  obtain ⟨a, haK, hlim, hcrit⟩ := gradient_flow_tendsto hgrad isOpen_Ureg (analytic_gAmb (k := k) T)
    isCompact_frames hKU hx hxK
  refine ⟨toM a, ?_, ?_⟩
  · exact ((continuous_toM.tendsto a).comp hlim).congr hxM
  · rw [gradient_gAmb hT haK] at hcrit
    have h := congrArg (toM : _ → Matrix n k ℝ) hcrit
    rw [toM_toE] at h
    rw [h]; ext i j; simp [toM]

/-! ### Theorem 2 -/

/-- **Theorem 2.** From a nonsingular `Q(s)`, the limit of the flow has a nonsingular predictor and a
`T`-invariant span. -/
theorem limit_of_flow' (hgrad : GradientInequality) (host : OstrowskiCongruence k) {T : Matrix n n ℝ}
    (hT : Tᵀ = T) {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (h0 : (Φ 0)ᵀ * Φ 0 = 1) {s : ℝ}
    (hs : (Φ s)ᵀ * Φ s = 1) (hdet : (Qm T (Φ s)).det ≠ 0) :
    ∃ Φinf : Matrix n k ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ (Qm T Φinf).det ≠ 0 ∧ T * Φinf = Φinf * Qm T Φinf :=
  limit_of_flow linearODEGlobal host hT hΦ (lojasiewicz_limit_of_flow hgrad hT hΦ h0) hs hdet

/-- **Theorem 2, signs.** Every ordered eigenvalue of the predictor of the limit keeps its sign and does not decrease
in absolute value. -/
theorem limit_signs' (hgrad : GradientInequality) (host : OstrowskiCongruence k) {T : Matrix n n ℝ}
    (hT : Tᵀ = T) {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (h0 : (Φ 0)ᵀ * Φ 0 = 1) {s : ℝ}
    (hs : (Φ s)ᵀ * Φ s = 1) (hdet : (Qm T (Φ s)).det ≠ 0) :
    ∃ Φinf : Matrix n k ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ T * Φinf = Φinf * Qm T Φinf ∧
      ∀ i, |(Qm_isHermitian hT (Φ s)).eigenvalues i| ≤ |(Qm_isHermitian hT Φinf).eigenvalues i| ∧
        (0 < (Qm_isHermitian hT (Φ s)).eigenvalues i ↔ 0 < (Qm_isHermitian hT Φinf).eigenvalues i) ∧
        ((Qm_isHermitian hT (Φ s)).eigenvalues i < 0 ↔ (Qm_isHermitian hT Φinf).eigenvalues i < 0) :=
  limit_signs linearODEGlobal host hT hΦ (lojasiewicz_limit_of_flow hgrad hT hΦ h0) hs hdet

/-- **Theorem 2, counts.** The limit frame is orthonormal and its predictor has as many positive and as many negative
eigenvalues as `Q(s)`. -/
theorem limit_counts' (hgrad : GradientInequality) (host : OstrowskiCongruence k) {T : Matrix n n ℝ}
    (hT : Tᵀ = T) {Φ : ℝ → Matrix n k ℝ} (hΦ : IsFlow T Φ) (h0 : (Φ 0)ᵀ * Φ 0 = 1) {s : ℝ}
    (hs : (Φ s)ᵀ * Φ s = 1) (hdet : (Qm T (Φ s)).det ≠ 0) :
    ∃ Φinf : Matrix n k ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
      (Finset.univ.filter fun i => 0 < (Qm_isHermitian hT Φinf).eigenvalues i).card =
        (Finset.univ.filter fun i => 0 < (Qm_isHermitian hT (Φ s)).eigenvalues i).card ∧
      (Finset.univ.filter fun i => (Qm_isHermitian hT Φinf).eigenvalues i < 0).card =
        (Finset.univ.filter fun i => (Qm_isHermitian hT (Φ s)).eigenvalues i < 0).card ∧
      (Finset.univ.filter fun i => 0 < (Qm_isHermitian hT Φinf).eigenvalues i).card +
        (Finset.univ.filter fun i => (Qm_isHermitian hT Φinf).eigenvalues i < 0).card = Fintype.card k ∧
      ∀ v ∈ LinearMap.range Φinf.mulVecLin, T *ᵥ v ∈ LinearMap.range Φinf.mulVecLin :=
  limit_counts linearODEGlobal host hT hΦ (lojasiewicz_limit_of_flow hgrad hT hΦ h0) hs hdet

end Ambient

/-! ### Almost every start -/

section AE

variable {n k : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}

lemma ae_frame_orth (hkn : k ≤ n) : ∀ᵐ Φ₀ ∂frameLaw hkn, Φ₀ᵀ * Φ₀ = 1 :=
  ae_frameLaw hkn (Eventually.of_forall fun O => frame_orth hkn O)

/-- **Theorem 3 (iii).** For almost every start the limit of the flow is an orthonormal invariant frame without
unstable pair, with the predictor signs of the start. -/
theorem ae_limit_form_i' (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hgrad : GradientInequality)
    (host : OstrowskiCongruence (Fin k)) (hkn : k ≤ n) (hT : T.IsHermitian) (hTt : Tᵀ = T) (hr : k ≤ T.rank) :
    ∀ᵐ Φ₀ ∂frameLaw hkn, (Qm T Φ₀).det ≠ 0 ∧ (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          T * Φinf = Φinf * Qm T Φinf ∧ ¬UnstablePair T Φinf ∧
          ∀ p, p = (Finset.univ.filter fun i => 0 < (Qm_isHermitian hTt Φ₀).eigenvalues i).card →
            (∀ i < p, sortedEig (Qm_isHermitian hTt Φinf) i = sortedEig hT i ∧ 0 < sortedEig hT i) ∧
            (∀ i, p ≤ i → i < k → sortedEig (Qm_isHermitian hTt Φinf) i = sortedEig hT (n - k + i) ∧
              sortedEig hT (n - k + i) < 0) := by
  filter_upwards [ae_frame_orth hkn, ae_limit_form_i hCS hA linearODEGlobal host hkn hT hTt hr] with Φ₀ h1 h
  refine ⟨h.1, h.2.1, fun Φ hΦ h0 => ?_⟩
  exact h.2.2 Φ hΦ h0 (lojasiewicz_limit_of_flow hgrad hTt hΦ (by rw [h0]; exact h1))

/-- **Corollary 4, the equivalence.** -/
theorem cor4_ae_iff' (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hgrad : GradientInequality)
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    (hr : k ≤ T.rank) {a : ℝ} (ha : KthAbs hT k a) (hsep : Separated hT k a) :
    (∃ s, IsTop hT k s) ∧ ∀ᵐ Φ₀ ∂frameLaw hkn,
      (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          ∀ s, IsTop hT k s → (IsGreatest (fobj T '' stiefelSet n k) (fobj T Φinf) ↔
            posCount hT Φ₀ = (s.filter fun i => 0 < sortedEig hT i).card) := by
  obtain ⟨hs, h⟩ := cor4_ae_iff hCS hA linearODEGlobal host hI hkn hT hr ha hsep
  refine ⟨hs, ?_⟩
  filter_upwards [ae_frame_orth hkn, h] with Φ₀ h1 h
  refine ⟨h.1, fun Φ hΦ h0 => ?_⟩
  exact h.2 Φ hΦ h0 (lojasiewicz_limit_of_flow hgrad (transpose_of_herm hT) hΦ (by rw [h0]; exact h1))

/-- **Corollary 4, positive semidefinite `T`.** -/
theorem cor4_psd' (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hgrad : GradientInequality)
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.PosSemidef)
    (hr : k ≤ T.rank) :
    ∀ᵐ Φ₀ ∂frameLaw hkn, (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          IsGreatest (fobj T '' stiefelSet n k) (fobj T Φinf) := by
  filter_upwards [ae_frame_orth hkn, cor4_psd hCS hA linearODEGlobal host hI hkn hT hr] with Φ₀ h1 h
  refine ⟨h.1, fun Φ hΦ h0 => ?_⟩
  exact h.2 Φ hΦ h0 (lojasiewicz_limit_of_flow hgrad (transpose_of_herm hT.1) hΦ (by rw [h0]; exact h1))

/-- **Corollary 4, wrong sign count.** -/
theorem cor4_wrong_sign' (hCS : CenterStableNull) (hA : AnalyticZeroNull n) (hgrad : GradientInequality)
    (host : OstrowskiCongruence (Fin k)) (hI : CauchyInterlacing) (hkn : k ≤ n) (hT : T.IsHermitian)
    (hr : k ≤ T.rank) {a : ℝ} (ha : KthAbs hT k a) (hsep : Separated hT k a) :
    (∃ s, IsTop hT k s) ∧ ∀ᵐ Φ₀ ∂frameLaw hkn, ∀ s, IsTop hT k s →
      posCount hT Φ₀ ≠ (s.filter fun i => 0 < sortedEig hT i).card →
      (∃ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ ∧ Φ 0 = Φ₀) ∧
      ∀ Φ : ℝ → Matrix (Fin n) (Fin k) ℝ, IsFlow T Φ → Φ 0 = Φ₀ →
        ∃ Φinf : Matrix (Fin n) (Fin k) ℝ, Tendsto Φ atTop (𝓝 Φinf) ∧ Φinfᵀ * Φinf = 1 ∧
          (∀ᶠ Ψ in 𝓝 Φinf, Ψᵀ * Ψ = 1 → fobj T Ψ ≤ fobj T Φinf) ∧
          ∃ Ψ : Matrix (Fin n) (Fin k) ℝ, Ψᵀ * Ψ = 1 ∧ fobj T Φinf < fobj T Ψ := by
  obtain ⟨hs, h⟩ := cor4_wrong_sign hCS hA linearODEGlobal host hI hkn hT hr ha hsep
  refine ⟨hs, ?_⟩
  filter_upwards [ae_frame_orth hkn, h] with Φ₀ h1 h s hs hne
  refine ⟨(h s hs hne).1, fun Φ hΦ h0 => ?_⟩
  exact (h s hs hne).2 Φ hΦ h0
    (lojasiewicz_limit_of_flow hgrad (transpose_of_herm hT) hΦ (by rw [h0]; exact h1))

end AE

/-! ### Instances -/

/-- `T = diag(1, -1)`. -/
def lojT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The angle `arctan(exp(-2t)) / 2`. -/
noncomputable def lojθ (t : ℝ) : ℝ := Real.arctan (Real.exp (-2 * t)) / 2

/-- The frame `(cos θ(t), sin θ(t))`. -/
noncomputable def lojΦ (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![Real.cos (lojθ t); Real.sin (lojθ t)]

lemma lojθ_deriv (t : ℝ) :
    HasDerivAt lojθ (-2 * Real.sin (lojθ t) * Real.cos (lojθ t) *
      (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2)) t := by
  have h : HasDerivAt lojθ (1 / (1 + Real.exp (-2 * t) ^ 2) * (Real.exp (-2 * t) * (-2 * 1)) / 2) t :=
    (((hasDerivAt_id t).const_mul (-2)).exp.arctan).div_const 2
  refine h.congr_deriv ?_
  set v := Real.exp (-2 * t) with hv
  have h4 : 2 * (2 * lojθ t) = 2 * (2 * lojθ t) := rfl
  have h2θ : 2 * lojθ t = Real.arctan v := by rw [lojθ, ← hv]; ring
  have e1 : 2 * Real.sin (lojθ t) * Real.cos (lojθ t) = Real.sin (Real.arctan v) := by
    rw [← h2θ, Real.sin_two_mul]
  have e2 : Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2 = Real.cos (Real.arctan v) := by
    rw [← h2θ, Real.cos_two_mul']
  have e3 : -2 * Real.sin (lojθ t) * Real.cos (lojθ t) * (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2)
      = -(Real.sin (Real.arctan v) * Real.cos (Real.arctan v)) := by
    rw [← e1, ← e2]; ring
  rw [e3, Real.sin_arctan, Real.cos_arctan]
  have hs : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (1 + v ^ 2) ≠ 0 := by positivity
  rw [div_mul_div_comm, mul_one, ← sq, hs]
  ring

lemma lojΦ_flow : IsFlow lojT lojΦ := by
  intro t i j
  have hc := (lojθ_deriv t).cos
  have hs := (lojθ_deriv t).sin
  have hp := Real.sin_sq_add_cos_sq (lojθ t)
  have key : vf lojT (lojΦ t) = !![-Real.sin (lojθ t) * (-2 * Real.sin (lojθ t) * Real.cos (lojθ t) *
        (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2));
      Real.cos (lojθ t) * (-2 * Real.sin (lojθ t) * Real.cos (lojθ t) *
        (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2))] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [vf, Pm, Qm, lojT, lojΦ, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    · linear_combination (-(Real.cos (lojθ t)) * (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2)) * hp
    · linear_combination (Real.sin (lojθ t) * (Real.cos (lojθ t) ^ 2 - Real.sin (lojθ t) ^ 2)) * hp
  rw [key]
  fin_cases i <;> fin_cases j
  · simpa [lojΦ] using hc
  · simpa [lojΦ] using hs

lemma lojΦ_orth (t : ℝ) : (lojΦ t)ᵀ * lojΦ t = 1 := by
  ext a b
  fin_cases a; fin_cases b
  simp [lojΦ, Matrix.mul_apply, Fin.sum_univ_two, ← sq]

/-- The hypotheses on `T` and on the solution in `lojasiewicz_limit_of_flow` and `limit_of_flow'` hold for
`T = diag(1, -1)` and a solution that is not constant and has a nonsingular predictor at time `0`. -/
theorem loj_content : lojTᵀ = lojT ∧ IsFlow lojT lojΦ ∧ (lojΦ 0)ᵀ * lojΦ 0 = 1 ∧ (Qm lojT (lojΦ 0)).det ≠ 0 ∧
    lojΦ 0 ≠ lojΦ 1 := by
  have h0 : lojθ 0 = Real.pi / 8 := by
    rw [lojθ, mul_zero, Real.exp_zero, Real.arctan_one]; ring
  refine ⟨?_, lojΦ_flow, lojΦ_orth 0, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [lojT]
  · have h : (Qm lojT (lojΦ 0)).det = Real.cos (2 * lojθ 0) := by
      rw [det_fin_one, Real.cos_two_mul']
      simp [Qm, lojT, lojΦ, Matrix.mul_apply, Fin.sum_univ_two, sq, ← sub_eq_add_neg]
    rw [h, h0]
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> linarith [Real.pi_pos]
  · intro h
    have h1 : Real.sin (lojθ 0) = Real.sin (lojθ 1) := by
      have := congrFun (congrFun h 1) 0
      simpa [lojΦ] using this
    have hmem : ∀ t, lojθ t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun t => by
      have h2 := Real.arctan_lt_pi_div_two (Real.exp (-2 * t))
      have h3 := Real.neg_pi_div_two_lt_arctan (Real.exp (-2 * t))
      unfold lojθ
      constructor <;> linarith [Real.pi_pos]
    have h2 := Real.injOn_sin (hmem 0) (hmem 1) h1
    unfold lojθ at h2
    have h3 := Real.arctan_injective ((div_left_inj' (two_ne_zero' ℝ)).1 h2)
    have h4 := Real.exp_injective h3
    norm_num at h4

/-- For `T = diag(1, -1)` the convergence theorem applies to the solution above, which is not constant. -/
theorem loj_limit_content (hgrad : GradientInequality) : LojasiewiczLimit lojT lojΦ :=
  lojasiewicz_limit_of_flow hgrad loj_content.1 lojΦ_flow (lojΦ_orth 0)

/-- The inequality holds for every constant function: both sides vanish. -/
theorem gradientInequality_const (d : ℕ) (c : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    ∃ V ∈ 𝓝 a, ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ V,
      |(fun _ => c) x - (fun _ => c) a| ^ θ ≤ C * ‖∇ (fun _ : EuclideanSpace ℝ (Fin d) => c) x‖ :=
  ⟨Set.univ, univ_mem, 1, one_pos, 1 / 2, le_rfl, by norm_num, fun x _ => by simp [Real.zero_rpow]⟩

/-- The inequality holds in dimension `0` for every function: the left side vanishes. -/
theorem gradientInequality_dim_zero (g : EuclideanSpace ℝ (Fin 0) → ℝ) (a : EuclideanSpace ℝ (Fin 0)) :
    ∃ V ∈ 𝓝 a, ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ V, |g x - g a| ^ θ ≤ C * ‖∇ g x‖ :=
  ⟨Set.univ, univ_mem, 1, one_pos, 1 / 2, le_rfl, by norm_num, fun x _ => by
    rw [Subsingleton.elim x a, sub_self, abs_zero, Real.zero_rpow (by norm_num)]; positivity⟩

end SelfPred
