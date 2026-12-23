import LVUnique.Defs

namespace LVUnique

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

noncomputable section

private def φ (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

private lemma phi_pos (x : ℝ) : 0 < φ x := by
  unfold φ
  positivity

private lemma phi_neg (x : ℝ) : φ (-x) = φ x := by simp [φ]

private lemma phi_shift (u : ℝ) : (fun y => φ (y - u)) = gaussianPDFReal u 1 := by
  funext y
  simp [φ, gaussianPDFReal]

private lemma phi_pdf : φ = gaussianPDFReal 0 1 := by
  simpa only [sub_zero] using phi_shift 0

private lemma phi_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  unfold φ
  convert! (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (√(2 * Real.pi))⁻¹) using 1 <;> ring!

private lemma Phi_int (x : ℝ) : Phi x = ∫ y in Iic x, φ y := by
  rw [Phi, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    phi_pdf, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

private lemma Phi_deriv (x : ℝ) : HasDerivAt Phi (φ x) x := by
  have hi : Integrable φ := by
    rw [phi_pdf]
    exact integrable_gaussianPDFReal _ _
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun y =>
    (phi_deriv y).continuousAt
  have he : Phi = fun z => (∫ y in (0 : ℝ)..z, φ y) + Phi 0 := by
    funext z
    rw [Phi_int, Phi_int, ← intervalIntegral.integral_Iic_sub_Iic
      hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [he]
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.add_const (Phi 0)

private lemma Phi_cdf : Phi = ⇑(cdf (gaussianReal 0 1)) := by
  funext x
  exact (cdf_eq_real _ _).symm

private lemma Phi_bot : Tendsto Phi atBot (𝓝 0) := by
  rw [Phi_cdf]
  exact tendsto_cdf_atBot _

private lemma Phi_neg (u : ℝ) : Phi (-u) = 1 - Phi u := by
  let f := fun x => Phi (-x) + Phi x
  have hd : ∀ x, HasDerivAt f 0 x := by
    intro x
    convert! ((Phi_deriv (-x)).comp x (hasDerivAt_id' x).neg).add (Phi_deriv x)
      using 1 <;> simp [phi_neg]
  have he : f = fun _ => f u := funext fun x =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x u
  have ht : Tendsto Phi atTop (𝓝 1) := by
    rw [Phi_cdf]
    exact tendsto_cdf_atTop _
  have hl : Tendsto f atTop (𝓝 (0 + 1)) := (Phi_bot.comp tendsto_neg_atTop_atBot).add ht
  rw [he] at hl
  have hu : f u = 0 + 1 := tendsto_nhds_unique tendsto_const_nhds hl
  unfold f at hu
  linarith

private lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

private lemma Phi_mono : StrictMono Phi :=
  strictMono_of_hasDerivAt_pos Phi_deriv phi_pos

private lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  have h : 0 ≤ Phi (x - 1) := by
    rw [Phi_cdf]
    exact cdf_nonneg _ _
  exact h.trans_lt (Phi_mono (by linarith : x - 1 < x))

private lemma Phi_lt (x : ℝ) : Phi x < 1 := by
  have h := Phi_pos (-x)
  rw [Phi_neg] at h
  linarith

private lemma Phi_shift_limit (u : ℝ) : Tendsto (fun y => Phi (u - y)) atTop (𝓝 0) := by
  have h : Tendsto (fun y => u - y) atTop atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  exact Phi_bot.comp h

private lemma Phi_shift_deriv (u y : ℝ) :
    HasDerivAt (fun z => Phi (u - z)) (-(φ (y - u))) y := by
  have he : φ (u - y) = φ (y - u) := by rw [← neg_sub y u, phi_neg]
  convert! (Phi_deriv (u - y)).comp y ((hasDerivAt_id' y).const_sub u)
    using 1 <;> simp [he]

private lemma Phi_shift_int (u : ℝ) :
    (∫ y in Ioi (0 : ℝ), φ (y - u)) = Phi u := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun z => -Phi (u - z)) (φ (y - u)) y :=
    fun y _ => by simpa only [neg_neg] using! (Phi_shift_deriv u y).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y _ => (phi_pos _).le)
    (Phi_shift_limit u).neg]
  simp

private lemma L_zero (u : ℝ) : L 0 u = Phi u := by
  simpa [L, φ] using Phi_shift_int u

theorem L_closed {θ : ℝ} (hθ : θ < 1 / 2) (u : ℝ) :
    L θ u = (√(1 - 2 * θ))⁻¹ * Real.exp (-(u ^ 2 / 2) * (1 - 1 / (1 - 2 * θ))) * Phi (u / √(1 - 2 * θ)) := by
  let s := √(1 - 2 * θ)
  have hc : 0 < 1 - 2 * θ := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hs2 : s ^ 2 = 1 - 2 * θ := Real.sq_sqrt hc.le
  let a := -(u ^ 2 / 2) * (1 - 1 / (1 - 2 * θ))
  have he (y : ℝ) :
      -((y - u) ^ 2) / 2 + θ * y ^ 2 = a + -(s * y - u / s) ^ 2 / 2 := by
    unfold a
    rw [← hs2]
    have ht : θ = (1 - s ^ 2) / 2 := by linarith
    rw [ht]
    field_simp
    <;> ring
  calc
    L θ u = ∫ y in Ioi (0 : ℝ), Real.exp a * φ (s * y - u / s) := by
      unfold L
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      unfold φ
      rw [mul_assoc, ← Real.exp_add, he, Real.exp_add]
      ring
    _ = _ := by
      have hi := integral_comp_mul_left_Ioi (fun z => φ (z - u / s)) 0 hs
      simp only [mul_zero, smul_eq_mul, Phi_shift_int] at hi
      rw [integral_const_mul, hi]
      change _ = s⁻¹ * Real.exp a * Phi (u / s)
      ring


private lemma boundary_limit (u : ℝ) :
    Tendsto (fun y => (y + u) * φ (y - u)) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => y - u) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ (-u) tendsto_id
  have h (s : ℝ) : Tendsto (fun t : ℝ => t ^ s * Real.exp (-(1 / 2) * t ^ 2))
      atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) s
      ).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by norm_num : -(1 / 2 : ℝ) < 0)))
  have hl := (((h 1).add ((h 0).const_mul (2 * u))).const_mul
    (√(2 * Real.pi))⁻¹).comp ht
  simp only [Real.rpow_one, Real.rpow_zero, one_mul, mul_zero, add_zero,
    Function.comp_def] at hl
  refine hl.congr' (Eventually.of_forall fun y => ?_)
  unfold φ
  rw [show -(1 / 2 : ℝ) * (y - u) ^ 2 = -(y - u) ^ 2 / 2 by ring]
  ring

private lemma F_closed (u : ℝ) : F u = (1 + u ^ 2) * Phi u + u * φ u := by
  let g := fun y => -(1 + u ^ 2) * Phi (u - y) - (y + u) * φ (y - u)
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (φ (y - u) * y ^ 2) y := by
    intro y _
    have hp : HasDerivAt (fun z => φ (z - u)) (-(y - u) * φ (y - u)) y := by
      simpa only [Function.comp_def, mul_one] using
        (phi_deriv (y - u)).comp y ((hasDerivAt_id' y).sub_const u)
    convert! ((Phi_shift_deriv u y).const_mul (-(1 + u ^ 2))).sub
      (((hasDerivAt_id' y).add_const u).mul hp) using 1 <;> ring!
  have hl : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((Phi_shift_limit u).const_mul (-(1 + u ^ 2))).sub (boundary_limit u)
  change (∫ y in Ioi (0 : ℝ), φ (y - u) * y ^ 2) = _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun y _ => mul_nonneg (phi_pos _).le (sq_nonneg y)) hl]
  simp only [g, sub_zero, zero_add, zero_sub, phi_neg]
  ring

private lemma F_zero : F 0 = 1 / 2 := by simp [F_closed, Phi_zero]

private lemma F_deriv (u : ℝ) : HasDerivAt F (2 * (u * Phi u + φ u)) u := by
  have he : F = fun x => (1 + x ^ 2) * Phi x + x * φ x := funext F_closed
  rw [he]
  convert! ((((hasDerivAt_id' u).fun_pow 2).const_add 1).mul (Phi_deriv u)).add
    ((hasDerivAt_id' u).mul (phi_deriv u)) using 1 <;> ring!

private lemma F_cont : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (F_deriv x).continuousAt

private lemma F_mono : StrictMonoOn F (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) F_cont.continuousOn
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  rw [(F_deriv x).deriv]
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
    (mul_nonneg hx' (Phi_pos x).le) (phi_pos x))

private lemma K_sq {K : ℝ} (hK : 0 < K) (hK2 : K < √2) : K ^ 2 < 2 := by
  exact (pow_lt_pow_left₀ hK2 hK.le (by norm_num : (2 : ℕ) ≠ 0)).trans_eq
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

private lemma half_lt {K : ℝ} (hK : 0 < K) (hK2 : K < √2) : 1 / 2 < 1 / K ^ 2 :=
  one_div_lt_one_div_of_lt (by positivity) (K_sq hK hK2)

theorem F_root {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃! u : ℝ, 0 ≤ u ∧ F u = 1 / K ^ 2 := by
  let b := √(2 / K ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 2 / K ^ 2 := Real.sq_sqrt (by positivity)
  have hhi : 1 / K ^ 2 ≤ F b := by
    have hp := Phi_mono.monotone hb
    rw [Phi_zero] at hp
    rw [F_closed]
    have he : 1 / K ^ 2 = b ^ 2 / 2 := by rw [hb2]; ring
    rw [he]
    nlinarith [mul_nonneg hb (phi_pos b).le, mul_le_mul_of_nonneg_left hp (sq_nonneg b)]
  have hlo : F 0 ≤ 1 / K ^ 2 := F_zero.le.trans (half_lt hK hK2).le
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hb F_cont.continuousOn
    (show 1 / K ^ 2 ∈ Icc (F 0) (F b) from ⟨hlo, hhi⟩)
  exact ⟨u, ⟨hu.1, he⟩, fun v hv => F_mono.injOn hv.1 hu.1 (hv.2.trans he.symm)⟩

theorem root_subcritical {K u : ℝ} (hK : 0 < K) (hK2 : K < √2) (hu : 0 ≤ u) (hF : F u = 1 / K ^ 2) :
    0 < u ∧ K ^ 2 * Phi u < 1 := by
  have hp : 0 < u := by
    rcases hu.eq_or_lt with he | h
    · rw [← he, F_zero] at hF
      exact False.elim ((half_lt hK hK2).ne hF)
    exact h
  refine ⟨hp, ?_⟩
  have hl : Phi u < 1 / K ^ 2 := by
    rw [← hF, F_closed]
    nlinarith [mul_pos (sq_pos_of_pos hp) (Phi_pos u), mul_pos hp (phi_pos u)]
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < K ^ 2)).mp hl


private def B (u α : ℝ) : ℝ :=
  Real.binEntropy α + (1 - α) * Real.log (Phi (-u)) + α * Real.log (Phi u)

private lemma B_eq (u : ℝ) : B u (Phi u) = 0 := by
  simp only [B, Real.binEntropy, Real.log_inv, Phi_neg]
  ring

private lemma weighted_log_lt {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hne : a ≠ p) :
    a * Real.log p - a * Real.log a < p - a := by
  rcases ha.eq_or_lt with he | ha
  · rw [← he]
    simpa using hp
  have hn : p / a ≠ 1 := fun h => hne ((div_eq_one_iff_eq ha.ne').mp h).symm
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hp ha) hn) ha
  rw [Real.log_div hp.ne' ha.ne', mul_sub a (p / a), mul_div_cancel₀ _ ha.ne',
    mul_sub, mul_one] at h
  exact h

private lemma B_lt {u α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hne : α ≠ Phi u) :
    B u α < 0 := by
  have hn : 1 - α ≠ Phi (-u) := by
    rw [Phi_neg]
    exact fun h => hne (by linarith)
  have h1 := weighted_log_lt (Phi_pos u) hα.1 hne
  have h2 := weighted_log_lt (Phi_pos (-u)) (sub_nonneg.mpr hα.2) hn
  simp only [B, Real.binEntropy, Real.log_inv]
  linear_combination h1 + h2 + Phi_neg u

private lemma B_le {u α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : B u α ≤ 0 := by
  by_cases h : α = Phi u
  · subst α
    exact (B_eq u).le
  exact (B_lt hα h).le

private lemma T_zero {K α : ℝ} (hb : K ^ 2 * α ≤ 1) (u : ℝ) : T K 0 u α = B u α := by
  simp [T, L_zero, D, if_neg (not_lt.mpr hb), B, not_lt.mpr hb]

private lemma L_deriv (u : ℝ) : HasDerivAt (fun t => L t u) (F u) 0 := by
  let c := fun t : ℝ => 1 - 2 * t
  let r := fun t : ℝ => (√(c t))⁻¹
  let e := fun t : ℝ => Real.exp (-(u ^ 2 / 2) * (1 - (c t)⁻¹))
  have hc : HasDerivAt c (-2) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1)
  have hc0 : c 0 = 1 := by norm_num [c]
  have hr0 : r 0 = 1 := by simp [r, hc0]
  have he0 : e 0 = 1 := by simp [e, hc0]
  have hr : HasDerivAt r 1 0 := by
    have hs : HasDerivAt (fun t => √(c t)) (-1) 0 := by
      convert! hc.sqrt (by rw [hc0]; norm_num) using 1 <;> norm_num [hc0]
    convert! hs.inv (by simp [hc0]) using 1 <;> norm_num [hc0]
  have he : HasDerivAt e (u ^ 2) 0 := by
    have hi : HasDerivAt (fun t => (c t)⁻¹) 2 0 := by
      convert! hc.inv (by simp [hc0]) using 1 <;> norm_num [hc0]
    convert! (((hi.const_sub 1).const_mul (-(u ^ 2 / 2))).exp) using 1 <;>
      norm_num [hc0] <;> ring
  have hp : HasDerivAt (fun t => Phi (u * r t)) (φ u * u) 0 := by
    convert! (Phi_deriv (u * r 0)).comp 0 (hr.const_mul u) using 1 <;> simp [hr0]
  have hd : HasDerivAt (fun t => r t * e t * Phi (u * r t)) (F u) 0 := by
    convert! (hr.mul he).mul hp using 1 <;> simp [hr0, he0, F_closed] <;> ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [L_closed ht]
  simp only [r, c, e, div_eq_mul_inv, one_mul]

private lemma T_deriv (K u : ℝ) :
    HasDerivAt (fun t => T K t u (Phi u)) (F u - 1 / K ^ 2) 0 := by
  have hp := Phi_pos u
  have hlog := (L_deriv u).log (by rw [L_zero]; exact hp.ne')
  have hd := (((hlog.const_mul (Phi u)).const_add
    (Real.binEntropy (Phi u) + (1 - Phi u) * Real.log (Phi (-u)))).sub
    ((hasDerivAt_id' (0 : ℝ)).div_const (K ^ 2))).add_const (D K (K ^ 2 * Phi u))
  convert! hd using 1 <;> rw [L_zero, mul_div_cancel₀ _ hp.ne']

private lemma T_small_strict {K u : ℝ} (hb : K ^ 2 * Phi u ≤ 1)
    (hne : F u ≠ 1 / K ^ 2) :
    ∃ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 4), T K θ u (Phi u) < 0 := by
  by_contra! h
  have hm : IsLocalMin (fun t => T K t u (Phi u)) 0 := by
    filter_upwards [Icc_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    change T K 0 u (Phi u) ≤ T K t u (Phi u)
    rw [T_zero hb, B_eq]
    exact h t ht
  exact hne (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (T_deriv K u)))


private lemma log_L {θ b : ℝ} (hb : 0 < b) (he : 1 - 2 * θ = b) (u : ℝ) :
    Real.log (L θ u) = -(Real.log b / 2) + -(u ^ 2 / 2) * (1 - 1 / b) +
      Real.log (Phi (u / √b)) := by
  have hs := Real.sqrt_pos.mpr hb
  rw [L_closed (by linarith : θ < 1 / 2), he,
    Real.log_mul (mul_ne_zero (inv_ne_zero hs.ne') (Real.exp_pos _).ne') (Phi_pos _).ne',
    Real.log_mul (inv_ne_zero hs.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt hb.le, Real.log_exp]

private lemma T_tilt {K u α b : ℝ} (hK : 0 < K) (hu : 0 ≤ u) (ha : 0 ≤ α)
    (he : b = K ^ 2 * α) (hb : 1 < b) :
    T K ((1 - b) / 2) u α ≤ B u α - α * (u ^ 2 / 2) * (1 - 1 / b) := by
  have hp : 0 < b := by linarith
  have hs : 1 ≤ √b := Real.one_le_sqrt.mpr hb.le
  have hm : u / √b ≤ u := (div_le_iff₀ (by linarith : 0 < √b)).mpr
    (le_mul_of_one_le_right hu hs)
  have hl := mul_le_mul_of_nonneg_left
    (Real.log_le_log (Phi_pos _) (Phi_mono.monotone hm)) ha
  have hc : α * (-(Real.log b / 2)) - (1 - b) / 2 / K ^ 2 +
      (b * Real.log b - b + 1) / (2 * K ^ 2) = 0 := by
    rw [he]
    field_simp
    <;> ring
  unfold T B
  rw [← he, D, if_pos hb, log_L hp (by ring : 1 - 2 * ((1 - b) / 2) = b)]
  linear_combination hl + hc

private lemma T_big_beta {K u α : ℝ} (hK : 0 < K) (hK2 : K < √2) (hu : 0 ≤ u)
    (hα : α ∈ Icc (0 : ℝ) 1) (hb : 1 < K ^ 2 * α) :
    ∃ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 4), T K θ u α < 0 := by
  have hk := K_sq hK hK2
  have hlt : K ^ 2 * α < 2 := (mul_le_of_le_one_right (sq_nonneg K) hα.2).trans_lt hk
  refine ⟨(1 - K ^ 2 * α) / 2, ⟨by linarith, by linarith⟩,
    (T_tilt hK hu hα.1 rfl hb).trans_lt ?_⟩
  rcases hu.eq_or_lt with he | hp
  · subst u
    have hn : α ≠ Phi 0 := by
      rw [Phi_zero]
      intro h
      rw [h] at hb
      linarith
    simpa using B_lt hα hn
  · have ha : 0 < α := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg K) h]
    have hq : 0 < 1 - 1 / (K ^ 2 * α) := by
      rw [sub_pos, div_lt_iff₀ (by linarith : 0 < K ^ 2 * α)]
      linarith
    exact sub_neg.mpr ((B_le (u := u) hα).trans_lt (by positivity))

theorem exponent_nonpos {K u α : ℝ} (hK : 0 < K) (hK2 : K < √2) (hu : 0 ≤ u) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ θ ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 4), T K θ u α ≤ 0 := by
  rcases le_or_gt (K ^ 2 * α) 1 with hb | hb
  · exact ⟨0, by norm_num, (T_zero hb u).le.trans (B_le hα)⟩
  obtain ⟨t, ht, h⟩ := T_big_beta hK hK2 hu hα hb
  exact ⟨t, ht, h.le⟩

theorem exponent_neg {K u α : ℝ} (hK : 0 < K) (hK2 : K < √2) (hu : 0 ≤ u) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (h : ¬ (α = Phi u ∧ F u = 1 / K ^ 2)) :
    ∃ θ ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 4), T K θ u α < 0 := by
  rcases le_or_gt (K ^ 2 * α) 1 with hb | hb
  · by_cases he : α = Phi u
    · subst α
      exact T_small_strict hb (fun hf => h ⟨rfl, hf⟩)
    exact ⟨0, by norm_num, (T_zero hb u).le.trans_lt (B_lt hα he)⟩
  exact T_big_beta hK hK2 hu hα hb

private lemma log_tail {u : ℝ} (hu : 0 ≤ u) : Real.log (Phi (-u)) ≤ -(u ^ 2) / 2 := by
  have hi (a : ℝ) : IntegrableOn (fun y => φ (y - a)) (Ioi (0 : ℝ)) := by
    rw [phi_shift]
    exact (integrable_gaussianPDFReal _ _).integrableOn
  have he : Phi (-u) ≤ Real.exp (-(u ^ 2) / 2) := by
    calc
      Phi (-u) = ∫ y in Ioi (0 : ℝ), φ (y - -u) := (Phi_shift_int _).symm
      _ ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2) * φ (y - 0) := by
        refine setIntegral_mono_on (hi (-u)) ((hi 0).const_mul _) measurableSet_Ioi ?_
        intro y hy
        rw [mem_Ioi] at hy
        unfold φ
        rw [mul_left_comm (Real.exp _), ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]
        nlinarith [mul_nonneg hu hy.le]
      _ = Real.exp (-(u ^ 2) / 2) * Phi 0 := by rw [integral_const_mul, Phi_shift_int]
      _ ≤ Real.exp (-(u ^ 2) / 2) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (Phi_lt _).le
  simpa only [Real.log_exp] using Real.log_le_log (Phi_pos _) he

private lemma log_L_tail (u : ℝ) : Real.log (L (-(1 / 2)) u) ≤ -(u ^ 2) / 4 := by
  rw [log_L (by norm_num : (0 : ℝ) < 2) (by norm_num : 1 - 2 * (-(1 / 2 : ℝ)) = 2)]
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    Real.log_nonpos (Phi_pos (u / √2)).le (Phi_lt _).le]

private lemma D_bound {K α : ℝ} (hK : 0 < K) (hK2 : K < √2)
    (hα : α ∈ Icc (0 : ℝ) 1) : D K (K ^ 2 * α) ≤ 1 / 2 := by
  unfold D
  split_ifs with hb
  · have hle := mul_le_of_le_one_right (sq_nonneg K) hα.2
    have hp : 0 < K ^ 2 * α := by linarith
    have hl : Real.log (K ^ 2 * α) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos hp, K_sq hK hK2]
    rw [div_le_iff₀ (by positivity : 0 < 2 * K ^ 2)]
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  norm_num

theorem exponent_large {K u α : ℝ} (hK : 0 < K) (hK2 : K < √2) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hu : √(8 * (3 + 1 / (2 * K ^ 2))) ≤ u) : T K (-(1 / 2)) u α ≤ -1 - u ^ 2 / 8 := by
  have hp := (Real.sqrt_nonneg _).trans hu
  have hs : 8 * (3 + 1 / (2 * K ^ 2)) ≤ u ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 * (3 + 1 / (2 * K ^ 2)))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  have h1 := mul_le_mul_of_nonneg_left (log_tail hp) (sub_nonneg.mpr hα.2)
  have h2 := mul_le_mul_of_nonneg_left (log_L_tail u) hα.1
  have h3 := mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg u)
  have h4 : Real.binEntropy α ≤ 1 := by
    exact Real.binEntropy_le_log_two.trans
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))
  have he : -(1 / 2 : ℝ) / K ^ 2 = -(1 / (2 * K ^ 2)) := by ring
  have hd : D K (K ^ 2 * α) ≤ 1 := (D_bound hK hK2 hα).trans (by norm_num)
  unfold T
  rw [he]
  linear_combination h1 + h2 + h3 / 4 + h4 + hd + hs / 8

theorem exponent_nonvacuous : ∃ K u : ℝ, 0 < K ∧ K < √2 ∧ 0 ≤ u ∧ F u = 1 / K ^ 2 ∧ T K 0 u (Phi u) = 0 := by
  have hk : (1 : ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  obtain ⟨u, ⟨hu, hf⟩, _⟩ := F_root zero_lt_one hk
  refine ⟨1, u, zero_lt_one, hk, hu, hf, ?_⟩
  rw [T_zero (by simpa using (Phi_lt u).le : (1 : ℝ) ^ 2 * Phi u ≤ 1), B_eq]

end

end LVUnique
