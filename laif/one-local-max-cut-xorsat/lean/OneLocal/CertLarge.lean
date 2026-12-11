import OneLocal.Certificate
import OneLocal.CertMid

/-!
# Depth-one QAOA beats every classical one-local rule for `q ≥ 117`

An analytic proof, with the definitions of `OneLocal.Certificate`.

* Classical side: with `Q(t) = 1/2 - Ig(t)/√(2π)` the Gaussian tail, `Q(T) ≥ φ(T)(1/T - 1/T³)` for `T > 0`,
  from `exp(-u²/2) ≥ 1 - u²/2` on `[T, T + √2]`; on `[0, T]` the function `Q - rφ` with `r = 1/T - 1/T³` is
  antitone, so `Q ≥ rφ` there. Then `|2Φ - 1|^(q-1) · 2φ ≤ exp(-2(q-1)rφ) · 2φ ≤ 1/(e (q-1) r)` on `[0, T]`, and
  the profile is at most `2φ(T)` beyond `T`. The split point is `T = √(2 log(q-1))`.
* QAOA side: with `θ = π/(2q)`, `w = exp(-2g²)` and `2β = arctan(tan θ / w)`, the number
  `cos 2β + i w sin 2β` has argument `θ`, so its `q`-th power is purely imaginary, and its modulus is at least
  `exp(-θ²/(2w²))`. This gives the value `√(2/q) g exp(-π² exp(4g²)/(8q))`, used at `exp(4g²) = q/e²`.
-/

namespace OneLocal.Cert

open Real

/-! ## Gaussian tail -/

lemma hasDerivAt_Ig (x : ℝ) : HasDerivAt Ig (exp (-(x ^ 2 / 2))) x :=
  (cont_g.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-(x ^ 2 / 2))) (exp (-(x ^ 2 / 2)) * (-x)) x := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; push_cast; ring
  exact h.exp

/-- Lower bound for the Gaussian integral over `[T, T + √2]`. -/
lemma piece_lower {T : ℝ} (hT : 0 < T) :
    exp (-(T ^ 2 / 2)) * (1 / T - 1 / T ^ 3) ≤ ∫ x in T..T + √2, exp (-(x ^ 2 / 2)) := by
  have hT0 : T ≠ 0 := hT.ne'
  set E := exp (-(T ^ 2 / 2)) with hE
  have hEpos : 0 < E := exp_pos _
  let G : ℝ → ℝ := fun x => E * (exp (-(T * (x - T))) * (1 - (x - T) ^ 2 / 2))
  let P : ℝ → ℝ := fun x =>
    E * (exp (-(T * (x - T))) * (1 / T ^ 3 - 1 / T + (x - T) / T ^ 2 + (x - T) ^ 2 / (2 * T)))
  have hP : ∀ x, HasDerivAt P (G x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(T * (x - T))) (-T) x := by
      have := (((hasDerivAt_id' x).sub_const T).const_mul T).neg
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => 1 / T ^ 3 - 1 / T + (x - T) / T ^ 2 + (x - T) ^ 2 / (2 * T))
        (1 / T ^ 2 + (x - T) / T) x := by
      have a := ((hasDerivAt_id' x).sub_const T).div_const (T ^ 2)
      have b := (((hasDerivAt_id' x).sub_const T).pow 2).div_const (2 * T)
      have := (a.const_add (1 / T ^ 3 - 1 / T)).add b
      convert this using 1; field_simp; ring
    have := (h1.exp.mul h3).const_mul E
    convert this using 1
    simp only [G]; field_simp; ring
  have hGc : Continuous G := by fun_prop
  have hint : ∫ x in T..T + √2, G x = P (T + √2) - P T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x) (hGc.intervalIntegrable _ _)
  have hval : P (T + √2) - P T = E * (1 / T - 1 / T ^ 3) + E * exp (-(T * √2)) * (1 / T ^ 3 + √2 / T ^ 2) := by
    simp only [P]
    rw [show T + √2 - T = √2 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self, mul_zero, neg_zero,
      exp_zero]
    field_simp; ring
  have hle : ∫ x in T..T + √2, G x ≤ ∫ x in T..T + √2, exp (-(x ^ 2 / 2)) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.sqrt_nonneg 2]) (hGc.intervalIntegrable _ _)
      (cont_g.intervalIntegrable _ _)
    intro x _
    have hsplit : exp (-(x ^ 2 / 2)) = E * (exp (-(T * (x - T))) * exp (-((x - T) ^ 2 / 2))) := by
      rw [hE, ← exp_add, ← exp_add]; congr 1; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ hEpos.le
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [add_one_le_exp (-((x - T) ^ 2 / 2))]
  have hextra : 0 ≤ E * exp (-(T * √2)) * (1 / T ^ 3 + √2 / T ^ 2) := by positivity
  linarith

/-- The Gaussian tail at `T > 0`: `∫_T^∞ exp(-x²/2) ≥ exp(-T²/2) (1/T - 1/T³)`. -/
lemma tail_at {T : ℝ} (hT : 0 < T) :
    exp (-(T ^ 2 / 2)) * (1 / T - 1 / T ^ 3) ≤ √(2 * π) / 2 - Ig T := by
  have h1 := piece_lower hT
  have h2 : Ig (T + √2) - Ig T = ∫ x in T..T + √2, exp (-(x ^ 2 / 2)) :=
    intervalIntegral.integral_interval_sub_left (cont_g.intervalIntegrable _ _) (cont_g.intervalIntegrable _ _)
  have h3 := Ig_le_half (show (0 : ℝ) ≤ T + √2 by positivity)
  linarith

lemma r_bounds {T : ℝ} (hT : 1 < T) : 0 < 1 / T - 1 / T ^ 3 ∧ (1 / T - 1 / T ^ 3) * T ≤ 1 := by
  have hT0 : 0 < T := by linarith
  have hT2 : 1 < T ^ 2 := by nlinarith
  have hT3 : T < T ^ 3 := by
    calc T = T * 1 := by ring
      _ < T * T ^ 2 := mul_lt_mul_of_pos_left hT2 hT0
      _ = T ^ 3 := by ring
  constructor
  · have := one_div_lt_one_div_of_lt hT0 hT3; linarith
  · have : (1 / T - 1 / T ^ 3) * T = 1 - 1 / T ^ 2 := by field_simp
    rw [this]; have : 0 < 1 / T ^ 2 := by positivity
    linarith

/-- Mills-type bound on `[0, T]`: `(1/T - 1/T³) exp(-t²/2) ≤ √(2π)/2 - Ig t`. -/
lemma mills_on {T t : ℝ} (hT : 1 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (1 / T - 1 / T ^ 3) * exp (-(t ^ 2 / 2)) ≤ √(2 * π) / 2 - Ig t := by
  obtain ⟨hr0, hr1⟩ := r_bounds hT
  set r := 1 / T - 1 / T ^ 3 with hr
  let H : ℝ → ℝ := fun x => √(2 * π) / 2 - Ig x - r * exp (-(x ^ 2 / 2))
  have hH : ∀ x, HasDerivAt H (exp (-(x ^ 2 / 2)) * (r * x - 1)) x := by
    intro x
    have := ((hasDerivAt_Ig x).const_sub (√(2 * π) / 2)).sub ((hasDerivAt_gauss x).const_mul r)
    convert this using 1; ring
  have hanti : AntitoneOn H (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun x _ => (hH x).continuousAt.continuousWithinAt
    · exact fun x _ => (hH x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hH x).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      have : r * x ≤ r * T := mul_le_mul_of_nonneg_left hx.2.le hr0.le
      linarith
  have hmono := hanti ⟨ht0, htT⟩ ⟨by linarith, le_rfl⟩ htT
  have hTT := tail_at (by linarith : (0 : ℝ) < T)
  simp only [H] at hmono
  linarith

/-! ## The classical profile -/

lemma prof_le_low (q : ℕ) (hq : 2 ≤ q) {T t : ℝ} (hT : 1 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    prof q t ≤ 1 / (exp 1 * ((q - 1 : ℕ) : ℝ) * (1 / T - 1 / T ^ 3)) := by
  obtain ⟨hr0, -⟩ := r_bounds hT
  set r := 1 / T - 1 / T ^ 3 with hr
  set m : ℝ := ((q - 1 : ℕ) : ℝ) with hmdef
  have hm : 1 ≤ m := by rw [hmdef]; exact_mod_cast (by omega : 1 ≤ q - 1)
  have hM := mills_on hT ht0 htT
  have hs := sqrt2pi_pos
  have hA : 2 * Phi t - 1 ≤ 1 - 2 * r * phi t := by
    unfold Phi phi
    have : 2 * (Ig t / √(2 * π)) ≤ 1 - 2 * r * (exp (-(t ^ 2 / 2)) / √(2 * π)) := by
      rw [show 1 - 2 * r * (exp (-(t ^ 2 / 2)) / √(2 * π)) = (√(2 * π) - 2 * r * exp (-(t ^ 2 / 2))) / √(2 * π) by
        field_simp, show 2 * (Ig t / √(2 * π)) = 2 * Ig t / √(2 * π) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith
  have h0 := twoPhi_nonneg ht0
  have hB : 2 * Phi t - 1 ≤ exp (-(2 * r * phi t)) := by linarith [add_one_le_exp (-(2 * r * phi t))]
  have hC : (2 * Phi t - 1) ^ (q - 1) ≤ exp (-(2 * r * phi t * m)) := by
    calc (2 * Phi t - 1) ^ (q - 1) ≤ (exp (-(2 * r * phi t))) ^ (q - 1) := pow_le_pow_left₀ h0 hB _
      _ = exp (-(2 * r * phi t * m)) := by rw [← exp_nat_mul, hmdef]; congr 1; ring
  have hphi := phi_pos t
  set y := 2 * r * phi t * m with hy
  have hyexp : y * exp (-y) ≤ exp (-1) := by
    have := add_one_le_exp (y - 1)
    calc y * exp (-y) ≤ exp (y - 1) * exp (-y) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; ring_nf
  unfold prof
  rw [abs_of_nonneg h0]
  calc (2 * Phi t - 1) ^ (q - 1) * (2 * phi t) ≤ exp (-y) * (2 * phi t) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = y * exp (-y) / (r * m) := by rw [hy]; field_simp
    _ ≤ exp (-1) / (r * m) := div_le_div_of_nonneg_right hyexp (by positivity)
    _ = 1 / (exp 1 * m * r) := by rw [exp_neg]; field_simp

lemma prof_le_high (q : ℕ) {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) : prof q t ≤ 2 * phi T := by
  have ht0 : 0 ≤ t := hT.trans ht
  unfold prof
  rw [abs_of_nonneg (twoPhi_nonneg ht0)]
  have h1 : (2 * Phi t - 1) ^ (q - 1) ≤ 1 := pow_le_one₀ (twoPhi_nonneg ht0) (twoPhi_le_one ht0)
  have h2 := phi_anti hT ht
  have h3 := phi_pos t
  have h4 : 0 ≤ (2 * Phi t - 1) ^ (q - 1) := pow_nonneg (twoPhi_nonneg ht0) _
  nlinarith

lemma prof_le_max (q : ℕ) (hq : 2 ≤ q) {T : ℝ} (hT : 1 < T) (t : ℝ) :
    prof q t ≤ max (1 / (exp 1 * ((q - 1 : ℕ) : ℝ) * (1 / T - 1 / T ^ 3))) (2 * phi T) := by
  wlog ht : 0 ≤ t generalizing t
  · rw [← prof_neg]; exact this (-t) (by linarith)
  rcases le_total t T with h | h
  · exact le_max_of_le_left (prof_le_low q hq hT ht h)
  · exact le_max_of_le_right (prof_le_high q (by linarith) h)

/-! ## The QAOA side -/

lemma qaoa_lower (q : ℕ) (hq : 2 ≤ q) {g : ℝ} (hg : 0 ≤ g) :
    ∃ β : ℝ, √(2 / q) * g * exp (-(π ^ 2 * exp (4 * g ^ 2) / (8 * q))) ≤ qaoaVal q g β := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set θ := π / (2 * q) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < π / 2 := by
    rw [hθ, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hsin0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  set w := exp (-(2 * g ^ 2)) with hw
  have hw0 : 0 < w := exp_pos _
  set v := tan θ / w with hv
  set S := √(1 + v ^ 2) with hSdef
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  set D := cos θ * S with hD
  have hD0 : 0 < D := mul_pos hcos hS
  set c := 1 / D with hc
  have hc0 : 0 < c := by positivity
  refine ⟨arctan v / 2, ?_⟩
  have h2b : 2 * (arctan v / 2) = arctan v := by ring
  have e1 : 1 / S = c * cos θ := by rw [hc, hD]; field_simp
  have e2 : exp (-(2 * g ^ 2)) * (v / S) = c * sin θ := by
    rw [hc, hD, hv, tan_eq_sin_div_cos, ← hw]; field_simp
  have hz : (((cos (2 * (arctan v / 2)) : ℝ) : ℂ) +
      Complex.I * ((exp (-(2 * g ^ 2)) * sin (2 * (arctan v / 2)) : ℝ) : ℂ)) =
      (c : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [h2b, cos_arctan, sin_arctan, ← hSdef, e1, e2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqθ : (q : ℂ) * (θ : ℂ) = ((π / 2 : ℝ) : ℂ) := by
    rw [hθ]; push_cast; field_simp
  have hpow : ((((cos (2 * (arctan v / 2)) : ℝ) : ℂ) +
      Complex.I * ((exp (-(2 * g ^ 2)) * sin (2 * (arctan v / 2)) : ℝ) : ℂ)) ^ q).im = c ^ q := by
    rw [hz, mul_pow, Complex.cos_add_sin_mul_I_pow, hqθ, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, Complex.mul_I_im]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  -- modulus bound
  have hD2 : D ^ 2 = cos θ ^ 2 + sin θ ^ 2 / w ^ 2 := by
    rw [hD, mul_pow, hSdef, Real.sq_sqrt (by positivity), hv, tan_eq_sin_div_cos]; field_simp
  have hsinθ : sin θ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hsin0 (sin_le hθ0.le) 2
  have hw2 : 1 / w ^ 2 = exp (4 * g ^ 2) := by
    rw [hw, ← exp_nat_mul, one_div, ← exp_neg]; congr 1; push_cast; ring
  have hw2ge : 1 ≤ 1 / w ^ 2 := by rw [hw2]; exact one_le_exp (by positivity)
  set x := θ ^ 2 * exp (4 * g ^ 2) with hx
  have hD2le : D ^ 2 ≤ exp (x / 2) ^ 2 := by
    rw [← exp_nat_mul]
    have hcs : cos θ ^ 2 = 1 - sin θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
    have h1 : D ^ 2 ≤ 1 + x := by
      rw [hD2, hcs, hx, ← hw2]
      have : sin θ ^ 2 / w ^ 2 = sin θ ^ 2 * (1 / w ^ 2) := by ring
      rw [this]; nlinarith [sq_nonneg (sin θ)]
    have h2 := add_one_le_exp x
    calc D ^ 2 ≤ 1 + x := h1
      _ ≤ exp x := by linarith
      _ = exp (((2 : ℕ) : ℝ) * (x / 2)) := by congr 1; push_cast; ring
  have hDle : D ≤ exp (x / 2) := le_of_pow_le_pow_left₀ two_ne_zero (exp_pos _).le hD2le
  have hcge : exp (-(x / 2)) ≤ c := by
    rw [hc, exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hD0 hDle
  have hcq : exp (-(π ^ 2 * exp (4 * g ^ 2) / (8 * q))) ≤ c ^ q := by
    have := pow_le_pow_left₀ (exp_pos _).le hcge q
    rw [← exp_nat_mul] at this
    convert this using 2
    rw [hx, hθ]; field_simp; ring
  unfold qaoaVal
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hcq (by positivity)

/-! ## Numerical facts -/

lemma exp_44_le : exp (4.4 : ℝ) ≤ 116 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : (0.6 : ℝ) ≤ exp (-(0.4 : ℝ)) := by linarith [add_one_le_exp (-(0.4 : ℝ))]
  have h3 : exp (0.4 : ℝ) * exp (-(0.4 : ℝ)) = 1 := by rw [← exp_add]; norm_num
  have h4 : exp (0.4 : ℝ) ≤ 5 / 3 := by nlinarith [exp_pos (0.4 : ℝ)]
  have h5 : exp (4.4 : ℝ) = exp 1 ^ 4 * exp 0.4 := by rw [← exp_nat_mul, ← exp_add]; norm_num
  have h6 : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le h1.le 4
  rw [h5]
  calc exp 1 ^ 4 * exp 0.4 ≤ (2.7182818286 : ℝ) ^ 4 * (5 / 3) :=
        mul_le_mul h6 h4 (exp_pos _).le (by positivity)
    _ ≤ 116 := by norm_num

lemma exp_one_sq_ge : (7.387 : ℝ) ≤ exp 1 ^ 2 := by
  have h := Real.exp_one_gt_d9
  nlinarith

lemma E_sq_ge : (0.71 : ℝ) ≤ exp (-(π ^ 2 * exp (-2) / 4)) := by
  have hpi := Real.pi_lt_d4
  have he2 : exp (-2 : ℝ) ≤ 0.1354 := by
    have h7 := exp_one_sq_ge
    have : exp (-2 : ℝ) * exp 1 ^ 2 = 1 := by rw [← exp_nat_mul, ← exp_add]; norm_num
    nlinarith [exp_pos (-2 : ℝ)]
  have hy : π ^ 2 * exp (-2) / 4 ≤ 0.335 := by
    have : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le hpi.le 2
    have h0 : 0 ≤ exp (-2 : ℝ) := (exp_pos _).le
    nlinarith
  have h1 : exp (-(0.335 : ℝ)) ≤ exp (-(π ^ 2 * exp (-2) / 4)) := exp_le_exp.mpr (by linarith)
  have h2 := le_exp_neg_odd 1 (by norm_num : (0 : ℝ) ≤ 0.335)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  linarith

lemma sqrt_two_pi_ge : (2.5 : ℝ) ≤ √(2 * π) := by
  rw [show (2.5 : ℝ) = √(2.5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_gt_three, Real.pi_gt_d2]

lemma polyA {s : ℝ} (hs : 8.8 ≤ s) : (117 / 232 : ℝ) ^ 2 * s ^ 3 < (s - 4) / 8 * 0.71 * (7.387 * (s - 1) ^ 2) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ s = 8.8 + u := ⟨s - 8.8, by linarith, by ring⟩
  nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu]

lemma branchA {q m s T e g E : ℝ} (hm0 : 0 < m) (hqm : q ≤ 117 / 116 * m) (hq0 : 0 < q) (hs : 8.8 ≤ s)
    (hT0 : 0 ≤ T) (hT2 : T ^ 2 = s) (he : 7.387 ≤ e ^ 2) (he0 : 0 < e)
    (hgE : (s - 4) / 8 * 0.71 ≤ (g * E) ^ 2) (hgE0 : 0 ≤ g * E) :
    q / 2 * (1 / (e * m * ((s - 1) / (T * s)))) < g * E := by
  have hs1 : 0 < s - 1 := by linarith
  have hT : 0 < T := by nlinarith
  have hY : q / 2 * (1 / (e * m * ((s - 1) / (T * s)))) ≤ 117 / 232 * (T * s / (e * (s - 1))) := by
    rw [show q / 2 * (1 / (e * m * ((s - 1) / (T * s)))) = (q / m) * (T * s / (2 * e * (s - 1))) by
      field_simp]
    rw [show (117 : ℝ) / 232 * (T * s / (e * (s - 1))) = (117 / 116) * (T * s / (2 * e * (s - 1))) by
      field_simp; ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hm0]; linarith
  refine lt_of_le_of_lt hY ?_
  apply lt_of_pow_lt_pow_left₀ 2 hgE0
  have hsq : (117 / 232 * (T * s / (e * (s - 1)))) ^ 2 = (117 / 232) ^ 2 * s ^ 3 / (e ^ 2 * (s - 1) ^ 2) := by
    rw [show s ^ 3 = T ^ 2 * s ^ 2 by rw [hT2]; ring]; field_simp
  rw [hsq]
  refine lt_of_lt_of_le ?_ hgE
  rw [div_lt_iff₀ (by positivity)]
  have hp := polyA hs
  have h4 : 0 ≤ (s - 4) / 8 * 0.71 := by nlinarith
  have : (s - 4) / 8 * 0.71 * (7.387 * (s - 1) ^ 2) ≤ (s - 4) / 8 * 0.71 * (e ^ 2 * (s - 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _)) h4
  linarith

lemma branchB {q m w g E : ℝ} (hm0 : 0 < m) (hqm : q ≤ 117 / 116 * m) (hw : 2.5 ≤ w)
    (hgE : 4.8 / 8 * 0.71 ≤ (g * E) ^ 2) (hgE0 : 0 ≤ g * E) :
    q / 2 * (2 * (1 / (m * w))) < g * E := by
  have hw0 : 0 < w := by linarith
  have hY : q / 2 * (2 * (1 / (m * w))) ≤ 117 / 116 / 2.5 := by
    rw [show q / 2 * (2 * (1 / (m * w))) = (q / m) / w by field_simp]
    exact div_le_div₀ (by norm_num) (by rw [div_le_iff₀ hm0]; linarith) (by norm_num) hw
  refine lt_of_le_of_lt hY ?_
  apply lt_of_pow_lt_pow_left₀ 2 hgE0
  nlinarith

/-! ## Main theorem for `q ≥ 117` -/

/-- **Certificate, large range.** For every `q ≥ 117` there are angles `g, β` at which the depth-one QAOA value
exceeds `√(q/2) · |2Φ(t) - 1|^(q-1) · 2φ(t)` for every threshold `t`. -/
theorem certificate_large (q : ℕ) (hq : 117 ≤ q) :
    ∃ g β : ℝ, ∀ t : ℝ, √((q : ℝ) / 2) * prof q t < qaoaVal q g β := by
  have hqR : (117 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set m : ℝ := ((q - 1 : ℕ) : ℝ) with hmdef
  have hmq : m = q - 1 := by rw [hmdef, Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
  have hm : (116 : ℝ) ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hqm : (q : ℝ) ≤ 117 / 116 * m := by linarith
  set L := Real.log m with hL
  have hL44 : 4.4 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hm0]; linarith [exp_44_le]
  set s := 2 * L with hs
  have hs88 : 8.8 ≤ s := by linarith
  set T := √s with hT
  have hT0 : 0 ≤ T := Real.sqrt_nonneg s
  have hT2 : T ^ 2 = s := Real.sq_sqrt (by linarith)
  have hT1 : 1 < T := by nlinarith
  have hlogq : L ≤ Real.log q := Real.log_le_log hm0 (by linarith)
  set g := √(Real.log q - 2) / 2 with hg
  have hg0 : 0 ≤ g := by positivity
  have hg2 : g ^ 2 = (Real.log q - 2) / 4 := by
    rw [hg, div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hg2s : (s - 4) / 8 ≤ g ^ 2 := by rw [hg2]; linarith
  obtain ⟨β, hβ⟩ := qaoa_lower q (by omega) hg0
  refine ⟨g, β, fun t => ?_⟩
  have hexp4 : exp (4 * g ^ 2) = q * exp (-2) := by
    rw [hg2, show 4 * ((Real.log q - 2) / 4) = Real.log q + (-2) by ring, exp_add, exp_log hq0]
  set E := exp (-(π ^ 2 * exp (4 * g ^ 2) / (8 * q))) with hEdef
  have hE0 : 0 < E := exp_pos _
  have hE2 : E ^ 2 = exp (-(π ^ 2 * exp (-2) / 4)) := by
    rw [hEdef, ← exp_nat_mul, hexp4]; congr 1; field_simp; ring
  have hEsq : (0.71 : ℝ) ≤ E ^ 2 := hE2 ▸ E_sq_ge
  have hgE2 : (s - 4) / 8 * 0.71 ≤ (g * E) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hg2s hEsq (by norm_num) (sq_nonneg _)
  have hgE0 : 0 ≤ g * E := by positivity
  have hp := prof_le_max q (by omega) hT1 t
  obtain ⟨hr0, -⟩ := r_bounds hT1
  set r := 1 / T - 1 / T ^ 3 with hrdef
  have hr : r = (s - 1) / (T * s) := by
    have hTne : T ≠ 0 := by linarith
    rw [hrdef, ← hT2]; field_simp
  have hA : (q : ℝ) / 2 * (1 / (exp 1 * m * r)) < g * E := by
    rw [hr]; exact branchA hm0 hqm hq0 hs88 hT0 hT2 exp_one_sq_ge (exp_pos 1) hgE2 hgE0
  have hB : (q : ℝ) / 2 * (2 * phi T) < g * E := by
    have hphiT : phi T = 1 / (m * √(2 * π)) := by
      unfold phi
      rw [hT2, show -(s / 2) = -L by rw [hs]; ring, exp_neg, exp_log hm0]; field_simp
    rw [hphiT]
    exact branchB hm0 hqm sqrt_two_pi_ge (le_trans (by linarith) hgE2) hgE0
  have hX : (q : ℝ) / 2 * max (1 / (exp 1 * m * r)) (2 * phi T) < g * E := by
    rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_lt hA hB
  -- assemble
  set X := max (1 / (exp 1 * m * r)) (2 * phi T) with hXdef
  have hX0 : 0 ≤ X := le_max_of_le_right (by linarith [phi_pos T])
  have hsq : 0 < √((q : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : √((q : ℝ) / 2) * X < √(2 / (q : ℝ)) * g * E := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h2 : ((q : ℝ) / 2 * X) ^ 2 < (g * E) ^ 2 := pow_lt_pow_left₀ hX (by positivity) two_ne_zero
    calc (q : ℝ) / 2 * X ^ 2 = 2 / q * ((q / 2 * X) ^ 2) := by field_simp
      _ < 2 / q * (g * E) ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 2 / q * g ^ 2 * E ^ 2 := by ring
  calc √((q : ℝ) / 2) * prof q t ≤ √((q : ℝ) / 2) * X := mul_le_mul_of_nonneg_left hp hsq.le
    _ < √(2 / (q : ℝ)) * g * E := hlt
    _ ≤ qaoaVal q g β := hβ

/-- **Certificate for every `q ≥ 5`.** -/
theorem certificate_all (q : ℕ) (h5 : 5 ≤ q) :
    ∃ g β : ℝ, ∀ t : ℝ, √((q : ℝ) / 2) * prof q t < qaoaVal q g β := by
  rcases Nat.lt_or_ge q 41 with h | h
  · exact certificate q h5 (by omega)
  rcases Nat.lt_or_ge q 117 with h' | h'
  · exact certificate_mid q h (by omega)
  · exact certificate_large q h'

end OneLocal.Cert
