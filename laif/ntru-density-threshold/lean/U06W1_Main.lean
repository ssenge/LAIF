import Mathlib
import U06W1_Gamma
import U06W1_Mgf
import U06Z_Main
import U06Z_FinalT1
import U06M1_Numerics
import U06M1_Main

open scoped Real NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology NtruThreshold

namespace U06W1

/-- General Chernoff bound for the geometric mean in the Gaussian key model with centre `c`:
for `0 < s < 2`, `P(GM < q) ≤ exp (s m b) Γ(2 - s)^m`, where `m = n/2` and `b = -log (c²/2)`. -/
theorem chernoff_general
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))))
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal ≤
      Real.exp (s * ((n / 2 : ℕ) : ℝ) * (-Real.log (c ^ 2 / 2))) * Real.Gamma (2 - s) ^ (n / 2) := by
  classical
  obtain ⟨k, hk⟩ := hpow
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hev : Even n := by rw [hk]; exact (Nat.even_pow.mpr ⟨even_two, hk0⟩)
  obtain ⟨m, rfl⟩ := hev
  have hm : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : ((m + m : ℕ) : ℝ) = m + m := by push_cast; ring
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  set v : ℝ≥0 := Real.toNNReal (c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ))) with hv
  have hvpos : (0:ℝ) < c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ)) := by rw [hnR]; positivity
  have hvR : (v : ℝ) = c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ)) := Real.coe_toNNReal _ hvpos.le
  have hv0 : 0 < v := by
    have : (0:ℝ) < v := by rw [hvR]; exact hvpos
    exact_mod_cast this
  have hmeas : ∀ a, Measurable (Sum.elim F G a) := by
    intro a; cases a with
    | inl k => exact hF k
    | inr k => exact hG k
  obtain ⟨Γ, hΓm, hΓind, hΓlaw, hΓeq⟩ := gamma_family P m hm (Sum.elim F G) v hv0 hmeas hind hlaw
  have hLm : ∀ j, Measurable (fun ω => Real.log (Γ j ω)) := fun j => Real.measurable_log.comp (hΓm j)
  have hLind : iIndepFun (fun j ω => Real.log (Γ j ω)) P :=
    hΓind.comp (fun _ => Real.log) (fun _ => Real.measurable_log)
  have hpos : ∀ᵐ ω ∂P, ∀ j, 0 < Γ j ω := by
    rw [ae_all_iff]
    intro j
    have h := gamma2_ae_pos
    rw [← hΓlaw j] at h
    exact (ae_map_iff (hΓm j).aemeasurable measurableSet_Ioi).1 h
  set b : ℝ := -Real.log (c ^ 2 / 2) with hb
  -- inclusion of events, almost everywhere
  have hsub : {ω | GM (m + m) (fun k => F k ω) (fun k => G k ω) < q}
      ≤ᵐ[P] {ω | (∑ j, fun ω => Real.log (Γ j ω)) ω ≤ (m : ℝ) * b} := by
    filter_upwards [hpos] with ω hω
    intro hlt
    have hX : ∀ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω)
        = 2 * ((v : ℝ) * m) * Γ j ω := by
      intro j
      rw [Xj_eq]
      have : (fun a => Sum.elim (fun k => F k ω) (fun k => G k ω) a) = fun a => Sum.elim F G a ω := by
        funext a; cases a <;> rfl
      simp only [this]
      exact hΓeq ω j
    have h2vm : 2 * ((v : ℝ) * m) = c ^ 2 * q / 2 := by
      rw [hvR, hnR]; field_simp; ring
    have hXpos : ∀ j : Fin m, 0 < embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω) := by
      intro j; rw [hX j, h2vm]; have := hω j; positivity
    have hNm : Nm (m + m) (fun k => F k ω) (fun k => G k ω) =
        (∏ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω)) ^ 2 := Nm_eq _ _ _
    have hprodpos : 0 < ∏ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω) :=
      Finset.prod_pos (fun j _ => hXpos j)
    have hlogGM : Real.log (GM (m + m) (fun k => F k ω) (fun k => G k ω))
        = Real.log (c ^ 2 * q / 2) + (1 / (m : ℝ)) * ∑ j, Real.log (Γ j ω) := by
      unfold GM
      rw [Real.log_rpow (by rw [hNm]; positivity), hNm, Real.log_pow, Real.log_prod (fun j _ => (hXpos j).ne')]
      simp_rw [hX, h2vm]
      have : ∀ j : Fin m, Real.log (c ^ 2 * q / 2 * Γ j ω) = Real.log (c ^ 2 * q / 2) + Real.log (Γ j ω) := by
        intro j
        rw [Real.log_mul (by positivity) (hω j).ne']
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hnR]
      push_cast
      field_simp
      ring
    have hGMpos : 0 < GM (m + m) (fun k => F k ω) (fun k => G k ω) := by
      unfold GM; rw [hNm]; positivity
    have hq2 : Real.log (c ^ 2 * q / 2) = Real.log (c ^ 2 / 2) + Real.log q := by
      rw [show c ^ 2 * q / 2 = c ^ 2 / 2 * q by ring, Real.log_mul (by positivity) hq.ne']
    have hlt' : Real.log (GM (m + m) (fun k => F k ω) (fun k => G k ω)) < Real.log q :=
      Real.log_lt_log hGMpos hlt
    rw [hlogGM, hq2] at hlt'
    have h3 : (1 / (m : ℝ)) * ∑ j, Real.log (Γ j ω) < b := by rw [hb]; linarith
    have h4 : ∑ j, Real.log (Γ j ω) < m * b := by
      have := mul_lt_mul_of_pos_left h3 hmR
      rw [← mul_assoc, mul_one_div_cancel hmR.ne', one_mul] at this
      exact this
    have hsum : (∑ j, fun ω => Real.log (Γ j ω)) ω = ∑ j, Real.log (Γ j ω) := by simp
    rw [hsum]; exact h4.le
  -- Chernoff
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ω => Real.exp ((-s) * Real.log (Γ j ω))) P :=
    fun j _ => (mgf_log_gamma2 P (Γ j) (hΓm j) (hΓlaw j) hs0 hs2).1
  have hintsum := hLind.integrable_exp_mul_sum (t := -s) hLm hint
  have hmark := measure_le_le_exp_mul_mgf (μ := P) (X := ∑ j, fun ω => Real.log (Γ j ω)) (t := -s)
    ((m : ℝ) * b) (by linarith) hintsum
  rw [hLind.mgf_sum hLm] at hmark
  have hprod : ∏ j : Fin m, mgf (fun ω => Real.log (Γ j ω)) P (-s) = Real.Gamma (2 - s) ^ m := by
    rw [Finset.prod_congr rfl (fun j _ => (mgf_log_gamma2 P (Γ j) (hΓm j) (hΓlaw j) hs0 hs2).2)]
    simp
  rw [hprod] at hmark
  have hmono : (P {ω | GM (m + m) (fun k => F k ω) (fun k => G k ω) < q}).toReal ≤
      P.real {ω | (∑ j, fun ω => Real.log (Γ j ω)) ω ≤ (m : ℝ) * b} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  refine hmono.trans (hmark.trans (le_of_eq ?_))
  rw [neg_neg]; ring_nf

/-- Taylor lower bound for the exponential, packaged: `exp (-x) ≤ y` once `1 ≤ y` times the
degree-seven partial sum. -/
lemma exp_neg_le_of_taylor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : 1 ≤ y * ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ)) : Real.exp (-x) ≤ y := by
  have h1 := U06M1.taylor_le_exp hx
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) hy, inv_eq_one_div, div_le_iff₀ hy]
  nlinarith

/-- The centre bound: `-log ((117/100)² / 2) ≤ 38/100`. -/
lemma centre_log_le : -Real.log (((117 : ℝ) / 100) ^ 2 / 2) ≤ 38 / 100 := by
  have h : Real.exp (-(38 / 100 : ℝ)) ≤ ((117 : ℝ) / 100) ^ 2 / 2 := by
    refine exp_neg_le_of_taylor (by norm_num) (by norm_num) ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have := (Real.le_log_iff_exp_le (by norm_num)).2 h
  linarith

/-- Numerical core: at `s = 1/25` the exponent is at most `-1/1500`. -/
lemma exponent_le : (1 / 25 : ℝ) * (38 / 100) - 1 / 25 * (1 - Real.eulerMascheroniConstant)
    + 7 / 20 * (1 / 25 : ℝ) ^ 2 ≤ -(1 / 1500) := by
  have := U06M1.eulerGamma_bounds
  nlinarith [this.1]

/-- **Chernoff bound.** In the Gaussian key model of `falcon_success_le`,
`P(GM < q) ≤ exp (-n / 3000)`. -/
theorem falcon_success_chernoff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (q : ℝ) (hq : 0 < q)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a)
      = gaussianReal 0 (Real.toNNReal ((117 / 100 : ℝ) ^ 2 * q / (2 * n)))) :
    (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal ≤ Real.exp (-(n : ℝ) / 3000) := by
  have h := chernoff_general P n hn hpow (117 / 100) q (by norm_num) hq F G hF hG hind hlaw
    (s := 1 / 25) (by norm_num) (by norm_num)
  refine h.trans ?_
  obtain ⟨k, hk⟩ := hpow
  have hk0 : k ≠ 0 := by rintro rfl; omega
  obtain ⟨m, hm⟩ : Even n := by rw [hk]; exact (Nat.even_pow.mpr ⟨even_two, hk0⟩)
  have hmn : n / 2 = m := by omega
  rw [hmn]
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnR : (n : ℝ) = m + m := by rw [hm]; push_cast; ring
  have hG0 : 0 < Real.Gamma (2 - 1 / 25) := Real.Gamma_pos_of_pos (by norm_num)
  have hlogG := log_gamma_two_sub_le (s := 1 / 25) (by norm_num) (by norm_num)
  have hGle : Real.Gamma (2 - 1 / 25) ≤ Real.exp (-(1 / 25) * (1 - Real.eulerMascheroniConstant) + 7 / 20 * (1 / 25) ^ 2) := by
    calc Real.Gamma (2 - 1 / 25) = Real.exp (Real.log (Real.Gamma (2 - 1 / 25))) := (Real.exp_log hG0).symm
      _ ≤ _ := Real.exp_le_exp.2 hlogG
  have hpw : Real.Gamma (2 - 1 / 25) ^ m ≤ Real.exp (-(1 / 25) * (1 - Real.eulerMascheroniConstant) + 7 / 20 * (1 / 25) ^ 2) ^ m :=
    pow_le_pow_left₀ hG0.le hGle m
  rw [← Real.exp_nat_mul] at hpw
  have hb := centre_log_le
  calc Real.exp (1 / 25 * (m : ℝ) * (-Real.log (((117 : ℝ) / 100) ^ 2 / 2))) * Real.Gamma (2 - 1 / 25) ^ m
      ≤ Real.exp (1 / 25 * (m : ℝ) * (38 / 100)) * Real.exp ((m : ℝ) * (-(1 / 25) * (1 - Real.eulerMascheroniConstant) + 7 / 20 * (1 / 25) ^ 2)) := by
        apply mul_le_mul _ hpw (by positivity) (by positivity)
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 / 25 * m)
        linarith
    _ = Real.exp ((m : ℝ) * ((1 / 25 : ℝ) * (38 / 100) - 1 / 25 * (1 - Real.eulerMascheroniConstant)
          + 7 / 20 * (1 / 25 : ℝ) ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(n : ℝ) / 3000) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left exponent_le hmR
        rw [hnR]; linarith

/-- Instance on the product Gaussian space for `n = 2048`: the bound is obtained as a term. -/
theorem falcon_success_chernoff_nonvacuous (q : ℝ) (hq : 0 < q) :
    ∃ P : Measure (Fin 2048 ⊕ Fin 2048 → ℝ), IsProbabilityMeasure P ∧
      (P {ω | GM 2048 (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal
        ≤ Real.exp (-((2048 : ℕ) : ℝ) / 3000) := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable 2048 (117 / 100) q
  haveI := hP
  exact ⟨P, hP, falcon_success_chernoff P 2048 (by norm_num) ⟨11, by norm_num⟩ q hq _ _ hF hG hind hlaw⟩

/-- The exact number at `n = 512`: `exp (-512/3000) < 0.85`. -/
lemma exp_512_lt : Real.exp (-((512 : ℕ) : ℝ) / 3000) ≤ 85 / 100 := by
  have := exp_neg_le_of_taylor (x := ((512 : ℕ) : ℝ) / 3000) (by norm_num) (by norm_num : (0 : ℝ) < 85 / 100) (by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num)
  simpa [neg_div] using this

/-- The exact number at `n = 1024`: `exp (-1024/3000) < 0.72`. -/
lemma exp_1024_lt : Real.exp (-((1024 : ℕ) : ℝ) / 3000) ≤ 72 / 100 := by
  have := exp_neg_le_of_taylor (x := ((1024 : ℕ) : ℝ) / 3000) (by norm_num) (by norm_num : (0 : ℝ) < 72 / 100) (by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num)
  simpa [neg_div] using this

/-- Falcon degree `n = 512`: on the product Gaussian space the probability of `GM < q` is at most `0.85`. -/
theorem falcon_chernoff_512 (q : ℝ) (hq : 0 < q) :
    ∃ P : Measure (Fin 512 ⊕ Fin 512 → ℝ), IsProbabilityMeasure P ∧
      (P {ω | GM 512 (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal ≤ 85 / 100 := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable 512 (117 / 100) q
  haveI := hP
  exact ⟨P, hP, (falcon_success_chernoff P 512 (by norm_num) ⟨9, by norm_num⟩ q hq _ _ hF hG hind hlaw).trans
    exp_512_lt⟩

/-- Falcon degree `n = 1024`: on the product Gaussian space the probability of `GM < q` is at most `0.72`. -/
theorem falcon_chernoff_1024 (q : ℝ) (hq : 0 < q) :
    ∃ P : Measure (Fin 1024 ⊕ Fin 1024 → ℝ), IsProbabilityMeasure P ∧
      (P {ω | GM 1024 (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal ≤ 72 / 100 := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable 1024 (117 / 100) q
  haveI := hP
  exact ⟨P, hP, (falcon_success_chernoff P 1024 (by norm_num) ⟨10, by norm_num⟩ q hq _ _ hF hG hind hlaw).trans
    exp_1024_lt⟩

/-- Failing case: the first order term of the exponent has the wrong sign at `c = 1`, because
`-log (1/2) = log 2 > 1 - γ`; so the Chernoff exponent is positive for every `s > 0` at first order. -/
theorem log_two_gt_psi_two : 1 - Real.eulerMascheroniConstant < -Real.log ((1 : ℝ) ^ 2 / 2) := by
  have h := U06M1.eulerGamma_bounds
  have h2 := Real.log_two_gt_d9
  rw [one_pow, one_div, Real.log_inv, neg_neg]
  linarith [h.1]

/-- Failing case along key sequences: at `c = 1` the bound `exp (-n/3000)` is false for large `n`. -/
theorem falcon_chernoff_fails_c_one (q : ℝ) (hq : 0 < q) :
    ∃ (P : ∀ i, Measure (U06M1.OmegaSeq i)), (∀ i, IsProbabilityMeasure (P i)) ∧
      ∀ᶠ k : ℕ in atTop, Real.exp (-(((2 ^ (k + 1) : ℕ) : ℝ)) / 3000) <
        ((P k) {ω | GM (2 ^ (k + 1)) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := U06M1.keyseq_exists' 1 q
  haveI := hP
  have hcs : (1 : ℝ) < cStar := (lt_trans (by norm_num) U06M1.cStar_bounds.1)
  have hT := ntru_threshold_below_of_proved 1 q one_pos hq hcs P
    (fun k i ω => ω (Sum.inl i)) (fun k i ω => ω (Sum.inr i)) hF hG hind hlaw
  refine ⟨P, hP, ?_⟩
  have h0 : Tendsto (fun k : ℕ => Real.exp (-(((2 ^ (k + 1) : ℕ) : ℝ)) / 3000)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((2 ^ (k + 1) : ℕ) : ℝ))) atTop atTop := by
      have : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      simpa using this
    have h2 : Tendsto (fun k : ℕ => -(((2 ^ (k + 1) : ℕ) : ℝ)) / 3000) atTop atBot := by
      have := Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 3000) : ℝ) < 0) h1
      simpa [neg_div, div_eq_mul_inv, mul_comm] using this
    exact Real.tendsto_exp_atBot.comp h2
  have := (h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).and
    (hT.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  exact this.mono (fun k hk => hk.1.trans hk.2)

end U06W1
