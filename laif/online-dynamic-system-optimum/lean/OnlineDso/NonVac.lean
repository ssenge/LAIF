import OnlineDso.Lower

/-!
# Non-vacuity of Theorem 1

The online rule `thr` that queues the excess up to time 1 and sends it to link 2 afterwards is causal and has
competitive ratio `16 + 4/(ν - 1)` on all bursts. So the hypotheses of `lower_bound` can hold. The proof bounds
the optimum from below on every burst (`opt_ge`) and computes the cost of `thr` in closed form.
-/

namespace OnlineDso

open Real MeasureTheory Set intervalIntegral

noncomputable section

/-- Reflected queue of a net inflow that is nonnegative up to `T` and falls afterwards. -/
lemma queue_eq_max {ν : ℝ} {u y F : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t, 0 ≤ t → netIn ν u y t = F t) (hF0 : F 0 = 0)
    (hnn : ∀ s, 0 ≤ s → s ≤ T → 0 ≤ F s) (hanti : ∀ s t, T < s → s ≤ t → F t ≤ F s)
    {t : ℝ} (ht : 0 ≤ t) : queue ν u y t = max 0 (F t) := by
  have himg : netIn ν u y '' Icc 0 t = F '' Icc 0 t := image_congr fun s hs => hF s hs.1
  have hinf : sInf (F '' Icc 0 t) = min 0 (F t) := by
    apply IsLeast.csInf_eq
    constructor
    · rcases le_total 0 (F t) with h | h
      · rw [min_eq_left h]; exact ⟨0, ⟨le_rfl, ht⟩, hF0⟩
      · rw [min_eq_right h]; exact ⟨t, ⟨ht, le_rfl⟩, rfl⟩
    · rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      by_cases hsT : s ≤ T
      · exact le_trans (min_le_left _ _) (hnn s hs0 hsT)
      · push_neg at hsT
        exact le_trans (min_le_right _ _) (hanti s t hsT hst)
  unfold queue
  rw [himg, hinf, hF t ht]
  rcases le_total 0 (F t) with h | h
  · rw [min_eq_left h, max_eq_right h]; simp
  · rw [min_eq_right h, min_eq_right h, max_eq_left h]; ring

/-! ### A lower bound on the optimum -/

/-- Every feasible routing of the burst of length `T` costs at least `3T²/8 - T Y/2 + Y` and at least `Y`,
where `Y` is its flow on link 2 up to time `T`. -/
lemma cost_ge {ν T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) :
    3 * T ^ 2 / 8 - T * (∫ s in (0:ℝ)..T, y s) / 2 + (∫ s in (0:ℝ)..T, y s) ≤ cost ν (burst ν T) y ∧
    (∫ s in (0:ℝ)..T, y s) ≤ cost ν (burst ν T) y ∧ 0 ≤ ∫ s in (0:ℝ)..T, y s := by
  set Yv := ∫ s in (0:ℝ)..T, y s with hYv
  have hyi : ∀ t, 0 ≤ t → IntervalIntegrable y volume 0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hF.int_detour.mono_set Icc_subset_Ici_self)
  have hY0 : 0 ≤ Yv := intervalIntegral.integral_nonneg hT fun s _ => hF.nonneg s
  have hQnn : ∀ t ∈ Ici (0:ℝ), 0 ≤ queue ν (burst ν T) y t := fun t ht => queue_nonneg_burst hF ht
  have hQ0 : 0 ≤ ∫ t in Ici 0, queue ν (burst ν T) y t := setIntegral_nonneg measurableSet_Ici hQnn
  have hdet : Yv ≤ ∫ t in Ici 0, y t := by
    have h := setIntegral_mono_set hF.int_detour (ae_of_all _ fun t => hF.nonneg t)
      (ae_of_all _ fun x (hx : x ∈ Icc 0 T) => (Icc_subset_Ici_self hx : x ∈ Ici 0))
    rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT] at h
  have hT2 : 0 ≤ T / 2 := by linarith
  have hQ : 3 * T ^ 2 / 8 - T * Yv / 2 ≤ ∫ t in Ici 0, queue ν (burst ν T) y t := by
    have h1 := setIntegral_mono_set hF.int_queue
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hQnn))
      (ae_of_all _ fun x (hx : x ∈ Icc (T / 2) T) => (show x ∈ Ici 0 from le_trans hT2 hx.1))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at h1
    have h2 : ∫ t in (T / 2)..T, (t - Yv) ≤ ∫ t in (T / 2)..T, queue ν (burst ν T) y t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_id'.sub continuous_const).intervalIntegrable _ _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (hF.int_queue.mono_set fun x hx => le_trans hT2 hx.1)) fun t ht => ?_
      have ht0 : 0 ≤ t := le_trans hT2 ht.1
      refine le_trans ?_ (netIn_le_queue ν _ _ t)
      have hnet : netIn ν (burst ν T) y t = t - ∫ s in (0:ℝ)..t, y s := by
        unfold netIn
        rw [intervalIntegral.integral_congr_ae (g := fun s => 1 - y s) (ae_of_all _ fun s hs => ?_)]
        · show ∫ s in (0:ℝ)..t, (1 - y s) = _
          rw [intervalIntegral.integral_sub intervalIntegrable_const (hyi t ht0)]; simp
        · rw [uIoc_of_le ht0] at hs
          have hsT : s ≤ T := hs.2.trans ht.2
          simp only [burst, if_pos hsT]; ring
      have hle : ∫ s in (0:ℝ)..t, y s ≤ Yv := by
        have := intervalIntegral.integral_add_adjacent_intervals (hyi t ht0)
          ((hyi t ht0).symm.trans (hyi T hT))
        have h3 : 0 ≤ ∫ s in t..T, y s := intervalIntegral.integral_nonneg ht.2 fun s _ => hF.nonneg s
        rw [hYv]; linarith
      rw [hnet]; linarith
    have h3 : ∫ t in (T / 2)..T, (t - Yv) = 3 * T ^ 2 / 8 - T * Yv / 2 := by
      rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  unfold cost
  exact ⟨by linarith, by linarith, hY0⟩

/-- Lower bound on the optimum of the burst of length `T`. -/
def optLow (T : ℝ) : ℝ := if T ≤ 2 then 3 * T ^ 2 / 8 else T / 4

lemma opt_ge {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) : optLow T ≤ opt ν (burst ν T) := by
  unfold opt
  refine le_csInf ⟨cost ν (burst ν T) (wit T), wit T, (wit_feasible_cost hν hT).1, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2, h3⟩ := cost_ge hT hy
  set Yv := ∫ s in (0:ℝ)..T, y s
  unfold optLow
  split_ifs with h
  · nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ 2 - T)]
  · push_neg at h
    by_cases hY : T / 4 ≤ Yv
    · linarith
    · push_neg at hY
      nlinarith [mul_le_mul_of_nonneg_left hY.le hT, mul_nonneg hT (by linarith : (0:ℝ) ≤ T - 1)]

/-! ### The threshold rule -/

/-- Online rule: queue the excess up to time 1 and send it to link 2 afterwards. -/
def thr (ν : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ := if 1 < s ∧ ν < u s then u s - ν else 0

lemma causal_thr (ν : ℝ) : Causal (thr ν) := by
  intro u₁ u₂ t h s hs
  simp only [thr, h s hs]

/-- The threshold rule on the burst of length `T`. -/
def thrB (T s : ℝ) : ℝ := if 1 < s ∧ s ≤ T then 1 else 0

lemma thr_burst {ν T : ℝ} (hν : 1 < ν) : thr ν (burst ν T) = thrB T := by
  funext s
  by_cases h1 : s ≤ T
  · have : ν < ν + 1 := by linarith
    simp [thr, thrB, burst, h1, this]
  · have : ¬ ν < 1 := not_lt.mpr hν.le
    simp [thr, thrB, burst, h1, this]

/-- Net inflow of the threshold rule, in closed form. -/
def thrX (ν T t : ℝ) : ℝ := min t (min T 1) - (ν - 1) * max 0 (t - T)

/-- Cost of the threshold rule. -/
def thrCost (ν T : ℝ) : ℝ :=
  (min T 1) ^ 2 / 2 + min T 1 * (T - min T 1) + (min T 1) ^ 2 / (2 * (ν - 1)) + (T - min T 1)

lemma thr_feasible_cost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) :
    Feasible ν (burst ν T) (thrB T) ∧ cost ν (burst ν T) (thrB T) = thrCost ν T := by
  set m := min T 1 with hm
  have hm0 : 0 ≤ m := le_min hT zero_le_one
  have hmT : m ≤ T := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  have hν0 : 0 < ν - 1 := by linarith
  have hne : ν - 1 ≠ 0 := hν0.ne'
  have hmeas : Measurable (thrB T) := by
    unfold thrB; exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  -- values of the rule on the three pieces
  have hb0 : ∀ s, s ≤ m → thrB T s = 0 := fun s hs => by
    unfold thrB; rw [if_neg (fun h => by linarith [h.1])]
  have hb1 : ∀ s, m < s → s ≤ T → thrB T s = 1 := fun s hs hsT => by
    unfold thrB
    have h1 : 1 < s := by
      by_contra h; push_neg at h; exact absurd (le_min hsT h) (not_le.mpr hs)
    rw [if_pos ⟨h1, hsT⟩]
  have hb2 : ∀ s, T < s → thrB T s = 0 := fun s hs => by
    unfold thrB; rw [if_neg (fun h => by linarith [h.2])]
  set f : ℝ → ℝ := fun s => burst ν T s - thrB T s - ν with hf
  have hfi : ∀ p q, IntervalIntegrable f volume p q := by
    intro p q
    refine intervalIntegrable_of_bdd (((measurable_burst ν T).sub hmeas).sub measurable_const)
      (2 * |ν| + 2) (fun s => ?_) p q
    show |burst ν T s - thrB T s - ν| ≤ _
    simp only [burst, thrB]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le ν, le_abs_self ν]
  have e1 : ∀ x, 0 ≤ x → x ≤ m → ∫ s in (0:ℝ)..x, f s = x := by
    intro x hx0 hxm
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) ?_]
    · simp
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hx0] at hs
    have hsT : s ≤ T := by linarith [hs.2]
    show burst ν T s - thrB T s - ν = 1
    rw [hb0 s (by linarith [hs.2])]; simp only [burst, if_pos hsT]; ring
  have e2 : ∀ x, m ≤ x → x ≤ T → ∫ s in m..x, f s = 0 := by
    intro x hmx hxT
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hmx] at hs
    have hsT : s ≤ T := by linarith [hs.2]
    show burst ν T s - thrB T s - ν = 0
    rw [hb1 s hs.1 hsT]; simp only [burst, if_pos hsT]; ring
  have e3 : ∀ x, T ≤ x → ∫ s in T..x, f s = (x - T) * (1 - ν) := by
    intro x hTx
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 - ν)) ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hTx] at hs
    show burst ν T s - thrB T s - ν = 1 - ν
    rw [hb2 s hs.1]; simp only [burst, if_neg (not_le.mpr hs.1)]; ring
  have hnet : ∀ t, 0 ≤ t → netIn ν (burst ν T) (thrB T) t = thrX ν T t := by
    intro t ht
    show ∫ s in (0:ℝ)..t, f s = _
    simp only [thrX, ← hm]
    rcases le_or_gt t m with htm | htm
    · rw [e1 t ht htm, min_eq_left htm, max_eq_left (by linarith : t - T ≤ 0)]; ring
    rcases le_or_gt t T with htT | htT
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 m) (hfi m t), e1 m hm0 le_rfl,
        e2 t htm.le htT, min_eq_right htm.le, max_eq_left (by linarith : t - T ≤ 0)]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 T) (hfi T t),
        ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 m) (hfi m T), e1 m hm0 le_rfl,
        e2 T hmT le_rfl, e3 t htT.le, min_eq_right (by linarith : m ≤ t),
        max_eq_right (by linarith : 0 ≤ t - T)]; ring
  have hX0 : thrX ν T 0 = 0 := by
    simp only [thrX, ← hm]
    rw [min_eq_left hm0, max_eq_left (by linarith : (0:ℝ) - T ≤ 0)]; ring
  have hXnn : ∀ s, 0 ≤ s → s ≤ T → 0 ≤ thrX ν T s := fun s hs0 hsT => by
    simp only [thrX, ← hm]
    rw [max_eq_left (by linarith : s - T ≤ 0)]
    simp only [mul_zero, sub_zero]; exact le_min hs0 hm0
  have hXgt : ∀ s, T < s → thrX ν T s = m - (ν - 1) * (s - T) := fun s hs => by
    simp only [thrX, ← hm]
    rw [min_eq_right (by linarith : m ≤ s), max_eq_right (by linarith : 0 ≤ s - T)]
  have hXanti : ∀ s t, T < s → s ≤ t → thrX ν T t ≤ thrX ν T s := fun s t hs hst => by
    rw [hXgt s hs, hXgt t (by linarith)]; nlinarith
  set g : ℝ → ℝ := fun t => max 0 (thrX ν T t) with hg
  have hgc : Continuous g := by
    simp only [hg, thrX]
    exact continuous_const.max ((continuous_id'.min continuous_const).sub
      (continuous_const.mul (continuous_const.max (continuous_id'.sub continuous_const))))
  have hqg : EqOn (queue ν (burst ν T) (thrB T)) g (Ici 0) := fun t ht =>
    queue_eq_max hnet hX0 hXnn hXanti ht
  set E := T + m / (ν - 1) with hE
  have hTE : T ≤ E := by have := div_nonneg hm0 hν0.le; linarith
  have hg0 : ∀ t, E < t → g t = 0 := by
    intro t ht
    have hTt : T < t := lt_of_le_of_lt hTE ht
    simp only [hg]
    rw [hXgt t hTt]
    apply max_eq_left
    have h1 : m < (ν - 1) * (t - T) := by
      have : m / (ν - 1) < t - T := by linarith
      rwa [div_lt_iff₀ hν0, mul_comm] at this
    linarith
  have hout : ∀ (b : ℝ) (φ : ℝ → ℝ), (∀ t, b < t → φ t = 0) → ∀ t ∈ Ici (0:ℝ) \ Icc 0 b, φ t = 0 :=
    fun b φ h t ht => h t (by
      rcases ht with ⟨ht0, ht1⟩
      by_contra h'; push_neg at h'; exact ht1 ⟨ht0, h'⟩)
  have hgint : IntegrableOn g (Ici 0) :=
    (hgc.integrableOn_Icc (a := 0) (b := E)).of_forall_sdiff_eq_zero measurableSet_Ici (hout E g hg0)
  have hbint : IntegrableOn (thrB T) (Ici 0) :=
    (Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne hmeas.aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs]; unfold thrB; split_ifs <;> simp) : IntegrableOn (thrB T) (Icc 0 T)
      ).of_forall_sdiff_eq_zero measurableSet_Ici (hout T _ hb2)
  refine ⟨⟨hmeas, fun t => by unfold thrB; split_ifs <;> norm_num, fun t => ?_,
    hgint.congr_fun hqg.symm measurableSet_Ici, hbint⟩, ?_⟩
  · unfold thrB burst; split_ifs <;> linarith
  have hQ : ∫ t in Ici 0, queue ν (burst ν T) (thrB T) t =
      m ^ 2 / 2 + m * (T - m) + m ^ 2 / (2 * (ν - 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ici hqg,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := g) measurableSet_Ici
        (Icc_subset_Ici_self : Icc (0:ℝ) E ⊆ Ici 0) (hout E g hg0),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ E)]
    have hii : ∀ p q, IntervalIntegrable g volume p q := fun p q => hgc.intervalIntegrable p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 T) (hii T E),
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 m) (hii m T)]
    have i1 : ∫ t in (0:ℝ)..m, g t = m ^ 2 / 2 := by
      have hc : ∫ t in (0:ℝ)..m, g t = ∫ t in (0:ℝ)..m, t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hm0] at ht
        simp only [hg, thrX, ← hm]
        rw [min_eq_left ht.2, max_eq_left (by linarith [ht.2] : t - T ≤ 0)]
        simp only [mul_zero, sub_zero]; exact max_eq_right ht.1
      rw [hc, integral_id]; ring
    have i2 : ∫ t in m..T, g t = m * (T - m) := by
      have hc : ∫ t in m..T, g t = ∫ _t in m..T, m := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hmT] at ht
        simp only [hg, thrX, ← hm]
        rw [min_eq_right ht.1, max_eq_left (by linarith [ht.2] : t - T ≤ 0)]
        simp only [mul_zero, sub_zero]; exact max_eq_right hm0
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    have i3 : ∫ t in T..E, g t = m ^ 2 / (2 * (ν - 1)) := by
      have hc : ∫ t in T..E, g t = ∫ t in T..E, (m - (ν - 1) * (t - T)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hTE] at ht
        have hw : thrX ν T t = m - (ν - 1) * (t - T) := by
          rcases eq_or_lt_of_le ht.1 with h | h
          · rw [← h]; simp only [thrX, ← hm]
            rw [min_eq_right hmT, max_eq_left (le_of_eq (sub_self T))]; ring
          · exact hXgt t h
        simp only [hg]
        rw [hw]; apply max_eq_right
        have : (ν - 1) * (t - T) ≤ m := by
          have h2 : t - T ≤ m / (ν - 1) := by linarith [ht.2]
          rwa [le_div_iff₀ hν0, mul_comm] at h2
        linarith
      rw [hc, intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ => (ν - 1) * (t - T)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id]
      simp only [intervalIntegral.integral_const, smul_eq_mul, hE]
      field_simp
      ring
    rw [i1, i2, i3]
  have hY : ∫ t in Ici 0, thrB T t = T - m := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := thrB T) measurableSet_Ici
        (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0) (hout T _ hb2),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    have hbi : ∀ p q, IntervalIntegrable (thrB T) volume p q := fun p q =>
      intervalIntegrable_of_bdd hmeas 1 (fun s => by unfold thrB; split_ifs <;> simp) p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbi 0 m) (hbi m T)]
    have j1 : ∫ t in (0:ℝ)..m, thrB T t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
      · simp
      rw [uIcc_of_le hm0] at ht; exact hb0 t ht.2
    have j2 : ∫ t in m..T, thrB T t = T - m := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) (ae_of_all _ fun t ht => ?_)]
      · simp
      rw [uIoc_of_le hmT] at ht; exact hb1 t ht.1 ht.2
    rw [j1, j2]; ring
  unfold cost thrCost
  rw [hQ, hY, ← hm]

lemma competitive_thr {ν : ℝ} (hν : 1 < ν) : CompetitiveOnBursts ν (16 + 4 / (ν - 1)) (thr ν) := by
  intro T hT
  rw [thr_burst hν]
  obtain ⟨hF, hc⟩ := thr_feasible_cost hν hT
  refine ⟨hF, ?_⟩
  have hν0 : 0 < ν - 1 := by linarith
  set k := 1 / (ν - 1) with hk
  have hk0 : 0 < k := by positivity
  have hc4 : 16 + 4 / (ν - 1) = 16 + 4 * k := by rw [hk]; ring
  have hlow := opt_ge hν hT
  have hcpos : 0 ≤ 16 + 4 / (ν - 1) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hcpos)
  rw [hc, hc4]
  unfold thrCost optLow
  have hsq : ∀ x : ℝ, x ^ 2 / (2 * (ν - 1)) = x ^ 2 * k / 2 := fun x => by
    rw [hk]; field_simp
  rw [hsq]
  rcases le_total T 1 with h1 | h1
  · rw [min_eq_left h1, if_pos (by linarith)]; nlinarith [sq_nonneg T, mul_nonneg hk0.le (sq_nonneg T)]
  · rw [min_eq_right h1]
    split_ifs with h2
    · nlinarith [mul_nonneg (mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ T - 1)) (by linarith : (0:ℝ) ≤ T + 1)]
    · push_neg at h2; nlinarith [mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ T - 1 / 2)]

/-- Non-vacuity of `lower_bound`: its hypotheses hold for the threshold rule. -/
theorem nonvacuous_lower {ν : ℝ} (hν : 1 < ν) :
    Causal (thr ν) ∧ CompetitiveOnBursts ν (16 + 4 / (ν - 1)) (thr ν) :=
  ⟨causal_thr ν, competitive_thr hν⟩

end

end OnlineDso
