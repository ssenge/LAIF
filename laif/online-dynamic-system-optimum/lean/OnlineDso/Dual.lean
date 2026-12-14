import OnlineDso.Lower

/-!
# Weak duality for the two-link model

For an inflow `u` and a dual function `p(t) = ∫ₜᴴ (-q)` with `q ≥ -1` and `0 ≤ p ≤ 1` on `[0, H]`, every
feasible routing costs at least `∫₀ᴴ p (u - ν)` (`weak_duality`). The proof writes the queue as the net inflow
plus a nondecreasing reflection term and integrates both against `-q`.
-/

namespace OnlineDso

open Real MeasureTheory Set intervalIntegral

noncomputable section

/-- Exchange of the order of integration over the triangle `0 ≤ s ≤ t ≤ H`. -/
lemma triangle_swap {H : ℝ} (hH : 0 ≤ H) {w f : ℝ → ℝ} (hw : IntegrableOn w (Ioc 0 H))
    (hf : IntegrableOn f (Ioc 0 H)) :
    ∫ t in (0:ℝ)..H, w t * ∫ s in (0:ℝ)..t, f s = ∫ s in (0:ℝ)..H, f s * ∫ t in s..H, w t := by
  set μ := volume.restrict (Ioc (0:ℝ) H) with hμ
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set F : ℝ × ℝ → ℝ := S.indicator fun p => w p.1 * f p.2 with hF
  have hFi : Integrable F (μ.prod μ) :=
    (Integrable.mul_prod (μ := μ) (ν := μ) hw hf).indicator hSm
  have h1 := integral_integral_swap (f := fun t s => F (t, s)) hFi
  rw [intervalIntegral.integral_of_le hH, intervalIntegral.integral_of_le hH]
  have eL : ∀ t ∈ Ioc (0:ℝ) H, ∫ s, F (t, s) ∂μ = w t * ∫ s in (0:ℝ)..t, f s := by
    intro t ht
    have : (fun s => F (t, s)) = (Iic t).indicator fun s => w t * f s := by
      funext s; simp only [hF, hS, indicator, mem_setOf_eq, mem_Iic]
    have hset : Iic t ∩ Ioc 0 H = Ioc 0 t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩
    rw [this, MeasureTheory.integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic,
      MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le ht.1.le, hset]
  have eR : ∀ s ∈ Ioc (0:ℝ) H, ∫ t, F (t, s) ∂μ = f s * ∫ t in s..H, w t := by
    intro s hs
    have : (fun t => F (t, s)) = (Ici s).indicator fun t => w t * f s := by
      funext t; simp only [hF, hS, indicator, mem_setOf_eq, mem_Ici]
    have hset : Ici s ∩ Ioc 0 H = Icc s H := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, lt_of_lt_of_le hs.1 h1, h3⟩
    rw [this, MeasureTheory.integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici,
      MeasureTheory.integral_mul_const, intervalIntegral.integral_of_le hs.2, hset, integral_Icc_eq_integral_Ioc]
    ring
  calc ∫ t in Ioc 0 H, w t * ∫ s in (0:ℝ)..t, f s
      = ∫ t, ∫ s, F (t, s) ∂μ ∂μ := (setIntegral_congr_fun measurableSet_Ioc fun t ht => (eL t ht).symm)
    _ = ∫ s, ∫ t, F (t, s) ∂μ ∂μ := h1
    _ = ∫ s in Ioc 0 H, f s * ∫ t in s..H, w t := setIntegral_congr_fun measurableSet_Ioc eR

/-- A weight with nonnegative tails integrates to a nonnegative value against a monotone function. -/
lemma weighted_monotone_nonneg {H B : ℝ} (hH : 0 ≤ H) {w M : ℝ → ℝ} (hw : IntegrableOn w (Ioc 0 H))
    (hM : Monotone M) (hM0 : ∀ t, 0 ≤ M t) (hMB : ∀ t, M t ≤ B)
    (htail : ∀ c ∈ Icc 0 H, 0 ≤ ∫ t in c..H, w t) : 0 ≤ ∫ t in (0:ℝ)..H, w t * M t := by
  have hB : 0 ≤ B := le_trans (hM0 0) (hMB 0)
  set μ := volume.restrict (Ioc (0:ℝ) H) with hμ
  set ν' := volume.restrict (Ioc (0:ℝ) B) with hν'
  -- layer cake: `M t = ∫₀ᴮ 1[h ≤ M t] dh`
  have hlayer : ∀ t, ∫ h, (Iic (M t)).indicator (fun _ => (1:ℝ)) h ∂ν' = M t := by
    intro t
    rw [hν', MeasureTheory.integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_one]
    have hset : Iic (M t) ∩ Ioc 0 B = Ioc 0 (M t) := by
      ext h; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans (hMB t)⟩
    rw [hset, Real.volume_real_Ioc_of_le (hM0 t)]; ring
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ M p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd (hM.measurable.comp measurable_fst)
  set F : ℝ × ℝ → ℝ := S.indicator fun p => w p.1 with hF
  have hFi : Integrable F (μ.prod ν') :=
    (Integrable.mul_prod (μ := μ) (ν := ν') hw (integrable_const (1:ℝ))).indicator hSm |>.congr
      (ae_of_all _ fun p => by simp only [hF, indicator]; split_ifs <;> simp)
  have h1 := integral_integral_swap (f := fun t h => F (t, h)) hFi
  have eL : ∀ t, ∫ h, F (t, h) ∂ν' = w t * M t := by
    intro t
    have : (fun h => F (t, h)) = fun h => w t * (Iic (M t)).indicator (fun _ => (1:ℝ)) h := by
      funext h; simp only [hF, hS, indicator, mem_setOf_eq, mem_Iic]; split_ifs <;> simp
    rw [this, MeasureTheory.integral_const_mul, hlayer]
  -- for each level `h` the inner integral is a tail of `w`
  have eR : ∀ h, 0 ≤ ∫ t, F (t, h) ∂μ := by
    intro h
    set U : Set ℝ := {t | h ≤ M t} with hU
    have hUup : ∀ s t, s ∈ U → s ≤ t → t ∈ U := fun s t hs hst => le_trans hs (hM hst)
    have : (fun t => F (t, h)) = U.indicator w := by
      funext t; simp only [hF, hS, hU, indicator, mem_setOf_eq]
    rw [this, MeasureTheory.integral_indicator (measurableSet_le measurable_const hM.measurable), hμ,
      Measure.restrict_restrict (measurableSet_le measurable_const hM.measurable)]
    by_cases hne : (U ∩ Ioc 0 H).Nonempty
    · set c := sInf (U ∩ Ioc 0 H) with hc
      have hbdd : BddBelow (U ∩ Ioc 0 H) := ⟨0, fun t ht => ht.2.1.le⟩
      have hc0 : 0 ≤ c := le_csInf hne fun t ht => ht.2.1.le
      have hcH : c ≤ H := by obtain ⟨t, ht⟩ := hne; exact (csInf_le hbdd ht).trans ht.2.2
      -- `U ∩ Ioc 0 H` lies between `Ioc c H` and `Icc c H`
      have hsub1 : Ioc c H ⊆ U ∩ Ioc 0 H := by
        intro t ht
        obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht.1
        exact ⟨hUup s t hs.1 hst.le, lt_of_le_of_lt hc0 ht.1, ht.2⟩
      have hsub2 : U ∩ Ioc 0 H ⊆ Icc c H := fun t ht => ⟨csInf_le hbdd ht, ht.2.2⟩
      have hae : (U ∩ Ioc 0 H : Set ℝ) =ᵐ[volume] Ioc c H := by
        refine (ae_eq_of_subset_of_measure_ge hsub1 ?_ ?_ ?_).symm
        · calc volume (U ∩ Ioc 0 H) ≤ volume (Icc c H) := measure_mono hsub2
            _ = volume (Ioc c H) := by rw [Real.volume_Icc, Real.volume_Ioc]
        · exact measurableSet_Ioc.nullMeasurableSet
        · exact (measure_mono hsub2).trans_lt measure_Icc_lt_top |>.ne
      rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hcH]
      exact htail c ⟨hc0, hcH⟩
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hmain : ∫ t in Ioc 0 H, w t * M t = ∫ h, ∫ t, F (t, h) ∂μ ∂ν' := by
    rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioc fun t _ => (eL t).symm
  rw [intervalIntegral.integral_of_le hH, hmain]
  exact integral_nonneg eR

/-- Weak duality: for a dual `p(t) = ∫ₜᴴ (-q)` with `q ≥ -1` and `0 ≤ p ≤ 1` on `[0, H]`, every feasible routing
of a locally integrable inflow `u` costs at least `∫₀ᴴ p (u - ν)`. -/
theorem weak_duality {ν H : ℝ} (hH : 0 ≤ H) {u y q : ℝ → ℝ}
    (hu : ∀ t, IntegrableOn u (Icc 0 t)) (hF : Feasible ν u y)
    (hq : IntegrableOn q (Icc 0 H)) (hq1 : ∀ t, -1 ≤ q t)
    (hp0 : ∀ t ∈ Icc 0 H, 0 ≤ ∫ s in t..H, -q s) (hp1 : ∀ t ∈ Icc 0 H, ∫ s in t..H, -q s ≤ 1) :
    ∫ t in (0:ℝ)..H, (∫ s in t..H, -q s) * (u t - ν) ≤ cost ν u y := by
  set p : ℝ → ℝ := fun t => ∫ s in t..H, -q s with hp
  set f : ℝ → ℝ := fun s => u s - y s - ν with hf
  have hfi : ∀ t, IntegrableOn f (Icc 0 t) := fun t =>
    ((hu t).sub (hF.int_detour.mono_set Icc_subset_Ici_self)).sub
      (integrableOn_const (s := Icc 0 t) (C := ν) (μ := volume) measure_Icc_lt_top.ne)
  set X := netIn ν u y with hX
  have hXc : ContinuousOn X (Icc 0 H) := continuousOn_netIn hH (hfi H)
  have hQnn : ∀ t, 0 ≤ t → 0 ≤ queue ν u y t := fun t ht => queue_nonneg ht (hfi t)
  -- the reflection term, extended to a monotone function on all of ℝ
  set cl : ℝ → ℝ := fun t => max 0 (min t H) with hcl
  have hcl0 : ∀ t, 0 ≤ cl t := fun t => le_max_left _ _
  have hclH : ∀ t, cl t ≤ H := fun t => max_le hH (min_le_right _ _)
  have hclm : Monotone cl := fun a b hab => max_le_max le_rfl (min_le_min_right H hab)
  obtain ⟨b, hb⟩ : BddBelow (X '' Icc 0 H) := (isCompact_Icc.image_of_continuousOn hXc).bddBelow
  have hbdd : ∀ c, c ≤ H → BddBelow (X '' Icc 0 c) := fun c hc =>
    ⟨b, fun _ ⟨s, hs, hsx⟩ => hsx ▸ hb ⟨s, ⟨hs.1, hs.2.trans hc⟩, rfl⟩⟩
  set M : ℝ → ℝ := fun t => -min 0 (sInf (X '' Icc 0 (cl t))) with hM
  have hMm : Monotone M := by
    intro a a' haa
    simp only [hM, neg_le_neg_iff]
    apply min_le_min_left
    exact csInf_le_csInf (hbdd _ (hclH a')) ⟨X 0, 0, ⟨le_rfl, hcl0 a⟩, rfl⟩
      (image_mono (Icc_subset_Icc_right (hclm haa)))
  have hM0 : ∀ t, 0 ≤ M t := fun t => by simp only [hM]; linarith [min_le_left (0:ℝ) (sInf (X '' Icc 0 (cl t)))]
  have hMB : ∀ t, M t ≤ max 0 (-b) := by
    intro t
    have : b ≤ sInf (X '' Icc 0 (cl t)) :=
      le_csInf ⟨X 0, 0, ⟨le_rfl, hcl0 t⟩, rfl⟩ fun _ ⟨s, hs, hsx⟩ =>
        hsx ▸ hb ⟨s, ⟨hs.1, hs.2.trans (hclH t)⟩, rfl⟩
    simp only [hM]
    rcases le_total 0 (sInf (X '' Icc 0 (cl t))) with h | h
    · rw [min_eq_left h]; simp
    · rw [min_eq_right h]; exact le_max_of_le_right (by linarith)
  have hQXM : ∀ t ∈ Icc (0:ℝ) H, queue ν u y t = X t + M t := by
    intro t ht
    have : cl t = t := by simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
    simp only [queue, hM, this, hX]; ring
  -- integrability on `[0, H]`
  have hqI : IntegrableOn q (Ioc 0 H) := hq.mono_set Ioc_subset_Icc_self
  have hpc : ContinuousOn p (Icc 0 H) := by
    have hqi' : IntegrableOn (fun s => -q s) (uIcc 0 H) := by rw [uIcc_of_le hH]; exact hq.neg
    have h1 := intervalIntegral.continuousOn_primitive_interval hqi'
    rw [uIcc_of_le hH] at h1
    have heq : EqOn p (fun t => (∫ s in (0:ℝ)..H, -q s) - ∫ s in (0:ℝ)..t, -q s) (Icc 0 H) := by
      intro t ht
      have hi : ∀ a c, a ∈ Icc 0 H → c ∈ Icc 0 H → IntervalIntegrable (fun s => -q s) volume a c :=
        fun a c ha hc => (hq.neg.mono_set (uIcc_subset_Icc ha hc)).intervalIntegrable
      show (∫ s in t..H, -q s) = (∫ s in (0:ℝ)..H, -q s) - ∫ s in (0:ℝ)..t, -q s
      rw [intervalIntegral.integral_interval_sub_left (hi 0 H ⟨le_rfl, hH⟩ ⟨hH, le_rfl⟩)
        (hi 0 t ⟨le_rfl, hH⟩ ht)]
    exact (continuousOn_const.sub h1).congr heq
  -- the cost is at least the cost on `[0, H]`
  have hsub : Ioc (0:ℝ) H ⊆ Ici 0 := Ioc_subset_Icc_self.trans Icc_subset_Ici_self
  have hA : (∫ t in (0:ℝ)..H, queue ν u y t) + (∫ t in (0:ℝ)..H, y t) ≤ cost ν u y := by
    have h1 : ∫ t in Ioc 0 H, queue ν u y t ≤ ∫ t in Ici 0, queue ν u y t :=
      setIntegral_mono_set hF.int_queue
        ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht => hQnn t ht))
        (ae_of_all _ fun x hx => hsub hx)
    have h2 : ∫ t in Ioc 0 H, y t ≤ ∫ t in Ici 0, y t :=
      setIntegral_mono_set hF.int_detour (ae_of_all _ fun t => hF.nonneg t) (ae_of_all _ fun x hx => hsub hx)
    rw [intervalIntegral.integral_of_le hH, intervalIntegral.integral_of_le hH]
    unfold cost; linarith
  -- integrability on `[0, H]`
  have hqI : IntegrableOn q (Ioc 0 H) := hq.mono_set Ioc_subset_Icc_self
  have hyI : IntegrableOn y (Icc 0 H) := hF.int_detour.mono_set Icc_subset_Ici_self
  have hqX : IntegrableOn (fun t => -q t * X t) (Icc 0 H) := hq.neg.mul_continuousOn hXc isCompact_Icc
  have hqM : IntegrableOn (fun t => -q t * M t) (Icc 0 H) :=
    Integrable.mul_bdd (c := max 0 (-b)) hq.neg hMm.measurable.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hM0 t)]; exact hMB t)
  have hqQ : IntegrableOn (fun t => -q t * queue ν u y t) (Icc 0 H) :=
    (hqX.add hqM).congr_fun (fun t ht => by simp only [Pi.add_apply, hQXM t ht]; ring) measurableSet_Icc
  have hpy : IntegrableOn (fun t => p t * y t) (Icc 0 H) := IntegrableOn.continuousOn_mul hpc hyI isCompact_Icc
  have hfp : IntegrableOn (fun t => f t * p t) (Icc 0 H) := (hfi H).mul_continuousOn hpc isCompact_Icc
  have ii : ∀ {g : ℝ → ℝ}, IntegrableOn g (Icc 0 H) → IntervalIntegrable g volume 0 H := fun hg =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr hg
  have hQI : IntegrableOn (queue ν u y) (Icc 0 H) := hF.int_queue.mono_set Icc_subset_Ici_self
  -- the chain of inequalities
  have c1 : ∫ t in (0:ℝ)..H, -q t * queue ν u y t ≤ ∫ t in (0:ℝ)..H, queue ν u y t :=
    intervalIntegral.integral_mono_on hH (ii hqQ) (ii hQI) fun t ht => by
      nlinarith [hq1 t, hQnn t ht.1]
  have c2 : ∫ t in (0:ℝ)..H, -q t * queue ν u y t =
      (∫ t in (0:ℝ)..H, -q t * X t) + ∫ t in (0:ℝ)..H, -q t * M t := by
    rw [← intervalIntegral.integral_add (ii hqX) (ii hqM)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hH] at ht
    simp only [hQXM t ht]; ring
  have c3 : ∫ t in (0:ℝ)..H, -q t * X t = ∫ t in (0:ℝ)..H, f t * p t :=
    triangle_swap hH hqI.neg ((hfi H).mono_set Ioc_subset_Icc_self)
  have c4 : 0 ≤ ∫ t in (0:ℝ)..H, -q t * M t :=
    weighted_monotone_nonneg hH hqI.neg hMm hM0 hMB hp0
  have c5 : ∫ t in (0:ℝ)..H, p t * y t ≤ ∫ t in (0:ℝ)..H, y t :=
    intervalIntegral.integral_mono_on hH (ii hpy) (ii hyI) fun t ht => by
      have h1 : p t ≤ 1 := hp1 t ht
      nlinarith [hF.nonneg t]
  have c6 : ∫ t in (0:ℝ)..H, p t * (u t - ν) = (∫ t in (0:ℝ)..H, f t * p t) + ∫ t in (0:ℝ)..H, p t * y t := by
    rw [← intervalIntegral.integral_add (ii hfp) (ii hpy)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]; ring
  show ∫ t in (0:ℝ)..H, p t * (u t - ν) ≤ _
  linarith
end

end OnlineDso
