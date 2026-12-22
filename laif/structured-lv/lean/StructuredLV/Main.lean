import StructuredLV.Limit

/-!
# Long-run mean abundances and growth rates
-/

namespace StructuredLV

open Filter Topology MeasureTheory

variable {n : Type*} [Fintype n]

/-- Core of Theorem 1: long-run means and growth rates along one bounded positive trajectory. -/
theorem mean_abundance {A : Matrix n n ℝ} {θ γ x : n → ℝ} (hA : IsVL A θ) (hx : IsLCP A γ x) {N : ℕ → n → ℝ} {B : ℝ}
    (hpos : ∀ t i, 0 < N t i) (hbd : ∀ t i, N t i ≤ B)
    (hrate : ∀ i, Tendsto (fun t : ℕ => (Real.log (N t i) - (A.mulVec (∑ u ∈ Finset.range t, N u)) i) / t) atTop (𝓝 (γ i))) :
    (∀ i, Tendsto (fun t : ℕ => (∑ u ∈ Finset.range t, N u i) / t) atTop (𝓝 (x i))) ∧
      ∀ i, Tendsto (fun t : ℕ => Real.log (N t i) / t) atTop (𝓝 (γ i + (A.mulVec x) i)) := by
  set B' : NNReal := B.toNNReal with hB'
  have hNB : ∀ t i, N t i ≤ B' := fun t i => (hbd t i).trans (Real.le_coe_toNNReal B)
  -- the piecewise linear interpolation of the partial sums
  set f : n → ℝ → ℝ := fun i v => N ⌊v⌋₊ i with hf
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (measurable_from_nat (f := fun k => N k i)).comp Nat.measurable_floor
  have hf0 : ∀ i v, 0 ≤ f i v := fun i v => (hpos _ i).le
  have hfB : ∀ i v, f i v ≤ B' := fun i v => hNB _ i
  have hfi : ∀ i a b, IntervalIntegrable (f i) volume a b := by
    intro i a b
    refine (intervalIntegrable_const (c := (B' : ℝ))).mono_fun' (hfm i).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    show ‖f i v‖ ≤ (B' : ℝ)
    rw [Real.norm_of_nonneg (hf0 i v)]; exact hfB i v
  set F : n → ℝ → ℝ := fun i s => ∫ v in (0:ℝ)..s, f i v with hF
  have hFsub : ∀ i a b, F i b - F i a = ∫ v in a..b, f i v := fun i a b =>
    intervalIntegral.integral_interval_sub_left (hfi i _ _) (hfi i _ _)
  have hFlip : ∀ i a b, |F i b - F i a| ≤ B' * |b - a| := by
    intro i a b
    rw [hFsub, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => ?_
    rw [Real.norm_of_nonneg (hf0 i v)]; exact hfB i v
  have hFmono : ∀ i, Monotone (F i) := by
    intro i a b hab
    have := intervalIntegral.integral_nonneg (μ := volume) hab fun v _ => hf0 i v
    rw [← hFsub] at this; linarith
  have hF0 : ∀ i, F i 0 = 0 := fun i => by simp [hF]
  have hFnat : ∀ i (t : ℕ), F i t = ∑ u ∈ Finset.range t, N u i := by
    intro i t
    have h1 : ∀ k : ℕ, ∫ v in (k:ℝ)..((k+1 : ℕ) : ℝ), f i v = N k i := by
      intro k
      have : ∫ v in (k:ℝ)..((k+1 : ℕ) : ℝ), f i v = ∫ _ in (k:ℝ)..((k+1 : ℕ) : ℝ), N k i := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [volume.ae_ne ((k+1 : ℕ) : ℝ)] with v hv hmem
        rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ k)] at hmem
        have : ⌊v⌋₊ = k := by
          rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hmem.1.le)]
          refine ⟨hmem.1.le, ?_⟩
          have := lt_of_le_of_ne hmem.2 hv
          exact_mod_cast this
        simp only [hf, this]
      rw [this]; simp
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f i) (μ := volume) (a := fun k : ℕ => (k:ℝ))
      (n := t) fun k _ => hfi i _ _
    simp only [h1, Nat.cast_zero] at this
    exact this.symm
  have hsum : ∀ (t : ℕ), (∑ u ∈ Finset.range t, N u) = fun j => F j t := by
    intro t; funext j; rw [Finset.sum_apply, hFnat]
  -- the limit of the partial averages along an arbitrary ultrafilter
  have main : ∀ i, Tendsto (fun t : ℕ => (∑ u ∈ Finset.range t, N u i) / t) atTop (𝓝 (x i)) := by
    intro i0
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have htop : Tendsto (fun t : ℕ => (t:ℝ)) U atTop := tendsto_natCast_atTop_atTop.mono_left hU
    have hinv : Tendsto (fun t : ℕ => ((t:ℝ))⁻¹) U (𝓝 0) := tendsto_inv_atTop_zero.comp htop
    have htpos : ∀ᶠ t : ℕ in (U : Filter ℕ), (0:ℝ) < t := htop.eventually_gt_atTop 0
    set M : ℕ → ℝ → n → ℝ := fun t u i => F i (u * t) / t with hM
    have hMlip : ∀ (t : ℕ), 0 < (t:ℝ) → ∀ i a b, |M t b i - M t a i| ≤ B' * |b - a| := by
      intro t ht i a b
      simp only [hM]
      rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
      refine (hFlip i _ _).trans_eq ?_
      rw [← sub_mul, abs_mul, abs_of_pos ht]; ring
    have hlim : ∀ u i, ∃ l, Tendsto (fun t => M t u i) U (𝓝 l) := by
      intro u i
      have hmem : (U.map fun t => M t u i : Filter ℝ) ≤ 𝓟 (Set.Icc (-(B' * |u|)) (B' * |u|)) := by
        rw [le_principal_iff]
        refine Ultrafilter.mem_map.2 ?_
        filter_upwards [htpos] with t ht
        have := hMlip t ht i 0 u
        simp only [hM, zero_mul, hF0, zero_div, sub_zero] at this
        exact abs_le.1 this
      obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
      exact ⟨l, hl⟩
    choose m hm using hlim
    have hmlip1 : ∀ i a b, |m b i - m a i| ≤ B' * |b - a| := by
      intro i a b
      refine le_of_tendsto ((hm b i).sub (hm a i)).abs ?_
      filter_upwards [htpos] with t ht using hMlip t ht i a b
    have hmlip : LipschitzWith B' m := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq, Real.dist_eq]
      exact hmlip1 i b a
    have hmmono : ∀ i, Monotone fun u => m u i := by
      intro i a b hab
      refine le_of_tendsto_of_tendsto (hm a i) (hm b i) ?_
      filter_upwards [htpos] with t ht
      exact div_le_div_of_nonneg_right (hFmono i (mul_le_mul_of_nonneg_right hab ht.le)) ht.le
    have hm0 : m 0 = 0 := by
      funext i
      refine tendsto_nhds_unique (hm 0 i) ?_
      simp only [hM, zero_mul, hF0, zero_div]
      exact tendsto_const_nhds
    -- uniform smallness of the error in the rate
    have herr : ∀ i, ∀ η > 0, ∀ᶠ s : ℕ in atTop,
        |Real.log (N s i) - (A.mulVec fun j => F j s) i - γ i * s| ≤ η * s := by
      intro i η hη
      filter_upwards [(hrate i).eventually (Metric.ball_mem_nhds (γ i) hη), eventually_gt_atTop 0] with s hs hs0
      have hs' : (0:ℝ) < s := by exact_mod_cast hs0
      rw [Real.dist_eq, hsum] at hs
      have : Real.log (N s i) - (A.mulVec fun j => F j s) i - γ i * s
          = ((Real.log (N s i) - (A.mulVec fun j => F j s) i) / s - γ i) * s := by field_simp
      rw [this, abs_mul, abs_of_pos hs']
      exact mul_le_mul_of_nonneg_right hs.le hs'.le
    have hAdiff : ∀ i (a b : n → ℝ) (d : ℝ), (∀ j, |a j - b j| ≤ d) →
        |(A.mulVec a) i - (A.mulVec b) i| ≤ (∑ j, |A i j|) * d := by
      intro i a b d h
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    have hG : ∀ u i, Tendsto (fun t => u * γ i + (A.mulVec (M t u)) i) U (𝓝 (u * γ i + (A.mulVec (m u)) i)) := by
      intro u i
      refine tendsto_const_nhds.add ?_
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ => (hm u j).const_mul _
    have hmy : ∀ u, 0 ≤ u → ∀ i, u * γ i + (A.mulVec (m u)) i ≤ 0 := by
      intro u hu i
      rcases hu.eq_or_lt with rfl | hu
      · simp [hm0]
      set s : ℕ → ℕ := fun t => ⌊u * t⌋₊ with hs
      have hsu : Tendsto (fun t : ℕ => (s t : ℝ) / t) U (𝓝 u) :=
        (tendsto_nat_floor_mul_div_atTop hu.le).comp htop
      have hstop : Tendsto s U atTop := tendsto_nat_floor_atTop.comp (htop.const_mul_atTop hu)
      have hsle : ∀ t : ℕ, |(s t : ℝ) - u * t| ≤ 1 := by
        intro t
        have h1 := Nat.floor_le (mul_nonneg hu.le (Nat.cast_nonneg t))
        have h2 := Nat.lt_floor_add_one (u * t)
        rw [abs_le]; constructor <;> simp only [hs] <;> linarith
      have herr0 : Tendsto (fun t => (Real.log (N (s t) i) - (A.mulVec fun j => F j (s t)) i - γ i * s t) / t) U (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hη : 0 < ε / (u + 1) := by positivity
        filter_upwards [hstop.eventually (herr i _ hη), htpos, hsu.eventually (gt_mem_nhds (lt_add_one u))]
          with t h1 ht h2
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
        refine h1.trans_lt ?_
        rw [div_lt_iff₀ ht] at h2
        have := mul_lt_mul_of_pos_left h2 hη
        refine this.trans_eq ?_
        field_simp
      have hFs : ∀ j, Tendsto (fun t => F j (s t) / t) U (𝓝 (m u j)) := by
        intro j
        have hd : Tendsto (fun t => F j (s t) / t - M t u j) U (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun t : ℕ => (B' : ℝ) * (t:ℝ)⁻¹) ?_ (by simpa using hinv.const_mul (B' : ℝ))
          filter_upwards [htpos] with t ht
          simp only [hM]
          rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ht, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ((hFlip j _ _).trans ?_) ht.le
          exact mul_le_of_le_one_right B'.coe_nonneg (hsle t)
        simpa using hd.add (hm u j)
      have hlog : Tendsto (fun t => Real.log (N (s t) i) / t) U (𝓝 (u * γ i + (A.mulVec (m u)) i)) := by
        have hAF : Tendsto (fun t => (A.mulVec fun j => F j (s t)) i / t) U (𝓝 ((A.mulVec (m u)) i)) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
          exact tendsto_finsetSum _ fun j _ => (hFs j).const_mul _
        have := (herr0.add (hsu.const_mul (γ i))).add hAF
        rw [zero_add, mul_comm (γ i)] at this
        refine this.congr' ?_
        filter_upwards [htpos] with t ht
        field_simp
        ring
      refine le_of_tendsto_of_tendsto hlog (g := fun t : ℕ => Real.log (max B 1) * (t:ℝ)⁻¹)
        (by simpa using hinv.const_mul (Real.log (max B 1))) ?_
      filter_upwards [htpos] with t ht
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (hpos _ _) ((hbd _ _).trans (le_max_left _ _))) ht.le
    have hmconst : ∀ i a b, 0 < a → a ≤ b → (∀ u ∈ Set.Icc a b, u * γ i + (A.mulVec (m u)) i < 0) → m a i = m b i := by
      intro i a b ha hab hneg
      have hcont : Continuous fun u => u * γ i + (A.mulVec (m u)) i := by
        refine (continuous_id.mul continuous_const).add ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp hmlip.continuous)
      obtain ⟨u0, hu0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab) hcont.continuousOn
      obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ u ∈ Set.Icc a b, u * γ i + (A.mulVec (m u)) i ≤ -(4 * δ) := by
        refine ⟨-(u0 * γ i + (A.mulVec (m u0)) i) / 4, by linarith [hneg u0 hu0], fun u hu => ?_⟩
        have h : u * γ i + (A.mulVec (m u)) i ≤ u0 * γ i + (A.mulVec (m u0)) i := hmax hu
        linarith
      set K : ℝ := |γ i| + (∑ j, |A i j|) * B' with hK
      have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) B'.coe_nonneg)
      obtain ⟨P, hP⟩ := exists_nat_gt (K * (b - a) / δ + 1)
      have hP0 : (0:ℝ) < P := lt_of_le_of_lt
        (add_nonneg (div_nonneg (mul_nonneg hK0 (sub_nonneg.2 hab)) hδ.le) zero_le_one) hP
      set d : ℝ := (b - a) / P with hd
      have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.2 hab) hP0.le
      have hPd : (P:ℝ) * d = b - a := by rw [hd]; field_simp
      have hKd : K * d ≤ δ := by
        have : K * (b - a) / δ < P := by linarith
        rw [div_lt_iff₀ hδ] at this
        rw [hd, mul_div_assoc', div_le_iff₀ hP0]; linarith
      have hgridmem : ∀ k ∈ Finset.range (P+1), a + k * d ∈ Set.Icc a b := by
        intro k hk
        have hk' : (k:ℝ) ≤ P := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h1 : (k:ℝ) * d ≤ P * d := mul_le_mul_of_nonneg_right hk' hd0
        have h3 : 0 ≤ (k:ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd0
        exact ⟨by linarith, by linarith⟩
      have hgrid : ∀ᶠ t in (U : Filter ℕ), ∀ k ∈ Finset.range (P+1),
          (a + k * d) * γ i + (A.mulVec (M t (a + k * d))) i < -(3 * δ) := by
        rw [eventually_all_finset]
        intro k hk
        refine (hG _ i).eventually (gt_mem_nhds ?_)
        linarith [hle _ (hgridmem k hk)]
      have hunif : ∀ᶠ t in (U : Filter ℕ), ∀ u ∈ Set.Icc a b, u * γ i + (A.mulVec (M t u)) i ≤ -(2 * δ) := by
        filter_upwards [hgrid, htpos] with t hg ht u hu
        obtain ⟨k, hk, hku⟩ : ∃ k ∈ Finset.range (P+1), |u - (a + k * d)| ≤ d := by
          rcases hd0.eq_or_lt with h | h
          · refine ⟨0, by simp, ?_⟩
            have : b - a = 0 := by rw [← hPd, ← h, mul_zero]
            have : u = a := by linarith [hu.1, hu.2]
            simp [this, ← h]
          · have hq : 0 ≤ (u - a) / d := div_nonneg (sub_nonneg.2 hu.1) h.le
            refine ⟨⌊(u - a) / d⌋₊, ?_, ?_⟩
            · rw [Finset.mem_range, Nat.lt_succ_iff]
              refine Nat.floor_le_of_le ?_
              rw [div_le_iff₀ h]
              linarith [hu.2]
            · have h1 := Nat.floor_le hq
              have h2 := Nat.lt_floor_add_one ((u - a) / d)
              rw [le_div_iff₀ h] at h1
              rw [div_lt_iff₀ h] at h2
              rw [abs_le]; constructor <;> linarith
        have h1 := hg k hk
        have h2 := hAdiff i (M t u) (M t (a + k * d)) (B' * d) fun j =>
          (hMlip t ht j _ _).trans (mul_le_mul_of_nonneg_left hku B'.coe_nonneg)
        have h3 : (u - (a + k * d)) * γ i ≤ |γ i| * d := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hku (abs_nonneg _)
        have h4 : K * d = |γ i| * d + (∑ j, |A i j|) * (B' * d) := by rw [hK]; ring
        linarith [(le_abs_self _).trans h2]
      set C : ℝ := (∑ j, |A i j|) * B' + |γ i| with hC
      obtain ⟨S, hS⟩ := eventually_atTop.1 (herr i (δ / (2 * (b + 1))) (div_pos hδ (by linarith)))
      have hsmall : ∀ᶠ t : ℕ in (U : Filter ℕ), ∀ v ∈ Set.Icc (a * t) (b * t), f i v ≤ Real.exp (-(δ * t)) := by
        filter_upwards [hunif, htpos, (htop.const_mul_atTop ha).eventually_ge_atTop ((S:ℝ) + 1),
          htop.eventually_ge_atTop (C / δ * 2)] with t hu ht hSt hCt v hv
        have hv0 : 0 ≤ v := le_trans (mul_nonneg ha.le ht.le) hv.1
        set s := ⌊v⌋₊ with hsdef
        have hs1 : (s:ℝ) ≤ v := Nat.floor_le hv0
        have hs2 : v < s + 1 := Nat.lt_floor_add_one v
        have hsS : S ≤ s := by
          refine Nat.le_floor ?_
          linarith [hv.1]
        have hu' : v / t ∈ Set.Icc a b := ⟨(le_div_iff₀ ht).2 hv.1, (div_le_iff₀ ht).2 hv.2⟩
        have h2 := hu _ hu'
        have h3 := hS s hsS
        have hsv : |(s:ℝ) - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h4 := hAdiff i (fun j => F j s) (fun j => F j v) B' fun j =>
          (hFlip j _ _).trans (mul_le_of_le_one_right B'.coe_nonneg hsv)
        have h5 : (A.mulVec fun j => F j v) i = (A.mulVec (M t (v / t))) i * t := by
          have : (fun j => F j v) = (t:ℝ) • M t (v / t) := by
            funext j
            simp only [hM, Pi.smul_apply, smul_eq_mul]
            rw [div_mul_cancel₀ v ht.ne']
            field_simp
          rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        have h6 : γ i * s ≤ v / t * γ i * t + |γ i| := by
          have : v / t * γ i * t = γ i * v := by field_simp
          have h7 : γ i * ((s:ℝ) - v) ≤ |γ i| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hsv
          rw [this]; linarith
        have h8 : δ / (2 * (b + 1)) * s ≤ δ * t / 2 := by
          have hb : 0 < b + 1 := by linarith
          have : (s:ℝ) ≤ (b + 1) * t := by nlinarith [hv.2]
          have := mul_le_mul_of_nonneg_left this (div_pos hδ (mul_pos two_pos hb)).le
          refine this.trans_eq ?_
          field_simp
        have h9 : C ≤ δ * t / 2 := by
          have := mul_le_mul_of_nonneg_left hCt hδ.le
          have e : δ * (C / δ * 2) = C * 2 := by field_simp
          rw [e] at this; linarith
        have h10 := mul_le_mul_of_nonneg_right h2 ht.le
        have hlog : Real.log (N s i) ≤ -(δ * t) / 1 := by
          have := (le_abs_self _).trans h3
          have := (le_abs_self _).trans h4
          rw [hC] at h9
          have : δ * t ≥ 0 := mul_nonneg hδ.le ht.le
          linarith
        rw [div_one] at hlog
        exact (Real.log_le_iff_le_exp (hpos _ _)).1 hlog
      have hbound : ∀ᶠ t : ℕ in (U : Filter ℕ), M t b i - M t a i ≤ (b - a) * Real.exp (-(δ * t)) := by
        filter_upwards [hsmall, htpos] with t hs ht
        simp only [hM]
        rw [← sub_div, div_le_iff₀ ht, hFsub]
        have hab' : a * t ≤ b * t := mul_le_mul_of_nonneg_right hab ht.le
        refine (intervalIntegral.integral_mono_on hab' (hfi i _ _) intervalIntegrable_const hs).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hexp : Tendsto (fun t : ℕ => (b - a) * Real.exp (-(δ * t))) U (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.const_mul_atTop hδ)
        simpa using this.const_mul (b - a)
      have h1 : m b i - m a i ≤ 0 := le_of_tendsto_of_tendsto ((hm b i).sub (hm a i)) hexp hbound
      exact le_antisymm (hmmono i hab) (by linarith)
    have hres := limit_rigid hA hx hmlip hmmono hm0 hmy hmconst 1 zero_le_one
    rw [one_smul] at hres
    have := hm 1 i0
    rw [hres] at this
    simpa only [hM, one_mul, hFnat] using this
  refine ⟨main, fun i => ?_⟩
  have hAS : Tendsto (fun t : ℕ => (A.mulVec (∑ u ∈ Finset.range t, N u)) i / t) atTop (𝓝 ((A.mulVec x) i)) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    simpa only [Finset.sum_apply] using main j
  refine ((hrate i).add hAS).congr fun t => ?_
  rw [← add_div, sub_add_cancel]

/-- Theorem 1 in discrete time: species `i` has the classes `k i`, projection matrices `L i t` and class weights `c i`; the density
acts with delays up to `h` through the matrices `K s`; `q i` is the population of species `i` without the density term. -/
theorem structured_community {k : n → Type*} [∀ i, Fintype (k i)] {h : ℕ} {K : ℕ → Matrix n n ℝ} {θ γ x : n → ℝ}
    (hA : IsVL (∑ s ∈ Finset.range (h + 1), K s) θ) (hx : IsLCP (∑ s ∈ Finset.range (h + 1), K s) γ x)
    {c : ∀ i, k i → ℝ} (hc : ∀ i a, 0 < c i a) {L : ∀ i, ℕ → Matrix (k i) (k i) ℝ} (hL : ∀ i t a b, 0 ≤ L i t a b)
    {p q : ∀ i, ℕ → k i → ℝ} (hp0 : ∀ i t a, 0 ≤ p i t a) (hppos : ∀ i t, 0 < ∑ a, c i a * p i t a)
    (hp : ∀ i t, h ≤ t → p i (t + 1) = Real.exp (∑ s ∈ Finset.range (h + 1),
      ((K s).mulVec fun j => ∑ a, c j a * p j (t - s) a) i) • (L i t).mulVec (p i t))
    (hq0 : ∀ i, q i h = p i h) (hq : ∀ i t, h ≤ t → q i (t + 1) = (L i t).mulVec (q i t))
    {B : ℝ} (hbd : ∀ i t, ∑ a, c i a * p i t a ≤ B)
    (hγ : ∀ i, Tendsto (fun t : ℕ => Real.log (∑ a, c i a * q i t a) / t) atTop (𝓝 (γ i))) :
    (∀ i, Tendsto (fun t : ℕ => (∑ u ∈ Finset.range t, ∑ a, c i a * p i u a) / t) atTop (𝓝 (x i))) ∧
      ∀ i, Tendsto (fun t : ℕ => Real.log (∑ a, c i a * p i t a) / t) atTop
        (𝓝 (γ i + ((∑ s ∈ Finset.range (h + 1), K s).mulVec x) i)) := by
  set N : ℕ → n → ℝ := fun t i => ∑ a, c i a * p i t a with hN
  refine mean_abundance hA hx (N := N) (B := B) (fun t i => hppos i t) (fun t i => hbd i t) fun i => ?_
  set g : ℕ → ℝ := fun u => ∑ s ∈ Finset.range (h + 1), ((K s).mulVec (N (u - s))) i with hg
  set E : ℕ → ℝ := fun t => ∑ u ∈ Finset.Ico h t, g u with hE
  have hpq : ∀ t, h ≤ t → p i t = Real.exp (E t) • q i t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp [hE, hq0]
    | succ t ht ih =>
      have hgt : (∑ s ∈ Finset.range (h + 1), ((K s).mulVec fun j => ∑ a, c j a * p j (t - s) a) i) = g t := rfl
      rw [hp i t ht, hgt, hq i t ht, ih, Matrix.mulVec_smul, smul_smul, ← Real.exp_add]
      simp only [hE]
      rw [Finset.sum_Ico_succ_top ht, add_comm]
  have hlog : ∀ t, h ≤ t → Real.log (N t i) = E t + Real.log (∑ a, c i a * q i t a) := by
    intro t ht
    have h1 : N t i = Real.exp (E t) * ∑ a, c i a * q i t a := by
      simp only [hN]
      rw [hpq t ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : (∑ a, c i a * q i t a) ≠ 0 := by
      intro h0
      have : 0 < N t i := hppos i t
      rw [h1, h0, mul_zero] at this
      exact lt_irrefl _ this
    rw [h1, Real.log_mul (Real.exp_ne_zero _) h2, Real.log_exp]
  -- the double sum differs from the sum with the total matrix by a constant
  have hN0 : ∀ t j, 0 ≤ N t j := fun t j => (hppos j t).le
  have hB0 : 0 ≤ B := (hN0 0 i).trans (hbd i 0)
  set M : ℕ → n → ℝ := fun t j => ∑ u ∈ Finset.range t, N u j with hM
  have hMd : ∀ (a d : ℕ) j, 0 ≤ M (a + d) j - M a j ∧ M (a + d) j - M a j ≤ d * B := by
    intro a d j
    simp only [hM]
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine ⟨Finset.sum_nonneg fun _ _ => hN0 _ _, ?_⟩
    refine (Finset.sum_le_sum fun u _ => (hbd j _ : N (a + u) j ≤ B)).trans_eq ?_
    simp
  have hshift : ∀ t s j, h ≤ t → s ≤ h → |(∑ u ∈ Finset.Ico h t, N (u - s) j) - M t j| ≤ 2 * (h * B) := by
    intro t s j ht hs
    have h1 : ∑ u ∈ Finset.Ico h t, N (u - s) j = M (t - s) j - M (h - s) j := by
      simp only [hM]
      rw [← Finset.sum_Ico_eq_sub _ (by lia : h - s ≤ t - s)]
      have := Finset.sum_Ico_add' (fun u => N (u - s) j) (h - s) (t - s) s
      rw [Nat.sub_add_cancel hs, Nat.sub_add_cancel (hs.trans ht)] at this
      rw [← this]
      simp
    have h2 := hMd (t - s) s j
    rw [Nat.sub_add_cancel (hs.trans ht)] at h2
    have h3 := hMd 0 (h - s) j
    have h4 : M 0 j = 0 := by simp [hM]
    rw [Nat.zero_add, h4, sub_zero] at h3
    have h5 : (s:ℝ) * B ≤ h * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0
    have h6 : ((h - s : ℕ) : ℝ) * B ≤ h * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h s) hB0
    rw [h1, abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  set C : ℝ := ∑ s ∈ Finset.range (h + 1), ∑ j, |K s i j| * (2 * (h * B)) with hC
  have hEC : ∀ t, h ≤ t → |E t - ((∑ s ∈ Finset.range (h + 1), K s).mulVec (∑ u ∈ Finset.range t, N u)) i| ≤ C := by
    intro t ht
    have h1 : E t = ∑ s ∈ Finset.range (h + 1), ∑ j, K s i j * ∑ u ∈ Finset.Ico h t, N (u - s) j := by
      simp only [hE, hg, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have h2 : ((∑ s ∈ Finset.range (h + 1), K s).mulVec (∑ u ∈ Finset.range t, N u)) i
        = ∑ s ∈ Finset.range (h + 1), ∑ j, K s i j * M t j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply, hM]
      rw [Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hshift t s j ht (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))) (abs_nonneg _)
  have hzero : Tendsto (fun t : ℕ => (E t - ((∑ s ∈ Finset.range (h + 1), K s).mulVec
      (∑ u ∈ Finset.range t, N u)) i) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℕ => C / t) ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_ge_atTop h] with t ht
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hEC t ht) (Nat.cast_nonneg _)
  have := hzero.add (hγ i)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop h] with t ht
  rw [hlog t ht, ← add_div]
  congr 1; ring

/-- Corollary: all long-run means are positive if and only if `A y = -γ` has a positive solution. -/
theorem coexistence_iff {A : Matrix n n ℝ} {θ γ x : n → ℝ} (hA : IsVL A θ) (hx : IsLCP A γ x) :
    (∀ i, 0 < x i) ↔ ∃ y : n → ℝ, (∀ i, 0 < y i) ∧ A.mulVec y = -γ := by
  constructor
  · intro h
    refine ⟨x, h, funext fun i => ?_⟩
    have := (mul_eq_zero.1 (hx.compl i)).resolve_left (h i).ne'
    rw [Pi.neg_apply]; linarith
  · rintro ⟨y, hy, hAy⟩
    have hr : ∀ i, γ i + (A.mulVec y) i = 0 := fun i => by rw [hAy]; simp
    have : IsLCP A γ y := ⟨fun i => (hy i).le, fun i => (hr i).le, fun i => by rw [hr i, mul_zero]⟩
    rw [lcp_unique hA hx this]; exact hy

/-- Non-vacuity. First, one species with two classes: the hypotheses of `structured_community` hold with a constant
bounded solution and `x > 0`. Second, two species with `A = -1`: the species with a negative rate is excluded. -/
theorem structured_community_nonvacuous :
    (∃ (K : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (θ γ x : Fin 1 → ℝ) (c : Fin 1 → Fin 2 → ℝ)
      (L : Fin 1 → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 1 → ℕ → Fin 2 → ℝ) (B : ℝ),
      IsVL (∑ s ∈ Finset.range (0 + 1), K s) θ ∧ IsLCP (∑ s ∈ Finset.range (0 + 1), K s) γ x ∧
      (∀ i a, 0 < c i a) ∧ (∀ i t a b, 0 ≤ L i t a b) ∧ (∀ i t a, 0 ≤ p i t a) ∧
      (∀ i t, 0 < ∑ a, c i a * p i t a) ∧
      (∀ i t, 0 ≤ t → p i (t + 1) = Real.exp (∑ s ∈ Finset.range (0 + 1),
        ((K s).mulVec fun j => ∑ a, c j a * p j (t - s) a) i) • (L i t).mulVec (p i t)) ∧
      (∀ i, q i 0 = p i 0) ∧ (∀ i t, 0 ≤ t → q i (t + 1) = (L i t).mulVec (q i t)) ∧
      (∀ i t, ∑ a, c i a * p i t a ≤ B) ∧
      (∀ i, Tendsto (fun t : ℕ => Real.log (∑ a, c i a * q i t a) / t) atTop (𝓝 (γ i))) ∧
      (∀ i, 0 < x i)) ∧
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (θ γ x : Fin 2 → ℝ), IsVL A θ ∧ IsLCP A γ x ∧ x 0 = 1 ∧ x 1 = 0 ∧
      γ 1 + (A.mulVec x) 1 < 0 := by
  have hVL : ∀ m : ℕ, IsVL (-1 : Matrix (Fin m) (Fin m) ℝ) (fun _ => 1) := by
    intro m
    refine ⟨fun _ => one_pos, fun z hz => ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    have : 0 < ∑ i, z i * z i :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩
    simpa [Matrix.neg_mulVec]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · obtain ⟨l, hldef⟩ : ∃ l, l = Real.log 2 := ⟨_, rfl⟩
    rw [← hldef] at hl
    have hsum : ∑ _a : Fin 2, (1:ℝ) * (l / 2) = l := by simp; ring
    refine ⟨fun _ => -1, fun _ => 1, fun _ => l, fun _ => l, fun _ _ => 1, fun _ _ => (2:ℝ) • 1,
      fun _ _ _ => l / 2, fun _ t _ => 2 ^ t * (l / 2), l, ?_, ?_, fun _ _ => one_pos, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, fun _ => hl⟩
    · simpa using hVL 1
    · refine ⟨fun _ => hl.le, fun i => ?_, fun i => ?_⟩ <;> simp [Matrix.neg_mulVec]
    · intro i t a b
      by_cases hab : a = b <;> simp [hab]
    · intro i t a; positivity
    · intro i t; rw [hsum]; exact hl
    · intro i t _
      funext a
      simp only [hsum, zero_add, Finset.sum_range_one, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [Real.exp_neg, hldef, Real.exp_log two_pos]
      ring
    · intro i; funext a; simp
    · intro i t _
      funext a
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    · intro i t; rw [hsum]
    · intro i
      have h1 : ∀ t : ℕ, ∑ _a : Fin 2, (1:ℝ) * (2 ^ t * (l / 2)) = 2 ^ t * l := by
        intro t; simp; ring
      have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log l)).const_add l
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [h1, Real.log_mul (by positivity) hl.ne', Real.log_pow, ← hldef]
      field_simp
  · refine ⟨-1, fun _ => 1, ![1, -1], ![1, 0], hVL 2, ⟨?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [Matrix.neg_mulVec]
    · intro i; fin_cases i <;> simp [Matrix.neg_mulVec]
    · simp [Matrix.neg_mulVec]

end StructuredLV
