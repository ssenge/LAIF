import OldInfo.Thm1

/-!
# The price of old information: Theorem 1, the share rule

The share rule as a flow over time: before time `0` all particles take link 1, on `[0, Δ)` a router sends at most
`c j + s/k` to link 1, and from `Δ` on the routers split `ν` in proportion to the rates they know. It has delayed
information (`admissible_share`), never queues, and its loss up to every horizon `T ≥ Δ` is exactly
`δ (1 - r/k) s Δ` on an instance with `r ≥ 1` rising routers (`share_loss`), at most `δ a` (`share_upper`).
-/

namespace OldInfo

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace Net

variable {k : ℕ} (N : Net k)

/-- The share rule. -/
def shareRule : Rule Unit k := fun _ j u U t =>
  if t < 0 then u t else if t < N.Δ then min (u t) (N.c j + N.s / k)
  else u t * min 1 (N.ν / ∑ i, U i (t - N.Δ))

variable {N}

lemma inflow_nonneg (hN : N.Valid) (S : Finset (Fin k)) (j : Fin k) (t : ℝ) : 0 ≤ N.inflow S j t := by
  have := hN.hc j
  have hb : 0 ≤ N.β := hN.hs.le.trans hN.hβ
  unfold inflow
  split_ifs <;> linarith

lemma inflow_meas (S : Finset (Fin k)) (j : Fin k) : Measurable (N.inflow S j) := by
  unfold inflow
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

lemma sum_inflow_pos (hN : N.Valid) (S : Finset (Fin k)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, N.inflow S i t = N.ν - N.s + S.card * N.β := by
  rw [Finset.sum_congr rfl fun i _ => inflow_pos S i hN ht, Finset.sum_add_distrib, hN.hcs,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma admissible_share (hN : N.Valid) : N.Admissible (shareRule N) where
  info := by
    intro ω j u u' U U' t hu hU
    simp only [shareRule]
    rw [hu t le_rfl, Finset.sum_congr rfl fun i _ => hU i _ le_rfl]
  feas := by
    intro S ω j t
    have h0 := inflow_nonneg hN S j t
    simp only [x, shareRule]
    split_ifs with h1 h2
    · exact ⟨h0, le_rfl⟩
    · have : 0 ≤ N.c j + N.s / k := add_nonneg (hN.hc j) (div_nonneg hN.hs.le (Nat.cast_nonneg _))
      exact ⟨le_min h0 this, min_le_left _ _⟩
    · have hsum : 0 ≤ ∑ i, N.inflow S i (t - N.Δ) := Finset.sum_nonneg fun i _ => inflow_nonneg hN S i _
      have hm0 : 0 ≤ min 1 (N.ν / ∑ i, N.inflow S i (t - N.Δ)) :=
        le_min zero_le_one (div_nonneg hN.hν.le hsum)
      exact ⟨mul_nonneg h0 hm0, mul_le_of_le_one_right h0 (min_le_left _ _)⟩
  meas := by
    intro S j
    simp only [x, shareRule]
    have hi := inflow_meas (N := N) S j
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) (hi.comp measurable_snd) ?_
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      ((hi.comp measurable_snd).min measurable_const) ?_
    refine (hi.comp measurable_snd).mul (measurable_const.min (measurable_const.div ?_))
    exact Finset.measurable_sum _ fun i _ => (inflow_meas S i).comp (measurable_snd.sub_const _)

lemma share_neg (S : Finset (Fin k)) (j : Fin k) {t : ℝ} (ht : t < 0) :
    N.x (shareRule N) S () j t = N.inflow S j t := by
  simp only [x, shareRule, if_pos ht]

lemma share_mid (hN : N.Valid) (S : Finset (Fin k)) (j : Fin k) {t : ℝ} (ht0 : 0 ≤ t) (htΔ : t < N.Δ) :
    N.x (shareRule N) S () j t = N.c j + if j ∈ S then N.s / k else 0 := by
  have hk : (0:ℝ) < k := by exact_mod_cast hN.hk
  have hsk : N.s / k ≤ N.β := (div_le_self hN.hs.le (by exact_mod_cast hN.hk)).trans hN.hβ
  simp only [x, shareRule, if_neg (not_lt.2 ht0), if_pos htΔ, inflow_pos S j hN ht0]
  split_ifs with h
  · exact min_eq_right (by linarith)
  · exact min_eq_left (by linarith [div_nonneg hN.hs.le hk.le])

lemma tot_pos (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) :
    N.ν ≤ N.ν - N.s + S.card * N.β := by
  have hr : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hb : 0 ≤ N.β := hN.hs.le.trans hN.hβ
  nlinarith [hN.hβ]

lemma share_late (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) (j : Fin k) {t : ℝ} (ht : N.Δ ≤ t) :
    N.x (shareRule N) S () j t = N.inflow S j t * (N.ν / (N.ν - N.s + S.card * N.β)) := by
  have htot := tot_pos hN hS
  simp only [x, shareRule, if_neg (not_lt.2 (hN.hΔ.le.trans ht)), if_neg (not_lt.2 ht),
    sum_inflow_pos hN S (sub_nonneg.2 ht)]
  rw [min_eq_right ((div_le_one (by linarith [hN.hν])).2 htot)]

lemma share_f1_neg (hN : N.Valid) (S : Finset (Fin k)) {t : ℝ} (ht : t ∈ Ico (-N.T0) 0) :
    N.f1 (shareRule N) S () t = N.ν - N.s := by
  unfold f1
  rw [Finset.sum_congr rfl fun j _ => (share_neg S j ht.2).trans (inflow_neg hN S j ht), hN.hcs]

lemma share_f1_mid (hN : N.Valid) (S : Finset (Fin k)) {t : ℝ} (ht0 : 0 ≤ t) (htΔ : t < N.Δ) :
    N.f1 (shareRule N) S () t = N.ν - N.s + S.card * (N.s / k) := by
  unfold f1
  rw [Finset.sum_congr rfl fun j _ => share_mid hN S j ht0 htΔ, Finset.sum_add_distrib, hN.hcs,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma share_f1_late (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) {t : ℝ} (ht : N.Δ ≤ t) :
    N.f1 (shareRule N) S () t = N.ν := by
  have htot := tot_pos hN hS
  unfold f1
  rw [Finset.sum_congr rfl fun j _ => share_late hN hS j ht, ← Finset.sum_mul,
    sum_inflow_pos hN S (hN.hΔ.le.trans ht)]
  field_simp [show N.ν - N.s + S.card * N.β ≠ 0 by linarith [hN.hν]]

lemma share_f1_le (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) {t : ℝ} (ht : -N.T0 ≤ t) :
    N.f1 (shareRule N) S () t ≤ N.ν := by
  rcases lt_or_ge t 0 with h0 | h0
  · rw [share_f1_neg hN S ⟨ht, h0⟩]; linarith [hN.hs]
  rcases lt_or_ge t N.Δ with h1 | h1
  · rw [share_f1_mid hN S h0 h1]
    have hk : (0:ℝ) < k := by exact_mod_cast hN.hk
    have hr : (S.card : ℝ) ≤ k := by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have : (S.card : ℝ) * (N.s / k) ≤ N.s := by
      rw [mul_div_assoc', div_le_iff₀ hk]; nlinarith [hN.hs]
    linarith
  · rw [share_f1_late hN hS h1]

lemma share_q (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) {t : ℝ} (ht : -N.T0 ≤ t) :
    N.q (shareRule N) S () t = 0 := by
  have hR := admissible_share hN
  have hXc := X_cont hN hR S ()
  have hanti : ∀ a b, -N.T0 ≤ a → a ≤ b → N.X (shareRule N) S () b ≤ N.X (shareRule N) S () a := by
    intro a b ha hab
    have h1 := X_sub hN hR S () a b
    have h2 : ∫ u in a..b, (N.f1 (shareRule N) S () u - N.ν) ≤ ∫ _ in a..b, (0:ℝ) :=
      intervalIntegral.integral_mono_on hab ((f1_ii hN hR S () _ _).sub intervalIntegrable_const)
        intervalIntegrable_const fun u hu => by linarith [share_f1_le hN hS (ha.trans hu.1)]
    rw [intervalIntegral.integral_zero] at h2
    linarith
  have hX0 : N.X (shareRule N) S () (-N.T0) = 0 := intervalIntegral.integral_same
  have hr : runInf (-N.T0) (N.X (shareRule N) S ()) t = N.X (shareRule N) S () t :=
    le_antisymm (runInf_le hXc ⟨ht, le_rfl⟩) (le_runInf ht fun s hs => hanti s t hs.1 hs.2)
  have hle : N.X (shareRule N) S () t ≤ 0 := hX0 ▸ hanti _ _ le_rfl ht
  simp only [q, refl, hr, min_eq_right hle, sub_self]

/-- **Theorem 1 (ii).** On an instance with `r ≥ 1` rising routers the share rule loses exactly `δ (1 - r/k) s Δ`
up to every horizon `T ≥ Δ`. -/
theorem share_loss (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) {T : ℝ} (hT : N.Δ ≤ T) :
    N.loss (shareRule N) S () T = N.δ * ((1 - S.card / (k : ℝ)) * N.s * N.Δ) := by
  have hR := admissible_share hN
  have hk : (0:ℝ) < k := by exact_mod_cast hN.hk
  have hT0 := neg_T0_lt hN
  -- `D(0) = 0`
  have hD0 : N.D (shareRule N) S () 0 = 0 := by
    unfold D
    rw [intervalIntegral.integral_of_le hT0.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ)) fun u hu => by
        simp only [opt1_neg (⟨hu.1.le, hu.2⟩ : u ∈ Ico (-N.T0) 0), share_f1_neg hN S ⟨hu.1.le, hu.2⟩, sub_self]]
    simp
  -- the volume on `[0, Δ)`
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ N.Δ := by
    rw [ae_iff]; simp only [ne_eq, not_not, setOf_eq_eq_singleton]; exact measure_singleton _
  have hvol : ∫ u in (0:ℝ)..N.Δ, N.f1 (shareRule N) S () u = (N.ν - N.s + S.card * (N.s / k)) * N.Δ := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => N.ν - N.s + S.card * (N.s / k)) ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    filter_upwards [hne] with t htne htI
    rw [uIoc_of_le hN.hΔ.le] at htI
    exact share_f1_mid hN S htI.1.le (lt_of_le_of_ne htI.2 htne)
  have hDΔ := D_Delta hN hR S ()
  have hDT : N.D (shareRule N) S () T - N.D (shareRule N) S () N.Δ = 0 := by
    rw [D_sub hN hR S (), intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hT] at hu
    simp only [opt1_pos hN (hN.hΔ.le.trans hu.1), share_f1_late hN hS hu.1, sub_self]
  have hq : ∫ t in -N.T0..T, N.q (shareRule N) S () t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith [hN.hΔ] : -N.T0 ≤ T)] at hu
    exact share_q hN hS hu.1
  have hqT : N.q (shareRule N) S () T = 0 := share_q hN hS (by linarith [hN.hΔ])
  unfold loss
  rw [hq, hqT]
  have : N.D (shareRule N) S () T = (1 - S.card / (k : ℝ)) * N.s * N.Δ := by
    rw [hvol, hD0] at hDΔ
    have e : (1 - S.card / (k : ℝ)) * N.s * N.Δ = N.ν * N.Δ - (N.ν - N.s + S.card * (N.s / k)) * N.Δ := by
      field_simp; ring
    linarith
  rw [this]
  ring

/-- The share rule loses at most `δ a` with `a = (1 - 1/k) s Δ` on every instance with a rising router. -/
theorem share_upper (hN : N.Valid) {S : Finset (Fin k)} (hS : S.Nonempty) {T : ℝ} (hT : N.Δ ≤ T) :
    N.loss (shareRule N) S () T ≤ N.δ * ((1 - 1 / (k : ℝ)) * N.s * N.Δ) := by
  rw [share_loss hN hS hT]
  have hk : (0:ℝ) < k := by exact_mod_cast hN.hk
  have hr : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have h1 : (1:ℝ) / k ≤ S.card / k := div_le_div_of_nonneg_right hr hk.le
  have h2 : 0 ≤ N.s * N.Δ := mul_nonneg hN.hs.le hN.hΔ.le
  have h3 : (1 - S.card / (k : ℝ)) * N.s * N.Δ ≤ (1 - 1 / (k : ℝ)) * N.s * N.Δ := by nlinarith
  exact mul_le_mul_of_nonneg_left h3 hN.hδ.le

/-- An instance family: two routers, `ν = 1`, `s = 1/2`, `β = δ = Δ = T0 = 1`, rates `1/4`. -/
def exNet : Net 2 := ⟨1, 1 / 2, 1, 1, 1, 1, fun _ => 1 / 4⟩

lemma exNet_valid : exNet.Valid where
  hk := by norm_num
  hν := by norm_num [exNet]
  hs := by norm_num [exNet]
  hsν := by norm_num [exNet]
  hβ := by norm_num [exNet]
  hδ := by norm_num [exNet]
  hΔ := by norm_num [exNet]
  hT0 := by norm_num [exNet]
  hc := fun _ => by norm_num [exNet]
  hcs := by simp [exNet, Fin.sum_univ_two]; norm_num

/-- Non-vacuity of Theorem 1: the hypotheses hold for `exNet` with the share rule and a point seed, the lower bound
`L*` is positive there, and the loss is not trivially large: on the instance where both routers rise the share rule
loses nothing, while a single rising router costs it `δ (1 - 1/2) s Δ = 1/4`. -/
theorem nonvacuous_flow :
    exNet.Valid ∧ exNet.Admissible (shareRule exNet) ∧
      0 < Vstar exNet.ν exNet.δ ((1 - 1 / (2 : ℝ)) * exNet.s * exNet.Δ) 2 ^ 2 / (2 * exNet.ν) ∧
      (∀ T, exNet.Δ ≤ T → exNet.loss (shareRule exNet) Finset.univ () T = 0) ∧
      (∀ T, exNet.Δ ≤ T → exNet.loss (shareRule exNet) {0} () T = 1 / 4) := by
  refine ⟨exNet_valid, admissible_share exNet_valid, ?_, fun T hT => ?_, fun T hT => ?_⟩
  · exact (nonvacuous).2 (by norm_num [exNet]) (by norm_num [exNet]) (by norm_num [exNet]) (by norm_num)
  · rw [share_loss exNet_valid ⟨0, Finset.mem_univ _⟩ hT]; simp
  · rw [share_loss exNet_valid (Finset.singleton_nonempty 0) hT]; norm_num [exNet]

end Net

end

end OldInfo
