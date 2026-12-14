import OnlineDso.Ski

/-!
# Theorem 1: lower bound for online routing on two links

Units δ = 1 and excess ρν = 1, so link 1 has capacity `ν = 1/ρ > 1` and link 2 has detour cost 1 per unit
of flow. An inflow `u` is split into `y` on link 2 and `u - y` on link 1; link 1 is a point queue of capacity
`ν`, whose queue is the reflection of the net inflow `X t = ∫₀ᵗ (u - y - ν)`. The cost is `∫ Q + ∫ y` over
`[0, ∞)`. The burst of length `T` has inflow `ν + 1` up to time `T` and `1` afterwards. An online rule maps
inflows to routings, and its value at time `s` depends only on the inflow up to time `s`.

Main result `lower_bound`: every online rule with competitive ratio `c` on the bursts has
`c ≥ (1 - ρ) e/(e - 1)`.
-/

namespace OnlineDso

open Real MeasureTheory Set intervalIntegral

noncomputable section

/-- Inflow of the burst of length `T`. -/
def burst (ν T t : ℝ) : ℝ := if t ≤ T then ν + 1 else 1

/-- Inflow of the burst that never ends. -/
def burstInf (ν : ℝ) (_t : ℝ) : ℝ := ν + 1

/-- Net inflow into link 1 up to time `t`. -/
def netIn (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (u s - y s - ν)

/-- Point queue of link 1: the reflection of the net inflow at zero. -/
def queue (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : ℝ :=
  netIn ν u y t - min 0 (sInf (netIn ν u y '' Icc 0 t))

/-- A feasible routing of the inflow `u`: a measurable rate `0 ≤ y ≤ u` on link 2 with finite cost. -/
structure Feasible (ν : ℝ) (u y : ℝ → ℝ) : Prop where
  meas : Measurable y
  nonneg : ∀ t, 0 ≤ y t
  le_inflow : ∀ t, y t ≤ u t
  int_queue : IntegrableOn (queue ν u y) (Ici 0)
  int_detour : IntegrableOn y (Ici 0)

/-- Total excess travel time: waiting in the queue of link 1 plus the detour on link 2. -/
def cost (ν : ℝ) (u y : ℝ → ℝ) : ℝ := (∫ t in Ici 0, queue ν u y t) + ∫ t in Ici 0, y t

/-- Clairvoyant optimum. -/
def opt (ν : ℝ) (u : ℝ → ℝ) : ℝ := sInf (cost ν u '' {y | Feasible ν u y})

/-- Online rule: inflows that agree up to time `t` get routings that agree up to time `t`. -/
def Causal (rule : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ u₁ u₂ : ℝ → ℝ, ∀ t, (∀ s ≤ t, u₁ s = u₂ s) → ∀ s ≤ t, rule u₁ s = rule u₂ s

/-- Competitive ratio `c` on all bursts. -/
def CompetitiveOnBursts (ν c : ℝ) (rule : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ T, 0 ≤ T → Feasible ν (burst ν T) (rule (burst ν T)) ∧
    cost ν (burst ν T) (rule (burst ν T)) ≤ c * opt ν (burst ν T)

/-! ### Queue facts -/

lemma netIn_le_queue (ν : ℝ) (u y : ℝ → ℝ) (t : ℝ) : netIn ν u y t ≤ queue ν u y t := by
  unfold queue; linarith [min_le_left (0:ℝ) (sInf (netIn ν u y '' Icc 0 t))]

lemma continuousOn_netIn {ν : ℝ} {u y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => u s - y s - ν) (Icc 0 t)) : ContinuousOn (netIn ν u y) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
    (f := fun s => u s - y s - ν) (by rwa [uIcc_of_le ht])
  rw [uIcc_of_le ht] at this
  exact this

lemma queue_nonneg {ν : ℝ} {u y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => u s - y s - ν) (Icc 0 t)) : 0 ≤ queue ν u y t := by
  have hb : BddBelow (netIn ν u y '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_netIn ht hi)).bddBelow
  have h1 : sInf (netIn ν u y '' Icc 0 t) ≤ netIn ν u y t := csInf_le hb ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  unfold queue; linarith [min_le_right (0:ℝ) (sInf (netIn ν u y '' Icc 0 t))]

lemma measurable_burst (ν T : ℝ) : Measurable (burst ν T) := by
  unfold burst; exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ s, |f s| ≤ M)
    (p q : ℝ) : IntervalIntegrable f volume p q :=
  (Measure.integrableOn_of_bounded (M := M) isCompact_uIcc.measure_lt_top.ne hf.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hM s)).intervalIntegrable

lemma abs_burst_le (ν T s : ℝ) : |burst ν T s| ≤ |ν| + 1 := by
  unfold burst; split_ifs
  · exact abs_le.mpr ⟨by linarith [neg_abs_le ν], by linarith [le_abs_self ν]⟩
  · rw [abs_one]; linarith [abs_nonneg ν]

lemma integrableOn_burst (ν T a b : ℝ) : IntegrableOn (burst ν T) (Icc a b) := by
  have h := intervalIntegrable_of_bdd (measurable_burst ν T) _ (abs_burst_le ν T) a b
  rcases le_or_gt a b with hab | hab
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp h
  · rw [Icc_eq_empty_of_lt hab]; exact integrableOn_empty

lemma integrand_integrableOn {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) (t : ℝ) :
    IntegrableOn (fun s => burst ν T s - y s - ν) (Icc 0 t) :=
  ((integrableOn_burst ν T 0 t).sub (hF.int_detour.mono_set Icc_subset_Ici_self)).sub
    (integrableOn_const (s := Icc 0 t) (C := ν) (μ := volume) measure_Icc_lt_top.ne)

lemma queue_nonneg_burst {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ queue ν (burst ν T) y t :=
  queue_nonneg ht (integrand_integrableOn hF t)

lemma cost_nonneg {ν T : ℝ} {y : ℝ → ℝ} (hF : Feasible ν (burst ν T) y) : 0 ≤ cost ν (burst ν T) y :=
  add_nonneg (setIntegral_nonneg measurableSet_Ici fun _ ht => queue_nonneg_burst hF ht)
    (setIntegral_nonneg measurableSet_Ici fun t _ => hF.nonneg t)

/-! ### The offline witness -/

/-- Offline routing for the burst of length `T`: the excess goes to link 2 until `T - min T 1` and is
queued afterwards. -/
def wit (T t : ℝ) : ℝ := if t ≤ T - min T 1 then 1 else 0

/-- Net inflow of the witness, in closed form. -/
def witX (ν T t : ℝ) : ℝ := max 0 (min (t - (T - min T 1)) (min T 1)) - (ν - 1) * max 0 (t - T)

lemma measurable_wit (T : ℝ) : Measurable (wit T) := by
  unfold wit; exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma continuous_witX (ν T : ℝ) : Continuous (witX ν T) := by
  unfold witX
  exact (continuous_const.max ((continuous_id.sub continuous_const).min continuous_const)).sub
    (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))

lemma netIn_wit {ν T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    netIn ν (burst ν T) (wit T) t = witX ν T t := by
  set m := min T 1 with hm
  have hm0 : 0 ≤ m := le_min hT zero_le_one
  have hmT : m ≤ T := min_le_left _ _
  set a := T - m with ha
  have ha0 : 0 ≤ a := by linarith
  set f : ℝ → ℝ := fun s => burst ν T s - wit T s - ν with hf
  have hfi : ∀ p q, IntervalIntegrable f volume p q := by
    intro p q
    refine intervalIntegrable_of_bdd (((measurable_burst ν T).sub (measurable_wit T)).sub
      measurable_const) (2 * |ν| + 2) (fun s => ?_) p q
    show |burst ν T s - wit T s - ν| ≤ _
    simp only [burst, wit]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le ν, le_abs_self ν]
  have e1 : ∀ x, 0 ≤ x → x ≤ a → ∫ s in (0:ℝ)..x, f s = 0 := by
    intro x hx0 hxa
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hx0] at hs
    simp only [hf, burst, wit]
    split_ifs <;> (try push_neg at *) <;> first | ring1 | (exfalso; linarith [hs.1, hs.2])
  have e2 : ∀ x, a ≤ x → x ≤ T → ∫ s in a..x, f s = x - a := by
    intro x hax hxT
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) ?_]
    · simp
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hax] at hs
    simp only [hf, burst, wit]
    split_ifs <;> (try push_neg at *) <;> first | ring1 | (exfalso; linarith [hs.1, hs.2])
  have e3 : ∀ x, T ≤ x → ∫ s in T..x, f s = (x - T) * (1 - ν) := by
    intro x hTx
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 - ν)) ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le hTx] at hs
    simp only [hf, burst, wit]
    split_ifs <;> (try push_neg at *) <;> first | ring1 | (exfalso; linarith [hs.1, hs.2])
  show ∫ s in (0:ℝ)..t, f s = _
  simp only [witX, ← hm, ← ha]
  rcases le_or_gt t a with hta | hta
  · rw [e1 t ht hta, max_eq_left (le_trans (min_le_left (t - a) m) (by linarith) : min (t - a) m ≤ 0),
      max_eq_left (by linarith : t - T ≤ 0)]; ring
  rcases le_or_gt t T with htT | htT
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 a) (hfi a t), e1 a ha0 le_rfl,
      e2 t hta.le htT, min_eq_left (by linarith : t - a ≤ m), max_eq_right (by linarith : 0 ≤ t - a),
      max_eq_left (by linarith : t - T ≤ 0)]; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 T) (hfi T t),
      ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 a) (hfi a T), e1 a ha0 le_rfl,
      e2 T (by linarith) le_rfl, e3 t htT.le, min_eq_right (by linarith : m ≤ t - a),
      max_eq_right hm0, max_eq_right (by linarith : 0 ≤ t - T)]; rw [ha]; ring

lemma witX_zero {ν T : ℝ} (hT : 0 ≤ T) : witX ν T 0 = 0 := by
  have hm0 : 0 ≤ min T 1 := le_min hT zero_le_one
  have hmT : min T 1 ≤ T := min_le_left _ _
  unfold witX
  rw [max_eq_left (le_trans (min_le_left (0 - (T - min T 1)) (min T 1)) (by linarith) :
      min (0 - (T - min T 1)) (min T 1) ≤ 0), max_eq_left (by linarith : (0:ℝ) - T ≤ 0)]
  ring

lemma witX_nonneg_of_le {ν T s : ℝ} (hs : s ≤ T) : 0 ≤ witX ν T s := by
  unfold witX
  rw [max_eq_left (by linarith : s - T ≤ 0)]
  simp only [mul_zero, sub_zero]; exact le_max_left _ _

lemma witX_of_gt {ν T s : ℝ} (hT : 0 ≤ T) (hs : T < s) :
    witX ν T s = min T 1 - (ν - 1) * (s - T) := by
  have hm0 : 0 ≤ min T 1 := le_min hT zero_le_one
  unfold witX
  rw [min_eq_right (by linarith : min T 1 ≤ s - (T - min T 1)), max_eq_right hm0,
    max_eq_right (by linarith : 0 ≤ s - T)]

lemma queue_wit {ν T : ℝ} (hν : 1 ≤ ν) (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    queue ν (burst ν T) (wit T) t = max 0 (witX ν T t) := by
  have himg : netIn ν (burst ν T) (wit T) '' Icc 0 t = witX ν T '' Icc 0 t :=
    image_congr fun s hs => netIn_wit hT hs.1
  have hinf : sInf (witX ν T '' Icc 0 t) = min 0 (witX ν T t) := by
    apply IsLeast.csInf_eq
    constructor
    · rcases le_total 0 (witX ν T t) with h | h
      · rw [min_eq_left h]; exact ⟨0, ⟨le_rfl, ht⟩, witX_zero hT⟩
      · rw [min_eq_right h]; exact ⟨t, ⟨ht, le_rfl⟩, rfl⟩
    · rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      by_cases hsT : s ≤ T
      · exact le_trans (min_le_left _ _) (witX_nonneg_of_le hsT)
      · push_neg at hsT
        refine le_trans (min_le_right _ _) ?_
        rw [witX_of_gt hT hsT, witX_of_gt hT (by linarith)]
        nlinarith
  unfold queue
  rw [himg, hinf, netIn_wit hT ht]
  rcases le_total 0 (witX ν T t) with h | h
  · rw [min_eq_left h, max_eq_right h]; simp
  · rw [min_eq_right h, min_eq_right h, max_eq_left h]; ring

/-- Cost of the witness. -/
def witCost (ν T : ℝ) : ℝ :=
  (T - min T 1) + (min T 1) ^ 2 / 2 + (min T 1) ^ 2 / (2 * (ν - 1))

lemma wit_feasible_cost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) :
    Feasible ν (burst ν T) (wit T) ∧ cost ν (burst ν T) (wit T) = witCost ν T := by
  set m := min T 1 with hm
  have hm0 : 0 ≤ m := le_min hT zero_le_one
  have hmT : m ≤ T := min_le_left _ _
  set a := T - m with ha
  have ha0 : 0 ≤ a := by linarith
  have hν0 : 0 < ν - 1 := by linarith
  set E := T + m / (ν - 1) with hE
  have hTE : T ≤ E := by have := div_nonneg hm0 hν0.le; linarith
  set g : ℝ → ℝ := fun t => max 0 (witX ν T t) with hg
  have hgc : Continuous g := continuous_const.max (continuous_witX ν T)
  have hg0 : ∀ t, E < t → g t = 0 := by
    intro t ht
    have hTt : T < t := lt_of_le_of_lt hTE ht
    simp only [hg]
    rw [witX_of_gt hT hTt, ← hm]
    apply max_eq_left
    have h1 : m < (ν - 1) * (t - T) := by
      have : m / (ν - 1) < t - T := by linarith
      rwa [div_lt_iff₀ hν0, mul_comm] at this
    linarith
  have hqg : EqOn (queue ν (burst ν T) (wit T)) g (Ici 0) := fun t ht => queue_wit hν.le hT ht
  have hgint : IntegrableOn g (Ici 0) :=
    (hgc.integrableOn_Icc (a := 0) (b := E)).of_forall_sdiff_eq_zero measurableSet_Ici
      fun t ht => hg0 t (by
        rcases ht with ⟨ht0, ht1⟩
        by_contra h; push_neg at h; exact ht1 ⟨ht0, h⟩)
  have hwit1 : EqOn (wit T) (fun _ => 1) (Icc 0 a) := fun t ht => by
    simp only [wit]; split_ifs with h
    · rfl
    · exact absurd (by linarith [ht.2]) h
  have hwit0 : ∀ t, a < t → wit T t = 0 := fun t ht => by
    simp only [wit]; split_ifs with h
    · exfalso; linarith
    · rfl
  have hwint : IntegrableOn (wit T) (Ici 0) :=
    ((integrableOn_const (s := Icc 0 a) (C := (1:ℝ)) (μ := volume) measure_Icc_lt_top.ne).congr_fun hwit1.symm measurableSet_Icc).of_forall_sdiff_eq_zero
      measurableSet_Ici fun t ht => hwit0 t (by
        rcases ht with ⟨ht0, ht1⟩
        by_contra h; push_neg at h; exact ht1 ⟨ht0, h⟩)
  refine ⟨⟨measurable_wit T, fun t => by unfold wit; split_ifs <;> norm_num, fun t => ?_,
    hgint.congr_fun hqg.symm measurableSet_Ici, hwint⟩, ?_⟩
  · unfold wit burst; split_ifs <;> linarith
  -- the two integrals
  have hQ : ∫ t in Ici 0, queue ν (burst ν T) (wit T) t = m ^ 2 / 2 + m ^ 2 / (2 * (ν - 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ici hqg]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := g) measurableSet_Ici
      (Icc_subset_Ici_self : Icc (0:ℝ) E ⊆ Ici 0) (fun t ht => hg0 t (by
        rcases ht with ⟨ht0, ht1⟩
        by_contra h; push_neg at h; exact ht1 ⟨ht0, h⟩))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ E)]
    have hii : ∀ p q, IntervalIntegrable g volume p q := fun p q => hgc.intervalIntegrable p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 T) (hii T E),
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a T)]
    have hne : ν - 1 ≠ 0 := hν0.ne'
    have i1 : ∫ t in (0:ℝ)..a, g t = 0 := by
      have hc : ∫ t in (0:ℝ)..a, g t = ∫ _t in (0:ℝ)..a, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le ha0] at ht
        simp only [hg, witX, ← hm, ← ha]
        rw [max_eq_left (le_trans (min_le_left (t - a) m) (by linarith [ht.2]) : min (t - a) m ≤ 0),
          max_eq_left (by linarith [ht.2] : t - T ≤ 0)]; simp
      rw [hc]; simp
    have i2 : ∫ t in a..T, g t = m ^ 2 / 2 := by
      have hc : ∫ t in a..T, g t = ∫ t in a..T, (t - a) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith : a ≤ T)] at ht
        simp only [hg, witX, ← hm, ← ha]
        rw [min_eq_left (by linarith [ht.2] : t - a ≤ m), max_eq_right (by linarith [ht.1] : 0 ≤ t - a),
          max_eq_left (by linarith [ht.2] : t - T ≤ 0)]
        simp only [mul_zero, sub_zero]; exact max_eq_right (by linarith [ht.1])
      rw [hc, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul, ha]; ring
    have i3 : ∫ t in T..E, g t = m ^ 2 / (2 * (ν - 1)) := by
      have hc : ∫ t in T..E, g t = ∫ t in T..E, (m - (ν - 1) * (t - T)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hTE] at ht
        have hw : witX ν T t = m - (ν - 1) * (t - T) := by
          rcases eq_or_lt_of_le ht.1 with h | h
          · rw [← h]; simp only [witX, ← hm, ← ha]
            rw [min_eq_right (by linarith : m ≤ T - a), max_eq_right hm0,
              max_eq_left (le_of_eq (sub_self T))]; ring
          · exact witX_of_gt hT h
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
    rw [i1, i2, i3]; ring
  have hY : ∫ t in Ici 0, wit T t = a := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := wit T) measurableSet_Ici
      (Icc_subset_Ici_self : Icc (0:ℝ) a ⊆ Ici 0) (fun t ht => hwit0 t (by
        rcases ht with ⟨ht0, ht1⟩
        by_contra h; push_neg at h; exact ht1 ⟨ht0, h⟩))]
    rw [setIntegral_congr_fun measurableSet_Icc hwit1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha0]
    simp
  unfold cost witCost
  rw [hQ, hY, ← hm]; ring

lemma opt_le_witCost {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) : opt ν (burst ν T) ≤ witCost ν T := by
  obtain ⟨hF, hc⟩ := wit_feasible_cost hν hT
  rw [← hc]
  exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact cost_nonneg hy⟩ ⟨wit T, hF, rfl⟩

lemma opt_nonneg {ν T : ℝ} (hν : 1 < ν) (hT : 0 ≤ T) : 0 ≤ opt ν (burst ν T) :=
  le_csInf ⟨_, wit T, (wit_feasible_cost hν hT).1, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact cost_nonneg hy)

/-! ### The path of an online rule on the burst that never ends -/

/-- Rate on link 2 of the rule `r` on the burst that never ends, set to zero up to time 0. -/
def pathZ (ν : ℝ) (r : (ℝ → ℝ) → ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then r (burstInf ν) s else 0

/-- Flow on link 2 up to time `t` of the rule `r` on the burst that never ends. -/
def pathY (ν : ℝ) (r : (ℝ → ℝ) → ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, pathZ ν r s

/-- The rate of an online rule on the burst that never ends lies in `[0, ν + 1]`, and its cost on the burst
of length `T` is at least `∫₀ᵀ (t - Y t) dt + Y T`. -/
lemma path_props {ν : ℝ} (hν : 1 < ν) {r : (ℝ → ℝ) → ℝ → ℝ} (hcausal : Causal r)
    (hF : ∀ T, 0 ≤ T → Feasible ν (burst ν T) (r (burst ν T))) :
    (∀ s, 0 ≤ pathZ ν r s) ∧ (∀ s, pathZ ν r s ≤ ν + 1) ∧
    (∀ p q, IntervalIntegrable (pathZ ν r) volume p q) ∧
    ∀ T, 0 ≤ T → (∫ t in (0:ℝ)..T, (t - pathY ν r t)) + pathY ν r T ≤ cost ν (burst ν T) (r (burst ν T)) := by
  have hagree : ∀ T, 0 ≤ T → ∀ s ≤ T, r (burst ν T) s = r (burstInf ν) s := by
    intro T _ s hs
    exact hcausal _ _ T (fun q hq => by simp [burst, burstInf, hq]) s hs
  set z := pathZ ν r with hz
  have hz_eq : ∀ T, 0 ≤ T → EqOn z (r (burst ν T)) (Ioc 0 T) := by
    intro T hT s hs
    simp only [hz, pathZ, if_pos hs.1]; exact (hagree T hT s hs.2).symm
  have hz_nonneg : ∀ s, 0 ≤ z s := by
    intro s; simp only [hz, pathZ]; split_ifs with h
    · rw [← hagree s h.le s le_rfl]; exact (hF s h.le).nonneg s
    · exact le_rfl
  have hz_le : ∀ s, z s ≤ ν + 1 := by
    intro s; simp only [hz, pathZ]; split_ifs with h
    · rw [← hagree s h.le s le_rfl]
      have := (hF s h.le).le_inflow s
      simp only [burst, if_pos le_rfl] at this; exact this
    · linarith
  have hzi0 : ∀ q, IntervalIntegrable z volume 0 q := by
    intro q
    rcases le_total 0 q with hq | hq
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      exact (((hF q hq).int_detour).mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).congr_fun
        (hz_eq q hq).symm measurableSet_Ioc
    · refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      exact (integrableOn_zero).congr_fun (fun s hs => by
        simp only [hz, pathZ, if_neg (not_lt.mpr hs.2)]) measurableSet_Ioc
  have hzi : ∀ p q, IntervalIntegrable z volume p q := fun p q => (hzi0 p).symm.trans (hzi0 q)
  refine ⟨hz_nonneg, hz_le, hzi, fun T hT => ?_⟩
  set Y : ℝ → ℝ := pathY ν r with hY
  have hYc : Continuous Y := intervalIntegral.continuous_primitive hzi 0
  have hXc : Continuous fun t => t - Y t := continuous_id'.sub hYc
  have hF' := hF T hT
  set yT := r (burst ν T)
  have hQnn : ∀ t ∈ Ici (0:ℝ), 0 ≤ queue ν (burst ν T) yT t := fun t ht => queue_nonneg_burst hF' ht
  have h1 : ∫ t in Icc 0 T, queue ν (burst ν T) yT t ≤ ∫ t in Ici 0, queue ν (burst ν T) yT t :=
    setIntegral_mono_set hF'.int_queue ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hQnn))
      (ae_of_all _ fun x hx => Icc_subset_Ici_self hx)
  have h2 : ∫ t in Icc 0 T, yT t ≤ ∫ t in Ici 0, yT t :=
    setIntegral_mono_set hF'.int_detour (ae_of_all _ fun t => hF'.nonneg t)
      (ae_of_all _ fun x hx => Icc_subset_Ici_self hx)
  have h3 : ∫ t in Icc 0 T, yT t = Y T := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    show ∫ x in (0:ℝ)..T, yT x = ∫ s in (0:ℝ)..T, z s
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le hT] at hs; exact (hz_eq T hT hs).symm
  have hXq : ∀ t ∈ Icc (0:ℝ) T, t - Y t ≤ queue ν (burst ν T) yT t := by
    intro t ht
    refine le_trans (le_of_eq ?_) (netIn_le_queue ν _ _ t)
    unfold netIn
    rw [intervalIntegral.integral_congr_ae (g := fun s => 1 - z s) (ae_of_all _ fun s hs => ?_)]
    · show t - Y t = ∫ s in (0:ℝ)..t, (1 - z s)
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hzi 0 t)]; simp [hY, pathY, hz]
    · rw [uIoc_of_le ht.1] at hs
      have hsT : s ≤ T := hs.2.trans ht.2
      simp only [burst, if_pos hsT]
      rw [show yT s = z s from (hz_eq T hT ⟨hs.1, hsT⟩).symm]; ring
  have h4 : ∫ t in (0:ℝ)..T, (t - Y t) ≤ ∫ t in Icc 0 T, queue ν (burst ν T) yT t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact intervalIntegral.integral_mono_on hT (hXc.intervalIntegrable _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (hF'.int_queue.mono_set Icc_subset_Ici_self)) hXq
  unfold cost
  rw [← h3]; linarith

/-- Core of Theorem 1: a continuous nondecreasing path `Y ≥ 0` with
`∫₀ᵀ (t - Y t) dt + Y T ≤ c · opt` on every burst forces `c ≥ (1 - 1/ν) e/(e - 1)`. -/
theorem lower_core {ν c : ℝ} (hν : 1 < ν) (Y : ℝ → ℝ) (hYc : Continuous Y)
    (hY_nonneg : ∀ t, 0 ≤ t → 0 ≤ Y t) (hY_mono : ∀ t T, 0 ≤ t → t ≤ T → Y t ≤ Y T)
    (hineq : ∀ T, 0 ≤ T → (∫ t in (0:ℝ)..T, (t - Y t)) + Y T ≤ c * opt ν (burst ν T)) :
    (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c := by
  have hν0 : 0 < ν - 1 := by linarith
  set X : ℝ → ℝ := fun t => t - Y t with hX
  have hXc : Continuous X := continuous_id'.sub hYc
  set G : ℝ → ℝ := fun T => ∫ t in (0:ℝ)..T, X t with hG
  have hGd : ∀ T, HasDerivAt G (X T) T := fun T => (hXc.integral_hasStrictDerivAt 0 T).hasDerivAt
  have hG0 : G 0 = 0 := by simp [hG]
  have hG_le : ∀ T, 0 ≤ T → G T ≤ T ^ 2 / 2 := by
    intro T hT
    have h1 : G T ≤ ∫ t in (0:ℝ)..T, t :=
      intervalIntegral.integral_mono_on hT (hXc.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _) fun t ht => by
          simp only [hX]; linarith [hY_nonneg t ht.1]
    rw [integral_id] at h1; norm_num at h1; linarith
  have halg : ∀ T, 0 ≤ T → G T + T - X T ≤ c * opt ν (burst ν T) := by
    intro T hT
    have h := hineq T hT
    have : G T + T - X T = (∫ t in (0:ℝ)..T, (t - Y t)) + Y T := by simp only [hG, hX]; ring
    rw [this]; exact h
  have hG1 : G 1 + 1 - X 1 ≥ 1 / 2 := by
    have h4 : G 1 = 1 / 2 - ∫ t in (0:ℝ)..1, Y t := by
      simp only [hG, hX]
      rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        (hYc.intervalIntegrable _ _), integral_id]; ring
    have h5 : ∫ t in (0:ℝ)..1, Y t ≤ ∫ _t in (0:ℝ)..1, Y 1 :=
      intervalIntegral.integral_mono_on zero_le_one (hYc.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => hY_mono t 1 ht.1 ht.2
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h5
    have h6 : G 1 + 1 - X 1 = G 1 + Y 1 := by simp only [hX]; ring
    linarith
  have hc0 : 0 ≤ c := by
    by_contra hneg; push_neg at hneg
    have h1 := halg 1 zero_le_one
    have h3 : c * opt ν (burst ν 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (opt_nonneg hν zero_le_one)
    linarith
  have hupper : ∀ T, 0 ≤ T → G T + T - X T ≤ c * witCost ν T := fun T hT =>
    le_trans (halg T hT) (mul_le_mul_of_nonneg_left (opt_le_witCost hν hT) hc0)
  have hne : ν - 1 ≠ 0 := hν0.ne'
  have hνne : ν ≠ 0 := by linarith
  set c' := c * ν / (ν - 1) with hc'
  have hc'0 : 0 ≤ c' := div_nonneg (mul_nonneg hc0 (by linarith)) hν0.le
  have hhead : ∀ T ∈ Icc (0:ℝ) 1, G T + T - c' * T ^ 2 / 2 ≤ X T := by
    intro T hT
    have h := hupper T hT.1
    have hm : min T 1 = T := min_eq_left hT.2
    have hw : c * witCost ν T = c' * T ^ 2 / 2 := by
      unfold witCost; rw [hm, hc']; field_simp; ring
    linarith
  have htail : ∀ T, 1 ≤ T → G T - ((c' - 1) * T - c' / 2) ≤ X T := by
    intro T hT
    have h := hupper T (by linarith)
    have hm : min T 1 = 1 := min_eq_right hT
    have hw : c * witCost ν T ≤ c' * (T - 1 / 2) := by
      unfold witCost; rw [hm, hc']
      have : c * (T - 1 + 1 ^ 2 / 2 + 1 ^ 2 / (2 * (ν - 1))) + c * (T - 1) / (ν - 1)
          = c * ν / (ν - 1) * (T - 1 / 2) := by field_simp; ring
      have h2 : 0 ≤ c * (T - 1) / (ν - 1) := div_nonneg (mul_nonneg hc0 (by linarith)) hν0.le
      linarith
    linarith
  have h1 := head_bound c' G X hG0 hGd hhead
  have h2 := tail_forces c' hc'0 G (fun T hT => hG_le T (by linarith))
    (fun T hT => tail_growth c' G X hGd htail T hT)
  have h3 := ratio_ge c' (by linarith)
  have hfac : (1 - 1 / ν) * c' = c := by rw [hc']; field_simp
  calc (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ (1 - 1 / ν) * c' :=
        mul_le_mul_of_nonneg_left h3 (by
          have : 1 / ν ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith)
    _ = c := hfac

/-- Theorem 1 (lower bound): every online rule with competitive ratio `c` on the bursts has
`c ≥ (1 - ρ) e/(e - 1)`, where `ρ = 1/ν`. -/
theorem lower_bound {ν : ℝ} (hν : 1 < ν) (rule : (ℝ → ℝ) → ℝ → ℝ) (hcausal : Causal rule) (c : ℝ)
    (hc : CompetitiveOnBursts ν c rule) : (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c := by
  obtain ⟨hz0, -, hzi, halg⟩ := path_props hν hcausal fun T hT => (hc T hT).1
  refine lower_core hν (pathY ν rule) (intervalIntegral.continuous_primitive hzi 0)
    (fun t ht => intervalIntegral.integral_nonneg ht fun s _ => hz0 s) (fun t T _ htT => ?_)
    (fun T hT => le_trans (halg T hT) (hc T hT).2)
  have := intervalIntegral.integral_add_adjacent_intervals (hzi 0 t) (hzi t T)
  have h2 : 0 ≤ ∫ s in t..T, pathZ ν rule s := intervalIntegral.integral_nonneg htT fun s _ => hz0 s
  simp only [pathY]; linarith

end

end OnlineDso
