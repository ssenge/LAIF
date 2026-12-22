import NcConv.Scalar
import NcConv.Ema
import NcConv.Sym

/-!
# The moving-average flow with scalar input: global convergence

The flow is `a' = -(Bᵀ R + λ a)`, `B' = -(R aᵀ + λ B)`, `c' = κ (a - c)` with `R = ρ B a - τ c`,
`ρ, λ, κ > 0` and `τ ≠ 0`, on `[0, ∞)`.

* `ema_bounded`: every solution is bounded.
* `ema_converges`: every solution converges to an equilibrium: the origin, or
  `(r e, sgn τ · r e eᵀ, r e)` with `|e| = 1` and `ρ r² - |τ| r + λ = 0`.
* `ema_converges_balanced`: the same for a balanced start `Bᵀ B = a aᵀ` with `c` parallel to `a`.
* `ema_planar`: every solution of `r' = r (τ p - ρ r² - λ)`, `p' = κ (r - p)` with `r, p > 0` converges to
  `(0, 0)` or to `(z, z)` with `ρ z² - τ z + λ = 0`.
* `ema_exists`: from every start there is a solution on `[0, ∞)`.
* `prop5`: for the stop-gradient flow with `Σ = ρ I`, `Σyx = τ I`, at a balanced state of full column rank the
  derivative of `tr (B (A Aᵀ)^{+1/2})` is `τ` times an explicit sum of nonnegative terms.

Away from the origin the direction of `a` converges, the cosine `u` tends to `1` exponentially, and
`V = ρ r³/3 + λ r + τ p²/2 - τ r p` decreases up to an exponentially small error, with dissipation
`r (τ p - ρ r² - λ)² + τ κ (p - r)²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Filter Topology Set

namespace NcConv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Scalar tools -/

/-- A box `f < F`, `g < G` is forward invariant if each coordinate decreases strictly on its face. -/
lemma box_trap {f g f' g' : ℝ → ℝ} {F G t0 T : ℝ}
    (hf : ∀ t ∈ Icc t0 T, ∀ s ∈ Icc t0 t, HasDerivWithinAt f (f' s) (Icc t0 t) s)
    (hg : ∀ t ∈ Icc t0 T, ∀ s ∈ Icc t0 t, HasDerivWithinAt g (g' s) (Icc t0 t) s)
    (h0 : f t0 < F) (h1 : g t0 < G)
    (ef : ∀ t ∈ Icc t0 T, f t = F → g t ≤ G → f' t < 0)
    (eg : ∀ t ∈ Icc t0 T, g t = G → f t < F → g' t < 0) :
    ∀ t ∈ Icc t0 T, f t < F ∧ g t < G := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t2, ht2, hbad⟩ := hcon
  have hfc : ContinuousOn f (Icc t0 T) := fun s hs =>
    (hf T ⟨hs.1.trans hs.2, le_rfl⟩ s hs).continuousWithinAt
  have hgc : ContinuousOn g (Icc t0 T) := fun s hs =>
    (hg T ⟨hs.1.trans hs.2, le_rfl⟩ s hs).continuousWithinAt
  set S := (Icc t0 T ∩ f ⁻¹' Ici F) ∪ (Icc t0 T ∩ g ⁻¹' Ici G) with hS
  have hScl : IsClosed S := (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
    (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hScl
    (union_subset inter_subset_left inter_subset_left)
  have h2 : t2 ∈ S := by
    by_cases h : F ≤ f t2
    · exact Or.inl ⟨ht2, h⟩
    · exact Or.inr ⟨ht2, hbad (not_le.1 h)⟩
  obtain ⟨t1, ht1, hmin⟩ := hScpt.exists_isLeast ⟨t2, h2⟩
  have ht1I : t1 ∈ Icc t0 T := by rcases ht1 with h | h <;> exact h.1
  have ht01 : t0 < t1 := by
    refine lt_of_le_of_ne ht1I.1 fun he => ?_
    rcases ht1 with h | h
    · have : F ≤ f t1 := h.2
      rw [← he] at this; linarith
    · have : G ≤ g t1 := h.2
      rw [← he] at this; linarith
  have below : ∀ s ∈ Ico t0 t1, f s < F ∧ g s < G := by
    intro s hs
    have hsI : s ∈ Icc t0 T := ⟨hs.1, hs.2.le.trans ht1I.2⟩
    constructor
    · refine lt_of_not_ge fun hge => ?_
      exact absurd (hmin (Or.inl ⟨hsI, hge⟩)) (not_le.2 hs.2)
    · refine lt_of_not_ge fun hge => ?_
      exact absurd (hmin (Or.inr ⟨hsI, hge⟩)) (not_le.2 hs.2)
  have hne : (𝓝[Ico t0 t1] t1).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ico ht01.ne]; exact ⟨ht01.le, le_rfl⟩
  have le_at : ∀ {h : ℝ → ℝ} {H : ℝ}, ContinuousOn h (Icc t0 T) → (∀ s ∈ Ico t0 t1, h s < H) → h t1 ≤ H := by
    intro h H hc hb
    have : Tendsto h (𝓝[Ico t0 t1] t1) (𝓝 (h t1)) :=
      ((hc t1 ht1I).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht1I.2⟩))
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs => (hb s hs).le)
  have hfle := le_at hfc fun s hs => (below s hs).1
  have hgle := le_at hgc fun s hs => (below s hs).2
  have drop : ∀ {h h' : ℝ → ℝ} {H : ℝ}, HasDerivWithinAt h (h' t1) (Icc t0 t1) t1 → h t1 = H →
      (∀ s ∈ Ico t0 t1, h s < H) → h' t1 < 0 → False := by
    intro h h' H hd he hb hneg
    have hd' : HasDerivWithinAt h (h' t1) (Ico t0 t1) t1 := hd.mono Ico_subset_Icc_self
    have hs := hasDerivWithinAt_iff_tendsto_slope.1 hd'
    rw [diff_singleton_eq_self (by simp)] at hs
    have : 0 ≤ h' t1 := by
      refine ge_of_tendsto hs (eventually_nhdsWithin_of_forall fun s hs => ?_)
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by rw [he]; linarith [hb s hs]) (by linarith [hs.2])
    linarith
  have hmem : t1 ∈ Icc t0 t1 := ⟨ht01.le, le_rfl⟩
  rcases ht1 with h | h
  · have he : f t1 = F := le_antisymm hfle h.2
    exact drop (hf t1 ht1I t1 hmem) he (fun s hs => (below s hs).1) (ef t1 ht1I he hgle)
  · have he : g t1 = G := le_antisymm hgle h.2
    rcases hfle.lt_or_eq with hlt | heq
    · exact drop (hg t1 ht1I t1 hmem) he (fun s hs => (below s hs).2) (eg t1 ht1I he hlt)
    · exact drop (hf t1 ht1I t1 hmem) heq (fun s hs => (below s hs).1) (ef t1 ht1I heq he.le)

/-- `f` is eventually exponentially small. -/
def ES (f : ℝ → ℝ) : Prop := ∃ mu K : ℝ, 0 < mu ∧ ∀ᶠ t in atTop, |f t| ≤ K * Real.exp (-(mu * t))

/-- `f` is eventually bounded. -/
def EB (f : ℝ → ℝ) : Prop := ∃ K : ℝ, ∀ᶠ t in atTop, |f t| ≤ K

lemma ES.tendsto {f : ℝ → ℝ} (h : ES f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨mu, K, hmu, h⟩ := h
  refine squeeze_zero_norm' h ?_
  simpa using (tendsto_expneg hmu).const_mul K

lemma ES.of_le {f g : ℝ → ℝ} (h : ES g) (hle : ∀ᶠ t in atTop, |f t| ≤ |g t|) : ES f := by
  obtain ⟨mu, K, hmu, h⟩ := h
  exact ⟨mu, K, hmu, by filter_upwards [h, hle] with t h1 h2 using h2.trans h1⟩

lemma ES.add {f g : ℝ → ℝ} (hf : ES f) (hg : ES g) : ES (fun t => f t + g t) := by
  obtain ⟨m1, K1, h1, hf⟩ := hf
  obtain ⟨m2, K2, h2, hg⟩ := hg
  refine ⟨min m1 m2, |K1| + |K2|, lt_min h1 h2, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop 0] with t a b ht
  have key : ∀ (m K : ℝ), min m1 m2 ≤ m → K * Real.exp (-(m * t)) ≤ |K| * Real.exp (-(min m1 m2 * t)) := by
    intro m K hm
    exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hm ht)))
      (Real.exp_pos _).le (abs_nonneg _)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (a.trans (key _ _ (min_le_left _ _)))
    (b.trans (key _ _ (min_le_right _ _))))

lemma ES.mul_EB {f g : ℝ → ℝ} (hf : ES f) (hg : EB g) : ES (fun t => f t * g t) := by
  obtain ⟨m, K, hm, hf⟩ := hf
  obtain ⟨L, hg⟩ := hg
  refine ⟨m, K * L, hm, ?_⟩
  filter_upwards [hf, hg] with t a b
  rw [abs_mul, mul_right_comm]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

lemma EB.mul_ES {f g : ℝ → ℝ} (hg : EB g) (hf : ES f) : ES (fun t => g t * f t) := by
  simpa only [mul_comm] using hf.mul_EB hg

lemma ES.neg {f : ℝ → ℝ} (hf : ES f) : ES (fun t => -f t) := hf.of_le (by simp)

lemma ES.sub {f g : ℝ → ℝ} (hf : ES f) (hg : ES g) : ES (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma ES.eb {f : ℝ → ℝ} (h : ES f) : EB f := by
  refine ⟨1, ?_⟩
  filter_upwards [(h.tendsto.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with t ht
  exact ht.le

lemma EB.const (c : ℝ) : EB (fun _ => c) := ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩

lemma EB.add {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB (fun t => f t + g t) := by
  obtain ⟨K, hf⟩ := hf
  obtain ⟨L, hg⟩ := hg
  exact ⟨K + L, by filter_upwards [hf, hg] with t a b using (abs_add_le _ _).trans (add_le_add a b)⟩

lemma EB.mul {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB (fun t => f t * g t) := by
  obtain ⟨K, hf⟩ := hf
  obtain ⟨L, hg⟩ := hg
  refine ⟨K * L, ?_⟩
  filter_upwards [hf, hg] with t a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

lemma EB.neg {f : ℝ → ℝ} (hf : EB f) : EB (fun t => -f t) := by
  simpa only [EB, abs_neg] using hf

lemma EB.sub {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma EB.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, EB (f i)) :
    EB (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using EB.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ES.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, ES (f i)) :
    ES (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, 0, one_pos, by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ES.sqrt {f : ℝ → ℝ} (h : ES f) : ES (fun t => Real.sqrt (f t)) := by
  obtain ⟨m, K, hm, h⟩ := h
  refine ⟨m / 2, Real.sqrt |K|, by positivity, ?_⟩
  filter_upwards [h] with t ht
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : f t ≤ |K| * Real.exp (-(m * t)) :=
    (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le))
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
  congr 2; ring

/-- A quantity with `z' ≤ -α z + e`, `e` exponentially small and `z ≥ 0`, is exponentially small. -/
lemma ES.of_decay {z z' e : ℝ → ℝ} {al : ℝ} (hal : 0 < al) (he : ES e)
    (hd : ∀ᶠ t in atTop, HasDerivAt z (z' t) t) (hz : ∀ᶠ t in atTop, 0 ≤ z t)
    (hle : ∀ᶠ t in atTop, z' t ≤ -al * z t + e t) : ES z := by
  obtain ⟨m, K, hm, he⟩ := he
  set g := min al (m / 2) with hg
  have hg0 : 0 < g := lt_min hal (by positivity)
  have hmg : 0 < m - g := by have := min_le_right al (m / 2); linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((hd.and hz).and (hle.and he)).and (eventually_ge_atTop (0:ℝ)))
  set K' := |K| / (m - g) with hK'
  have hK0 : 0 ≤ K' := div_nonneg (abs_nonneg _) hmg.le
  set h := fun t => z t * Real.exp (g * t) + K' * Real.exp (-((m - g) * t)) with hh
  have hhd : ∀ t, T ≤ t → HasDerivAt h
      (z' t * Real.exp (g * t) + z t * (Real.exp (g * t) * g) - |K| * Real.exp (-((m - g) * t))) t := by
    intro t ht
    have e1 : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
      simpa using ((hasDerivAt_id t).const_mul g).exp
    have e2 : HasDerivAt (fun s => Real.exp (-((m - g) * s)))
        (Real.exp (-((m - g) * t)) * -(m - g)) t := by
      simpa using (((hasDerivAt_id t).const_mul (m - g)).neg).exp
    refine (((hT t ht).1.1.1.fun_mul e1).fun_add (e2.const_mul K')).congr_deriv ?_
    have : K' * (m - g) = |K| := by rw [hK']; field_simp
    rw [← this]; ring
  have anti : ∀ t, T ≤ t → h t ≤ h T := by
    intro t ht
    have : AntitoneOn h (Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T)
        (fun s hs => (hhd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ici] at hs; exact (hhd s hs.le).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        rw [(hhd s hs.le).deriv]
        have h1 := (hT s hs.le).1.2.1
        have h2 := (hT s hs.le).1.2.2
        have h3 := (hT s hs.le).1.1.2
        have hga : g ≤ al := min_le_left _ _
        have h4 : z' s + z s * g ≤ |K| * Real.exp (-(m * s)) := by
          have : e s ≤ |K| * Real.exp (-(m * s)) :=
            (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le))
          nlinarith [mul_le_mul_of_nonneg_left hga h3]
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (g * s)).le
        rw [mul_assoc, ← Real.exp_add] at h5
        have : -(m * s) + g * s = -((m - g) * s) := by ring
        rw [this] at h5
        nlinarith [h5]
    exact this (mem_Ici.2 le_rfl) ht ht
  refine ⟨g, |h T|, hg0, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have h1 := (hT t ht).1.1.2
  have h2 : z t * Real.exp (g * t) ≤ |h T| := by
    have a := anti t ht
    have b : 0 ≤ K' * Real.exp (-((m - g) * t)) := mul_nonneg hK0 (Real.exp_pos _).le
    have c : h t = z t * Real.exp (g * t) + K' * Real.exp (-((m - g) * t)) := rfl
    linarith [le_abs_self (h T)]
  rw [abs_of_nonneg h1, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h2

/-- A bounded function with exponentially small derivative converges. -/
lemma tendsto_of_ES {f f' : ℝ → ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hf : EB f) (he : ES f') :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨M, hf⟩ := hf
  obtain ⟨m, K, hm, he⟩ := he
  refine tendsto_of_deriv_ge (K := |K|) (M := M) hm (abs_nonneg _) hd
    (by filter_upwards [hf] with t h using (le_abs_self _).trans h) ?_
  filter_upwards [he] with t h
  have := h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
  exact (abs_le.1 this).1

/-- If `f' ≥ d > 0` whenever `f ≤ z`, and `f` is bounded, then `f ≥ z` eventually. -/
lemma eventually_ge_of {f f' : ℝ → ℝ} {z d : ℝ} (hd0 : 0 < d) (hf : EB f)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (h : ∀ᶠ t in atTop, f t ≤ z → d ≤ f' t) :
    ∀ᶠ t in atTop, z ≤ f t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and h)
  by_cases hc : ∃ t0, T ≤ t0 ∧ z ≤ f t0
  · obtain ⟨t0, ht0, hx⟩ := hc
    filter_upwards [eventually_ge_atTop t0] with t ht
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -f s)
      (f' := fun s => -f' s) (a := t0) (b := t)
      (fun s hs => (hT s (ht0.trans hs.1)).1.neg.continuousAt.continuousWithinAt)
      (fun s hs => (hT s (ht0.trans hs.1)).1.neg.hasDerivWithinAt)
      (B := fun _ => -z) (B' := fun _ => 0) (neg_le_neg hx) (fun s => hasDerivAt_const s _)
      (fun s hs heq => by
        have hxs : f s = z := neg_injective heq
        have := (hT s (ht0.trans hs.1)).2 hxs.le
        linarith) (right_mem_Icc.2 ht)
    exact neg_le_neg_iff.1 this
  · exfalso
    obtain ⟨M, hM⟩ := hf
    refine no_drift hd hM hd0 ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hT t ht).2 (le_of_not_ge fun hz => hc ⟨t, ht, hz⟩)

/-- A convergent energy with `V' ≤ -W + e`, `e → 0`, and `W ≥ 0` eventually Lipschitz forces `W → 0`. -/
lemma tendsto_zero_of_energy {V V' W e : ℝ → ℝ} {L K : ℝ} (hV : Tendsto V atTop (𝓝 L))
    (hd : ∀ᶠ t in atTop, HasDerivAt V (V' t) t) (hle : ∀ᶠ t in atTop, V' t ≤ -W t + e t)
    (he : Tendsto e atTop (𝓝 0)) (hW : ∀ᶠ t in atTop, 0 ≤ W t) (hK : 0 < K)
    (hlip : ∃ T, ∀ s t, T ≤ s → T ≤ t → |W s - W t| ≤ K * |s - t|) : Tendsto W atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨T0, hlip⟩ := hlip
  set del := eps / (2 * K) with hdel
  have hdel0 : 0 < del := by positivity
  set c := eps * del / 8 with hc
  have hc0 : 0 < c := by positivity
  have hVc := (Metric.tendsto_atTop.1 hV) (c / 2) (by positivity)
  obtain ⟨T1, hT1⟩ := hVc
  have he' : ∀ᶠ t in atTop, e t < eps / 4 := he.eventually (gt_mem_nhds (by positivity))
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (((hd.and hle).and (he'.and hW)))
  refine ⟨max T0 (max T1 T2), fun t ht => ?_⟩
  have h0 : T0 ≤ t := (le_max_left _ _).trans ht
  have h1 : T1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h2 : T2 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hT2 t h2).2.2]
  by_contra hcon
  push Not at hcon
  have hint : ∀ s ∈ Icc t (t + del), V' s ≤ -(eps / 4) := by
    intro s hs
    have a := hlip s t (h0.trans hs.1) h0
    have b : |s - t| ≤ del := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    have c' : K * del = eps / 2 := by rw [hdel]; field_simp
    have d := (abs_le.1 (a.trans (mul_le_mul_of_nonneg_left b hK.le))).1
    have f := (hT2 s (h2.trans hs.1)).1.2
    have g := (hT2 s (h2.trans hs.1)).2.1
    linarith
  have hmv : V (t + del) - V t ≤ -(eps / 4) * (t + del - t) := by
    refine (convex_Icc t (t + del)).image_sub_le_mul_sub_of_deriv_le
      (fun s hs => (hT2 s (h2.trans hs.1)).1.1.continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_) t (left_mem_Icc.2 (by linarith)) (t + del)
      (right_mem_Icc.2 (by linarith)) (by linarith)
    · rw [interior_Icc] at hs
      exact (hT2 s (h2.trans hs.1.le)).1.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hT2 s (h2.trans hs.1.le)).1.1.deriv]; exact hint s ⟨hs.1.le, hs.2.le⟩
  have a := hT1 t h1
  have b := hT1 (t + del) (by linarith)
  rw [Real.dist_eq] at a b
  have a' := abs_lt.1 a
  have b' := abs_lt.1 b
  have : -(eps / 4) * (t + del - t) = -(2 * c) := by rw [hc]; ring
  linarith [a'.1, a'.2, b'.1, b'.2]

/-- A continuous function along which a quadratic with positive leading coefficient tends to `0`
converges to a root. -/
lemma tendsto_root {x : ℝ → ℝ} {rho tau lam : ℝ} (hrho : 0 < rho) (hc : ∀ᶠ t in atTop, ContinuousAt x t)
    (h : Tendsto (fun t => rho * x t ^ 2 - tau * x t + lam) atTop (𝓝 0)) :
    ∃ z, rho * z ^ 2 - tau * z + lam = 0 ∧ Tendsto x atTop (𝓝 z) := by
  set m := tau / (2 * rho) with hm
  set De := (tau ^ 2 - 4 * rho * lam) / (4 * rho ^ 2) with hDe
  have hsq : ∀ y, rho * y ^ 2 - tau * y + lam = rho * ((y - m) ^ 2 - De) := by
    intro y; rw [hm, hDe]; field_simp; ring
  have h2 : Tendsto (fun t => (x t - m) ^ 2) atTop (𝓝 De) := by
    have := (h.const_mul rho⁻¹).add_const De
    rw [mul_zero, zero_add] at this
    refine this.congr fun t => ?_
    rw [hsq, inv_mul_cancel_left₀ hrho.ne']; ring
  have hD0 : 0 ≤ De := ge_of_tendsto' h2 fun t => sq_nonneg _
  have habs : Tendsto (fun t => |x t - m|) atTop (𝓝 (Real.sqrt De)) := by
    simpa only [Real.sqrt_sq_eq_abs] using h2.sqrt
  set d := Real.sqrt De with hd
  have hd2 : d ^ 2 = De := Real.sq_sqrt hD0
  have root : ∀ z, (z - m) ^ 2 = d ^ 2 → rho * z ^ 2 - tau * z + lam = 0 := by
    intro z hz; rw [hsq, hz, hd2, sub_self, mul_zero]
  rcases (show 0 ≤ d from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · refine ⟨m, root m (by rw [← h0]; ring), ?_⟩
    rw [← h0] at habs
    have := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
    simpa using this.add_const m
  · obtain ⟨T, hT⟩ := eventually_atTop.1
      (hc.and (habs.eventually (lt_mem_nhds (show d / 2 < d by linarith))))
    have hne : ∀ t, T ≤ t → x t ≠ m := fun t ht he => by
      have := (hT t ht).2
      rw [he, sub_self, abs_zero] at this; linarith
    have hco : ContinuousOn x (Ici T) := fun t ht => (hT t ht).1.continuousWithinAt
    have side : (∀ t, T ≤ t → m < x t) ∨ (∀ t, T ≤ t → x t < m) := by
      have : ∀ s t, T ≤ s → T ≤ t → x s < m → m < x t → False := by
        intro s t hs ht a b
        have hsub : uIcc s t ⊆ Ici T := fun y hy => (le_min hs ht).trans hy.1
        obtain ⟨y, hy, hxy⟩ := intermediate_value_uIcc (hco.mono hsub)
          (show m ∈ uIcc (x s) (x t) from mem_uIcc_of_le a.le b.le)
        exact hne y (hsub hy) hxy
      rcases lt_or_gt_of_ne (hne T le_rfl) with a | a
      · right; intro t ht
        rcases lt_or_gt_of_ne (hne t ht) with b | b
        · exact b
        · exact (this T t le_rfl ht a b).elim
      · left; intro t ht
        rcases lt_or_gt_of_ne (hne t ht) with b | b
        · exact (this t T ht le_rfl b a).elim
        · exact b
    rcases side with s | s
    · refine ⟨m + d, root _ (by ring), ?_⟩
      have := habs.const_add m
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      rw [abs_of_pos (sub_pos.2 (s t ht))]; ring
    · refine ⟨m - d, root _ (by ring), ?_⟩
      have := habs.const_sub m
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      rw [abs_of_neg (sub_neg.2 (s t ht))]; ring

/-! ## The flow in vector form -/

/-- State `(a, B, c)`. -/
abbrev StE (n : Type*) := (n → ℝ) × (n → n → ℝ) × (n → ℝ)

/-- The predictor of a state. -/
def Mx (x : StE n) : Matrix n n ℝ := Matrix.of x.2.1

/-- The residual `ρ B a - τ c`. -/
def Re (rho tau : ℝ) (x : StE n) : n → ℝ := rho • (Mx x *ᵥ x.1) - tau • x.2.2

/-- The vector field of the moving-average flow. -/
def vfE (rho tau lam kap : ℝ) (x : StE n) : StE n :=
  (-((Mx x)ᵀ *ᵥ Re rho tau x + lam • x.1), fun i j => -(Re rho tau x i * x.1 j + lam * x.2.1 i j),
    kap • (x.1 - x.2.2))

/-- A solution of the vector field on the time set `J`. -/
def IsT (rho tau lam kap : ℝ) (x : ℝ → StE n) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t

/-- The balance gap `Bᵀ B - a aᵀ`. -/
def De (x : StE n) : Matrix n n ℝ := (Mx x)ᵀ * Mx x - vecMulVec x.1 x.1

/-- Sum of the absolute values of the entries of the gap. -/
def ddE (x : StE n) : ℝ := ∑ i, ∑ j, |De x i j|

lemma ddE_nonneg (x : StE n) : 0 ≤ ddE x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma dot_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma cs_dot (u v : n → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma abs_cs (u v : n → ℝ) : |u ⬝ᵥ v| ≤ Real.sqrt ((u ⬝ᵥ u) * (v ⬝ᵥ v)) :=
  Real.abs_le_sqrt (cs_dot u v)

lemma dot_Mx (x : StE n) (u v : n → ℝ) : u ⬝ᵥ ((Mx x)ᵀ *ᵥ v) = (Mx x *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma norm_Mv (x : StE n) (v : n → ℝ) :
    (Mx x *ᵥ v) ⬝ᵥ (Mx x *ᵥ v) = (x.1 ⬝ᵥ v) ^ 2 + v ⬝ᵥ (De x *ᵥ v) := by
  rw [De, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dot_Mx, vmv_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v x.1]
  ring

lemma abs_Dv (x : StE n) (v : n → ℝ) (i : n) : |(De x *ᵥ v) i| ≤ ddE x * Real.sqrt (v ⬝ᵥ v) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ j, |De x i j * v j| ≤ (∑ j, |De x i j|) * Real.sqrt (v ⬝ᵥ v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_sqrt_dot v j) (abs_nonneg _)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact Finset.single_le_sum (f := fun i => ∑ j, |De x i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma quad_De (x : StE n) (v : n → ℝ) : |v ⬝ᵥ (De x *ᵥ v)| ≤ ddE x * (v ⬝ᵥ v) := by
  have hv := dot_nonneg v
  have h1 : |v ⬝ᵥ (De x *ᵥ v)| ≤ ∑ i, ∑ j, |De x i j| * (v ⬝ᵥ v) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : v i * (De x *ᵥ v) i = ∑ j, v i * (De x i j * v j) := by
      rw [← Finset.mul_sum]; rfl
    change |v i * (De x *ᵥ v) i| ≤ _
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [show v i * (De x i j * v j) = De x i j * (v i * v j) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (De x i j))
    refine (abs_mul _ _).le.trans ?_
    refine (mul_le_mul (abs_le_sqrt_dot v i) (abs_le_sqrt_dot v j) (abs_nonneg _)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    exact Real.mul_self_sqrt hv
  refine h1.trans (le_of_eq ?_)
  simp only [ddE, Finset.sum_mul]

lemma norm_Mv_le (x : StE n) (v : n → ℝ) :
    (Mx x *ᵥ v) ⬝ᵥ (Mx x *ᵥ v) ≤ (x.1 ⬝ᵥ x.1 + ddE x) * (v ⬝ᵥ v) := by
  rw [norm_Mv, add_mul]
  exact add_le_add (cs_dot _ _) ((le_abs_self _).trans (quad_De x v))

lemma norm_MTv_le (x : StE n) (v : n → ℝ) :
    ((Mx x)ᵀ *ᵥ v) ⬝ᵥ ((Mx x)ᵀ *ᵥ v) ≤ (x.1 ⬝ᵥ x.1 + ddE x) * (v ⬝ᵥ v) := by
  set w := (Mx x)ᵀ *ᵥ v with hw
  have hC : 0 ≤ x.1 ⬝ᵥ x.1 + ddE x := add_nonneg (dot_nonneg _) (ddE_nonneg _)
  have h1 : w ⬝ᵥ w = (Mx x *ᵥ w) ⬝ᵥ v := by rw [← dot_Mx, ← hw]
  have h2 : (w ⬝ᵥ w) ^ 2 ≤ (x.1 ⬝ᵥ x.1 + ddE x) * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    calc (w ⬝ᵥ w) ^ 2 = ((Mx x *ᵥ w) ⬝ᵥ v) ^ 2 := by rw [h1]
      _ ≤ ((Mx x *ᵥ w) ⬝ᵥ (Mx x *ᵥ w)) * (v ⬝ᵥ v) := cs_dot _ _
      _ ≤ (x.1 ⬝ᵥ x.1 + ddE x) * (w ⬝ᵥ w) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right (norm_Mv_le x w) (dot_nonneg _)
      _ = _ := by ring
  rcases (dot_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hC (dot_nonneg _)
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h0

/-! ### Derivatives -/

section Deriv

variable {rho tau lam kap : ℝ} {x : ℝ → StE n} {t : ℝ} {J : Set ℝ}

lemma dt_a (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) :
    HasDerivWithinAt (fun s => (x s).1) (vfE rho tau lam kap (x t)).1 J t :=
  (ContinuousLinearMap.fst ℝ (n → ℝ) ((n → n → ℝ) × (n → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t h

lemma dt_p (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) :
    HasDerivWithinAt (fun s => (x s).2) (vfE rho tau lam kap (x t)).2 J t :=
  (ContinuousLinearMap.snd ℝ (n → ℝ) ((n → n → ℝ) × (n → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t h

lemma dt_B (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) (i j : n) :
    HasDerivWithinAt (fun s => (x s).2.1 i j) ((vfE rho tau lam kap (x t)).2.1 i j) J t := by
  have h1 := (ContinuousLinearMap.fst ℝ (n → n → ℝ) (n → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (dt_p h)
  exact hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 h1 i) j

lemma dt_c (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) :
    HasDerivWithinAt (fun s => (x s).2.2) (vfE rho tau lam kap (x t)).2.2 J t :=
  (ContinuousLinearMap.snd ℝ (n → n → ℝ) (n → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (dt_p h)

lemma dt_dot {a b : ℝ → n → ℝ} {a' b' : n → ℝ} (ha : HasDerivWithinAt a a' J t)
    (hb : HasDerivWithinAt b b' J t) :
    HasDerivWithinAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') J t := by
  have hai := hasDerivWithinAt_pi.1 ha
  have hbi := hasDerivWithinAt_pi.1 hb
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hai i).fun_mul (hbi i)

lemma dt_De (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) (i j : n) :
    HasDerivWithinAt (fun s => De (x s) i j) (-2 * lam * De (x t) i j) J t := by
  have ha := hasDerivWithinAt_pi.1 (dt_a h)
  have hs : HasDerivWithinAt (fun s => ∑ k, (x s).2.1 k i * (x s).2.1 k j - (x s).1 i * (x s).1 j)
      (∑ k, ((vfE rho tau lam kap (x t)).2.1 k i * (x t).2.1 k j
          + (x t).2.1 k i * (vfE rho tau lam kap (x t)).2.1 k j)
        - ((vfE rho tau lam kap (x t)).1 i * (x t).1 j + (x t).1 i * (vfE rho tau lam kap (x t)).1 j)) J t :=
    (HasDerivWithinAt.fun_sum fun k _ => (dt_B h k i).fun_mul (dt_B h k j)).fun_sub
      ((ha i).fun_mul (ha j))
  have e : ∀ y : StE n, De y i j = ∑ k, y.2.1 k i * y.2.1 k j - y.1 i * y.1 j := by
    intro y; simp [De, Mx, Matrix.mul_apply, vecMulVec_apply]
  simp only [e]
  refine hs.congr_deriv ?_
  have s1 : ∑ k, ((vfE rho tau lam kap (x t)).2.1 k i * (x t).2.1 k j
        + (x t).2.1 k i * (vfE rho tau lam kap (x t)).2.1 k j)
      = -((x t).1 i * ((Mx (x t))ᵀ *ᵥ Re rho tau (x t)) j
          + (x t).1 j * ((Mx (x t))ᵀ *ᵥ Re rho tau (x t)) i
          + 2 * lam * ∑ k, (x t).2.1 k i * (x t).2.1 k j) := by
    simp only [mulVec, dotProduct, transpose_apply, Mx, of_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [vfE]; ring
  rw [s1]
  simp only [vfE, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Deriv

lemma dd_eq {rho tau lam kap : ℝ} {x : ℝ → StE n} {T : ℝ} (h : IsT rho tau lam kap x (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ddE (x t) = ddE (x 0) * Real.exp (-(2 * lam * t)) := by
  have key : ∀ i j, De (x t) i j = Real.exp (-(2 * lam * t)) * De (x 0) i j := by
    intro i j
    have hd : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun s => Real.exp (2 * lam * s) * De (x s) i j) 0 (Icc 0 T) s := by
      intro s hs
      have he : HasDerivAt (fun s => Real.exp (2 * lam * s)) (Real.exp (2 * lam * s) * (2 * lam)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * lam)).exp
      exact (he.hasDerivWithinAt.fun_mul (dt_De (h s hs) i j)).congr_deriv (by ring)
    have := constant_of_has_deriv_right_zero (f := fun s => Real.exp (2 * lam * s) * De (x s) i j)
      (a := 0) (b := T) (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) t ht
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    rw [← this, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  simp only [ddE, key, abs_mul, abs_of_pos (Real.exp_pos _), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma dd_le0 {rho tau lam kap : ℝ} (hlam : 0 ≤ lam) {x : ℝ → StE n} {T : ℝ}
    (h : IsT rho tau lam kap x (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : ddE (x t) ≤ ddE (x 0) := by
  rw [dd_eq h ht]
  exact mul_le_of_le_one_right (ddE_nonneg _)
    (Real.exp_le_one_iff.2 (by have := mul_nonneg hlam ht.1; linarith))

/-- The derivative of `|a|²`. -/
def qd (rho tau lam : ℝ) (x : StE n) : ℝ :=
  -2 * (rho * ((Mx x *ᵥ x.1) ⬝ᵥ (Mx x *ᵥ x.1)) - tau * ((Mx x *ᵥ x.1) ⬝ᵥ x.2.2) + lam * (x.1 ⬝ᵥ x.1))

/-- The derivative of `|c|²`. -/
def sd (kap : ℝ) (x : StE n) : ℝ := 2 * kap * (x.1 ⬝ᵥ x.2.2 - x.2.2 ⬝ᵥ x.2.2)

lemma dt_q {rho tau lam kap : ℝ} {x : ℝ → StE n} {t : ℝ} {J : Set ℝ}
    (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) :
    HasDerivWithinAt (fun s => (x s).1 ⬝ᵥ (x s).1) (qd rho tau lam (x t)) J t := by
  refine (dt_dot (dt_a h) (dt_a h)).congr_deriv ?_
  rw [dotProduct_comm]
  simp only [vfE, qd, Re, dotProduct_neg, dotProduct_add, dot_Mx, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  ring

lemma dt_s {rho tau lam kap : ℝ} {x : ℝ → StE n} {t : ℝ} {J : Set ℝ}
    (h : HasDerivWithinAt x (vfE rho tau lam kap (x t)) J t) :
    HasDerivWithinAt (fun s => (x s).2.2 ⬝ᵥ (x s).2.2) (sd kap (x t)) J t := by
  refine (dt_dot (dt_c h) (dt_c h)).congr_deriv ?_
  simp only [vfE, sd, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul,
    dotProduct_comm (x t).2.2 (x t).1]
  ring

lemma IsT.sub {rho tau lam kap : ℝ} {x : ℝ → StE n} {J K : Set ℝ} (h : IsT rho tau lam kap x J)
    (hK : K ⊆ J) : IsT rho tau lam kap x K := fun t ht => (h t (hK ht)).mono hK

/-! ### Boundedness -/

/-- The level beyond which the box `|a|, |c| < N` cannot be left. -/
noncomputable def N0 (rho tau : ℝ) (x : StE n) : ℝ :=
  1 + ddE x + |tau| * (1 + Real.sqrt (ddE x)) / rho + Real.sqrt (x.1 ⬝ᵥ x.1)
    + Real.sqrt (x.2.2 ⬝ᵥ x.2.2)

lemma cross_le {q s d Q S D : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hd : 0 ≤ d) (h1 : q ≤ Q) (h2 : s ≤ S)
    (h3 : d ≤ D) : (q + d) * q * s ≤ (Q + D) * Q * S := by
  have hQ := hq.trans h1
  exact mul_le_mul (mul_le_mul (add_le_add h1 h3) h1 hq (add_nonneg hQ (hd.trans h3))) h2 hs
    (mul_nonneg (add_nonneg hQ (hd.trans h3)) hQ)

lemma abs_bc (x : StE n) : |(Mx x *ᵥ x.1) ⬝ᵥ x.2.2|
    ≤ Real.sqrt ((x.1 ⬝ᵥ x.1 + ddE x) * (x.1 ⬝ᵥ x.1) * (x.2.2 ⬝ᵥ x.2.2)) :=
  (abs_cs _ _).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (norm_Mv_le x x.1) (dot_nonneg _)))

lemma box_bound {rho tau lam kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap) {x : ℝ → StE n}
    {T : ℝ} (h : IsT rho tau lam kap x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, (x t).1 ⬝ᵥ (x t).1 ≤ N0 rho tau (x 0) ^ 2 ∧
      (x t).2.2 ⬝ᵥ (x t).2.2 ≤ N0 rho tau (x 0) ^ 2 := by
  intro t ht
  set N := N0 rho tau (x 0) with hN
  set d0 := ddE (x 0) with hd0
  have hd : 0 ≤ d0 := ddE_nonneg _
  have hsd : 0 ≤ Real.sqrt d0 := Real.sqrt_nonneg _
  have hf : 0 ≤ |tau| * (1 + Real.sqrt d0) / rho := by positivity
  have sqa : 0 ≤ Real.sqrt ((x 0).1 ⬝ᵥ (x 0).1) := Real.sqrt_nonneg _
  have sqc : 0 ≤ Real.sqrt ((x 0).2.2 ⬝ᵥ (x 0).2.2) := Real.sqrt_nonneg _
  have hN1 : 1 ≤ N := by simp only [hN, N0, ← hd0]; linarith
  have init : ∀ v : n → ℝ, Real.sqrt (v ⬝ᵥ v) < N → v ⬝ᵥ v < N ^ 2 := fun v hv =>
    (Real.sqrt_lt' (by linarith)).1 hv
  have big : rho * d0 + |tau| * (N + Real.sqrt d0) < rho * N ^ 2 := by
    have h1 : rho * (1 + d0) + |tau| * (1 + Real.sqrt d0) ≤ rho * N := by
      have : 1 + d0 + |tau| * (1 + Real.sqrt d0) / rho ≤ N := by simp only [hN, N0, ← hd0]; linarith
      have := mul_le_mul_of_nonneg_left this hrho.le
      rwa [mul_add, mul_div_cancel₀ _ hrho.ne'] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ N by linarith)
    have h3 : rho * d0 ≤ rho * d0 * N := le_mul_of_one_le_right (by positivity) hN1
    have h4 : |tau| * Real.sqrt d0 ≤ |tau| * Real.sqrt d0 * N := le_mul_of_one_le_right (by positivity) hN1
    have h5 : 0 < rho * N := by positivity
    nlinarith
  have key := box_trap (f := fun s => (x s).1 ⬝ᵥ (x s).1) (g := fun s => (x s).2.2 ⬝ᵥ (x s).2.2)
    (f' := fun s => qd rho tau lam (x s)) (g' := fun s => sd kap (x s)) (F := N ^ 2) (G := N ^ 2)
    (t0 := 0) (T := T)
    (fun u hu s hs => (dt_q (h s ⟨hs.1, hs.2.trans hu.2⟩)).mono (Icc_subset_Icc_right hu.2))
    (fun u hu s hs => (dt_s (h s ⟨hs.1, hs.2.trans hu.2⟩)).mono (Icc_subset_Icc_right hu.2))
    (init _ (by simp only [hN, N0, ← hd0]; linarith)) (init _ (by simp only [hN, N0, ← hd0]; linarith))
    (fun u hu hq hs => by
      have hdu : ddE (x u) ≤ d0 := dd_le0 hlam.le h hu
      have hbb : (Mx (x u) *ᵥ (x u).1) ⬝ᵥ (Mx (x u) *ᵥ (x u).1)
          = ((x u).1 ⬝ᵥ (x u).1) ^ 2 + (x u).1 ⬝ᵥ (De (x u) *ᵥ (x u).1) := norm_Mv _ _
      have hDa := (abs_le.1 (quad_De (x u) (x u).1)).1
      have hbc := abs_bc (x u)
      have hcr : Real.sqrt (((x u).1 ⬝ᵥ (x u).1 + ddE (x u)) * ((x u).1 ⬝ᵥ (x u).1) *
          ((x u).2.2 ⬝ᵥ (x u).2.2)) ≤ N ^ 2 * (N + Real.sqrt d0) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        refine (cross_le (dot_nonneg _) (dot_nonneg _) (ddE_nonneg _) hq.le hs hdu).trans ?_
        have : N ^ 2 + d0 ≤ (N + Real.sqrt d0) ^ 2 := by
          nlinarith [Real.sq_sqrt hd, mul_nonneg (show 0 ≤ N by linarith) hsd]
        calc (N ^ 2 + d0) * N ^ 2 * N ^ 2 ≤ (N + Real.sqrt d0) ^ 2 * N ^ 2 * N ^ 2 := by gcongr
          _ = _ := by ring
      have htb : tau * ((Mx (x u) *ᵥ (x u).1) ⬝ᵥ (x u).2.2) ≤ |tau| * (N ^ 2 * (N + Real.sqrt d0)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbc.trans hcr) (abs_nonneg _)
      simp only [qd, hbb]
      rw [hq] at hDa ⊢
      have h6 := mul_le_mul_of_nonneg_right hdu (sq_nonneg N)
      have h7 := mul_le_mul_of_nonneg_left (show -(d0 * N ^ 2) ≤ (x u).1 ⬝ᵥ (De (x u) *ᵥ (x u).1) by
        linarith) hrho.le
      have h8 := mul_lt_mul_of_pos_right big (show 0 < N ^ 2 by positivity)
      have h9 : 0 < lam * N ^ 2 := by positivity
      linarith)
    (fun u hu hs hq => by
      have h1 := abs_cs (x u).1 (x u).2.2
      have h2 : Real.sqrt (((x u).1 ⬝ᵥ (x u).1) * ((x u).2.2 ⬝ᵥ (x u).2.2)) < N ^ 2 := by
        rw [hs]
        refine (Real.sqrt_lt' (by positivity)).2 ?_
        rw [sq (N ^ 2)]; exact mul_lt_mul_of_pos_right hq (by positivity)
      have h3 : (x u).1 ⬝ᵥ (x u).2.2 < N ^ 2 := (le_abs_self _).trans_lt (h1.trans_lt h2)
      simp only [sd, hs]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith))
    t ht
  exact ⟨key.1.le, key.2.le⟩

lemma entry_le (x : StE n) (i j : n) : x.2.1 i j ^ 2 ≤ x.1 ⬝ᵥ x.1 + ddE x := by
  have h := norm_Mv_le x (Pi.single j 1)
  have e : (Pi.single j (1:ℝ) : n → ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp
  rw [e, mul_one] at h
  refine le_trans ?_ h
  have := sq_le_dot (Mx x *ᵥ Pi.single j 1) i
  simpa [Mx] using this

/-! ### The sink -/

lemma sink_E {rho tau lam kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap) {x : ℝ → StE n}
    (h : IsT rho tau lam kap x (Ici 0))
    (hlow : ∀ q0 : ℝ, 0 < q0 → ¬ ∀ᶠ t in atTop, q0 ≤ (x t).1 ⬝ᵥ (x t).1) :
    Tendsto (fun t => (x t).1 ⬝ᵥ (x t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (x t).2.2 ⬝ᵥ (x t).2.2) atTop (𝓝 0) ∧
      Tendsto (fun t => ddE (x t)) atTop (𝓝 0) := by
  have hT : ∀ T, IsT rho tau lam kap x (Icc 0 T) := fun T => h.sub Icc_subset_Ici_self
  set d0 := ddE (x 0) with hd0
  have hd0n : 0 ≤ d0 := ddE_nonneg _
  have hdd : ∀ t, 0 ≤ t → ddE (x t) = d0 * Real.exp (-(2 * lam * t)) := fun t ht =>
    dd_eq (hT t) ⟨ht, le_rfl⟩
  have hdT : Tendsto (fun t => ddE (x t)) atTop (𝓝 0) := by
    have := (tendsto_expneg (show 0 < 2 * lam by positivity)).const_mul d0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (hdd t ht).symm
  set N := N0 rho tau (x 0) with hN
  set Q := N ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have bnd : ∀ t, 0 ≤ t → (x t).1 ⬝ᵥ (x t).1 ≤ Q ∧ (x t).2.2 ⬝ᵥ (x t).2.2 ≤ Q := fun t ht =>
    box_bound hrho hlam hkap (hT t) t ⟨ht, le_rfl⟩
  have hder : ∀ t, 0 < t → HasDerivAt x (vfE rho tau lam kap (x t)) t := fun t ht =>
    (h t ht.le).hasDerivAt (Ici_mem_nhds ht)
  set K := 2 * rho * (Q + d0) + 3 * |tau| * Real.sqrt Q + 2 * lam with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := Real.sqrt_nonneg Q; positivity
  have rate : ∀ t, 0 ≤ t → -(K * ((x t).1 ⬝ᵥ (x t).1)) - K * ddE (x t) ≤ qd rho tau lam (x t) := by
    intro t ht
    set q := (x t).1 ⬝ᵥ (x t).1 with hq
    set d := ddE (x t) with hd
    have hq0 : 0 ≤ q := dot_nonneg _
    have hdn : 0 ≤ d := ddE_nonneg _
    have hdd0 : d ≤ d0 := dd_le0 hlam.le (hT t) ⟨ht, le_rfl⟩
    have h1 := norm_Mv_le (x t) (x t).1
    rw [← hd, ← hq] at h1
    have h2 := abs_bc (x t)
    rw [← hd, ← hq] at h2
    have h3 : Real.sqrt ((q + d) * q * ((x t).2.2 ⬝ᵥ (x t).2.2)) ≤ Real.sqrt Q * (3 / 2 * q + d / 2) := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
      rw [mul_pow, Real.sq_sqrt hQ0]
      have a : (q + d) * q ≤ (3 / 2 * q + d / 2) ^ 2 := by
        nlinarith [sq_nonneg (q - d), sq_nonneg q, sq_nonneg d, mul_nonneg hq0 hdn]
      calc (q + d) * q * ((x t).2.2 ⬝ᵥ (x t).2.2) ≤ (3 / 2 * q + d / 2) ^ 2 * Q :=
            mul_le_mul a (bnd t ht).2 (dot_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have h4 : -(|tau| * (Real.sqrt Q * (3 / 2 * q + d / 2))) ≤ tau * ((Mx (x t) *ᵥ (x t).1) ⬝ᵥ (x t).2.2) := by
      refine (abs_le.1 ?_).1
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
    have h5 : (q + d) * q ≤ (Q + d0) * q :=
      mul_le_mul_of_nonneg_right (add_le_add (bnd t ht).1 hdd0) hq0
    have h6 := mul_le_mul_of_nonneg_left (h1.trans h5) hrho.le
    have hsQ := Real.sqrt_nonneg Q
    have h7 : 0 ≤ |tau| * Real.sqrt Q := mul_nonneg (abs_nonneg _) hsQ
    have h8 : 0 ≤ (2 * rho * (Q + d0) + 2 * lam) * d := by positivity
    have h9 := mul_nonneg h7 hdn
    simp only [qd, ← hq, hK]
    nlinarith
  have small : ∀ eps : ℝ, 0 < eps → ∀ T0 : ℝ, ∃ t, T0 ≤ t ∧ 0 ≤ t ∧ (x t).1 ⬝ᵥ (x t).1 < eps ∧
      (x t).2.2 ⬝ᵥ (x t).2.2 < eps := by
    intro eps heps T0
    -- the length of the backward window
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ Q * Real.exp (-(kap * L)) < eps / 2 := by
      have := (tendsto_expneg hkap).const_mul Q
      rw [mul_zero] at this
      obtain ⟨L, hL⟩ := ((this.eventually (gt_mem_nhds (show 0 < eps / 2 by positivity))).and
        (eventually_ge_atTop 0)).exists
      exact ⟨L, hL.2, hL.1⟩
    set E := Real.exp (K * L) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hK0 hL0)
    set eta := eps / (4 * E) with heta
    have heta0 : 0 < eta := by positivity
    have hsm : ∀ᶠ t in atTop, E * (K * L * ddE (x (t - L))) < eps / 8 := by
      have := ((hdT.comp (tendsto_atTop_add_const_right atTop (-L) tendsto_id)).const_mul (K * L)).const_mul E
      simp only [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hsm.and (eventually_ge_atTop (max (T0) L + 1)))
    have := hlow eta heta0
    rw [not_eventually] at this
    obtain ⟨t, htq, htT⟩ := (this.and_eventually (eventually_ge_atTop T1)).exists
    rw [not_le] at htq
    obtain ⟨hd1, ht1⟩ := hT1 t htT
    have hm1 := le_max_left T0 L
    have hm2 := le_max_right T0 L
    have htL : 0 < t - L := by linarith
    set d1 := ddE (x (t - L)) with hd1'
    have hd1n : 0 ≤ d1 := ddE_nonneg _
    have back : ∀ s ∈ Icc (t - L) t, (x s).1 ⬝ᵥ (x s).1 < eps / 2 := by
      intro s hs
      have hmono : MonotoneOn (fun u => Real.exp (K * (u - t)) * ((x u).1 ⬝ᵥ (x u).1) + K * d1 * u)
          (Icc s t) := by
        have hd : ∀ u ∈ Icc s t, HasDerivAt
            (fun u => Real.exp (K * (u - t)) * ((x u).1 ⬝ᵥ (x u).1) + K * d1 * u)
            (Real.exp (K * (u - t)) * K * ((x u).1 ⬝ᵥ (x u).1)
              + Real.exp (K * (u - t)) * qd rho tau lam (x u) + K * d1) u := by
          intro u hu
          have hu0 : 0 < u := htL.trans_le (hs.1.trans hu.1)
          have he : HasDerivAt (fun u => Real.exp (K * (u - t))) (Real.exp (K * (u - t)) * K) u := by
            simpa using (((hasDerivAt_id u).sub_const t).const_mul K).exp
          have hq := (dt_q (J := Set.univ) (hder u hu0).hasDerivWithinAt).hasDerivAt univ_mem
          have hl : HasDerivAt (fun u => K * d1 * u) (K * d1) u := by
            simpa using (hasDerivAt_id u).const_mul (K * d1)
          exact (he.fun_mul hq).fun_add hl
        refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => ?_)
        have hu' := interior_subset hu
        rw [(hd u hu').deriv]
        have hu0 : 0 < u := htL.trans_le (hs.1.trans hu'.1)
        have h1 := rate u hu0.le
        have h2 : ddE (x u) ≤ d1 := by
          rw [hd1', hdd u hu0.le, hdd (t - L) htL.le]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd0n
          have := mul_le_mul_of_nonneg_left (hs.1.trans hu'.1) (show 0 ≤ 2 * lam by positivity)
          linarith
        have h3 : Real.exp (K * (u - t)) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith [hu'.2]))
        have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (K * (u - t))).le
        have h5 : Real.exp (K * (u - t)) * (K * ddE (x u)) ≤ 1 * (K * d1) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hK0) (mul_nonneg hK0 (ddE_nonneg _)) zero_le_one
        linarith
      have h1 := hmono (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2) hs.2
      simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at h1
      have h2 : Real.exp (K * (s - t)) * ((x s).1 ⬝ᵥ (x s).1) ≤ (x t).1 ⬝ᵥ (x t).1 + K * d1 * L := by
        have : K * d1 * (t - s) ≤ K * d1 * L :=
          mul_le_mul_of_nonneg_left (by linarith [hs.1]) (mul_nonneg hK0 hd1n)
        linarith
      have h3 : 1 ≤ E * Real.exp (K * (s - t)) := by
        rw [hE, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_nonneg hK0 (show 0 ≤ L + (s - t) by linarith [hs.1])
        linarith
      have h4 : (x s).1 ⬝ᵥ (x s).1 ≤ E * ((x t).1 ⬝ᵥ (x t).1 + K * d1 * L) := by
        refine (le_mul_of_one_le_left (dot_nonneg _) h3).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : E * eta = eps / 4 := by rw [heta]; field_simp
      have h6 := mul_le_mul_of_nonneg_left htq.le (show 0 ≤ E by positivity)
      have h7 : E * (K * d1 * L) = E * (K * L * d1) := by ring
      rw [mul_add, h7] at h4
      linarith
    refine ⟨t, by linarith, by linarith, lt_of_lt_of_le (back t ⟨by linarith, le_rfl⟩) (by linarith), ?_⟩
    have hd : ∀ u ∈ Icc (t - L) t, HasDerivAt
        (fun u => Real.exp (kap * (u - t)) * ((x u).2.2 ⬝ᵥ (x u).2.2 - eps / 2))
        (Real.exp (kap * (u - t)) * kap * ((x u).2.2 ⬝ᵥ (x u).2.2 - eps / 2)
          + Real.exp (kap * (u - t)) * sd kap (x u)) u := by
      intro u hu
      have hu0 : 0 < u := htL.trans_le hu.1
      have he : HasDerivAt (fun u => Real.exp (kap * (u - t))) (Real.exp (kap * (u - t)) * kap) u := by
        simpa using (((hasDerivAt_id u).sub_const t).const_mul kap).exp
      have hs := (dt_s (J := Set.univ) (hder u hu0).hasDerivWithinAt).hasDerivAt univ_mem
      exact he.fun_mul (hs.sub_const (eps / 2))
    have hanti : AntitoneOn (fun u => Real.exp (kap * (u - t)) * ((x u).2.2 ⬝ᵥ (x u).2.2 - eps / 2))
        (Icc (t - L) t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      have hu' := interior_subset hu
      rw [(hd u hu').deriv]
      have h1 := back u hu'
      have h2 : sd kap (x u) ≤ kap * (eps / 2 - (x u).2.2 ⬝ᵥ (x u).2.2) := by
        have a : 0 ≤ ((x u).1 - (x u).2.2) ⬝ᵥ ((x u).1 - (x u).2.2) := dot_nonneg _
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (x u).2.2 (x u).1] at a
        have b : 2 * ((x u).1 ⬝ᵥ (x u).2.2 - (x u).2.2 ⬝ᵥ (x u).2.2)
            ≤ eps / 2 - (x u).2.2 ⬝ᵥ (x u).2.2 := by linarith
        have := mul_le_mul_of_nonneg_left b hkap.le
        simp only [sd]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (kap * (u - t))).le
      linarith
    have h1 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at h1
    have h2 : kap * (t - L - t) = -(kap * L) := by ring
    rw [h2] at h1
    have h3 : Real.exp (-(kap * L)) * ((x (t - L)).2.2 ⬝ᵥ (x (t - L)).2.2 - eps / 2)
        ≤ Q * Real.exp (-(kap * L)) := by
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_left (by linarith [(bnd (t - L) htL.le).2]) (Real.exp_pos _).le
    linarith
  -- forward invariance of small boxes
  have trap : ∀ eps : ℝ, 0 < eps → ∀ᶠ t in atTop, (x t).1 ⬝ᵥ (x t).1 < eps ∧
      (x t).2.2 ⬝ᵥ (x t).2.2 < eps := by
    intro eps heps
    set th := lam ^ 2 / (8 * (tau ^ 2 + 1)) with hth
    have hth0 : 0 < th := by positivity
    set eta := min (eps / 4) th with heta
    have heta0 : 0 < eta := lt_min (by positivity) hth0
    obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hdT.eventually (gt_mem_nhds hth0))
    obtain ⟨t0, ht0T, ht0, hq, hs⟩ := small eta heta0 T1
    refine eventually_atTop.2 ⟨t0, fun t ht => ?_⟩
    have key := box_trap (f := fun s => (x s).1 ⬝ᵥ (x s).1) (g := fun s => (x s).2.2 ⬝ᵥ (x s).2.2)
      (f' := fun s => qd rho tau lam (x s)) (g' := fun s => sd kap (x s)) (F := eta) (G := 4 * eta)
      (t0 := t0) (T := t)
      (fun u hu s hs => (dt_q (h s (ht0.trans hs.1))).mono (fun y hy => ht0.trans hy.1))
      (fun u hu s hs => (dt_s (h s (ht0.trans hs.1))).mono (fun y hy => ht0.trans hy.1))
      hq (by linarith)
      (fun u hu hq hs => by
        have hd := hT1 u (ht0T.trans hu.1)
        have h1 := abs_bc (x u)
        rw [hq] at h1
        have h2 : Real.sqrt ((eta + ddE (x u)) * eta * ((x u).2.2 ⬝ᵥ (x u).2.2))
            ≤ 2 * eta * Real.sqrt (eta + ddE (x u)) := by
          have hn : 0 ≤ eta + ddE (x u) := add_nonneg heta0.le (ddE_nonneg _)
          refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), ?_⟩
          rw [mul_pow, Real.sq_sqrt hn]
          calc (eta + ddE (x u)) * eta * ((x u).2.2 ⬝ᵥ (x u).2.2)
              ≤ (eta + ddE (x u)) * eta * (4 * eta) :=
                mul_le_mul_of_nonneg_left hs (mul_nonneg hn heta0.le)
            _ = _ := by ring
        have h3 : 2 * |tau| * Real.sqrt (eta + ddE (x u)) < lam := by
          have hn : 0 ≤ eta + ddE (x u) := add_nonneg heta0.le (ddE_nonneg _)
          refine lt_of_pow_lt_pow_left₀ 2 hlam.le ?_
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hn]
          have a : eta + ddE (x u) ≤ 2 * th := by have := min_le_right (eps / 4) th; linarith
          have b : 2 ^ 2 * tau ^ 2 * (2 * th) < lam ^ 2 := by
            rw [hth]
            have : 0 < tau ^ 2 + 1 := by positivity
            field_simp
            nlinarith [sq_nonneg tau]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a (by positivity)) b
        have h4 : tau * ((Mx (x u) *ᵥ (x u).1) ⬝ᵥ (x u).2.2)
            ≤ |tau| * (2 * eta * Real.sqrt (eta + ddE (x u))) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
        have h5 := mul_lt_mul_of_pos_right h3 heta0
        have h6 : 0 ≤ rho * ((Mx (x u) *ᵥ (x u).1) ⬝ᵥ (Mx (x u) *ᵥ (x u).1)) :=
          mul_nonneg hrho.le (dot_nonneg _)
        simp only [qd, hq]
        linarith)
      (fun u hu hs hq => by
        have a : 0 ≤ ((2:ℝ) • (x u).1 - (x u).2.2) ⬝ᵥ ((2:ℝ) • (x u).1 - (x u).2.2) := dot_nonneg _
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm (x u).2.2 (x u).1] at a
        simp only [sd, hs]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith))
      t ⟨ht, le_rfl⟩
    have := min_le_left (eps / 4) th
    exact ⟨lt_of_lt_of_le key.1 (by linarith), lt_of_lt_of_le key.2 (by linarith)⟩
  have conv : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → (∀ eps : ℝ, 0 < eps → ∀ᶠ t in atTop, f t < eps) →
      Tendsto f atTop (𝓝 0) := by
    intro f hf hs
    exact tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (hf t), fun a ha => hs a ha⟩
  exact ⟨conv _ (fun t => dot_nonneg _) fun e he => (trap e he).mono fun t ht => ht.1,
    conv _ (fun t => dot_nonneg _) fun e he => (trap e he).mono fun t ht => ht.2, hdT⟩

/-! ### Away from the origin, `τ > 0` -/

set_option maxHeartbeats 2000000 in
lemma main_E {rho tau lam kap : ℝ} (hrho : 0 < rho) (htau : 0 < tau) (hlam : 0 < lam) (hkap : 0 < kap)
    {x : ℝ → StE n} (h : IsT rho tau lam kap x (Ici 0)) {q0 : ℝ} (hq0 : 0 < q0)
    (hlow : ∀ᶠ t in atTop, q0 ≤ (x t).1 ⬝ᵥ (x t).1) :
    ∃ (z : ℝ) (e : n → ℝ), 0 < z ∧ rho * z ^ 2 - tau * z + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      Tendsto x atTop (𝓝 (z • e, fun i j => z * e i * e j, z • e)) := by
  have hT : ∀ T, IsT rho tau lam kap x (Icc 0 T) := fun T => h.sub Icc_subset_Ici_self
  set Q := N0 rho tau (x 0) ^ 2 with hQ
  have bnd : ∀ t, 0 ≤ t → (x t).1 ⬝ᵥ (x t).1 ≤ Q ∧ (x t).2.2 ⬝ᵥ (x t).2.2 ≤ Q := fun t ht =>
    box_bound hrho hlam hkap (hT t) t ⟨ht, le_rfl⟩
  have hder : ∀ t, 0 < t → HasDerivAt x (vfE rho tau lam kap (x t)) t := fun t ht =>
    (h t ht.le).hasDerivAt (Ici_mem_nhds ht)
  set d0 := ddE (x 0) with hd0
  have hd0n : 0 ≤ d0 := ddE_nonneg _
  set d := fun t => ddE (x t) with hdd
  have dES : ES d := by
    refine ⟨2 * lam, d0, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [abs_of_nonneg (ddE_nonneg _)]
    exact (dd_eq (hT t) ⟨ht, le_rfl⟩).le
  -- abbreviations
  set a := fun t => (x t).1 with haa
  set c := fun t => (x t).2.2 with hcc
  set q := fun t => a t ⬝ᵥ a t with hqq
  set b := fun t => Mx (x t) *ᵥ a t with hbb
  set r := fun t => Real.sqrt (q t) with hr
  set m := fun t => (c t ⬝ᵥ a t) / q t with hm
  set p := fun t => (c t ⬝ᵥ a t) / r t with hp
  set u := fun t => (a t ⬝ᵥ b t) / (q t * r t) with hu
  set cp := fun t => c t - m t • a t with hcp
  set k := fun t => -rho * q t + tau * (b t ⬝ᵥ c t) / q t - lam with hk
  set g := fun t => (Mx (x t))ᵀ *ᵥ c t - ((b t ⬝ᵥ c t) / q t) • a t with hg
  set er := fun t => -(rho • (De (x t) *ᵥ a t)) + tau • g t with her
  set r0 := Real.sqrt q0 with hr0
  have hr00 : 0 < r0 := Real.sqrt_pos.2 hq0
  have facts : ∀ᶠ t in atTop, 0 < t ∧ 0 < q t ∧ q0 ≤ q t ∧ q t ≤ Q ∧ c t ⬝ᵥ c t ≤ Q ∧ 0 < r t ∧
      r0 ≤ r t ∧ r t * r t = q t := by
    filter_upwards [eventually_gt_atTop 0, hlow] with t ht hq
    have hqp : 0 < q t := hq0.trans_le hq
    exact ⟨ht, hqp, hq, (bnd t ht.le).1, (bnd t ht.le).2, Real.sqrt_pos.2 hqp, Real.sqrt_le_sqrt hq,
      Real.mul_self_sqrt hqp.le⟩
  have ac : ∀ i, EB (fun t => a t i) := fun i => ⟨Real.sqrt Q, by
    filter_upwards [facts] with t h
    exact (abs_le_sqrt_dot _ _).trans (Real.sqrt_le_sqrt h.2.2.2.1)⟩
  have cc : ∀ i, EB (fun t => c t i) := fun i => ⟨Real.sqrt Q, by
    filter_upwards [facts] with t h
    exact (abs_le_sqrt_dot _ _).trans (Real.sqrt_le_sqrt h.2.2.2.2.1)⟩
  have Bc : ∀ i j, EB (fun t => (x t).2.1 i j) := fun i j => ⟨Real.sqrt (Q + d0), by
    filter_upwards [facts] with t h
    refine Real.abs_le_sqrt ((entry_le (x t) i j).trans (add_le_add h.2.2.2.1 ?_))
    exact dd_le0 hlam.le (hT t) ⟨h.1.le, le_rfl⟩⟩
  have dotEB : ∀ (f g : ℝ → n → ℝ), (∀ i, EB (fun t => f t i)) → (∀ i, EB (fun t => g t i)) →
      EB (fun t => f t ⬝ᵥ g t) := fun f g hf hg => by
    exact EB.sum _ fun i _ => (hf i).mul (hg i)
  have bc : ∀ i, EB (fun t => b t i) := fun i => by
    exact EB.sum _ fun j _ => (Bc i j).mul (ac j)
  have qc : EB q := dotEB _ _ ac ac
  have rc : EB r := ⟨Real.sqrt Q, by
    filter_upwards [facts] with t h
    rw [abs_of_nonneg h.2.2.2.2.2.1.le]; exact Real.sqrt_le_sqrt h.2.2.2.1⟩
  have iqc : EB (fun t => (q t)⁻¹) := ⟨q0⁻¹, by
    filter_upwards [facts] with t h
    rw [abs_inv, abs_of_pos h.2.1]; exact inv_anti₀ hq0 h.2.2.1⟩
  have irc : EB (fun t => (r t)⁻¹) := ⟨r0⁻¹, by
    filter_upwards [facts] with t h
    rw [abs_inv, abs_of_pos h.2.2.2.2.2.1]; exact inv_anti₀ hr00 h.2.2.2.2.2.2.1⟩
  have acd : EB (fun t => c t ⬝ᵥ a t) := dotEB _ _ cc ac
  have mc : EB m := by simpa only [hm, div_eq_mul_inv] using acd.mul iqc
  have pc : EB p := by simpa only [hp, div_eq_mul_inv] using acd.mul irc
  have uc : EB u := by
    have := (dotEB _ _ ac bc).mul (iqc.mul irc)
    simpa only [hu, div_eq_mul_inv, mul_inv] using this
  have cpc : ∀ i, EB (fun t => cp t i) := fun i => by
    exact (cc i).sub (mc.mul (ac i))
  -- the error in the encoder velocity
  have gperp : ∀ t, 0 < q t → a t ⬝ᵥ g t = 0 := by
    intro t hq
    simp only [hg, dotProduct_sub, dotProduct_smul, dot_Mx, smul_eq_mul]
    change b t ⬝ᵥ c t - b t ⬝ᵥ c t / q t * q t = 0
    field_simp; ring
  have gg : ∀ t, 0 < q t → g t ⬝ᵥ g t ≤ d t * (c t ⬝ᵥ c t) := by
    intro t hq
    have h1 : g t ⬝ᵥ g t = (Mx (x t) *ᵥ g t) ⬝ᵥ c t := by
      have : g t ⬝ᵥ g t = g t ⬝ᵥ ((Mx (x t))ᵀ *ᵥ c t) := by
        conv_lhs => arg 2; rw [hg]
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm (g t) (a t), gperp t hq, mul_zero, sub_zero]
      rw [this, dot_Mx]
    have h2 : (Mx (x t) *ᵥ g t) ⬝ᵥ (Mx (x t) *ᵥ g t) ≤ d t * (g t ⬝ᵥ g t) := by
      rw [norm_Mv]
      change (a t ⬝ᵥ g t) ^ 2 + _ ≤ _
      rw [gperp t hq]
      simpa using (abs_le.1 (quad_De (x t) (g t))).2
    have h3 : (g t ⬝ᵥ g t) ^ 2 ≤ d t * (c t ⬝ᵥ c t) * (g t ⬝ᵥ g t) := by
      calc (g t ⬝ᵥ g t) ^ 2 = ((Mx (x t) *ᵥ g t) ⬝ᵥ c t) ^ 2 := by rw [← h1]
        _ ≤ ((Mx (x t) *ᵥ g t) ⬝ᵥ (Mx (x t) *ᵥ g t)) * (c t ⬝ᵥ c t) := cs_dot _ _
        _ ≤ d t * (g t ⬝ᵥ g t) * (c t ⬝ᵥ c t) := mul_le_mul_of_nonneg_right h2 (dot_nonneg _)
        _ = _ := by ring
    rcases (dot_nonneg (g t)).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (ddE_nonneg _) (dot_nonneg _)
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h3) h0
  have gES : ∀ i, ES (fun t => g t i) := by
    intro i
    refine (dES.mul_EB (EB.const Q)).sqrt.of_le ?_
    filter_upwards [facts] with t h
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (abs_le_sqrt_dot _ _).trans (Real.sqrt_le_sqrt ((gg t h.2.1).trans ?_))
    exact mul_le_mul_of_nonneg_left h.2.2.2.2.1 (ddE_nonneg _)
  have DaES : ∀ i, ES (fun t => (De (x t) *ᵥ a t) i) := by
    intro i
    refine (dES.mul_EB (EB.const (Real.sqrt Q))).of_le ?_
    filter_upwards [facts] with t h
    refine (abs_Dv _ _ _).trans (le_trans ?_ (le_abs_self _))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.2.2.2.1) (ddE_nonneg _)
  have erES : ∀ i, ES (fun t => er t i) := fun i => by
    exact ((EB.const rho).mul_ES (DaES i)).neg.add ((EB.const tau).mul_ES (gES i))
  have dotES : ∀ (f : ℝ → n → ℝ), (∀ i, EB (fun t => f t i)) → ES (fun t => f t ⬝ᵥ er t) := fun f hf => by
    exact ES.sum _ fun i _ => (hf i).mul_ES (erES i)
  -- derivatives
  have ad : ∀ t, 0 < t → 0 < q t → HasDerivAt a (k t • a t + er t) t := by
    intro t ht hq
    have h0 := (dt_a (J := Set.univ) (hder t ht).hasDerivWithinAt).hasDerivAt univ_mem
    refine h0.congr_deriv ?_
    have h1 : (Mx (x t))ᵀ *ᵥ b t = q t • a t + De (x t) *ᵥ a t := by
      rw [De, sub_mulVec, ← mulVec_mulVec, vmv_mulVec]
      change _ = q t • a t + ((Mx (x t))ᵀ *ᵥ b t - q t • a t)
      abel
    change -((Mx (x t))ᵀ *ᵥ (rho • b t - tau • c t) + lam • a t) = k t • a t + er t
    rw [mulVec_sub, mulVec_smul, mulVec_smul, h1]
    funext i
    simp only [hk, her, hg, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have cd : ∀ t, 0 < t → HasDerivAt c (kap • (a t - c t)) t := fun t ht =>
    (dt_c (J := Set.univ) (hder t ht).hasDerivWithinAt).hasDerivAt univ_mem
  have qdv : ∀ t, 0 < t → 0 < q t → HasDerivAt q (2 * k t * q t + 2 * (a t ⬝ᵥ er t)) t := by
    intro t ht hq
    refine (hasDerivAt_dot (ad t ht hq) (ad t ht hq)).congr_deriv ?_
    rw [dotProduct_comm (k t • a t + er t)]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hqq]
    ring
  have acdv : ∀ t, 0 < t → 0 < q t → HasDerivAt (fun s => c s ⬝ᵥ a s)
      (kap * (q t - c t ⬝ᵥ a t) + k t * (c t ⬝ᵥ a t) + c t ⬝ᵥ er t) t := by
    intro t ht hq
    refine (hasDerivAt_dot (cd t ht) (ad t ht hq)).congr_deriv ?_
    simp only [smul_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, hqq]
    ring
  set e1 := fun t => tau * (b t ⬝ᵥ cp t) * r t * (q t)⁻¹ + (a t ⬝ᵥ er t) * (r t)⁻¹ with he1
  set e2 := fun t => (cp t ⬝ᵥ er t) * (r t)⁻¹ with he2
  set e3 := fun t => ((a t + (0 : ℝ) • a t) ⬝ᵥ (0 : n → ℝ)) + (er t ⬝ᵥ (b t + (Mx (x t))ᵀ *ᵥ a t)) * ((q t)⁻¹ * (r t)⁻¹)
      - tau * u t * (b t ⬝ᵥ cp t) * (q t)⁻¹ - 3 * u t * (a t ⬝ᵥ er t) * (q t)⁻¹ with he3
  have bcp : ∀ t, 0 < q t → 0 < r t → r t * r t = q t → b t ⬝ᵥ c t = p t * u t * q t + b t ⬝ᵥ cp t := by
    intro t hq hr0 hrr
    have : b t ⬝ᵥ cp t = b t ⬝ᵥ c t - m t * (a t ⬝ᵥ b t) := by
      simp only [hcp, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (b t) (a t)]
    rw [this]
    simp only [hm, hp, hu]
    rw [← hrr]; field_simp; ring
  have rdv : ∀ t, 0 < t → 0 < q t → 0 < r t → r t * r t = q t →
      HasDerivAt r (r t * (tau * u t * p t - rho * r t ^ 2 - lam) + e1 t) t := by
    intro t ht hq hr1 hrr
    refine ((qdv t ht hq).sqrt hq.ne').congr_deriv ?_
    change (2 * k t * q t + 2 * (a t ⬝ᵥ er t)) / (2 * r t) = _
    have hkk : k t = -rho * q t + tau * p t * u t + tau * (b t ⬝ᵥ cp t) / q t - lam := by
      simp only [hk]; rw [bcp t hq hr1 hrr]; field_simp; ring
    rw [hkk]; simp only [he1]; rw [← hrr]; field_simp; ring
  have pdv : ∀ t, 0 < t → 0 < q t → 0 < r t → r t * r t = q t →
      HasDerivAt p (kap * (r t - p t) + e2 t) t := by
    intro t ht hq hr1 hrr
    have hrd := (qdv t ht hq).sqrt hq.ne'
    refine ((acdv t ht hq).fun_div hrd hr1.ne').congr_deriv ?_
    change (_ * r t - (c t ⬝ᵥ a t) * ((2 * k t * q t + 2 * (a t ⬝ᵥ er t)) / (2 * r t))) / r t ^ 2 = _
    have : cp t ⬝ᵥ er t = c t ⬝ᵥ er t - m t * (a t ⬝ᵥ er t) := by
      simp only [hcp, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [he2, this, hm, hp]
    rw [← hrr]; field_simp; ring
  have udv : ∀ t, 0 < t → 0 < q t → 0 < r t → r t * r t = q t →
      HasDerivAt u (tau * p t * (1 - u t ^ 2) + e3 t) t := by
    intro t ht hq hr1 hrr
    have h0 := (hder t ht).hasDerivWithinAt (s := Set.univ)
    have bd : HasDerivAt b (-(q t • (rho • b t - tau • c t) + lam • b t)
        + Mx (x t) *ᵥ (k t • a t + er t)) t := by
      refine hasDerivAt_pi.2 fun i => ?_
      have hB : ∀ j, HasDerivAt (fun s => (x s).2.1 i j)
          (-((rho * b t i - tau * c t i) * a t j + lam * (x t).2.1 i j)) t := fun j =>
        (dt_B h0 i j).hasDerivAt univ_mem
      have hs : HasDerivAt (fun s => ∑ j, (x s).2.1 i j * a s j)
          (∑ j, (-((rho * b t i - tau * c t i) * a t j + lam * (x t).2.1 i j) * a t j
            + (x t).2.1 i j * (k t • a t + er t) j)) t :=
        HasDerivAt.fun_sum fun j _ => (hB j).fun_mul (hasDerivAt_pi.1 (ad t ht hq) j)
      refine hs.congr_deriv ?_
      have e : q t * (rho * b t i - tau * c t i) + lam * b t i
          = ∑ j, ((rho * b t i - tau * c t i) * a t j + lam * (x t).2.1 i j) * a t j := by
        have eb : b t i = ∑ j, (x t).2.1 i j * a t j := rfl
        have eq : q t = ∑ j, a t j * a t j := rfl
        conv_rhs => arg 2; ext j; rw [add_mul, mul_assoc, mul_assoc lam]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← eb, ← eq, mul_comm (q t)]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [e, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have Nd : HasDerivAt (fun s => a s ⬝ᵥ b s)
        ((a t ⬝ᵥ b t) * (2 * k t - rho * q t - lam) + tau * q t * (c t ⬝ᵥ a t)
          + er t ⬝ᵥ (b t + (Mx (x t))ᵀ *ᵥ a t)) t := by
      refine (hasDerivAt_dot (ad t ht hq) bd).congr_deriv ?_
      have h1 : a t ⬝ᵥ (Mx (x t) *ᵥ (k t • a t + er t))
          = k t * (a t ⬝ᵥ b t) + er t ⬝ᵥ ((Mx (x t))ᵀ *ᵥ a t) := by
        rw [mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [dot_Mx, dotProduct_comm]
      simp only [dotProduct_add, dotProduct_neg, dotProduct_sub, dotProduct_smul, add_dotProduct,
        smul_dotProduct, smul_eq_mul, h1, dotProduct_comm (a t) (c t)]
      ring
    have hrd := (qdv t ht hq).sqrt hq.ne'
    refine (Nd.fun_div ((qdv t ht hq).fun_mul hrd) (mul_pos hq hr1).ne').congr_deriv ?_
    change (_ * (q t * r t) - (a t ⬝ᵥ b t) * ((2 * k t * q t + 2 * (a t ⬝ᵥ er t)) * r t
        + q t * ((2 * k t * q t + 2 * (a t ⬝ᵥ er t)) / (2 * r t)))) / (q t * r t) ^ 2 = _
    have hkk : k t = -rho * q t + tau * p t * u t + tau * (b t ⬝ᵥ cp t) / q t - lam := by
      simp only [hk]; rw [bcp t hq hr1 hrr]; field_simp; ring
    have hN : a t ⬝ᵥ b t = u t * (q t * r t) := by
      simp only [hu]; field_simp
    have hac : c t ⬝ᵥ a t = p t * r t := by
      simp only [hp]; field_simp
    simp only [he3, dotProduct_zero, zero_add]
    rw [hN, hac, hkk, ← hrr]; field_simp; ring
  -- the orthogonal part of the target
  have bcpc : EB (fun t => b t ⬝ᵥ cp t) := dotEB _ _ bc cpc
  have aerES := dotES _ ac
  have cperES := dotES _ cpc
  set zz := fun t => cp t ⬝ᵥ cp t with hzz
  have zES : ES zz := by
    have herr : ES (fun t => -2 * m t * (cp t ⬝ᵥ er t)) :=
      ((EB.const (-2)).mul mc).mul_ES cperES
    refine ES.of_decay (z' := fun t => -2 * kap * zz t + -2 * m t * (cp t ⬝ᵥ er t)) (al := 2 * kap)
      (by positivity) herr ?_ (Eventually.of_forall fun t => dot_nonneg _)
      (Eventually.of_forall fun t => by simp)
    filter_upwards [facts] with t hf
    obtain ⟨ht, hq, -, -, -, hr1, -, hrr⟩ := hf
    have md := (acdv t ht hq).fun_div (qdv t ht hq) hq.ne'
    set m' := ((kap * (q t - c t ⬝ᵥ a t) + k t * (c t ⬝ᵥ a t) + c t ⬝ᵥ er t) * q t
      - (c t ⬝ᵥ a t) * (2 * k t * q t + 2 * (a t ⬝ᵥ er t))) / q t ^ 2 with hm'
    have cpd : HasDerivAt cp (kap • (a t - c t) - (m' • a t + m t • (k t • a t + er t))) t := by
      refine hasDerivAt_pi.2 fun i => ?_
      have hci := hasDerivAt_pi.1 (cd t ht) i
      have hai := hasDerivAt_pi.1 (ad t ht hq) i
      exact (hci.fun_sub (md.fun_mul hai)).congr_deriv (by simp [hm]; ring)
    have perp : cp t ⬝ᵥ a t = 0 := by
      simp only [hcp, sub_dotProduct, smul_dotProduct, smul_eq_mul, hm]
      change c t ⬝ᵥ a t - (c t ⬝ᵥ a t) / q t * q t = 0
      field_simp; ring
    have pc' : cp t ⬝ᵥ c t = zz t := by
      have : c t = cp t + m t • a t := by simp [hcp]
      conv_lhs => arg 2; rw [this]
      rw [dotProduct_add, dotProduct_smul, perp, smul_zero, add_zero]
    refine (hasDerivAt_dot cpd cpd).congr_deriv ?_
    rw [dotProduct_comm (_ - _) (cp t)]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, perp, pc']
    ring
  have cpES : ∀ i, ES (fun t => cp t i) := fun i => by
    refine zES.sqrt.of_le (Eventually.of_forall fun t => ?_)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact abs_le_sqrt_dot _ _
  have bcpES : ES (fun t => b t ⬝ᵥ cp t) := by
    exact ES.sum _ fun i _ => (bc i).mul_ES (cpES i)
  have e1ES : ES e1 := by
    exact ((((EB.const tau).mul_ES bcpES).mul_EB rc).mul_EB iqc).add (aerES.mul_EB irc)
  have e2ES : ES e2 := cperES.mul_EB irc
  have e3ES : ES e3 := by
    have h1 : ES (fun t => er t ⬝ᵥ (b t + (Mx (x t))ᵀ *ᵥ a t)) := by
      refine ES.sum _ fun i _ => (erES i).mul_EB ((bc i).add ?_)
      exact EB.sum _ fun j _ => (Bc j i).mul (ac j)
    have h2 := (h1.mul_EB (iqc.mul irc)).sub ((((EB.const tau).mul uc).mul_ES bcpES).mul_EB iqc)
    have h3 := h2.sub ((((EB.const 3).mul uc).mul_ES aerES).mul_EB iqc)
    refine h3.of_le (Eventually.of_forall fun t => le_of_eq ?_)
    simp only [he3, dotProduct_zero, zero_add]
  -- `p` is eventually bounded away from zero
  have prc : ∀ᶠ t in atTop, r0 / 2 ≤ p t := by
    refine eventually_ge_of (f' := fun t => kap * (r t - p t) + e2 t) (d := kap * r0 / 4) (by positivity)
      pc (facts.mono fun t h => pdv t h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2) ?_
    filter_upwards [facts, e2ES.tendsto.eventually
      (lt_mem_nhds (show -(kap * r0 / 4) < 0 by have := mul_pos hkap hr00; linarith))] with t h he hle
    have := mul_le_mul_of_nonneg_left (show r0 / 2 ≤ r t - p t by linarith [h.2.2.2.2.2.2.1]) hkap.le
    linarith
  -- `u` converges, and its limit is `1`
  have u2 : ∀ᶠ t in atTop, u t ^ 2 ≤ 1 + d t * q0⁻¹ := by
    filter_upwards [facts] with t h
    obtain ⟨-, hq, hqlo, -, -, hr1, -, hrr⟩ := h
    have h1 := cs_dot (a t) (b t)
    have h2 := norm_Mv_le (x t) (a t)
    have h3 : (a t ⬝ᵥ b t) ^ 2 ≤ q t * ((q t + d t) * q t) := h1.trans (mul_le_mul_of_nonneg_left h2 hq.le)
    have h4 : u t ^ 2 = (a t ⬝ᵥ b t) ^ 2 / (q t * (q t * q t)) := by
      simp only [hu]; rw [div_pow, mul_pow, sq (r t), hrr]; ring
    have h5 : u t ^ 2 ≤ 1 + d t / q t := by
      rw [h4, div_le_iff₀ (by positivity)]
      refine h3.trans (le_of_eq ?_)
      field_simp
    refine h5.trans ?_
    rw [div_eq_mul_inv]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (inv_anti₀ hq0 hqlo) (ddE_nonneg _))
  have udF : ∀ᶠ t in atTop, HasDerivAt u (tau * p t * (1 - u t ^ 2) + e3 t) t :=
    facts.mono fun t h => udv t h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  obtain ⟨L, hL⟩ : ∃ L, Tendsto u atTop (𝓝 L) := by
    obtain ⟨M, hM⟩ := uc
    have hlow2 : ES (fun t => |e3 t| + |tau * p t * (d t * q0⁻¹)|) := by
      have a1 : ES (fun t => |e3 t|) := e3ES.of_le (by simp)
      have a2 : ES (fun t => tau * p t * (d t * q0⁻¹)) :=
        ((EB.const tau).mul pc).mul_ES (dES.mul_EB (EB.const q0⁻¹))
      exact a1.add (a2.of_le (by simp))
    obtain ⟨mu, K, hmu, hK⟩ := hlow2
    refine tendsto_of_deriv_ge (K := |K|) (M := M) hmu (abs_nonneg _) udF
      (hM.mono fun t h => (le_abs_self _).trans h) ?_
    filter_upwards [hK, u2, prc] with t hK hu2 hpt
    have hp0 : 0 ≤ tau * p t := mul_nonneg htau.le (le_trans (by positivity) hpt)
    have h1 : -(tau * p t * (d t * q0⁻¹)) ≤ tau * p t * (1 - u t ^ 2) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) hp0
    have h2 := hK.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
    have h3 := (le_abs_self (|e3 t| + |tau * p t * (d t * q0⁻¹)|)).trans h2
    linarith [neg_abs_le (e3 t), le_abs_self (tau * p t * (d t * q0⁻¹))]
  have hL1 : L ^ 2 ≤ 1 := by
    have h1 : Tendsto (fun t => 1 + d t * q0⁻¹) atTop (𝓝 (1 + 0 * q0⁻¹)) :=
      (dES.tendsto.mul_const _).const_add 1
    rw [zero_mul, add_zero] at h1
    exact le_of_tendsto_of_tendsto (hL.pow 2) h1 u2
  have hL2 : L ^ 2 = 1 := by
    refine le_antisymm hL1 (le_of_not_gt fun hlt => ?_)
    obtain ⟨M, hM⟩ := uc
    set g := 1 - L ^ 2 with hg'
    have hg0 : 0 < g := by linarith
    set dlt := tau * (r0 / 2) * (g / 2) with hdlt
    have hdlt0 : 0 < dlt := by positivity
    refine no_drift udF hM (show 0 < dlt / 2 by positivity) ?_
    have h1 : ∀ᶠ t in atTop, g / 2 < 1 - u t ^ 2 :=
      ((hL.pow 2).const_sub 1).eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, prc, e3ES.tendsto.eventually (lt_mem_nhds (show -(dlt / 2) < 0 by linarith))]
      with t h1 h2 h3
    have : dlt ≤ tau * p t * (1 - u t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 htau.le) h1.le (by positivity)
        (mul_nonneg htau.le (le_trans (by positivity) h2))
    linarith
  have hLone : L = 1 := by
    rcases sq_eq_one_iff.1 hL2 with h1 | h1
    · exact h1
    exfalso
    obtain ⟨M, hM⟩ := rc
    refine no_drift (c := lam * r0 / 2)
      (f := fun t => -r t) (f' := fun t => -(r t * (tau * u t * p t - rho * r t ^ 2 - lam) + e1 t))
      (M := M) (facts.mono fun t h => (rdv t h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2).neg)
      (hM.mono fun t h => by rwa [abs_neg]) (by positivity) ?_
    filter_upwards [facts, prc, hL.eventually (gt_mem_nhds (show L < 0 by rw [h1]; norm_num)),
      e1ES.tendsto.eventually (gt_mem_nhds (show 0 < lam * r0 / 2 by positivity))] with t h hpt hut he
    have hr1 := h.2.2.2.2.2.1
    have h2 : tau * u t * p t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos htau.le hut.le)
        (le_trans (by positivity) hpt)
    have h3 : r t * (tau * u t * p t - rho * r t ^ 2 - lam) ≤ r t * (-lam) := by
      refine mul_le_mul_of_nonneg_left ?_ hr1.le
      have := mul_nonneg hrho.le (sq_nonneg (r t))
      linarith
    have h4 := mul_le_mul_of_nonneg_left h.2.2.2.2.2.2.1 hlam.le
    linarith
  rw [hLone] at hL
  -- exponential rate of `u`
  have wES : ES (fun t => 1 - u t) := by
    set m0 := tau * (r0 / 2) with hm0
    have hm00 : 0 < m0 := by positivity
    have zES' : ES (fun t => (1 - u t) ^ 2) := by
      refine ES.of_decay (e := fun t => e3 t * (e3 t * m0⁻¹))
        (z' := fun t => 2 * (1 - u t) * -(tau * p t * (1 - u t ^ 2) + e3 t)) (al := m0) hm00
        (e3ES.mul_EB (e3ES.eb.mul (EB.const _))) ?_ (Eventually.of_forall fun t => sq_nonneg _) ?_
      · filter_upwards [udF] with t h
        exact ((h.const_sub 1).fun_pow 2).congr_deriv (by push_cast; ring)
      · filter_upwards [prc, hL.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h1 h2
        have h3 : m0 ≤ tau * p t * (1 + u t) := by
          have a1 : m0 ≤ tau * p t := mul_le_mul_of_nonneg_left h1 htau.le
          exact a1.trans (le_mul_of_one_le_right (hm00.le.trans a1) (by linarith))
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (1 - u t))
        have h5 : 0 ≤ (m0 * (1 - u t) + e3 t) ^ 2 * m0⁻¹ := mul_nonneg (sq_nonneg _) (by positivity)
        have h6 : (m0 * (1 - u t) + e3 t) ^ 2 * m0⁻¹
            = m0 * (1 - u t) ^ 2 + 2 * (1 - u t) * e3 t + e3 t * (e3 t * m0⁻¹) := by
          field_simp; ring
        nlinarith
    refine zES'.sqrt.of_le (Eventually.of_forall fun t => ?_)
    rw [Real.sqrt_sq_eq_abs, abs_abs]
  -- the energy
  set F := fun t => tau * p t - rho * r t ^ 2 - lam with hF
  set V := fun t => rho * r t ^ 3 / 3 + lam * r t + tau * p t ^ 2 / 2 - tau * r t * p t with hV
  set W := fun t => r t * F t ^ 2 + tau * kap * (p t - r t) ^ 2 with hW
  set ee := fun t => F t * tau * r t * p t * (1 - u t) - F t * e1 t + tau * (p t - r t) * e2 t with hee
  have Fc : EB F := by
    have := (((EB.const tau).mul pc).sub ((EB.const rho).mul (rc.mul rc))).sub (EB.const lam)
    simpa only [hF, sq] using this
  have eeES : ES ee := by
    have h1 := ((((Fc.mul (EB.const tau)).mul rc).mul pc).mul_ES wES).sub (Fc.mul_ES e1ES)
    exact h1.add (((EB.const tau).mul (pc.sub rc)).mul_ES e2ES)
  have Vd : ∀ᶠ t in atTop, HasDerivAt V (-W t + ee t) t := by
    filter_upwards [facts] with t h
    obtain ⟨ht, hq, -, -, -, hr1, -, hrr⟩ := h
    have hr' := rdv t ht hq hr1 hrr
    have hp' := pdv t ht hq hr1 hrr
    have := (((((hr'.fun_pow 3).const_mul rho).div_const 3).fun_add (hr'.const_mul lam)).fun_add
      (((hp'.fun_pow 2).const_mul tau).div_const 2)).fun_sub ((hr'.const_mul tau).fun_mul hp')
    refine this.congr_deriv ?_
    simp only [hW, hee, hF]; push_cast; ring
  have Vc : EB V := by
    have h1 := (((EB.const rho).mul (rc.mul (rc.mul rc))).mul (EB.const 3⁻¹)).add ((EB.const lam).mul rc)
    have h2 := h1.add (((EB.const tau).mul (pc.mul pc)).mul (EB.const 2⁻¹))
    have h3 := h2.sub (((EB.const tau).mul rc).mul pc)
    obtain ⟨M, hM⟩ := h3
    refine ⟨M, hM.mono fun t h => ?_⟩
    have : V t = rho * (r t * (r t * r t)) * 3⁻¹ + lam * r t + tau * (p t * p t) * 2⁻¹
        - tau * r t * p t := by simp only [hV]; ring
    rw [this]; exact h
  have Wnn : ∀ᶠ t in atTop, 0 ≤ W t := facts.mono fun t h =>
    add_nonneg (mul_nonneg h.2.2.2.2.2.1.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg htau.le hkap.le) (sq_nonneg _))
  obtain ⟨Vl, hVl⟩ : ∃ Vl, Tendsto V atTop (𝓝 Vl) := by
    obtain ⟨mu, K, hmu, hK⟩ := eeES
    obtain ⟨M, hM⟩ := Vc
    obtain ⟨Vl, hVl⟩ := tendsto_of_deriv_ge (f := fun t => -V t) (f' := fun t => -(-W t + ee t))
      (K := |K|) (M := M) hmu (abs_nonneg _) (Vd.mono fun t h => h.neg)
      (hM.mono fun t h => (neg_le_abs _).trans h) (by
        filter_upwards [hK, Wnn] with t h1 h2
        have h3 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
        linarith [le_abs_self (ee t)])
    exact ⟨-Vl, by simpa using hVl.neg⟩
  -- the dissipation is eventually Lipschitz, hence tends to zero
  have lipEB : ∀ (f f' : ℝ → ℝ), (∀ᶠ t in atTop, HasDerivAt f (f' t) t) → EB f' →
      ∃ T K, 0 < K ∧ ∀ s t, T ≤ s → T ≤ t → |f s - f t| ≤ K * |s - t| := by
    intro f f' hd ⟨M, hM⟩
    obtain ⟨T, hT'⟩ := eventually_atTop.1 (hd.and hM)
    refine ⟨T, |M| + 1, by positivity, fun s t hs ht => ?_⟩
    have := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := |M| + 1)
      (fun y hy => (hT' y hy).1.hasDerivWithinAt)
      (fun y hy => (hT' y hy).2.trans ((le_abs_self M).trans (by linarith))) ht hs
    simpa only [Real.norm_eq_abs] using this
  have rdc : EB (fun t => r t * (tau * u t * p t - rho * r t ^ 2 - lam) + e1 t) := by
    have := rc.mul (((((EB.const tau).mul uc).mul pc).sub ((EB.const rho).mul (rc.mul rc))).sub
      (EB.const lam))
    simpa only [sq] using this.add e1ES.eb
  have pdc : EB (fun t => kap * (r t - p t) + e2 t) := ((EB.const kap).mul (rc.sub pc)).add e2ES.eb
  have rdF : ∀ᶠ t in atTop, HasDerivAt r (r t * (tau * u t * p t - rho * r t ^ 2 - lam) + e1 t) t :=
    facts.mono fun t h => rdv t h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  have pdF : ∀ᶠ t in atTop, HasDerivAt p (kap * (r t - p t) + e2 t) t :=
    facts.mono fun t h => pdv t h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  have W0 : Tendsto W atTop (𝓝 0) := by
    set r' := fun t => r t * (tau * u t * p t - rho * r t ^ 2 - lam) + e1 t with hr'
    set p' := fun t => kap * (r t - p t) + e2 t with hp'
    set F' := fun t => tau * p' t - rho * (2 * r t * r' t) with hF'
    set W' := fun t => r' t * F t ^ 2 + r t * (2 * F t * F' t) + tau * kap * (2 * (p t - r t) * (p' t - r' t))
      with hW'
    have F'c : EB F' := ((EB.const tau).mul pdc).sub
      ((EB.const rho).mul (((EB.const 2).mul rc).mul rdc))
    have W'c : EB W' := by
      have h1 := (rdc.mul (Fc.mul Fc)).add (rc.mul (((EB.const 2).mul Fc).mul F'c))
      have h2 := h1.add ((EB.const (tau * kap)).mul (((EB.const 2).mul (pc.sub rc)).mul (pdc.sub rdc)))
      simpa only [hW', sq] using h2
    have Wd : ∀ᶠ t in atTop, HasDerivAt W (W' t) t := by
      filter_upwards [rdF, pdF] with t h1 h2
      have hFd : HasDerivAt F (F' t) t := by
        refine (((h2.const_mul tau).fun_sub ((h1.fun_pow 2).const_mul rho)).sub_const lam).congr_deriv ?_
        simp only [hF', hr', hp']; push_cast; ring
      refine ((h1.fun_mul (hFd.fun_pow 2)).fun_add (((h2.fun_sub h1).fun_pow 2).const_mul (tau * kap))
        ).congr_deriv ?_
      simp only [hW', hr', hp']; push_cast; ring
    obtain ⟨T, K, hK, hlip⟩ := lipEB W W' Wd W'c
    exact tendsto_zero_of_energy (V' := fun t => -W t + ee t) hVl Vd (Eventually.of_forall fun t => le_rfl)
      eeES.tendsto Wnn hK ⟨T, hlip⟩
  have tk : 0 < tau * kap := mul_pos htau hkap
  have pr0 : Tendsto (fun t => p t - r t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => (p t - r t) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) (g := fun t => W t * (tau * kap)⁻¹)
        ?_ (by simpa using W0.mul_const (tau * kap)⁻¹)
      filter_upwards [facts] with t h
      rw [← div_eq_mul_inv, le_div_iff₀ tk]
      have := mul_nonneg h.2.2.2.2.2.1.le (sq_nonneg (F t))
      simp only [hW]; linarith
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using h1.sqrt
  have F0 : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => F t ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) (g := fun t => W t * r0⁻¹)
        ?_ (by simpa using W0.mul_const r0⁻¹)
      filter_upwards [facts] with t h
      rw [← div_eq_mul_inv, le_div_iff₀ hr00]
      have := mul_nonneg tk.le (sq_nonneg (p t - r t))
      have := mul_le_mul_of_nonneg_left h.2.2.2.2.2.2.1 (sq_nonneg (F t))
      simp only [hW]; linarith
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using h1.sqrt
  obtain ⟨z, hz, hrz⟩ : ∃ z, rho * z ^ 2 - tau * z + lam = 0 ∧ Tendsto r atTop (𝓝 z) := by
    refine tendsto_root hrho (rdF.mono fun t h => h.continuousAt) ?_
    have := (pr0.const_mul tau).sub F0
    rw [mul_zero, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hF]; ring
  have hz0 : 0 < z := hr00.trans_le (ge_of_tendsto hrz (facts.mono fun t h => h.2.2.2.2.2.2.1))
  have hpz : Tendsto p atTop (𝓝 z) := by
    have := pr0.add hrz
    rw [zero_add] at this
    exact this.congr fun t => by ring
  -- the direction of the encoder
  have dirc : ∀ i, ∃ e, Tendsto (fun t => a t i / r t) atTop (𝓝 e) := by
    intro i
    refine tendsto_of_ES (f' := fun t => (er t i - (a t ⬝ᵥ er t) * (q t)⁻¹ * a t i) * (r t)⁻¹) ?_
      (by simpa only [div_eq_mul_inv] using (ac i).mul irc)
      (((erES i).sub ((aerES.mul_EB iqc).mul_EB (ac i))).mul_EB irc)
    filter_upwards [facts] with t h
    obtain ⟨ht, hq, -, -, -, hr1, -, hrr⟩ := h
    have hai := hasDerivAt_pi.1 (ad t ht hq) i
    refine (hai.fun_div (rdv t ht hq hr1 hrr) hr1.ne').congr_deriv ?_
    have hkk : k t = -rho * q t + tau * p t * u t + tau * (b t ⬝ᵥ cp t) / q t - lam := by
      simp only [hk]; rw [bcp t hq hr1 hrr]; field_simp; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1]
    rw [hkk, ← hrr]; field_simp; ring
  choose e he using dirc
  have he1' : e ⬝ᵥ e = 1 := by
    have h1 : Tendsto (fun t => ∑ i, (a t i / r t) * (a t i / r t)) atTop (𝓝 (e ⬝ᵥ e)) :=
      tendsto_finsetSum _ fun i _ => (he i).mul (he i)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [facts] with t h
    obtain ⟨-, hq, -, -, -, hr1, -, hrr⟩ := h
    have : ∑ i, (a t i / r t) * (a t i / r t) = q t / (r t * r t) := by
      simp only [hqq, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hrr, div_self hq.ne']
  have haz : ∀ i, Tendsto (fun t => a t i) atTop (𝓝 (z * e i)) := by
    intro i
    refine (hrz.mul (he i)).congr' ?_
    filter_upwards [facts] with t h
    have := h.2.2.2.2.2.1.ne'
    field_simp
  have hcz : ∀ i, Tendsto (fun t => c t i) atTop (𝓝 (z * e i)) := by
    intro i
    have := (cpES i).tendsto.add (hpz.mul (he i))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [facts] with t h
    obtain ⟨-, hq, -, -, -, hr1, -, hrr⟩ := h
    simp only [hcp, hm, hp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hrr]; field_simp; ring
  -- the predictor
  have hbz : ∀ i, Tendsto (fun t => b t i) atTop (𝓝 (z * z * e i)) := by
    intro i
    set v := fun t => b t - (u t * r t) • a t with hv
    have vv : Tendsto (fun t => v t ⬝ᵥ v t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => q t * q t * (1 - u t ^ 2) + a t ⬝ᵥ (De (x t) *ᵥ a t)) atTop (𝓝 0) := by
        have s1 : ES (fun t => q t * q t * ((1 - u t) * (1 + u t))) :=
          (qc.mul qc).mul_ES (wES.mul_EB ((EB.const 1).add uc))
        have s2 : ES (fun t => a t ⬝ᵥ (De (x t) *ᵥ a t)) := by
          exact ES.sum _ fun i _ => (ac i).mul_ES (DaES i)
        exact ((s1.add s2).of_le (Eventually.of_forall fun t => le_of_eq (by ring_nf))).tendsto
      refine h1.congr' ?_
      filter_upwards [facts] with t h
      obtain ⟨-, hq, -, -, -, hr1, -, hrr⟩ := h
      have hN : a t ⬝ᵥ b t = u t * (q t * r t) := by
        simp only [hu]; field_simp
      have hbn : b t ⬝ᵥ b t = q t ^ 2 + a t ⬝ᵥ (De (x t) *ᵥ a t) := norm_Mv (x t) (a t)
      have ha : a t ⬝ᵥ a t = q t := rfl
      simp only [hv, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (b t) (a t), hbn, hN, ha]
      rw [← hrr]; ring
    have vi : Tendsto (fun t => v t i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => Real.sqrt (v t ⬝ᵥ v t)) (fun t => abs_le_sqrt_dot _ _) ?_
      simpa using vv.sqrt
    have := vi.add ((hL.mul hrz).mul (haz i))
    rw [zero_add, one_mul, ← mul_assoc] at this
    refine this.congr fun t => ?_
    simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hBz : ∀ i j, Tendsto (fun t => (x t).2.1 i j) atTop (𝓝 (z * e i * e j)) := by
    intro i j
    set v : ℝ → n → ℝ := fun t => Pi.single j 1 - (a t j / q t) • a t with hv
    have vperp : ∀ t, 0 < q t → a t ⬝ᵥ v t = 0 := by
      intro t hq
      simp only [hv, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
      change a t j - a t j / q t * q t = 0
      field_simp; ring
    have vc : ∀ k, EB (fun t => v t k) := fun k => by
      have := (EB.const ((Pi.single j (1:ℝ) : n → ℝ) k)).sub (((ac j).mul iqc).mul (ac k))
      simpa only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv] using this
    have Bv : Tendsto (fun t => (Mx (x t) *ᵥ v t) i) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => v t ⬝ᵥ (De (x t) *ᵥ v t)) atTop (𝓝 0) := by
        have : ES (fun t => (ddE (x t)) * (v t ⬝ᵥ v t)) := dES.mul_EB (dotEB _ _ vc vc)
        exact (this.of_le (Eventually.of_forall fun t =>
          (quad_De (x t) (v t)).trans (le_abs_self _))).tendsto
      refine squeeze_zero_norm' (a := fun t => Real.sqrt (v t ⬝ᵥ (De (x t) *ᵥ v t))) ?_
        (by simpa using h1.sqrt)
      filter_upwards [facts] with t h
      refine (abs_le_sqrt_dot _ _).trans (Real.sqrt_le_sqrt (le_of_eq ?_))
      rw [norm_Mv]
      change (a t ⬝ᵥ v t) ^ 2 + _ = _
      rw [vperp t h.2.1]; ring
    have hq : Tendsto q atTop (𝓝 (z * z)) := (hrz.mul hrz).congr' (facts.mono fun t h => h.2.2.2.2.2.2.2)
    have := Bv.add ((hbz i).mul ((haz j).div hq (mul_pos hz0 hz0).ne'))
    have h2 : (0:ℝ) + z * z * e i * (z * e j / (z * z)) = z * e i * e j := by
      have := hz0.ne'; field_simp; ring
    rw [h2] at this
    refine this.congr fun t => ?_
    have : (Mx (x t) *ᵥ v t) i = (x t).2.1 i j - a t j / q t * b t i := by
      simp only [hv, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one]
      rfl
    simp only [Pi.div_apply]
    rw [this]; ring
  refine ⟨z, e, hz0, hz, he1', ?_⟩
  refine (tendsto_pi_nhds.2 fun i => ?_).prodMk_nhds
    ((tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hBz i j).prodMk_nhds
      (tendsto_pi_nhds.2 fun i => ?_))
  · simpa using haz i
  · simpa using hcz i

/-! ### All signs of `τ` -/

lemma flip_E {rho tau lam kap : ℝ} {x : ℝ → StE n} {J : Set ℝ} (h : IsT rho tau lam kap x J) :
    IsT rho (-tau) lam kap (fun t => ((x t).1, -(x t).2.1, (x t).2.2)) J := by
  intro t ht
  have h0 := h t ht
  refine (dt_a h0).prodMk ((hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j =>
    (dt_B h0 i j).neg).prodMk (dt_c h0)) |>.congr_deriv ?_
  have eM : Mx ((x t).1, -(x t).2.1, (x t).2.2) = -Mx (x t) := rfl
  have eR : Re rho (-tau) ((x t).1, -(x t).2.1, (x t).2.2) = -Re rho tau (x t) := by
    simp only [Re, eM, neg_mulVec, smul_neg, neg_smul]; abel
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [vfE, eR, eM, transpose_neg, neg_mulVec, mulVec_neg, neg_neg]
  · funext i j
    change -(vfE rho tau lam kap (x t)).2.1 i j = _
    simp only [vfE, eR, Pi.neg_apply]; ring

lemma convE {rho tau lam kap : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam) (hkap : 0 < kap)
    {x : ℝ → StE n} (h : IsT rho tau lam kap x (Ici 0)) :
    Tendsto x atTop (𝓝 0) ∨
    ∃ (z : ℝ) (e : n → ℝ), 0 < z ∧ rho * z ^ 2 - |tau| * z + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      Tendsto x atTop (𝓝 (z • e, fun i j => (SignType.sign tau : ℝ) * (z * e i * e j), z • e)) := by
  by_cases hlow : ∃ q0 : ℝ, 0 < q0 ∧ ∀ᶠ t in atTop, q0 ≤ (x t).1 ⬝ᵥ (x t).1
  · obtain ⟨q0, hq0, hlow⟩ := hlow
    right
    rcases lt_or_gt_of_ne htau with hneg | hpos
    · obtain ⟨z, e, hz, hr, he, ht⟩ :=
        main_E hrho (neg_pos.2 hneg) hlam hkap (flip_E h) hq0 hlow
      refine ⟨z, e, hz, by rwa [abs_of_neg hneg], he, ?_⟩
      have := ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.neg.prodMk_nhds ht.snd_nhds.snd_nhds)
      simp only [neg_neg] at this
      rw [sign_neg hneg]
      have e2 : (fun i j => ((SignType.neg : SignType) : ℝ) * (z * e i * e j))
          = -(fun i j => z * e i * e j) := by
        funext i j; simp
      rw [show (SignType.neg : SignType) = -1 from rfl] at e2
      rw [e2]; exact this
    · obtain ⟨z, e, hz, hr, he, ht⟩ := main_E hrho hpos hlam hkap h hq0 hlow
      refine ⟨z, e, hz, by rwa [abs_of_pos hpos], he, ?_⟩
      simpa [sign_pos hpos] using ht
  · left
    push Not at hlow
    have hl : ∀ q0 : ℝ, 0 < q0 → ¬ ∀ᶠ t in atTop, q0 ≤ (x t).1 ⬝ᵥ (x t).1 := fun q0 hq0 hc => by
      obtain ⟨t, h1, h2⟩ := ((hlow q0 hq0).and_eventually hc).exists
      linarith
    obtain ⟨h1, h2, h3⟩ := sink_E hrho hlam hkap h hl
    have coord : ∀ (f : ℝ → n → ℝ), Tendsto (fun t => f t ⬝ᵥ f t) atTop (𝓝 0) → ∀ i,
        Tendsto (fun t => f t i) atTop (𝓝 0) := by
      intro f hf i
      refine squeeze_zero_norm (a := fun t => Real.sqrt (f t ⬝ᵥ f t)) (fun t => abs_le_sqrt_dot _ _) ?_
      simpa using hf.sqrt
    have hB : ∀ i j, Tendsto (fun t => (x t).2.1 i j) atTop (𝓝 0) := by
      intro i j
      have h4 := h1.add h3
      rw [add_zero] at h4
      refine squeeze_zero_norm (a := fun t => Real.sqrt ((x t).1 ⬝ᵥ (x t).1 + ddE (x t)))
        (fun t => Real.abs_le_sqrt (entry_le (x t) i j)) ?_
      simpa using h4.sqrt
    refine (tendsto_pi_nhds.2 fun i => ?_).prodMk_nhds
      ((tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hB i j).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => ?_))
    · exact coord _ h1 i
    · exact coord _ h2 i

/-! ## Existence -/

lemma contDiff_vfE (rho tau lam kap : ℝ) : ContDiff ℝ 1 (vfE (n := n) rho tau lam kap) := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · refine contDiff_pi.2 fun i => ?_
    simp only [Re, Mx, mulVec, dotProduct, transpose_apply, of_apply, Pi.neg_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Re, Mx, mulVec, dotProduct, of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · fun_prop

/-- Truncation of every coordinate to `[-K, K]`. -/
def clampS (K : ℝ) (x : StE n) : StE n :=
  (fun i => max (-K) (min K (x.1 i)), fun i j => max (-K) (min K (x.2.1 i j)),
    fun i => max (-K) (min K (x.2.2 i)))

lemma clampS_lip (K : ℝ) : LipschitzWith 1 (clampS (n := n) K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq (x := x), Prod.dist_eq, Prod.dist_eq (x := x.2)]
  refine max_le_max ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) (max_le_max
    ((dist_pi_le_iff dist_nonneg).2 fun i => (dist_pi_le_iff dist_nonneg).2 fun j => ?_)
    ((dist_pi_le_iff dist_nonneg).2 fun i => ?_))
  · exact (clamp_dist _ _ _).trans (dist_le_pi_dist x.1 y.1 i)
  · exact (clamp_dist _ _ _).trans ((dist_le_pi_dist (x.2.1 i) (y.2.1 i) j).trans
      (dist_le_pi_dist x.2.1 y.2.1 i))
  · exact (clamp_dist _ _ _).trans (dist_le_pi_dist x.2.2 y.2.2 i)

lemma normE_le {x : StE n} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, |x.1 i| ≤ C) (hB : ∀ i j, |x.2.1 i j| ≤ C)
    (hc : ∀ i, |x.2.2 i| ≤ C) : ‖x‖ ≤ C :=
  norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hC).2 ha, norm_prod_le_iff.2
    ⟨(pi_norm_le_iff_of_nonneg hC).2 fun i => (pi_norm_le_iff_of_nonneg hC).2 (hB i),
      (pi_norm_le_iff_of_nonneg hC).2 hc⟩⟩

lemma clampS_eq {K : ℝ} {x : StE n} (hx : ‖x‖ ≤ K) : clampS K x = x := by
  have hc : ∀ a : ℝ, |a| ≤ K → max (-K) (min K a) = a := fun a ha => by
    rw [min_eq_right (abs_le.1 ha).2, max_eq_right (abs_le.1 ha).1]
  have h1 : ∀ i, |x.1 i| ≤ K := fun i => ((norm_le_pi_norm x.1 i).trans (norm_fst_le x)).trans hx
  have h2 : ∀ i j, |x.2.1 i j| ≤ K := fun i j =>
    (((norm_le_pi_norm (x.2.1 i) j).trans (norm_le_pi_norm x.2.1 i)).trans
      ((norm_fst_le x.2).trans (norm_snd_le x))).trans hx
  have h3 : ∀ i, |x.2.2 i| ≤ K := fun i =>
    ((norm_le_pi_norm x.2.2 i).trans ((norm_snd_le x.2).trans (norm_snd_le x))).trans hx
  exact Prod.ext (funext fun i => hc _ (h1 i)) (Prod.ext
    (funext fun i => funext fun j => hc _ (h2 i j)) (funext fun i => hc _ (h3 i)))

/-- An a priori bound for the state. -/
noncomputable def CbE (rho tau : ℝ) (x : StE n) : ℝ :=
  N0 rho tau x + Real.sqrt (N0 rho tau x ^ 2 + ddE x)

lemma N0_nonneg {rho tau : ℝ} (hrho : 0 < rho) (x : StE n) : 0 ≤ N0 rho tau x := by
  have := ddE_nonneg x
  unfold N0; positivity

lemma norm_trajE {rho tau lam kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap) {x : ℝ → StE n}
    {T : ℝ} (h : IsT rho tau lam kap x (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ CbE rho tau (x 0) := by
  have hN := N0_nonneg (tau := tau) hrho (x 0)
  have hs := Real.sqrt_nonneg (N0 rho tau (x 0) ^ 2 + ddE (x 0))
  have hb := box_bound hrho hlam hkap h t ht
  have h1 : ∀ v : n → ℝ, v ⬝ᵥ v ≤ N0 rho tau (x 0) ^ 2 → ∀ i, |v i| ≤ CbE rho tau (x 0) := by
    intro v hv i
    refine (abs_le_sqrt_dot v i).trans ((Real.sqrt_le_sqrt hv).trans ?_)
    rw [Real.sqrt_sq hN]; exact le_add_of_nonneg_right hs
  refine normE_le (add_nonneg hN hs) (h1 _ hb.1) (fun i j => ?_) (h1 _ hb.2)
  refine (Real.abs_le_sqrt ((entry_le (x t) i j).trans
    (add_le_add hb.1 (dd_le0 hlam.le h ht)))).trans (le_add_of_nonneg_left hN)

lemma exists_trajE {rho tau lam kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap) (x0 : StE n)
    {T : ℝ} (hT : 0 ≤ T) : ∃ y : ℝ → StE n, y 0 = x0 ∧ IsT rho tau lam kap y (Icc 0 T) := by
  set C := CbE rho tau x0 with hC
  have hC0 : 0 ≤ C := add_nonneg (N0_nonneg hrho _) (Real.sqrt_nonneg _)
  set K := C + 1 with hK
  have hK0 : 0 ≤ K := by linarith
  set G := fun y : StE n => vfE rho tau lam kap (clampS K y) with hG
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L (vfE (n := n) rho tau lam kap) (Metric.closedBall 0 K) :=
    (contDiff_vfE rho tau lam kap).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
  have hmaps : ∀ y : StE n, clampS K y ∈ Metric.closedBall (0 : StE n) K := fun y => by
    rw [mem_closedBall_zero_iff]
    have : ∀ a : ℝ, |max (-K) (min K a)| ≤ K := fun a => abs_clamp hK0 a
    exact normE_le hK0 (fun _ => this _) (fun _ _ => this _) (fun _ => this _)
  have hGlip : LipschitzWith (L * 1) G := by
    refine lipschitzOnWith_univ.1 ?_
    exact hL.comp (clampS_lip K).lipschitzOnWith fun y _ => hmaps y
  obtain ⟨Lb, hLb⟩ := (isCompact_closedBall (0 : StE n) K).exists_bound_of_continuousOn
    (contDiff_vfE rho tau lam kap).continuous.continuousOn
  have hLb0 : 0 ≤ Lb := (norm_nonneg _).trans (hLb _ (hmaps 0))
  set t0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hPL : IsPicardLindelof (fun _ => G) t0 x0 (Lb.toNNReal * T.toNNReal) 0 Lb.toNNReal (L * 1) := by
    refine ⟨fun t _ => hGlip.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun t _ y _ => (hLb _ (hmaps y)).trans (Real.le_coe_toNNReal _), ?_⟩
    simp [t0, hT, Real.coe_toNNReal, hLb0]
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy00 : y 0 = x0 := hy0
  have hycont : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hsmall : ∀ t ∈ Icc 0 T, ‖y t‖ < K := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t2, ht2, hK2⟩ := hcon
    set S := Icc 0 T ∩ (fun t => ‖y t‖) ⁻¹' Ici K with hS
    have hScl : IsClosed S := hycont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
    obtain ⟨t1, ht1, hmin⟩ := hScpt.exists_isLeast ⟨t2, ht2, hK2⟩
    have hbelow : ∀ t ∈ Ico 0 t1, ‖y t‖ ≤ K := fun t ht => by
      refine le_of_lt (lt_of_not_ge fun hge => ?_)
      exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans ht1.1.2⟩, hge⟩) (not_le.2 ht.2)
    have ht10 : 0 < t1 := by
      refine lt_of_le_of_ne ht1.1.1 fun he => ?_
      have h2 : K ≤ ‖y t1‖ := ht1.2
      have h3 : ‖y 0‖ ≤ C := by
        rw [hy00]
        have hz : IsT rho tau lam kap (fun _ => x0) (Icc 0 0) := by
          intro s hs
          rw [Icc_self]
          exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton
        exact norm_trajE (x := fun _ => x0) hrho hlam hkap hz (t := 0) ⟨le_rfl, le_rfl⟩
      rw [← he] at h2; linarith
    have hcl : ∀ t ∈ Icc 0 t1, ‖y t‖ ≤ K := by
      intro t ht
      have hsub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc_right ht1.1.2
      have : closure (Ico 0 t1) = Icc 0 t1 := closure_Ico ht10.ne
      rw [← this] at ht
      exact le_on_closure hbelow (by rw [this]; exact (hycont.mono hsub).norm) continuousOn_const ht
    have htraj : IsT rho tau lam kap y (Icc 0 t1) := by
      intro t ht
      have := (hy t ⟨ht.1, ht.2.trans ht1.1.2⟩).mono (Icc_subset_Icc_right ht1.1.2)
      simp only [hG, clampS_eq (hcl t ht)] at this
      exact this
    have := norm_trajE hrho hlam hkap htraj (t := t1) ⟨ht10.le, le_rfl⟩
    rw [hy00, ← hC] at this
    have h2 : K ≤ ‖y t1‖ := ht1.2
    linarith
  refine ⟨y, hy00, fun t ht => ?_⟩
  have := hy t ht
  simp only [hG, clampS_eq (hsmall t ht).le] at this
  exact this

lemma exists_E {rho tau lam kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap) (x0 : StE n) :
    ∃ x : ℝ → StE n, x 0 = x0 ∧ IsT rho tau lam kap x (Ici 0) := by
  have hex := fun N : ℕ => exists_trajE (tau := tau) hrho hlam hkap x0 (T := (N : ℝ)) (Nat.cast_nonneg N)
  choose y hy0 hyd using hex
  have agree : ∀ N M : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ N → s ≤ M → y N s = y M s := by
    intro N M s hs hN hM
    set T : ℝ := ((min N M : ℕ) : ℝ) with hT
    have r : ∀ K : ℕ, T ≤ K → IsT rho tau lam kap (y K) (Icc 0 T) :=
      fun K hK => (hyd K).sub (Icc_subset_Icc_right hK)
    have hN' : T ≤ N := by rw [hT]; exact_mod_cast min_le_left N M
    have hM' : T ≤ M := by rw [hT]; exact_mod_cast min_le_right N M
    have hsT : s ∈ Icc 0 T := ⟨hs, by rw [hT, Nat.cast_min]; exact le_min hN hM⟩
    set C := CbE rho tau x0 with hC
    obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L (vfE (n := n) rho tau lam kap) (Metric.closedBall 0 C) :=
      (contDiff_vfE rho tau lam kap).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
        (isCompact_closedBall _ _)
    have right : ∀ K : ℕ, T ≤ K → ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (y K) (vfE rho tau lam kap (y K t)) (Ici t) t := fun K hK t ht =>
      ((r K hK t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    have inball : ∀ K : ℕ, T ≤ K → ∀ t ∈ Ico 0 T, y K t ∈ Metric.closedBall (0 : StE n) C := by
      intro K hK t ht
      rw [mem_closedBall_zero_iff, hC, ← hy0 K]
      exact norm_trajE hrho hlam hkap (r K hK) (Ico_subset_Icc_self ht)
    exact dist_le_zero.1 (le_trans (dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => vfE rho tau lam kap) (s := fun _ => Metric.closedBall 0 C) (K := L) (δ := 0)
      (fun _ _ => hL) (fun t ht => (r N hN' t ht).continuousWithinAt) (right N hN') (inball N hN')
      (fun t ht => (r M hM' t ht).continuousWithinAt) (right M hM') (inball M hM')
      (by rw [hy0, hy0, dist_self]) s hsT) (by simp))
  have hlt : ∀ s : ℝ, s < ((⌊s⌋₊ + 2 : ℕ) : ℝ) := fun s => by
    push_cast; linarith [Nat.lt_floor_add_one s]
  refine ⟨fun t => y (⌊t⌋₊ + 2) t, hy0 _, fun t ht => ?_⟩
  set N := ⌊t⌋₊ + 2 with hN
  have htN : t < N := hlt t
  have heq : (fun s => y (⌊s⌋₊ + 2) s) =ᶠ[𝓝[Ici 0] t] y N := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN)] with s hs hsN
    exact agree _ _ s hs (hlt s).le (le_of_lt hsN)
  have hd : HasDerivWithinAt (y N) (vfE rho tau lam kap (y N t)) (Ici 0) t := by
    refine (hyd N t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htN))) fun s hs => ⟨hs.1, le_of_lt hs.2⟩
  exact hd.congr_of_eventuallyEq heq rfl

/-! ## The matrix flow -/

/-- A solution on `[0, ∞)` of the moving-average flow with scalar input, derivatives taken entrywise, one
sided at `0`. -/
def IsSolEOn (lam rho tau kap : ℝ) (A : ℝ → Matrix n (Fin 1) ℝ) (B : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix n (Fin 1) ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ i j, HasDerivWithinAt (fun s => A s i j)
      (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (C t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => B s i j)
      (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (C t) i j) (Ici 0) t) ∧
    (∀ i j, HasDerivWithinAt (fun s => C s i j) (kap * (A t i j - C t i j)) (Ici 0) t)

/-- The state of a triple of matrices. -/
def toE (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) (C : Matrix n (Fin 1) ℝ) : StE n :=
  (colv A, fun i j => B i j, colv C)

lemma fieldA_toE (lam rho tau kap : ℝ) (A C : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) (i : n) :
    fieldA lam (rho • 1) (tau • 1) A B C i 0 = (vfE rho tau lam kap (toE A B C)).1 i :=
  congrFun (colv_fieldA_gen lam rho tau A C B) i

lemma fieldB_toE (lam rho tau kap : ℝ) (A C : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) (i j : n) :
    fieldB lam (rho • 1) (tau • 1) A B C i j = (vfE rho tau lam kap (toE A B C)).2.1 i j := by
  have hR : colv (resid (rho • 1) (tau • 1) A B C) = Re rho tau (toE A B C) := by
    have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
    simp only [resid, e, colv_smul_one]
    simp only [colv_mul]
    rfl
  simp only [fieldB, vfE, ← hR, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  rfl

lemma IsSolEOn.toT {lam rho tau kap : ℝ} {A C : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolEOn lam rho tau kap A B C) :
    IsT rho tau lam kap (fun t => toE (A t) (B t) (C t)) (Ici 0) := by
  intro t ht
  obtain ⟨hA, hB, hC⟩ := h t ht
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_) (HasDerivWithinAt.prodMk
    (hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => ?_)
    (hasDerivWithinAt_pi.2 fun i => ?_))
  · exact (hA i 0).congr_deriv (fieldA_toE lam rho tau kap (A t) (C t) (B t) i)
  · exact (hB i j).congr_deriv (fieldB_toE lam rho tau kap (A t) (C t) (B t) i j)
  · exact hC i 0

/-- Solutions exist on `[0, ∞)` from every start. -/
theorem ema_exists {lam rho tau kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap)
    (A0 : Matrix n (Fin 1) ℝ) (B0 : Matrix n n ℝ) (C0 : Matrix n (Fin 1) ℝ) :
    ∃ A B C, IsSolEOn lam rho tau kap A B C ∧ A 0 = A0 ∧ B 0 = B0 ∧ C 0 = C0 := by
  obtain ⟨x, h0, hx⟩ := exists_E (tau := tau) hrho hlam hkap (toE A0 B0 C0)
  set A : ℝ → Matrix n (Fin 1) ℝ := fun t => Matrix.of fun i _ => (x t).1 i with hA
  set B : ℝ → Matrix n n ℝ := fun t => Matrix.of (x t).2.1 with hB
  set C : ℝ → Matrix n (Fin 1) ℝ := fun t => Matrix.of fun i _ => (x t).2.2 i with hC
  have eA : A 0 = A0 := by
    ext i j
    have : j = 0 := Subsingleton.elim _ _
    subst this; simp only [hA, of_apply, h0]; rfl
  have eC : C 0 = C0 := by
    ext i j
    have : j = 0 := Subsingleton.elim _ _
    subst this; simp only [hC, of_apply, h0]; rfl
  refine ⟨A, B, C, fun t ht => ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, eA, by
    simp only [hB, h0]; rfl, eC⟩
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    refine (hasDerivWithinAt_pi.1 (dt_a (hx t ht)) i).congr_deriv ?_
    rw [fieldA_toE lam rho tau kap]; rfl
  · refine (dt_B (hx t ht) i j).congr_deriv ?_
    rw [fieldB_toE lam rho tau kap]; rfl
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact hasDerivWithinAt_pi.1 (dt_c (hx t ht)) i

/-- **Boundedness.** Every solution on `[0, ∞)` of the moving-average flow is bounded. -/
theorem ema_bounded {lam rho tau kap : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) (hkap : 0 < kap)
    {A C : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ} (h : IsSolEOn lam rho tau kap A B C) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → (∀ i j, |A t i j| ≤ M) ∧ (∀ i j, |B t i j| ≤ M) ∧ (∀ i j, |C t i j| ≤ M) := by
  refine ⟨CbE rho tau (toE (A 0) (B 0) (C 0)), fun t ht => ?_⟩
  have hx := norm_trajE hrho hlam hkap (h.toT.sub Icc_subset_Ici_self) (t := t) ⟨ht, le_rfl⟩
  set y := toE (A t) (B t) (C t)
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact ((norm_le_pi_norm y.1 i).trans (norm_fst_le y)).trans hx
  · exact (((norm_le_pi_norm (y.2.1 i) j).trans (norm_le_pi_norm y.2.1 i)).trans
      ((norm_fst_le y.2).trans (norm_snd_le y))).trans hx
  · have : j = 0 := Subsingleton.elim _ _
    subst this
    exact ((norm_le_pi_norm y.2.2 i).trans ((norm_snd_le y.2).trans (norm_snd_le y))).trans hx

/-- **Global convergence of the moving-average flow.** For `ρ, λ, κ > 0` and `τ ≠ 0` every solution on
`[0, ∞)` converges to the origin, or to `(r e, sgn τ · r e eᵀ, r e)` with `|e| = 1` and
`ρ r² - |τ| r + λ = 0`. -/
theorem ema_converges {lam rho tau kap : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hkap : 0 < kap) {A C : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolEOn lam rho tau kap A B C) :
    ((∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 0)) ∧ (∀ i j, Tendsto (fun t => B t i j) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun t => C t i j) atTop (𝓝 0))) ∨
    ∃ (r : ℝ) (e : n → ℝ), 0 < r ∧ rho * r ^ 2 - |tau| * r + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      (∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 (r * e i))) ∧
      (∀ i j, Tendsto (fun t => B t i j) atTop (𝓝 ((SignType.sign tau : ℝ) * (r * e i * e j)))) ∧
      (∀ i j, Tendsto (fun t => C t i j) atTop (𝓝 (r * e i))) := by
  have key : ∀ y : StE n, Tendsto (fun t => toE (A t) (B t) (C t)) atTop (𝓝 y) →
      (∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 (y.1 i))) ∧
      (∀ i j, Tendsto (fun t => B t i j) atTop (𝓝 (y.2.1 i j))) ∧
      (∀ i j, Tendsto (fun t => C t i j) atTop (𝓝 (y.2.2 i))) := by
    intro y hy
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      exact tendsto_pi_nhds.1 hy.fst_nhds i
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hy.snd_nhds.fst_nhds i) j
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      exact tendsto_pi_nhds.1 hy.snd_nhds.snd_nhds i
  rcases convE hrho htau hlam hkap h.toT with h0 | ⟨r, e, hr, hq, he, ht⟩
  · left
    simpa using key 0 h0
  · right
    have := key _ ht
    exact ⟨r, e, hr, hq, he, by simpa using this.1, this.2.1, by simpa using this.2.2⟩

/-- **Balanced starts.** A solution with `Bᵀ B = A Aᵀ` and `C` parallel to `A` at time `0` converges to an
equilibrium. -/
theorem ema_converges_balanced {lam rho tau kap : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hkap : 0 < kap) {A C : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolEOn lam rho tau kap A B C) (hbal : gap (A 0) (B 0) = 0)
    (hpar : ∃ μ : ℝ, colv (C 0) = μ • colv (A 0)) :
    ((∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 0)) ∧ (∀ i j, Tendsto (fun t => B t i j) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun t => C t i j) atTop (𝓝 0))) ∨
    ∃ (r : ℝ) (e : n → ℝ), 0 < r ∧ rho * r ^ 2 - |tau| * r + lam = 0 ∧ e ⬝ᵥ e = 1 ∧
      (∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 (r * e i))) ∧
      (∀ i j, Tendsto (fun t => B t i j) atTop (𝓝 ((SignType.sign tau : ℝ) * (r * e i * e j)))) ∧
      (∀ i j, Tendsto (fun t => C t i j) atTop (𝓝 (r * e i))) :=
  ema_converges hrho htau hlam hkap h

/-- **The planar system.** Every solution on `[0, ∞)` of `r' = r (τ p - ρ r² - λ)`, `p' = κ (r - p)` with
`r, p > 0` converges to `(0, 0)` or to `(z, z)` with `z > 0` and `ρ z² - τ z + λ = 0`. -/
theorem ema_planar {lam rho tau kap : ℝ} (hrho : 0 < rho) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hkap : 0 < kap) {r p : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ t → HasDerivWithinAt r (r t * (tau * p t - rho * r t ^ 2 - lam)) (Ici 0) t)
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (kap * (r t - p t)) (Ici 0) t)
    (hr0 : ∀ t, 0 ≤ t → 0 < r t) (hp0 : ∀ t, 0 ≤ t → 0 < p t) :
    ∃ z : ℝ, (z = 0 ∨ 0 < z ∧ rho * z ^ 2 - tau * z + lam = 0) ∧
      Tendsto r atTop (𝓝 z) ∧ Tendsto p atTop (𝓝 z) := by
  set A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => Matrix.of fun _ _ => r t with hA
  set B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => Matrix.of fun _ _ => r t with hB
  set C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => Matrix.of fun _ _ => p t with hC
  have hsol : IsSolEOn lam rho tau kap A B C := by
    intro t ht
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · refine (hr t ht).congr_deriv ?_
      simp [fieldA, resid, hA, hB, hC, Matrix.mul_apply]; ring
    · refine (hr t ht).congr_deriv ?_
      simp [fieldB, resid, hA, hB, hC, Matrix.mul_apply]; ring
    · exact hp t ht
  have pos : ∀ {f : ℝ → ℝ} {z : ℝ}, (∀ t, 0 ≤ t → 0 < f t) → Tendsto f atTop (𝓝 z) → 0 ≤ z :=
    fun hf h => ge_of_tendsto h ((eventually_ge_atTop 0).mono fun t ht => (hf t ht).le)
  rcases ema_converges hrho htau hlam hkap hsol with ⟨h1, -, h3⟩ | ⟨z, e, hz, hq, he, h1, h2, h3⟩
  · exact ⟨0, Or.inl rfl, h1 0 0, h3 0 0⟩
  · have hrl : Tendsto r atTop (𝓝 (z * e 0)) := h1 0 0
    have hpl : Tendsto p atTop (𝓝 (z * e 0)) := h3 0 0
    have he0 : e 0 * e 0 = 1 := by simpa [dotProduct] using he
    have h0 : 0 ≤ e 0 := nonneg_of_mul_nonneg_right (pos hr0 hrl) hz
    have he1 : e 0 = 1 := by
      rcases mul_self_eq_one_iff.1 he0 with h | h
      · exact h
      · rw [h] at h0; linarith
    rw [he1, mul_one] at hrl hpl
    have hs : (SignType.sign tau : ℝ) * z = z := by
      have hb : Tendsto r atTop (𝓝 ((SignType.sign tau : ℝ) * (z * e 0 * e 0))) := h2 0 0
      rw [he1, mul_one, mul_one] at hb
      exact tendsto_nhds_unique hb hrl
    have htp : 0 < tau := by
      rcases lt_or_gt_of_ne htau with h | h
      · rw [sign_neg h] at hs
        simp at hs; linarith
      · exact h
    rw [abs_of_pos htp] at hq
    exact ⟨z, Or.inr ⟨hz, hq⟩, hrl, hpl⟩

/-! ## Non-vacuity -/

/-- The hypotheses of `ema_converges` and `ema_converges_balanced` hold for a solution that starts off
equilibrium: `ρ = 1`, `τ = 3`, `λ = 2`, `κ = 1`, `a(0) = 2`, `B(0) = 2`, `c(0) = 1`. -/
theorem ema_converges_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsSolEOn 2 1 3 1 A B C ∧ gap (A 0) (B 0) = 0 ∧ (∃ μ : ℝ, colv (C 0) = μ • colv (A 0)) ∧
        C 0 ≠ A 0 := by
  obtain ⟨A, B, C, h, hA, hB, hC⟩ := ema_exists (n := Fin 1) (lam := 2) (rho := 1) (tau := 3) (kap := 1)
    one_pos two_pos one_pos (Matrix.of fun _ _ => 2) (Matrix.of fun _ _ => 2) (Matrix.of fun _ _ => 1)
  refine ⟨A, B, C, h, ?_, ⟨1 / 2, ?_⟩, ?_⟩
  · rw [hA, hB]; ext i j; simp [gap, Matrix.mul_apply]
  · rw [hA, hC]; funext i; simp [colv]
  · rw [hA, hC]; intro hc
    have := congrFun (congrFun hc 0) 0
    norm_num at this

/-- The hypotheses of `ema_planar` hold for a solution that starts off equilibrium: `ρ = 1`, `τ = 3`, `λ = 2`,
`κ = 1`, `r(0) = 2`, `p(0) = 1`. -/
theorem ema_planar_nonvacuous :
    ∃ r p : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt r (r t * (3 * p t - 1 * r t ^ 2 - 2)) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt p (1 * (r t - p t)) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → 0 < r t) ∧ (∀ t, 0 ≤ t → 0 < p t) ∧ r 0 = 2 ∧ p 0 = 1 := by
  obtain ⟨x, h0, hx⟩ := exists_E (n := Fin 1) (rho := 1) (tau := 3) (lam := 2) (kap := 1)
    one_pos two_pos one_pos (fun _ => 2, fun _ _ => 2, fun _ => 1)
  set r := fun t => (x t).1 0 with hr
  set B := fun t => (x t).2.1 0 0 with hB
  set p := fun t => (x t).2.2 0 with hp
  have r00 : r 0 = 2 := by simp only [hr, h0]
  have B0 : B 0 = 2 := by simp only [hB, h0]
  have p0 : p 0 = 1 := by simp only [hp, h0]
  have dr : ∀ t, 0 ≤ t → HasDerivWithinAt r (-(B t * (1 * (B t * r t) - 3 * p t) + 2 * r t)) (Ici 0) t := by
    intro t ht
    refine (hasDerivWithinAt_pi.1 (dt_a (hx t ht)) 0).congr_deriv ?_
    simp [vfE, Re, Mx, mulVec, dotProduct, hr, hB, hp]
  have dB : ∀ t, 0 ≤ t → HasDerivWithinAt B (-((1 * (B t * r t) - 3 * p t) * r t + 2 * B t)) (Ici 0) t := by
    intro t ht
    refine (dt_B (hx t ht) 0 0).congr_deriv ?_
    simp [vfE, Re, Mx, mulVec, dotProduct, hr, hB, hp]
  have dp : ∀ t, 0 ≤ t → HasDerivWithinAt p (1 * (r t - p t)) (Ici 0) t := by
    intro t ht
    refine (hasDerivWithinAt_pi.1 (dt_c (hx t ht)) 0).congr_deriv ?_
    simp [vfE, hr, hp]
  have bal : ∀ t, 0 ≤ t → B t ^ 2 = r t ^ 2 := by
    intro t ht
    have h := dd_eq (hx.sub Icc_subset_Ici_self (K := Icc 0 t)) (t := t) ⟨ht, le_rfl⟩
    have e : ∀ s, ddE (x s) = |B s ^ 2 - r s ^ 2| := fun s => by
      simp [ddE, De, Mx, Matrix.mul_apply, vecMulVec_apply, hr, hB, sq]
    rw [e, e, B0, r00, sub_self, abs_zero, zero_mul, abs_eq_zero, sub_eq_zero] at h
    exact h
  have bnd : ∀ t, 0 ≤ t → |r t| ≤ CbE 1 3 (x 0) ∧ |p t| ≤ CbE 1 3 (x 0) := by
    intro t ht
    have h := norm_trajE one_pos two_pos one_pos (hx.sub Icc_subset_Ici_self (K := Icc 0 t)) (t := t)
      ⟨ht, le_rfl⟩
    exact ⟨((norm_le_pi_norm (x t).1 0).trans (norm_fst_le _)).trans h,
      ((norm_le_pi_norm (x t).2.2 0).trans ((norm_snd_le _).trans (norm_snd_le _))).trans h⟩
  -- a solution of `f' ≥ -K f` with positive start stays positive
  have pos : ∀ (f f' : ℝ → ℝ) (K : ℝ), (∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) →
      (∀ t, 0 ≤ t → -(K * f t) ≤ f' t) → 0 < f 0 → ∀ t, 0 ≤ t → 0 < f t := by
    intro f f' K hd hle h0 t ht
    have hd' : ∀ u, 0 ≤ u → HasDerivWithinAt (fun u => Real.exp (K * u) * f u)
        (Real.exp (K * u) * K * f u + Real.exp (K * u) * f' u) (Ici 0) u := by
      intro u hu
      have he : HasDerivAt (fun u => Real.exp (K * u)) (Real.exp (K * u) * K) u := by
        simpa using ((hasDerivAt_id u).const_mul K).exp
      exact he.hasDerivWithinAt.fun_mul (hd u hu)
    have mono : MonotoneOn (fun u => Real.exp (K * u) * f u) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u hu => (hd' u hu).continuousWithinAt)
        (fun u hu => ?_) (fun u hu => ?_)
      · rw [interior_Ici] at hu ⊢
        exact ((hd' u (le_of_lt hu)).hasDerivAt (Ici_mem_nhds hu)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hu
        rw [((hd' u (le_of_lt hu)).hasDerivAt (Ici_mem_nhds hu)).deriv]
        have := mul_le_mul_of_nonneg_left (hle u (le_of_lt hu)) (Real.exp_pos (K * u)).le
        linarith
    have := mono (mem_Ici.2 le_rfl) ht ht
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    exact pos_of_mul_pos_right (h0.trans_le this) (Real.exp_pos _).le
  set Q := CbE 1 3 (x 0) with hQ
  have r2 : ∀ t, 0 ≤ t → 0 < r t ^ 2 := by
    refine pos (fun t => r t ^ 2) (fun t => 2 * r t * -(B t * (1 * (B t * r t) - 3 * p t) + 2 * r t))
      (2 * (Q ^ 2 + 3 * Q + 2)) (fun t ht => ?_) (fun t ht => ?_) (by rw [r00]; norm_num)
    · exact ((dr t ht).fun_pow 2).congr_deriv (by push_cast; ring)
    · have b := bal t ht
      obtain ⟨h1, h2⟩ := bnd t ht
      have hQ0 : 0 ≤ Q := (abs_nonneg _).trans h1
      have h3 : r t ^ 2 ≤ Q ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : r t * B t * p t ≤ r t ^ 2 * Q := by
        refine (le_abs_self _).trans ?_
        have : |B t| = |r t| := (sq_eq_sq_iff_abs_eq_abs _ _).1 b
        rw [abs_mul, abs_mul, this, ← sq, sq_abs]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (r t))
      have e : 2 * r t * -(B t * (1 * (B t * r t) - 3 * p t) + 2 * r t)
          = -2 * (B t ^ 2 * r t ^ 2) + 6 * (r t * B t * p t) - 4 * r t ^ 2 := by ring
      rw [e, b]
      have h6 : -(r t ^ 2 * Q) ≤ r t * B t * p t := by
        refine (abs_le.1 ?_).1
        have : |B t| = |r t| := (sq_eq_sq_iff_abs_eq_abs _ _).1 b
        rw [abs_mul, abs_mul, this, ← sq, sq_abs]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      linarith
  have rc : ContinuousOn r (Ici 0) := fun t ht => (dr t ht).continuousWithinAt
  have rpos : ∀ t, 0 ≤ t → 0 < r t := by
    intro t ht
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨u, hu, h0u⟩ := intermediate_value_Icc' ht (rc.mono Icc_subset_Ici_self)
      (show (0:ℝ) ∈ Icc (r t) (r 0) from ⟨hle, by rw [r00]; norm_num⟩)
    have := r2 u hu.1
    rw [h0u] at this; norm_num at this
  have Bc : ContinuousOn B (Ici 0) := fun t ht => (dB t ht).continuousWithinAt
  have Br : ∀ t, 0 ≤ t → B t = r t := by
    intro t ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (bal t ht) with h | h
    · exact h
    exfalso
    have hBt : B t ≤ 0 := by rw [h]; linarith [rpos t ht]
    obtain ⟨u, hu, h0u⟩ := intermediate_value_Icc' ht (Bc.mono Icc_subset_Ici_self)
      (show (0:ℝ) ∈ Icc (B t) (B 0) from ⟨hBt, by rw [B0]; norm_num⟩)
    have := bal u hu.1
    rw [h0u] at this
    have := r2 u hu.1
    nlinarith
  refine ⟨r, p, fun t ht => ?_, dp, rpos, ?_, r00, p0⟩
  · refine (dr t ht).congr_deriv ?_
    rw [Br t ht]; ring
  · refine pos p (fun t => 1 * (r t - p t)) 1 dp (fun t ht => ?_) (by rw [p0]; norm_num)
    linarith [rpos t ht]

/-! ## The trace of the polar factor, isotropic data in every dimension -/

section Polar

variable {m : Type*} [Fintype m] [DecidableEq m]

open SelfPred

/-- The sum of squares, in an eigenbasis of `Y` with eigenvalues `y`. -/
noncomputable def sosP (y : m → ℝ) (O : Matrix m m ℝ) : ℝ :=
  (∑ i, ∑ j, (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j)))
    + (1 / 2) * (∑ i, y i * (1 - ∑ j, O i j ^ 2))
    + (1 / 2) * (∑ j, y j * (1 - ∑ i, O i j ^ 2))

lemma sosP_nonneg {y : m → ℝ} {O : Matrix m m ℝ} (hy : ∀ i, 0 < y i) (hr : ∀ i, ∑ j, O i j ^ 2 ≤ 1)
    (hc : ∀ j, ∑ i, O i j ^ 2 ≤ 1) : 0 ≤ sosP y O := by
  have h1 : 0 ≤ ∑ i, ∑ j, (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have := hy i; have := hy j; positivity
  have h2 : 0 ≤ ∑ i, y i * (1 - ∑ j, O i j ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hy i).le (by linarith [hr i])
  have h3 : 0 ≤ ∑ j, y j * (1 - ∑ i, O i j ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy j).le (by linarith [hc j])
  unfold sosP; positivity

/-- The sum of squares vanishes exactly when `O` is symmetric with rows of norm one. -/
lemma sosP_eq_zero_iff {y : m → ℝ} {O : Matrix m m ℝ} (hy : ∀ i, 0 < y i) (hr : ∀ i, ∑ j, O i j ^ 2 ≤ 1)
    (hc : ∀ j, ∑ i, O i j ^ 2 ≤ 1) : sosP y O = 0 ↔ Oᵀ = O ∧ ∀ i, ∑ j, O i j ^ 2 = 1 := by
  have t1 : ∀ i j, 0 ≤ (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j)) := fun i j => by
    have := hy i; have := hy j; positivity
  have t2 : ∀ i, 0 ≤ y i * (1 - ∑ j, O i j ^ 2) := fun i => mul_nonneg (hy i).le (by linarith [hr i])
  have t3 : ∀ j, 0 ≤ y j * (1 - ∑ i, O i j ^ 2) := fun j => mul_nonneg (hy j).le (by linarith [hc j])
  have h1 : 0 ≤ ∑ i, ∑ j, (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => t1 i j
  have h2 := Finset.sum_nonneg (s := Finset.univ) fun i _ => t2 i
  have h3 := Finset.sum_nonneg (s := Finset.univ) fun j _ => t3 j
  constructor
  · intro h
    unfold sosP at h
    have e1 : ∑ i, ∑ j, (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j)) = 0 := by linarith
    have e2 : ∑ i, y i * (1 - ∑ j, O i j ^ 2) = 0 := by linarith
    have hsym : Oᵀ = O := by
      ext i j
      have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => t1 i j).1 e1 i
        (Finset.mem_univ _)
      have b := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => t1 i j).1 a j (Finset.mem_univ _)
      have hi := hy i
      have hj := hy j
      rw [div_eq_zero_iff] at b
      rcases b with b | b
      · rcases mul_eq_zero.1 b with b | b
        · have : 0 < y i ^ 2 + y j ^ 2 := by positivity
          linarith
        · have := pow_eq_zero_iff (two_ne_zero) |>.1 b
          rw [transpose_apply]; linarith
      · linarith
    have hu : ∀ i, ∑ j, O i j ^ 2 = 1 := by
      intro i
      have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => t2 i).1 e2 i (Finset.mem_univ _)
      rcases mul_eq_zero.1 a with a | a
      · exact absurd a (hy i).ne'
      · linarith
    exact ⟨hsym, hu⟩
  · rintro ⟨hsym, hu⟩
    have hs : ∀ i j, O j i = O i j := fun i j => by
      have := congrFun (congrFun hsym i) j
      simpa using this
    have hu' : ∀ j, ∑ i, O i j ^ 2 = 1 := fun j => by
      simp only [hs j]; exact hu j
    simp [sosP, hs, hu, hu']

/-- A contraction has rows and columns of norm at most one. -/
lemma rows_le {O : Matrix m m ℝ} (h : (1 - O * Oᵀ).PosSemidef) (i : m) : ∑ j, O i j ^ 2 ≤ 1 := by
  have := h.diag_nonneg (i := i)
  rw [Matrix.sub_apply, one_apply_eq, Matrix.mul_apply] at this
  simp only [transpose_apply, ← sq] at this
  linarith

lemma cols_le {O : Matrix m m ℝ} (h : (1 - Oᵀ * O).PosSemidef) (j : m) : ∑ i, O i j ^ 2 ≤ 1 := by
  have := h.diag_nonneg (i := j)
  rw [Matrix.sub_apply, one_apply_eq, Matrix.mul_apply] at this
  simp only [transpose_apply, ← sq] at this
  linarith

/-- The algebraic identity behind `prop5`. -/
lemma sos_identity {y : m → ℝ} (hy : ∀ i, 0 < y i) (O M : Matrix m m ℝ) (rho tau lam : ℝ)
    (hM : ∀ i j, M i j = y i * O i j * y j ^ 2) :
    -(∑ i, ∑ j, ((if i = j then -2 * rho * y i ^ 4 - 2 * lam * y i ^ 2 else 0) + tau * (M i j + M j i))
          / (y i + y j) * M j i * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)))
      + ∑ i, (y i ^ 3)⁻¹ * (-rho * (y i ^ 2 * M i i + 2 * (M i i * y i ^ 2)) - 3 * lam * M i i
          + tau * (y i ^ 4 + ∑ j, M i j * (y j ^ 2)⁻¹ * M j i + ∑ j, M i j * (y j ^ 2)⁻¹ * M i j))
      = tau * sosP y O := by
  set T : m → m → ℝ := fun i j => (y i ^ 3)⁻¹ * (M i j * (y j ^ 2)⁻¹ * (M j i + M i j))
    - (M i j + M j i) / (y i + y j) * M j i * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)) with hT
  have key : ∑ i, ∑ j, (T i j - (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j))
      + (y i + y j) * O i j ^ 2 / 2) = 0 := by
    set f : m → m → ℝ := fun i j => T i j - (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j))
      + (y i + y j) * O i j ^ 2 / 2 with hf
    have anti : ∀ i j, f i j + f j i = 0 := by
      intro i j
      have hi := hy i
      have hj := hy j
      have hij : y i + y j ≠ 0 := by positivity
      have hji : y j + y i ≠ 0 := by positivity
      simp only [hf, hT, hM, add_comm (y j) (y i)]
      field_simp
      ring
    have h1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := Finset.sum_comm
    have h2 : ∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i = 0 := by
      simp only [← Finset.sum_add_distrib, anti, Finset.sum_const_zero]
    linarith
  have diag : ∀ i, -(∑ j, ((if i = j then -2 * rho * y i ^ 4 - 2 * lam * y i ^ 2 else 0)
          + tau * (M i j + M j i))
          / (y i + y j) * M j i * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)))
      + (y i ^ 3)⁻¹ * (-rho * (y i ^ 2 * M i i + 2 * (M i i * y i ^ 2)) - 3 * lam * M i i
          + tau * (y i ^ 4 + ∑ j, M i j * (y j ^ 2)⁻¹ * M j i + ∑ j, M i j * (y j ^ 2)⁻¹ * M i j))
      = tau * (y i + ∑ j, T i j) := by
    intro i
    have hi := hy i
    have split : ∑ j, ((if i = j then -2 * rho * y i ^ 4 - 2 * lam * y i ^ 2 else 0) + tau * (M i j + M j i))
          / (y i + y j) * M j i * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3))
        = (-2 * rho * y i ^ 4 - 2 * lam * y i ^ 2) / (y i + y i) * M i i
            * ((y i ^ 2 + y i * y i + y i ^ 2) / (y i ^ 3 * y i ^ 3))
          + tau * ∑ j, (M i j + M j i) / (y i + y j) * M j i
              * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)) := by
      rw [Finset.mul_sum]
      have : ∀ j, ((if i = j then -2 * rho * y i ^ 4 - 2 * lam * y i ^ 2 else 0) + tau * (M i j + M j i))
            / (y i + y j) * M j i * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3))
          = (if i = j then (-2 * rho * y i ^ 4 - 2 * lam * y i ^ 2) / (y i + y j) * M j i
              * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)) else 0)
            + tau * ((M i j + M j i) / (y i + y j) * M j i
              * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3))) := by
        intro j
        split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hsum : ∑ j, T i j = (y i ^ 3)⁻¹ * (∑ j, M i j * (y j ^ 2)⁻¹ * M j i
          + ∑ j, M i j * (y j ^ 2)⁻¹ * M i j)
        - ∑ j, (M i j + M j i) / (y i + y j) * M j i
              * ((y i ^ 2 + y i * y j + y j ^ 2) / (y i ^ 3 * y j ^ 3)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hT]; ring
    have d : (-2 * rho * y i ^ 4 - 2 * lam * y i ^ 2) / (y i + y i) * M i i
            * ((y i ^ 2 + y i * y i + y i ^ 2) / (y i ^ 3 * y i ^ 3))
        = (y i ^ 3)⁻¹ * (-rho * (y i ^ 2 * M i i + 2 * (M i i * y i ^ 2)) - 3 * lam * M i i) := by
      field_simp; ring
    have y4 : (y i ^ 3)⁻¹ * y i ^ 4 = y i := by field_simp
    rw [split, hsum, d]
    linear_combination tau * y4
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => diag i,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have e : ∑ i, ∑ j, (T i j - (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j))
        + (y i + y j) * O i j ^ 2 / 2)
      = ∑ i, ∑ j, T i j - ∑ i, ∑ j, (y i ^ 2 + y j ^ 2) * (O i j - O j i) ^ 2 / (4 * (y i + y j))
        + ((1 / 2) * ∑ i, ∑ j, y i * O i j ^ 2 + (1 / 2) * ∑ j, ∑ i, y j * O i j ^ 2) := by
    rw [Finset.sum_comm (f := fun j i => y j * O i j ^ 2)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have r1 : ∑ i, y i * (1 - ∑ j, O i j ^ 2) = ∑ i, y i - ∑ i, ∑ j, y i * O i j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_one, Finset.mul_sum]
  have r2 : ∑ j, y j * (1 - ∑ i, O i j ^ 2) = ∑ i, y i - ∑ j, ∑ i, y j * O i j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_one, Finset.mul_sum]
  unfold sosP
  rw [r1, r2]
  linarith

/-- **Derivative of the positive square root** at a diagonal point, through the Sylvester equation. -/
lemma hasMatDeriv_sqrt {Z G : ℝ → Matrix m m ℝ} {H : Matrix m m ℝ} {y : m → ℝ} {t : ℝ}
    (hy : ∀ i, 0 < y i) (hZ0 : Z t = diagonal y)
    (hZ : ∀ᶠ s in 𝓝 t, (Z s).PosDef ∧ Z s * Z s = G s) (hG : HasMatDeriv G H t) :
    HasMatDeriv Z (Matrix.of fun i j => H i j / (y i + y j)) t := by
  set c := ∑ j, (y j)⁻¹ with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun j _ => (inv_pos.2 (hy j)).le
  have cy : ∀ j, 1 ≤ c * y j := fun j => by
    have h1 : (y j)⁻¹ ≤ c :=
      Finset.single_le_sum (f := fun j => (y j)⁻¹) (fun j _ => (inv_pos.2 (hy j)).le) (Finset.mem_univ j)
    have := mul_le_mul_of_nonneg_right h1 (hy j).le
    rwa [inv_mul_cancel₀ (hy j).ne'] at this
  set D := fun s => Z s - Z t with hD
  set N := fun s => ∑ i, ∑ j, D s i j ^ 2 with hN
  set M := fun s => ∑ i, ∑ j, (G s i j - G t i j) ^ 2 with hM
  have sylv : ∀ᶠ s in 𝓝 t, ∀ i j, (y i + y j) * D s i j + ∑ k, D s i k * D s k j = G s i j - G t i j := by
    filter_upwards [hZ] with s hs i j
    have e1 : G t = diagonal y * diagonal y := by rw [← (hZ.self_of_nhds).2, hZ0]
    have e2 : Z s = diagonal y + D s := by simp only [hD, hZ0]; abel
    rw [← hs.2, e1, e2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, diagonal_mul_diagonal, diagonal_mul,
      mul_diagonal, Matrix.mul_apply (M := D s) (N := D s)]
    simp only [diagonal_apply]
    split_ifs with h <;> (try subst h) <;> ring
  have NM : ∀ᶠ s in 𝓝 t, N s ≤ c ^ 2 * M s := by
    filter_upwards [hZ, sylv] with s hs hsy
    have hsym : ∀ i j, D s j i = D s i j := by
      intro i j
      have a := hs.1.isHermitian.apply i j
      have b := (hZ.self_of_nhds).1.isHermitian.apply i j
      simp only [star_trivial] at a b
      simp only [hD, Matrix.sub_apply, a, b]
    have pos : 0 ≤ ∑ j, ∑ i, D s i j * ∑ k, Z s i k * D s k j := by
      refine Finset.sum_nonneg fun j _ => ?_
      have := hs.1.posSemidef.dotProduct_mulVec_nonneg (fun k => D s k j)
      simpa [dotProduct, mulVec] using this
    have pair : ∑ i, ∑ j, D s i j * (G s i j - G t i j)
        = (∑ j, ∑ i, D s i j * ∑ k, Z s i k * D s k j) + ∑ i, ∑ j, y j * D s i j ^ 2 := by
      rw [Finset.sum_comm (f := fun j i => D s i j * ∑ k, Z s i k * D s k j), ← Finset.sum_add_distrib]
      have e : ∀ i j, G s i j - G t i j = (∑ k, Z s i k * D s k j) + D s i j * y j := by
        intro i j
        have e1 : G t = diagonal y * diagonal y := by rw [← (hZ.self_of_nhds).2, hZ0]
        have e2 : G s - G t = Z s * D s + D s * diagonal y := by
          rw [← hs.2, e1]
          simp only [hD, hZ0, Matrix.mul_sub, Matrix.sub_mul]
          abel
        have := congrFun (congrFun e2 i) j
        simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply (M := Z s), mul_diagonal] using this
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [e]; ring
    have low : N s ≤ c * ∑ i, ∑ j, D s i j * (G s i j - G t i j) := by
      have h1 : N s ≤ c * ∑ i, ∑ j, y j * D s i j ^ 2 := by
        simp only [hN, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (cy j)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hc0)
    have cs : (∑ i, ∑ j, D s i j * (G s i j - G t i j)) ^ 2 ≤ N s * M s := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × m => D s p.1 p.2)
        (fun p : m × m => G s p.1 p.2 - G t p.1 p.2)
      simpa only [Fintype.sum_prod_type] using this
    have hN0 : 0 ≤ N s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM0 : 0 ≤ M s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : N s ^ 2 ≤ c ^ 2 * M s * N s := by
      have := pow_le_pow_left₀ hN0 low 2
      rw [mul_pow] at this
      refine this.trans ((mul_le_mul_of_nonneg_left cs (sq_nonneg c)).trans (le_of_eq (by ring)))
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) hM0
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h0
  -- difference quotients
  have gsl : ∀ i j, Tendsto (fun s => (G s i j - G t i j) / (s - t)) (𝓝[≠] t) (𝓝 (H i j)) := by
    intro i j
    have := hasDerivAt_iff_tendsto_slope.1 (hG i j)
    refine this.congr fun s => ?_
    rw [slope_def_field]
  have gc : ∀ i j, Tendsto (fun s => G s i j - G t i j) (𝓝[≠] t) (𝓝 0) := by
    intro i j
    have := ((hG i j).continuousAt.tendsto.sub_const (G t i j)).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    simpa using this
  have entry : ∀ s i j, D s i j ^ 2 ≤ N s := fun s i j =>
    (Finset.single_le_sum (f := fun j => D s i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, D s i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have Dc : ∀ i j, Tendsto (fun s => D s i j) (𝓝[≠] t) (𝓝 0) := by
    intro i j
    have hMt : Tendsto M (𝓝[≠] t) (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => (gc i j).pow 2
      simpa using this
    refine squeeze_zero_norm' (a := fun s => Real.sqrt (c ^ 2 * M s)) ?_
      (by simpa using (hMt.const_mul (c ^ 2)).sqrt)
    filter_upwards [nhdsWithin_le_nhds NM] with s hs
    exact Real.abs_le_sqrt ((entry s i j).trans hs)
  have prod0 : ∀ i j k, Tendsto (fun s => D s i k / (s - t) * D s k j) (𝓝[≠] t) (𝓝 0) := by
    intro i j k
    set Mq := fun s => ∑ i, ∑ j, ((G s i j - G t i j) / (s - t)) ^ 2 with hMq
    have hMt : Tendsto Mq (𝓝[≠] t) (𝓝 (∑ i, ∑ j, H i j ^ 2)) :=
      tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => (gsl i j).pow 2
    refine squeeze_zero_norm' (a := fun s => Real.sqrt (c ^ 2 * Mq s) * |D s k j|) ?_
      (by simpa using ((hMt.const_mul (c ^ 2)).sqrt).mul (Dc k j).abs)
    filter_upwards [nhdsWithin_le_nhds NM] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right (Real.abs_le_sqrt ?_) (abs_nonneg _)
    have e : c ^ 2 * Mq s = c ^ 2 * M s / (s - t) ^ 2 := by
      simp only [hMq, hM, div_pow, ← Finset.sum_div]; ring
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right ((entry s i k).trans hs) (sq_nonneg _)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have lim := ((gsl i j).sub (tendsto_finsetSum Finset.univ fun k _ => prod0 i j k)).div_const (y i + y j)
  rw [Finset.sum_const_zero, sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds sylv] with s hs
  have hij : y i + y j ≠ 0 := (add_pos (hy i) (hy j)).ne'
  have h := hs i j
  have e : ∑ k, D s i k / (s - t) * D s k j = (∑ k, D s i k * D s k j) / (s - t) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [slope_def_field, e, ← h]
  have : D s i j = Z s i j - Z t i j := rfl
  rw [← this]
  field_simp
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Φ = tr (Y⁻³ Aᵀ B A)` with `Y = (Aᵀ A)^{1/2}`. It equals `tr (B (A Aᵀ)^{+1/2})`, see `phi_eq`. -/
noncomputable def phiP (A : Matrix n m ℝ) (B : Matrix n n ℝ) (Z : Matrix m m ℝ) : ℝ :=
  trace (Z⁻¹ * Z⁻¹ * Z⁻¹ * (Aᵀ * B * A))

/-- The compression of the isometry factor of `B` to the column space of `A`. -/
noncomputable def polarO (A : Matrix n m ℝ) (B : Matrix n n ℝ) (Z : Matrix m m ℝ) : Matrix m m ℝ :=
  Z⁻¹ * (Aᵀ * B * A) * Z⁻¹ * Z⁻¹

lemma prop5_diag {lam rho tau : ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ} {Z : ℝ → Matrix m m ℝ}
    {t : ℝ} {y : m → ℝ}
    (hA : HasMatDeriv A (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hB : HasMatDeriv B (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hD : gap (A t) (B t) = 0) (hZ : ∀ᶠ s in 𝓝 t, (Z s).PosDef ∧ Z s * Z s = (A s)ᵀ * A s)
    (hy : ∀ i, 0 < y i) (hZ0 : Z t = diagonal y) :
    HasDerivAt (fun s => phiP (A s) (B s) (Z s)) (tau * sosP y (polarO (A t) (B t) (Z t))) t ∧
      (1 - polarO (A t) (B t) (Z t) * (polarO (A t) (B t) (Z t))ᵀ).PosSemidef ∧
      (1 - (polarO (A t) (B t) (Z t))ᵀ * polarO (A t) (B t) (Z t)).PosSemidef := by
  set W : Matrix m m ℝ := diagonal fun i => (y i)⁻¹ with hW
  have hWt : Wᵀ = W := diagonal_transpose _
  have hZW : Z t * W = 1 := by
    rw [hZ0, hW, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hy i).ne'
  have hWZ : W * Z t = 1 := mul_eq_one_comm.1 hZW
  have hinv : (Z t)⁻¹ = W := inv_eq_right_inv hZW
  set G := (A t)ᵀ * A t with hG
  have hGZ : G = Z t * Z t := (hZ.self_of_nhds).2.symm
  have hZt : (Z t)ᵀ = Z t := by rw [hZ0]; exact diagonal_transpose _
  have hWWG : W * W * G = 1 := by
    rw [hGZ, Matrix.mul_assoc, ← Matrix.mul_assoc W (Z t), hWZ, Matrix.one_mul, hWZ]
  have hGWW : G * (W * W) = 1 := mul_eq_one_comm.1 hWWG
  have hbal : (B t)ᵀ * B t = A t * (A t)ᵀ := sub_eq_zero.1 hD
  -- the predictor vanishes off the column space
  set P := A t * (W * W) * (A t)ᵀ with hP
  have hPt : Pᵀ = P := by
    simp only [hP, transpose_mul, transpose_transpose, hWt, Matrix.mul_assoc]
  have hPA : P * A t = A t := by
    rw [hP, Matrix.mul_assoc, ← hG, Matrix.mul_assoc, hWWG, Matrix.mul_one]
  have hBP : B t * P = B t := by
    have h0 : (1 - P) * A t = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
    have h1 : (B t * (1 - P))ᵀ * (B t * (1 - P)) = 0 := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B t)ᵀ, hbal, transpose_sub, transpose_one,
        hPt, Matrix.mul_assoc (A t), ← Matrix.mul_assoc (1 - P), h0, Matrix.zero_mul]
    have h2 : B t * (1 - P) = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_eq_transpose_of_trivial]; exact h1
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
    exact h2.symm
  set M := (A t)ᵀ * B t * A t with hM
  have hMt : Mᵀ = (A t)ᵀ * (B t)ᵀ * A t := by
    simp only [hM, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hBB : (A t)ᵀ * B t * B t * A t = M * (W * W) * M := by
    conv_lhs => rw [← hBP]
    rw [hBP]
    conv_lhs => arg 1; arg 1; arg 2; rw [← hBP]
    simp only [hM, hP, Matrix.mul_assoc]
  have hBBt : (A t)ᵀ * B t * (B t)ᵀ * A t = M * (W * W) * Mᵀ := by
    have : (A t)ᵀ * B t * (B t)ᵀ * A t = (A t)ᵀ * (B t * P) * (B t)ᵀ * A t := by rw [hBP]
    rw [this, hMt]
    simp only [hM, hP, Matrix.mul_assoc]
  -- the velocities
  have eA : fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t)
      = -rho • (A t * G) + tau • ((B t)ᵀ * A t) - lam • A t := by
    have h1 : (B t)ᵀ * (B t * A t) = A t * G := by
      rw [← Matrix.mul_assoc, hbal, Matrix.mul_assoc, ← hG]
    simp only [fieldA, resid, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, h1]
    module
  have eB : fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)
      = -rho • (B t * A t * (A t)ᵀ) + tau • (A t * (A t)ᵀ) - lam • B t := by
    simp only [fieldB, resid, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul]
    module
  have eAt : (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t))ᵀ
      = -rho • (G * (A t)ᵀ) + tau • ((A t)ᵀ * B t) - lam • (A t)ᵀ := by
    have hGt : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
    rw [eA]
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hGt]
  have hGd := hA.transpose.mul hA
  have hGd' : HasMatDeriv (fun s => (A s)ᵀ * A s) (-(2 * rho) • (G * G) - (2 * lam) • G + tau • (M + Mᵀ)) t := by
    refine hGd.congr_deriv ?_
    rw [eAt, eA, hMt]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hM, hG, Matrix.mul_assoc]
    module
  have hMd := (hA.transpose.mul hB).mul hA
  set M' := -rho • (G * M + (2:ℝ) • (M * G)) - (3 * lam) • M
      + tau • (G * G + M * (W * W) * M + M * (W * W) * Mᵀ) with hM'
  have hMd' : HasMatDeriv (fun s => (A s)ᵀ * B s * A s) M' t := by
    refine hMd.congr_deriv ?_
    rw [eAt, hM', ← hBB, ← hBBt, eB]
    conv_lhs => arg 2; arg 2; rw [eA]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hM, hG, Matrix.mul_assoc]
    module
  set H := -(2 * rho) • (G * G) - (2 * lam) • G + tau • (M + Mᵀ) with hH
  have hZd := hasMatDeriv_sqrt hy hZ0 hZ hGd'
  set Z' : Matrix m m ℝ := Matrix.of fun i j => H i j / (y i + y j) with hZ'
  -- derivative of the inverse
  have hZc : ContinuousAt Z t :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hZd i j).continuousAt
  have hunit : ∀ᶠ s in 𝓝 t, IsUnit (Z s).det := by
    filter_upwards [hZ] with s hs using hs.1.det_pos.ne'.isUnit
  have hWc : ContinuousAt (fun s => (Z s)⁻¹) t := by
    refine (continuousAt_matrix_inv (Z t) ?_).comp hZc
    have : (Z t).det ≠ 0 := (hZ.self_of_nhds).1.det_pos.ne'
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun a => Ring.inverse_eq_inv a]
    exact continuousAt_inv₀ this
  have hWd : HasMatDeriv (fun s => (Z s)⁻¹) (-(W * Z' * W)) t := by
    intro i j
    rw [hasDerivAt_iff_tendsto_slope]
    have l1 : ∀ a b, Tendsto (fun s => (Z s)⁻¹ a b) (𝓝[≠] t) (𝓝 (W a b)) := by
      intro a b
      have := (continuousAt_pi.1 (continuousAt_pi.1 hWc a) b).tendsto
      rw [hinv] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : ∀ a b, Tendsto (fun s => slope (fun u => Z u a b) t s) (𝓝[≠] t) (𝓝 (Z' a b)) := fun a b =>
      hasDerivAt_iff_tendsto_slope.1 (hZd a b)
    have lim : Tendsto (fun s => -∑ b, (∑ a, (Z s)⁻¹ i a * slope (fun u => Z u a b) t s) * W b j)
        (𝓝[≠] t) (𝓝 ((-(W * Z' * W)) i j)) := by
      rw [Matrix.neg_apply, Matrix.mul_apply]
      simp only [Matrix.mul_apply (M := W) (N := Z')]
      exact (tendsto_finsetSum Finset.univ fun b _ => (tendsto_finsetSum Finset.univ fun a _ =>
        (l1 i a).mul (l2 a b)).mul_const _).neg
    refine lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hunit] with s hs
    have res : (Z s)⁻¹ - W = -((Z s)⁻¹ * (Z s - Z t) * W) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hs, Matrix.one_mul, Matrix.mul_assoc, hZW,
        Matrix.mul_one, neg_sub]
    have := congrFun (congrFun res i) j
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at this
    simp only [Matrix.mul_apply (M := (Z s)⁻¹), Matrix.sub_apply] at this
    rw [slope_def_field, hinv, this, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_right_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slope_def_field, mul_div_assoc]
  have hPhi := hasDerivAt_trace (((hWd.mul hWd).mul hWd).mul hMd')
  simp only [hinv] at hPhi
  have hO : polarO (A t) (B t) (Z t) = W * M * W * W := by rw [polarO, hinv, ← hM]
  have hOe : ∀ i j, M i j = y i * polarO (A t) (B t) (Z t) i j * y j ^ 2 := by
    intro i j
    have := hy i
    have := hy j
    rw [hO]
    simp only [hW, mul_diagonal, diagonal_mul]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · refine hPhi.congr_deriv ?_
    rw [← sos_identity hy _ M rho tau lam hOe]
    have hGd2 : G = diagonal fun i => y i ^ 2 := by
      rw [hGZ, hZ0, diagonal_mul_diagonal]; congr 1; funext i; ring
    have hWW : W * W = diagonal fun i => (y i ^ 2)⁻¹ := by
      rw [hW, diagonal_mul_diagonal]; congr 1; funext i; rw [sq, mul_inv]
    have hHe : ∀ i j, H i j = (if i = j then -2 * rho * y i ^ 4 - 2 * lam * y i ^ 2 else 0)
        + tau * (M i j + M j i) := by
      intro i j
      rw [hH, hGd2, diagonal_mul_diagonal]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
        diagonal_apply]
      split_ifs <;> ring
    have hM'e : ∀ i, M' i i = -rho * (y i ^ 2 * M i i + 2 * (M i i * y i ^ 2)) - 3 * lam * M i i
        + tau * (y i ^ 4 + ∑ j, M i j * (y j ^ 2)⁻¹ * M j i + ∑ j, M i j * (y j ^ 2)⁻¹ * M i j) := by
      intro i
      rw [hM', hWW, hGd2, diagonal_mul_diagonal]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul,
        mul_diagonal, Matrix.mul_apply (M := M * diagonal fun i => (y i ^ 2)⁻¹), transpose_apply,
        diagonal_apply_eq]
      ring
    have split : trace ((((-(W * Z' * W)) * W + W * (-(W * Z' * W))) * W + W * W * (-(W * Z' * W))) * M
          + W * W * W * M')
        = -(trace (W * Z' * (W * W * W) * M) + trace (W * W * Z' * (W * W) * M)
            + trace (W * W * W * Z' * W * M)) + trace (W * W * W * M') := by
      simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, trace_add, trace_neg, Matrix.mul_assoc]
      ring
    have W3 : W * W * W = diagonal fun i => (y i ^ 3)⁻¹ := by
      rw [hWW, hW, diagonal_mul_diagonal]; congr 1; funext i; rw [← mul_inv, pow_succ (y i) 2]
    have tr3 : ∀ (a b : m → ℝ), trace (diagonal a * Z' * diagonal b * M)
        = ∑ i, ∑ j, a i * Z' i j * b j * M j i := by
      intro a b
      simp only [trace, diag, Matrix.mul_apply (N := M), mul_diagonal, diagonal_mul]
    rw [← hM, split, W3, hWW, hW, tr3, tr3, tr3]
    congr 1
    · congr 1
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := hy i
      have := hy j
      have hij : y i + y j ≠ 0 := (add_pos (hy i) (hy j)).ne'
      rw [← hHe]
      simp only [hZ', of_apply]
      field_simp
    · simp only [trace, diag, diagonal_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hM'e]
  all_goals
    set Q := A t * W with hQ
    set C := B t * A t * (W * W) with hC
    have hQQ : Qᵀ * Q = 1 := by
      rw [hQ, transpose_mul, hWt, Matrix.mul_assoc, ← Matrix.mul_assoc (A t)ᵀ, ← hG, hGZ,
        Matrix.mul_assoc, hZW, Matrix.mul_one, hWZ]
    have hCC : Cᵀ * C = 1 := by
      have h1 : Cᵀ * C = W * W * ((A t)ᵀ * ((B t)ᵀ * B t) * A t) * (W * W) := by
        simp only [hC, transpose_mul, hWt, Matrix.mul_assoc]
      have h2 : (A t)ᵀ * (A t * (A t)ᵀ) * A t = G * G := by simp only [hG, Matrix.mul_assoc]
      rw [h1, hbal, h2, ← Matrix.mul_assoc (W * W) G, hWWG, Matrix.one_mul, hGWW]
    have hOQ : polarO (A t) (B t) (Z t) = Qᵀ * C := by
      rw [hO]; simp only [hQ, hC, hM, transpose_mul, hWt, Matrix.mul_assoc]
    have nn : ∀ E : Matrix n m ℝ, (Eᵀ * E).PosSemidef := fun E => by
      have := posSemidef_conjTranspose_mul_self E
      rwa [conjTranspose_eq_transpose_of_trivial] at this
  · have e : (Q - C * (Cᵀ * Q))ᵀ * (Q - C * (Cᵀ * Q))
        = 1 - polarO (A t) (B t) (Z t) * (polarO (A t) (B t) (Z t))ᵀ := by
      have h1 : ∀ X : Matrix m m ℝ, Cᵀ * (C * X) = X := fun X => by
        rw [← Matrix.mul_assoc, hCC, Matrix.one_mul]
      rw [hOQ]
      simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, h1, hQQ]
      abel
    rw [← e]; exact nn _
  · have e : (C - Q * (Qᵀ * C))ᵀ * (C - Q * (Qᵀ * C))
        = 1 - (polarO (A t) (B t) (Z t))ᵀ * polarO (A t) (B t) (Z t) := by
      have h1 : ∀ X : Matrix m m ℝ, Qᵀ * (Q * X) = X := fun X => by
        rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
      rw [hOQ]
      simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, h1, hCC]
      abel
    rw [← e]; exact nn _

/-- **The derivative of the trace of the polar factor.** Stop-gradient flow with `Σ = ρ I`, `Σyx = τ I`, at a
time `t` with `Bᵀ B = A Aᵀ` and `A` of full column rank: `Z s = (A(s)ᵀ A(s))^{1/2}` positive definite near `t`.
If `Z t = V diag(y) Vᵀ` with `V` orthogonal and `O = Vᵀ (Z⁻¹ Aᵀ B A Z⁻²) V`, then `Φ' = τ · sosP y O`, and the
matrix `O` is a contraction. -/
theorem prop5 {lam rho tau : ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ} {Z : ℝ → Matrix m m ℝ}
    {t : ℝ} {y : m → ℝ} {V : Matrix m m ℝ}
    (hA : HasMatDeriv A (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hB : HasMatDeriv B (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hD : gap (A t) (B t) = 0) (hZ : ∀ᶠ s in 𝓝 t, (Z s).PosDef ∧ Z s * Z s = (A s)ᵀ * A s)
    (hy : ∀ i, 0 < y i) (hV : Vᵀ * V = 1) (hZ0 : Z t = V * diagonal y * Vᵀ) :
    HasDerivAt (fun s => phiP (A s) (B s) (Z s))
        (tau * sosP y (Vᵀ * polarO (A t) (B t) (Z t) * V)) t ∧
      (1 - (Vᵀ * polarO (A t) (B t) (Z t) * V) * (Vᵀ * polarO (A t) (B t) (Z t) * V)ᵀ).PosSemidef ∧
      (1 - (Vᵀ * polarO (A t) (B t) (Z t) * V)ᵀ * (Vᵀ * polarO (A t) (B t) (Z t) * V)).PosSemidef := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have c1 : ∀ X : Matrix m m ℝ, V * (Vᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
  have c2 : ∀ X : Matrix m m ℝ, Vᵀ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have inv : ∀ X : Matrix m m ℝ, IsUnit X.det → (Vᵀ * X * V)⁻¹ = Vᵀ * X⁻¹ * V := by
    intro X hX
    refine inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc, c1]
    rw [← Matrix.mul_assoc X, mul_nonsing_inv _ hX, Matrix.one_mul, hV]
  have cV : ∀ X : ℝ → Matrix n m ℝ, ∀ X' : Matrix n m ℝ, HasMatDeriv X X' t →
      HasMatDeriv (fun s => X s * V) (X' * V) t := fun X X' h =>
    (h.mul (hasMatDeriv_const V t)).congr_deriv (by simp)
  have eR : ∀ (a : Matrix n m ℝ) (b : Matrix n n ℝ),
      resid (rho • 1) (tau • 1) (a * V) b (a * V) = resid (rho • 1) (tau • 1) a b a * V := by
    intro a b
    simp only [resid, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hA' : HasMatDeriv (fun s => A s * V)
      (fieldA lam (rho • 1) (tau • 1) (A t * V) (B t) (A t * V)) t := by
    refine (cV _ _ hA).congr_deriv ?_
    simp only [fieldA, eR, Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have outer : ∀ X Y : Matrix n m ℝ, (X * V) * (Y * V)ᵀ = X * Yᵀ := fun X Y => by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV', Matrix.one_mul]
  have hB' : HasMatDeriv B (fieldB lam (rho • 1) (tau • 1) (A t * V) (B t) (A t * V)) t := by
    refine hB.congr_deriv ?_
    simp only [fieldB, eR, outer]
  have hD' : gap (A t * V) (B t) = 0 := by rw [gap, outer]; exact hD
  have gram : ∀ X : Matrix n m ℝ, (X * V)ᵀ * (X * V) = Vᵀ * (Xᵀ * X) * V := fun X => by
    simp only [transpose_mul, Matrix.mul_assoc]
  have hZ' : ∀ᶠ s in 𝓝 t, (Vᵀ * Z s * V).PosDef ∧
      (Vᵀ * Z s * V) * (Vᵀ * Z s * V) = (A s * V)ᵀ * (A s * V) := by
    filter_upwards [hZ] with s hs
    constructor
    · have hinj : Function.Injective V.mulVec := fun u v h => by
        have := congrArg (fun w => Vᵀ *ᵥ w) h
        simpa only [mulVec_mulVec, hV, one_mulVec] using this
      have := hs.1.conjTranspose_mul_mul_same hinj
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    · rw [gram, ← hs.2]
      simp only [Matrix.mul_assoc, c1]
  have hZ0' : Vᵀ * Z t * V = diagonal y := by
    rw [hZ0]; simp only [Matrix.mul_assoc, c2, hV, Matrix.mul_one]
  have key := prop5_diag (Z := fun s => Vᵀ * Z s * V) hA' hB' hD' hZ' hy hZ0'
  have mid : ∀ (X : Matrix n m ℝ) (b : Matrix n n ℝ), (X * V)ᵀ * b * (X * V) = Vᵀ * (Xᵀ * b * X) * V :=
    fun X b => by simp only [transpose_mul, Matrix.mul_assoc]
  have eO : polarO (A t * V) (B t) (Vᵀ * Z t * V) = Vᵀ * polarO (A t) (B t) (Z t) * V := by
    have hu : IsUnit (Z t).det := (hZ.self_of_nhds).1.det_pos.ne'.isUnit
    simp only [polarO]
    rw [inv _ hu, mid]
    simp only [Matrix.mul_assoc, c1]
  rw [eO] at key
  refine ⟨key.1.congr_of_eventuallyEq ?_, key.2⟩
  filter_upwards [hZ] with s hs
  have hu : IsUnit (Z s).det := hs.1.det_pos.ne'.isUnit
  simp only [phiP]
  rw [inv _ hu, mid]
  simp only [Matrix.mul_assoc, c1]
  rw [trace_mul_comm Vᵀ]
  simp only [Matrix.mul_assoc, hV', Matrix.mul_one]

/-- **Monotonicity of the trace of the polar factor.** For `τ ≥ 0` the derivative exists and is nonnegative,
and for `τ > 0` it vanishes only if the compressed isometry factor is symmetric and orthogonal. -/
theorem prop5_mono {lam rho tau : ℝ} (htau : 0 ≤ tau) {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    {Z : ℝ → Matrix m m ℝ} {t : ℝ}
    (hA : HasMatDeriv A (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hB : HasMatDeriv B (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)) t)
    (hD : gap (A t) (B t) = 0) (hZ : ∀ᶠ s in 𝓝 t, (Z s).PosDef ∧ Z s * Z s = (A s)ᵀ * A s) :
    ∃ d, HasDerivAt (fun s => phiP (A s) (B s) (Z s)) d t ∧ 0 ≤ d ∧
      (0 < tau → d = 0 → (polarO (A t) (B t) (Z t))ᵀ = polarO (A t) (B t) (Z t) ∧
        polarO (A t) (B t) (Z t) * (polarO (A t) (B t) (Z t))ᵀ = 1) := by
  have hP := (hZ.self_of_nhds).1
  have hH := hP.isHermitian
  set V : Matrix m m ℝ := (hH.eigenvectorUnitary : Matrix m m ℝ) with hVd
  set y := hH.eigenvalues with hyd
  have hV : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hZ0 : Z t = V * diagonal y * Vᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  have hy : ∀ i, 0 < y i := hP.eigenvalues_pos
  obtain ⟨h1, h2, h3⟩ := prop5 hA hB hD hZ hy hV hZ0
  refine ⟨_, h1, mul_nonneg htau (sosP_nonneg hy (rows_le h2) (cols_le h3)), fun ht h0 => ?_⟩
  have h5 := (sosP_eq_zero_iff hy (rows_le h2) (cols_le h3)).1 ((mul_eq_zero.1 h0).resolve_left ht.ne')
  have h4 : (Vᵀ * polarO (A t) (B t) (Z t) * V)ᵀ = Vᵀ * polarO (A t) (B t) (Z t) * V ∧
      (Vᵀ * polarO (A t) (B t) (Z t) * V) * (Vᵀ * polarO (A t) (B t) (Z t) * V)ᵀ = 1 := by
    refine ⟨h5.1, (sub_eq_zero.1 (h2.trace_eq_zero_iff.1 ?_)).symm⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [diag_apply, Matrix.sub_apply, one_apply_eq, Matrix.mul_apply]
    simp only [transpose_apply, ← sq]
    rw [h5.2 i, sub_self]
  set O := polarO (A t) (B t) (Z t)
  have c1 : ∀ X : Matrix m m ℝ, V * (Vᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
  have back : ∀ X : Matrix m m ℝ, V * (Vᵀ * X * V) * Vᵀ = X := fun X => by
    simp only [Matrix.mul_assoc, c1, hV', Matrix.mul_one]
  constructor
  · have := congrArg (fun X => V * X * Vᵀ) h4.1
    have e : (Vᵀ * O * V)ᵀ = Vᵀ * Oᵀ * V := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    simpa only [e, back] using this
  · have := congrArg (fun X => V * X * Vᵀ) h4.2
    have e : (Vᵀ * O * V) * (Vᵀ * O * V)ᵀ = Vᵀ * (O * Oᵀ) * V := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, c1]
    simpa only [e, back, Matrix.mul_one, hV'] using this

/-- `Φ` is the trace of `B` against the square root of the pseudoinverse of `A Aᵀ`: with `S = A Z⁻³ Aᵀ`,
`S` is positive semidefinite, `N = S²` is the Moore-Penrose inverse of `P = A Aᵀ`, and `tr (B S) = Φ`. -/
lemma phi_eq (A : Matrix n m ℝ) (B : Matrix n n ℝ) {Z : Matrix m m ℝ} (hZ : Z.PosDef)
    (h : Z * Z = Aᵀ * A) :
    let S := A * (Z⁻¹ * Z⁻¹ * Z⁻¹) * Aᵀ
    let P := A * Aᵀ
    S.PosSemidef ∧ P * (S * S) * P = P ∧ S * S * P * (S * S) = S * S ∧ (P * (S * S))ᵀ = P * (S * S) ∧
      (S * S * P)ᵀ = S * S * P ∧ trace (B * S) = phiP A B Z := by
  intro S P
  have hu : IsUnit Z.det := hZ.det_pos.ne'.isUnit
  set W := Z⁻¹ with hW
  have hZW : Z * W = 1 := mul_nonsing_inv _ hu
  have hWZ : W * Z = 1 := nonsing_inv_mul _ hu
  have hWt : Wᵀ = W := by
    have := hZ.isHermitian.inv.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have c1 : ∀ X : Matrix m n ℝ, W * (Z * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hWZ, Matrix.one_mul]
  have c2 : ∀ X : Matrix m n ℝ, Z * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hZW, Matrix.one_mul]
  have cg : ∀ X : Matrix m n ℝ, Aᵀ * (A * X) = Z * (Z * X) := fun X => by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  have hSS : S * S = A * (W * W * W * W) * Aᵀ := by
    simp only [S, ← hW, Matrix.mul_assoc, cg, c1, c2]
  have hPN : P * (S * S) = A * (W * W) * Aᵀ := by
    rw [hSS]; simp only [P, Matrix.mul_assoc, cg, c1, c2]
  have hNP : S * S * P = A * (W * W) * Aᵀ := by
    rw [hSS]; simp only [P, Matrix.mul_assoc, cg, c1, c2]
  have sym : (A * (W * W) * Aᵀ)ᵀ = A * (W * W) * Aᵀ := by
    simp only [transpose_mul, transpose_transpose, hWt, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, by rw [hPN, sym], by rw [hNP, sym], ?_⟩
  · have := (hZ.inv.posSemidef.pow 3).mul_mul_conjTranspose_same A
    rw [conjTranspose_eq_transpose_of_trivial, pow_succ, pow_two] at this
    exact this
  · rw [hPN]; simp only [P, Matrix.mul_assoc, cg, c1, c2]
  · rw [hNP, hSS]; simp only [Matrix.mul_assoc, cg, c1, c2]
  · rw [phiP, ← hW]
    simp only [S]
    rw [show B * (A * (W * W * W) * Aᵀ) = (B * A * (W * W * W)) * Aᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm, show Aᵀ * (B * A * (W * W * W)) = (Aᵀ * B * A) * (W * W * W) by
        simp only [Matrix.mul_assoc], trace_mul_comm]

/-- A positive definite square root `(Aᵀ A)^{1/2}` exists when `Aᵀ A` is positive definite, so the hypothesis on
`Z` in `prop5` asks only for full column rank near `t`. -/
lemma exists_sqrtP {G : Matrix m m ℝ} (hG : G.PosDef) : ∃ Z : Matrix m m ℝ, Z.PosDef ∧ Z * Z = G := by
  have hH := hG.isHermitian
  set V : Matrix m m ℝ := (hH.eigenvectorUnitary : Matrix m m ℝ) with hVd
  have hV : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hG0 : G = V * diagonal hH.eigenvalues * Vᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rfl
  have hpos : ∀ i, 0 < Real.sqrt (hH.eigenvalues i) := fun i => Real.sqrt_pos.2 (hG.eigenvalues_pos i)
  refine ⟨V * diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Vᵀ, ?_, ?_⟩
  · have hinj : Function.Injective Vᵀ.mulVec := fun u v h => by
      have := congrArg (fun w => V *ᵥ w) h
      simpa only [mulVec_mulVec, hV', one_mulVec] using this
    have := (PosDef.diagonal hpos).conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this
  · conv_rhs => rw [hG0]
    have c : ∀ X : Matrix m m ℝ, Vᵀ * (V * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    simp only [Matrix.mul_assoc, c]
    rw [← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hG.eigenvalues_pos i).le

/-- **Non-vacuity of `prop5`.** `ρ = λ = 0`, `τ = 1`, `A = e₁` (`n = 2`, `m = 1`), `B = e₂ e₁ᵀ`: the hypotheses
hold at `t = 0` and the derivative is `1 ≠ 0`. -/
theorem prop5_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Z : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      HasMatDeriv A (fieldA 0 ((0 : ℝ) • 1) ((1 : ℝ) • 1) (A 0) (B 0) (A 0)) 0 ∧
      HasMatDeriv B (fieldB 0 ((0 : ℝ) • 1) ((1 : ℝ) • 1) (A 0) (B 0) (A 0)) 0 ∧
      gap (A 0) (B 0) = 0 ∧ (∀ᶠ s in 𝓝 (0 : ℝ), (Z s).PosDef ∧ Z s * Z s = (A s)ᵀ * A s) ∧
      HasDerivAt (fun s => phiP (A s) (B s) (Z s)) 1 0 := by
  set a : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0] with ha
  set b : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0] with hb
  set d : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0] with hd
  refine ⟨fun _ => a, fun s => b + s • d, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
  · have : fieldA 0 ((0 : ℝ) • 1) ((1 : ℝ) • 1) a (b + (0:ℝ) • d) a = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fieldA, resid, ha, hb, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; exact hasMatDeriv_const _ 0
  · have : fieldB 0 ((0 : ℝ) • 1) ((1 : ℝ) • 1) a (b + (0:ℝ) • d) a = d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fieldB, resid, ha, hb, hd, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    rw [this]
    intro i j
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d i j)).const_add (b i j)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gap, ha, hb, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  · refine Eventually.of_forall fun _ => ⟨PosDef.one, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [ha, Matrix.mul_apply, Fin.sum_univ_two]
  · have : (fun s => phiP a (b + s • d) 1) = fun s => s := by
      funext s
      simp [phiP, ha, hb, hd, trace, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]; exact hasDerivAt_id 0

end Polar

end NcConv
