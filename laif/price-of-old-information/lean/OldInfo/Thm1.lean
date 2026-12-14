import OldInfo.Flow

/-!
# The price of old information: Theorem 1, lower bound

For every rule with delayed information (`Net.Admissible`), with any random seed, there is an instance with at
least one rising router whose expected loss is at least `V*^2/(2ν)` in the limit (`Net.lower_bound`).
-/

namespace OldInfo

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace Net

variable {k : ℕ} {N : Net k} {Ω : Type*} [MeasurableSpace Ω] {R : Rule Ω k}

/-! ### Information before time `Δ` -/

lemma inflow_congr {S S' : Finset (Fin k)} {j : Fin k} (h : j ∈ S ↔ j ∈ S') : N.inflow S j = N.inflow S' j := by
  funext t; simp only [inflow, h]

lemma inflow_early (hN : N.Valid) (S S' : Finset (Fin k)) (i : Fin k) {t : ℝ} (ht : t < 0) :
    N.inflow S i t = N.inflow S' i t := by
  unfold inflow
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- Before time `Δ` a router acts the same in all instances in which it rises or does not rise alike. -/
lemma x_early (hN : N.Valid) (hR : N.Admissible R) {S S' : Finset (Fin k)} {j : Fin k} (h : j ∈ S ↔ j ∈ S')
    (ω : Ω) {t : ℝ} (ht : t < N.Δ) : N.x R S ω j t = N.x R S' ω j t :=
  hR.info ω j _ _ _ _ t (fun s _ => by rw [inflow_congr h]) fun i s hs =>
    inflow_early hN S S' i (by linarith)

/-- Link-1 volume of router `j` on `[0, Δ)`. -/
def vol (N : Net k) (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) : ℝ := ∫ t in (0:ℝ)..N.Δ, N.x R S ω j t

lemma vol_congr (hN : N.Valid) (hR : N.Admissible R) {S S' : Finset (Fin k)} {j : Fin k} (h : j ∈ S ↔ j ∈ S')
    (ω : Ω) : vol N R S ω j = vol N R S' ω j := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ N.Δ := by
    rw [ae_iff]; simp only [ne_eq, not_not, setOf_eq_eq_singleton]; exact measure_singleton _
  unfold vol
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with t ht htI
  rw [uIoc_of_le hN.hΔ.le] at htI
  exact x_early hN hR h ω (lt_of_le_of_ne htI.2 ht)

lemma int_f1 (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) :
    ∫ t in (0:ℝ)..N.Δ, N.f1 R S ω t = ∑ j, vol N R S ω j := by
  unfold f1 vol
  exact intervalIntegral.integral_finsetSum fun j _ => x_ii hN hR S ω j _ _

lemma int_f1_single (hN : N.Valid) (hR : N.Admissible R) (ω : Ω) (j : Fin k) :
    ∫ t in (0:ℝ)..N.Δ, N.f1 R {j} ω t =
      vol N R Finset.univ ω j + ∑ i ∈ Finset.univ.erase j, vol N R ∅ ω i := by
  rw [int_f1 hN hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · exact vol_congr hN hR (by simp) ω
  · refine Finset.sum_congr rfl fun i hi => vol_congr hN hR ?_ ω
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    exact Finset.ne_of_mem_erase hi

lemma vol_empty_le (hN : N.Valid) (hR : N.Admissible R) (ω : Ω) (i : Fin k) :
    vol N R ∅ ω i ≤ N.c i * N.Δ := by
  unfold vol
  have := intervalIntegral.integral_mono_on (g := fun _ => N.c i) hN.hΔ.le (x_ii hN hR ∅ ω i _ _)
    intervalIntegrable_const fun t ht => (hR.feas ∅ ω i t).2.trans (by rw [inflow_pos ∅ i hN ht.1]; simp)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

lemma vol_nonneg (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) :
    0 ≤ vol N R S ω j :=
  intervalIntegral.integral_nonneg hN.hΔ.le fun t _ => (hR.feas S ω j t).1

lemma vol_le (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) :
    vol N R S ω j ≤ (N.c j + N.β) * N.Δ := by
  unfold vol
  have := intervalIntegral.integral_mono_on hN.hΔ.le (x_ii hN hR S ω j _ _) intervalIntegrable_const
    fun t _ => (hR.feas S ω j t).2.trans (inflow_le hN S j t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-! ### Measurability and bounds -/

lemma intg_meas {F : Ω × ℝ → ℝ} (hF : Measurable F) (a b : ℝ) : Measurable fun ω => ∫ u in a..b, F (ω, u) := by
  have h1 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b a))).measurable
  exact h1.sub h2

lemma f1_jmeas (hR : N.Admissible R) (S : Finset (Fin k)) : Measurable fun p : Ω × ℝ => N.f1 R S p.1 p.2 := by
  show Measurable fun p : Ω × ℝ => ∑ j, N.x R S p.1 j p.2
  exact Finset.measurable_sum _ fun j _ => hR.meas S j

lemma vol_meas (hR : N.Admissible R) (S : Finset (Fin k)) (j : Fin k) : Measurable fun ω => vol N R S ω j :=
  intg_meas (F := fun p : Ω × ℝ => N.x R S p.1 j p.2) (hR.meas S j) _ _

lemma X_joint (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) :
    Measurable (Function.uncurry fun t ω => N.X R S ω t) :=
  measurable_uncurry_of_continuous_of_measurable (fun ω => X_cont hN hR S ω) fun t =>
    intg_meas (F := fun p : Ω × ℝ => N.f1 R S p.1 p.2 - N.ν) ((f1_jmeas hR S).sub measurable_const) _ _

lemma q_joint (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) :
    Measurable (Function.uncurry fun t ω => N.q R S ω t) := by
  have e : (Function.uncurry fun t ω => N.q R S ω t) = fun p : ℝ × Ω =>
      N.X R S p.2 p.1 - min 0 (⨅ r : ℚ, N.X R S p.2 (max (-N.T0) (min (r : ℝ) p.1))) := by
    funext p
    simp only [Function.uncurry, q, refl, runInf_eq_rat (X_cont hN hR S p.2)]
  rw [e]
  have hX := X_joint hN hR S
  refine hX.sub (measurable_const.min (Measurable.iInf fun r => ?_))
  exact hX.comp ((measurable_const.max (measurable_const.min measurable_fst)).prodMk measurable_snd)

lemma q_meas (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (t : ℝ) :
    Measurable fun ω => N.q R S ω t :=
  (q_joint hN hR S).comp (measurable_const.prodMk measurable_id)

lemma D_meas (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (t : ℝ) :
    Measurable fun ω => N.D R S ω t :=
  intg_meas (F := fun p : Ω × ℝ => N.opt1 p.2 - N.f1 R S p.1 p.2)
    ((opt1_meas.comp measurable_snd).sub (f1_jmeas hR S)) _ _

/-- A bound on all rates: `C = ν + (ν - s + k β)`. -/
def C (N : Net k) : ℝ := N.ν + (N.ν - N.s + k * N.β)

lemma C_nonneg (hN : N.Valid) : 0 ≤ N.C := by
  have : 0 ≤ (k : ℝ) * N.β := mul_nonneg (Nat.cast_nonneg _) (hN.hs.le.trans hN.hβ)
  unfold C; linarith [hN.hsν, hN.hν]

lemma X_bound (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t T : ℝ} (ht : -N.T0 ≤ t)
    (htT : t ≤ T) : |N.X R S ω t| ≤ N.C * (T + N.T0) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -N.T0) (b := t) (C := N.C)
    (f := fun u => N.f1 R S ω u - N.ν) fun u _ => by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := f1_nonneg hR S ω u
      have h2 := f1_le hN hR S ω u
      have : 0 ≤ (k : ℝ) * N.β := mul_nonneg (Nat.cast_nonneg _) (hN.hs.le.trans hN.hβ)
      unfold C
      constructor <;> linarith [hN.hsν, hN.hν]
  rw [Real.norm_eq_abs] at this
  have h3 : |t - -N.T0| ≤ T + N.T0 := by rw [abs_of_nonneg (by linarith)]; linarith
  exact this.trans (mul_le_mul_of_nonneg_left h3 (C_nonneg hN))

lemma q_bound (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t T : ℝ} (ht : -N.T0 ≤ t)
    (htT : t ≤ T) : |N.q R S ω t| ≤ 2 * (N.C * (T + N.T0)) := by
  rw [abs_of_nonneg (q_nonneg hN hR S ω ht)]
  have h1 := (abs_le.1 (X_bound hN hR S ω ht htT)).2
  have h2 : -(N.C * (T + N.T0)) ≤ runInf (-N.T0) (N.X R S ω) t :=
    le_runInf ht fun s hs => (abs_le.1 (X_bound hN hR S ω hs.1 (hs.2.trans htT))).1
  have h0 : 0 ≤ N.C * (T + N.T0) := mul_nonneg (C_nonneg hN) (by linarith)
  have h3 : -(N.C * (T + N.T0)) ≤ min 0 (runInf (-N.T0) (N.X R S ω) t) := le_min (by linarith) h2
  simp only [q, refl]
  linarith

lemma D_bound (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {T : ℝ} (hT : -N.T0 ≤ T) :
    |N.D R S ω T| ≤ N.C * (T + N.T0) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -N.T0) (b := T) (C := N.C)
    (f := fun u => N.opt1 u - N.f1 R S ω u) fun u _ => by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := f1_nonneg hR S ω u
      have h2 := f1_le hN hR S ω u
      have h3 : 0 ≤ N.opt1 u := by unfold opt1; split_ifs <;> linarith [hN.hsν, hN.hν]
      have h4 : N.opt1 u ≤ N.ν := by unfold opt1; split_ifs <;> linarith [hN.hs, hN.hν]
      have : 0 ≤ (k : ℝ) * N.β := mul_nonneg (Nat.cast_nonneg _) (hN.hs.le.trans hN.hβ)
      unfold C
      constructor <;> linarith [hN.hsν, hN.hν]
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T - -N.T0)] at this
  unfold D
  linarith

lemma q_prod (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (P : Measure Ω) [IsFiniteMeasure P]
    {t t' : ℝ} (ht : -N.T0 ≤ t) (htt : t ≤ t') :
    Integrable (Function.uncurry fun u ω => N.q R S ω u) ((volume.restrict (Ioc t t')).prod P) := by
  have hj := q_joint hN hR S
  refine Integrable.of_bound hj.aestronglyMeasurable (2 * (N.C * (t' + N.T0))) ?_
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hj.norm measurable_const)]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact q_bound hN hR S ω (ht.trans hu.1.le) hu.2

lemma q_int (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (P : Measure Ω) [IsFiniteMeasure P]
    {t : ℝ} (ht : -N.T0 ≤ t) : Integrable (fun ω => N.q R S ω t) P :=
  Integrable.of_bound (q_meas hN hR S t).aestronglyMeasurable _
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact q_bound hN hR S ω ht le_rfl)

lemma intq_int (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (P : Measure Ω) [IsFiniteMeasure P]
    {t t' : ℝ} (ht : -N.T0 ≤ t) (htt : t ≤ t') : Integrable (fun ω => ∫ u in t..t', N.q R S ω u) P :=
  (q_prod hN hR S P ht htt).integral_prod_right.congr
    (ae_of_all _ fun ω => (intervalIntegral.integral_of_le htt).symm)

lemma loss_int (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (P : Measure Ω) [IsFiniteMeasure P]
    {T : ℝ} (hT : -N.T0 ≤ T) : Integrable (fun ω => N.loss R S ω T) P := by
  have hD : Integrable (fun ω => N.D R S ω T) P :=
    Integrable.of_bound (D_meas hN hR S T).aestronglyMeasurable _
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact D_bound hN hR S ω hT)
  have hq2 : Integrable (fun ω => N.q R S ω T ^ 2 / (2 * N.ν)) P :=
    Integrable.of_bound (((q_meas hN hR S T).pow_const 2).div_const _).aestronglyMeasurable
      ((2 * (N.C * (T + N.T0))) ^ 2 / (2 * N.ν)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hN.hν] : 0 < 2 * N.ν), abs_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (q_bound hN hR S ω hT le_rfl) 2) (by linarith [hN.hν]))
  exact ((hD.const_mul N.δ).add (intq_int hN hR S P le_rfl hT)).add hq2

/-! ### Expected loss -/

/-- If `Y - δ q(T)` bounds the loss for every realization, the expected loss is eventually at least `E Y - ε`. -/
lemma exp_bound (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Integrable Y P)
    (hYle : ∀ ω T, N.Δ ≤ T → Y ω - N.δ * N.q R S ω T ≤ N.loss R S ω T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (∫ ω, Y ω ∂P) - ε ≤ ∫ ω, N.loss R S ω T ∂P := by
  have ha : -N.T0 ≤ N.Δ := by linarith [hN.hΔ, hN.hT0]
  set g : ℝ → ℝ := fun t => ∫ ω, N.q R S ω t ∂P with hg
  have hg0 : ∀ t, N.Δ ≤ t → 0 ≤ g t := fun t ht =>
    integral_nonneg fun ω => q_nonneg hN hR S ω (ha.trans ht)
  have hgL : ∀ t t', N.Δ ≤ t → t ≤ t' → g t - N.ν * (t' - t) ≤ g t' := by
    intro t t' ht htt
    have hI : Integrable (fun ω => N.q R S ω t - N.ν * (t' - t)) P :=
      (q_int hN hR S P (ha.trans ht)).sub (integrable_const _)
    have h1 := integral_mono hI (q_int hN hR S P (ha.trans (ht.trans htt)))
      fun ω => q_fall hN hR S ω (ha.trans ht) htt
    rw [integral_sub (q_int hN hR S P (ha.trans ht)) (integrable_const _), MeasureTheory.integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hgi : ∀ t t', N.Δ ≤ t → t ≤ t' → IntervalIntegrable g volume t t' := fun t t' ht htt =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htt).mpr
      (q_prod hN hR S P (ha.trans ht) htt).integral_prod_left
  have hfub : ∀ T, N.Δ ≤ T → ∫ t in N.Δ..T, g t = ∫ ω, (∫ t in N.Δ..T, N.q R S ω t) ∂P := by
    intro T hT
    rw [intervalIntegral.integral_of_le hT]
    calc ∫ t in Ioc N.Δ T, g t = ∫ t, ∫ ω, N.q R S ω t ∂P ∂(volume.restrict (Ioc N.Δ T)) := rfl
      _ = ∫ ω, ∫ t, N.q R S ω t ∂(volume.restrict (Ioc N.Δ T)) ∂P :=
          integral_integral_swap (q_prod hN hR S P ha hT)
      _ = _ := by congr 1; funext ω; exact (intervalIntegral.integral_of_le hT).symm
  have hA : ∀ T, N.Δ ≤ T → (∫ ω, Y ω ∂P) - N.δ * g T ≤ ∫ ω, N.loss R S ω T ∂P := by
    intro T hT
    have hqi := (q_int hN hR S P (ha.trans hT)).const_mul N.δ
    have hI : Integrable (fun ω => Y ω - N.δ * N.q R S ω T) P := hY.sub hqi
    have := integral_mono hI (loss_int hN hR S P (ha.trans hT)) fun ω => hYle ω T hT
    rwa [integral_sub hY hqi, integral_const_mul] at this
  have hB : ∀ T, N.Δ ≤ T → -(N.ν * N.δ ^ 2 / 2) + ∫ t in N.Δ..T, g t ≤ ∫ ω, N.loss R S ω T ∂P := by
    intro T hT
    have hI : Integrable (fun ω => -(N.ν * N.δ ^ 2 / 2) + ∫ t in N.Δ..T, N.q R S ω t) P :=
      (integrable_const _).add (intq_int hN hR S P ha hT)
    have := integral_mono hI (loss_int hN hR S P (ha.trans hT)) fun ω => loss_ge_int hN hR S ω hT
    rw [integral_add (integrable_const _) (intq_int hN hR S P ha hT), MeasureTheory.integral_const,
      probReal_univ, one_smul] at this
    rw [hfub T hT]
    exact this
  filter_upwards [small_or_large (M := (∫ ω, Y ω ∂P) + N.ν * N.δ ^ 2 / 2) hN.hν (div_pos hε hN.hδ) hg0 hgL hgi,
    eventually_ge_atTop N.Δ] with T hT hΔT
  rcases hT with h | h
  · have h1 := hA T hΔT
    have h2 : N.δ * g T ≤ ε := by
      have := mul_le_mul_of_nonneg_left h hN.hδ.le
      rwa [mul_div_cancel₀ _ hN.hδ.ne'] at this
    linarith
  · have := hB T hΔT
    linarith

lemma jensen_sq (P : Measure Ω) [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Integrable V P)
    (hV2 : Integrable (fun ω => V ω ^ 2) P) : (∫ ω, V ω ∂P) ^ 2 ≤ ∫ ω, V ω ^ 2 ∂P := by
  set m := ∫ ω, V ω ∂P with hm
  have h : 0 ≤ ∫ ω, (V ω - m) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have e : (fun ω => (V ω - m) ^ 2) = fun ω => V ω ^ 2 - 2 * m * V ω + m ^ 2 := by funext ω; ring
  have hI : Integrable (fun ω => V ω ^ 2 - 2 * m * V ω) P := hV2.sub (hV.const_mul _)
  rw [e, integral_add hI (integrable_const _), integral_sub hV2 (hV.const_mul _), integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul, ← hm] at h
  nlinarith

/-! ### Theorem 1, lower bound -/

/-- **Theorem 1 (i).** For every rule with delayed information, deterministic or randomized, there is an instance with
at least one rising router (a single router or all of them) whose expected loss up to `T` is, for every `ε > 0`,
eventually at least `L* - ε`, where `L* = V*^2/(2ν)` is the minimax value for `a = (1 - 1/k) s Δ`. -/
theorem lower_bound (hN : N.Valid) (hR : N.Admissible R) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ S : Finset (Fin k), S.Nonempty ∧ (∀ T, N.Δ ≤ T → Integrable (fun ω => N.loss R S ω T) P) ∧
      ∀ ε > 0, ∀ᶠ T in atTop,
        Vstar N.ν N.δ ((1 - 1 / (k : ℝ)) * N.s * N.Δ) k ^ 2 / (2 * N.ν) - ε ≤ ∫ ω, N.loss R S ω T ∂P := by
  have ha : -N.T0 ≤ N.Δ := by linarith [hN.hΔ, hN.hT0]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hN.hk
  set F1 : Ω → Fin k → ℝ := fun ω j => vol N R Finset.univ ω j with hF1
  set F0 : Ω → Fin k → ℝ := fun ω j => vol N R ∅ ω j with hF0
  have hvi : ∀ S j, Integrable (fun ω => vol N R S ω j) P := fun S j =>
    Integrable.of_bound (vol_meas hR S j).aestronglyMeasurable ((N.c j + N.β) * N.Δ) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (vol_nonneg hN hR S ω j)]; exact vol_le hN hR S ω j)
  have hF1i : ∀ j, Integrable (fun ω => F1 ω j) P := hvi _
  have hF0i : ∀ j, Integrable (fun ω => F0 ω j) P := hvi _
  set V : Ω → ℝ := fun ω => max (∑ j, F1 ω j - N.ν * N.Δ) 0 with hV
  have hSumi : Integrable (fun ω => ∑ j, F1 ω j) P := integrable_finsetSum _ fun j _ => hF1i j
  have hVm : Measurable V :=
    ((Finset.measurable_sum _ fun j _ => vol_meas hR _ j).sub measurable_const).max measurable_const
  have hVi : Integrable V P :=
    (hSumi.sub (integrable_const (N.ν * N.Δ))).abs.mono' hVm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  set W : ℝ := ∑ j, (N.c j + N.β) * N.Δ with hW
  have hVW : ∀ ω, V ω ≤ W := fun ω => by
    have h1 : ∑ j, F1 ω j ≤ W := Finset.sum_le_sum fun j _ => vol_le hN hR _ ω j
    have h2 : 0 ≤ ∑ j, F1 ω j := Finset.sum_nonneg fun j _ => vol_nonneg hN hR _ ω j
    have h3 : 0 ≤ N.ν * N.Δ := mul_nonneg hN.hν.le hN.hΔ.le
    exact max_le (by linarith) (h2.trans h1)
  have hV2 : Integrable (fun ω => V ω ^ 2) P :=
    Integrable.of_bound (hVm.pow_const 2).aestronglyMeasurable (W ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (hVW ω) 2)
  -- the realization bounds
  have hsingle : ∀ j ω T, N.Δ ≤ T →
      N.δ * deficit N.ν N.Δ (F1 ω) (F0 ω) j - N.δ * N.q R {j} ω T ≤ N.loss R {j} ω T := by
    intro j ω T hT
    have h1 := loss_ge_main hN hR {j} ω hT
    have h2 := D_Delta hN hR {j} ω
    have h3 := int_f1_single hN hR ω j
    have h4 := D0_nonneg hN hR {j} ω
    have h5 := q_nonneg hN hR {j} ω ha
    have h6 : 0 ≤ ∫ t in N.Δ..T, N.q R {j} ω t :=
      intervalIntegral.integral_nonneg hT fun t ht => q_nonneg hN hR {j} ω (ha.trans ht.1)
    have h7 : 0 ≤ N.q R {j} ω T ^ 2 / (2 * N.ν) := by have := hN.hν; positivity
    have h8 : deficit N.ν N.Δ (F1 ω) (F0 ω) j ≤ N.D R {j} ω N.Δ + N.q R {j} ω N.Δ := by
      unfold deficit; simp only [hF1, hF0]; linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hN.hδ.le
    linarith
  have hall : ∀ ω T, N.Δ ≤ T →
      V ω ^ 2 / (2 * N.ν) - N.δ * N.q R Finset.univ ω T ≤ N.loss R Finset.univ ω T := by
    intro ω T hT
    have h1 := loss_ge_main hN hR Finset.univ ω hT
    have h2 := tri hN hR Finset.univ ω hT
    have h3 := Dq_mono hN hR Finset.univ ω le_rfl hN.hΔ.le
    have h4 := D0_nonneg hN hR Finset.univ ω
    have h5 := q_nonneg hN hR Finset.univ ω (neg_T0_lt hN).le
    have h6 : 0 ≤ N.δ * (N.D R Finset.univ ω N.Δ + N.q R Finset.univ ω N.Δ) :=
      mul_nonneg hN.hδ.le (by linarith)
    have h7 : V ω ≤ N.q R Finset.univ ω N.Δ := by
      refine max_le ?_ (q_nonneg hN hR Finset.univ ω ha)
      have := q_Delta hN hR Finset.univ ω
      rw [int_f1 hN hR] at this
      exact this
    have h8 : V ω ^ 2 / (2 * N.ν) ≤ N.q R Finset.univ ω N.Δ ^ 2 / (2 * N.ν) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) h7 2) (by linarith [hN.hν])
    linarith
  -- expectations
  set EF1 : Fin k → ℝ := fun j => ∫ ω, F1 ω j ∂P with hEF1
  set EF0 : Fin k → ℝ := fun j => ∫ ω, F0 ω j ∂P with hEF0
  have hE0 : ∑ j, EF0 j ≤ (N.ν - N.s) * N.Δ := by
    calc ∑ j, EF0 j ≤ ∑ j, N.c j * N.Δ := Finset.sum_le_sum fun j _ => by
          have := integral_mono (hF0i j) (integrable_const (N.c j * N.Δ)) fun ω => vol_empty_le hN hR ω j
          rwa [MeasureTheory.integral_const, probReal_univ, one_smul] at this
      _ = (N.ν - N.s) * N.Δ := by rw [← Finset.sum_mul, hN.hcs]
  have hE1 : ∑ j, EF1 j - N.ν * N.Δ ≤ ∫ ω, V ω ∂P := by
    have h1 : ∑ j, EF1 j = ∫ ω, ∑ j, F1 ω j ∂P := (integral_finsetSum _ fun j _ => hF1i j).symm
    have hI : Integrable (fun ω => ∑ j, F1 ω j - N.ν * N.Δ) P := hSumi.sub (integrable_const _)
    have h2 := integral_mono hI hVi fun ω => le_max_left _ _
    rw [integral_sub hSumi (integrable_const _), MeasureTheory.integral_const, probReal_univ, one_smul] at h2
    linarith
  have hEV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg fun ω => le_max_right _ _
  obtain ⟨j, hj⟩ := exists_large_deficit hN.hk N.ν N.s N.Δ (∫ ω, V ω ∂P) EF1 EF0 hE0 hE1
  have hDi : Integrable (fun ω => deficit N.ν N.Δ (F1 ω) (F0 ω) j) P := by
    unfold deficit
    exact ((integrable_const _).sub (hF1i j)).sub (integrable_finsetSum _ fun i _ => hF0i i)
  have hEdef : ∫ ω, N.δ * deficit N.ν N.Δ (F1 ω) (F0 ω) j ∂P = N.δ * deficit N.ν N.Δ EF1 EF0 j := by
    rw [integral_const_mul]
    congr 1
    unfold deficit
    have hI : Integrable (fun ω => N.ν * N.Δ - F1 ω j) P := (integrable_const _).sub (hF1i j)
    rw [integral_sub hI (integrable_finsetSum _ fun i _ => hF0i i), integral_sub (integrable_const _) (hF1i j),
      integral_finsetSum _ fun i _ => hF0i i, MeasureTheory.integral_const, probReal_univ, one_smul]
  have ha0 : 0 ≤ (1 - 1 / (k : ℝ)) * N.s * N.Δ := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 1 / k) hN.hs.le) hN.hΔ.le
    exact this
  have hmm := minimax_ge (k := k) hN.hν hN.hδ ha0 hN.hk hEV
  rcases le_max_iff.1 hmm with h | h
  · refine ⟨{j}, Finset.singleton_nonempty j, fun T hT => loss_int hN hR _ P (ha.trans hT), fun ε hε => ?_⟩
    filter_upwards [exp_bound hN hR {j} P _ (hDi.const_mul N.δ) (hsingle j) hε] with T hT
    rw [hEdef] at hT
    have : N.δ * ((1 - 1 / (k : ℝ)) * N.s * N.Δ - (∫ ω, V ω ∂P) / k) ≤ N.δ * deficit N.ν N.Δ EF1 EF0 j :=
      mul_le_mul_of_nonneg_left hj hN.hδ.le
    linarith
  · refine ⟨Finset.univ, ⟨⟨0, hN.hk⟩, Finset.mem_univ _⟩, fun T hT => loss_int hN hR _ P (ha.trans hT),
      fun ε hε => ?_⟩
    filter_upwards [exp_bound hN hR Finset.univ P _ (hV2.div_const (2 * N.ν)) hall hε] with T hT
    rw [integral_div] at hT
    have hJ := jensen_sq P hVi hV2
    have : (∫ ω, V ω ∂P) ^ 2 / (2 * N.ν) ≤ (∫ ω, V ω ^ 2 ∂P) / (2 * N.ν) :=
      div_le_div_of_nonneg_right hJ (by linarith [hN.hν])
    linarith

end Net

end

end OldInfo
