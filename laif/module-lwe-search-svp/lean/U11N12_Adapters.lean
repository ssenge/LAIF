import Mathlib
import U11N12_Iface
import U11N1_Main
import U11N3_Main
import U11N5_Main
import U11N9_Main
import U11M7_Main
import U11AD_Dec
import U11G_Main
import U11K_Main

/-!
# Interface adapters, truncation, next-round sampler, and decoder-branch round system

Discharges the interface predicates from the proved theorems:

* `adapt_NP` from `U11N1.np_spec`;
* `adapt_sd_map`, `adapt_sd_pi`, `adapt_sd_cond`, `adapt_sd_bind` from `U11N5`;
* `adapt_Trunc` from `Fact23bTail`, `U11N5.sd_cond`, `U11N5.sd_pi`, and `U11M3.exists_norm_ge`;
* `adapt_Fact23b` from `U11E.slot_concentration`;
* `adapt_Babai` from `U11N1.np_babai`;
* `adapt_MoMFail` from `U11N3.i_momfail_of_lemma215`;
* `adapt_Lemma213e` from `U11G.SlotModel.lemma5e` and `U11AD`;
* `adapt_Thm196b` and `adapt_C197` from `U11M7.QInterface` and `U11M7.cor197_chernoff`;
* `nextSampler`, `accurate_next_of_thm196b`, `decoderRoundSys`, `adapt_R1_of_test_decoder`,
  and `adapt_R3_of_test_decoder_smooth` from `U11Q.DecoderModel.test_decoder` and
  `U11Q.DecoderModel.test_decoder_smooth`;
* `adapt_Prop22Fl` and `adapt_Prop22FlBudget` from `U11N9`;
* `solves_of_solvesSph_transfer` from `U11K.cor4_slots`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N12

/-! ## Direct interface adapters (`I_NP`, `I_sd_*`, `I_MoMFail`, `I_Thm196b`, `I_Prop22Fl`) -/

/-- Discharges `I_NP` from `U11N1.np_spec`. -/
theorem adapt_NP {n d : ℕ} (b : Fin d → En n) (hb : LinearIndependent ℝ b) :
    I_NP b (U11N1.np b) :=
  U11N1.np_spec b hb

/-- Identification of `I_NP` with `U11N1.I_NP`. -/
theorem I_NP_iff_N1 {n d : ℕ} (b : Fin d → En n) (np : En n → En n) :
    I_NP b np ↔ U11N1.I_NP b np := Iff.rfl

/-- Discharges `I_sd_map` from `U11N5.sd_map`. -/
theorem adapt_sd_map : I_sd_map := U11N5.sd_map

/-- Discharges `I_sd_pi` from `U11N5.sd_pi`. -/
theorem adapt_sd_pi : I_sd_pi := U11N5.sd_pi

/-- Discharges `I_sd_cond` from `U11N5.sd_cond`. -/
theorem adapt_sd_cond : I_sd_cond := U11N5.sd_cond

/-- Discharges `I_sd_bind` from `U11N5.sd_bind`. -/
theorem adapt_sd_bind : I_sd_bind := U11N5.sd_bind

/-- Discharges `I_MoMFail` from `U11N3.i_momfail_of_lemma215`. -/
theorem adapt_MoMFail {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : U11N3.StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    (hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      U11N3.Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      U11N3.Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hbatch : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      U11N3.Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
          |(B.batchLaw e i j x k).real A -
            (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
              U11N3.finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8)
    (hindep : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      U11N3.Reachable M d0 e i x →
      U11N3.finLaw (U11N3.fiberWeight (U11N3.jointWeight M e) (U11N3.atState M d0 e i x))
        (B.batches e i j x) = Measure.pi (B.batchLaw e i j x)) :
    I_MoMFail M θ0 d0 p Θs As I :=
  U11N3.i_momfail_of_lemma215 B hv hε hp0 hp1 hε3 hvar hmean hbatch hindep

/-- Identification of `I_MoMFail` with `U11N3.I_MoMFail`. -/
theorem I_MoMFail_iff_N3 {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] (M : U11Q.DecoderModel S F) (θ0 d0 p : ℝ)
    (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) (I : ℕ) :
    I_MoMFail M θ0 d0 p Θs As I ↔ U11N3.I_MoMFail M θ0 d0 p Θs As I := Iff.rfl

/-- Discharges `I_Thm196b` directly from the `thm196b` field of `U11M7.QInterface`. -/
theorem adapt_Thm196b {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ)
    (Q : U11M7.QInterface X R) : I_Thm196b X R Q :=
  Q.thm196b

/-- Discharges `I_Prop22Fl` from `U11N9.prop22Fl_RW_iface`. -/
theorem adapt_Prop22Fl {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    I_Prop22Fl (U11N9.GoodRW C1 Ce) C1 Ce :=
  U11N9.prop22Fl_RW_iface hC1 hCe

/-- Discharges `I_Prop22FlBudget` from `U11N9.prop22Fl_RW_budget`. -/
theorem adapt_Prop22FlBudget {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    I_Prop22FlBudget (U11N9.GoodRWBudget C1 Ce) (U11N9.eps0RW C1 Ce) C1 Ce :=
  U11N9.prop22Fl_RW_budget hC1 hCe

/-! ## Ball truncation adapter (`I_Trunc`) -/

private lemma exists_finset_lat_ball {n : ℕ} {L : Submodule ℤ (En n)} (hL : U11M3.IsLat L)
    {R : ℝ} (_hR : 0 ≤ R) :
    ∃ Lb : Finset (En n), ∀ x, x ∈ Lb ↔ x ∈ L ∧ ‖x‖ ≤ R := by
  classical
  obtain ⟨r, b, hb, rfl⟩ := hL
  obtain ⟨K, hKpos, hK⟩ := U11M3.exists_norm_ge b hb
  set M : ℤ := ⌈Real.sqrt (K * R ^ 2)⌉
  set box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r => Finset.Icc (-M) M
  refine ⟨(box.image (U11M3.pt b)).filter (fun x => ‖x‖ ≤ R), fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, _, rfl⟩, hxR⟩
    refine ⟨?_, hxR⟩
    unfold U11M3.pt MlweJ.lat
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨hxL, hxR⟩
    refine ⟨?_, hxR⟩
    unfold MlweJ.lat at hxL
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxL
    have hpt : U11M3.pt b c = x := by
      rw [← hc]
      unfold U11M3.pt
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_smul_eq_zsmul]
    refine ⟨c, ?_, hpt⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hsq : (c i : ℝ) ^ 2 ≤ K * R ^ 2 := by
      have h1 := hK c i
      rw [hpt] at h1
      have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
    have habs : |(c i : ℝ)| ≤ Real.sqrt (K * R ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hleM : Real.sqrt (K * R ^ 2) ≤ (M : ℝ) := Int.le_ceil _
    have hbd : |(c i : ℝ)| ≤ (M : ℝ) := habs.trans hleM
    rw [abs_le] at hbd
    exact ⟨by exact_mod_cast hbd.1, by exact_mod_cast hbd.2⟩

/-- Discharges `I_Trunc` from `Fact23bTail`, `U11N5.sd_cond`, `U11N5.sd_pi`, and finiteness of
lattice points in a closed ball. -/
theorem adapt_Trunc : I_Trunc := by
  intro hT n hn L hL σ t hσ ht
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  set R : ℝ := t * Real.sqrt (n : ℝ) * σ with hRdef
  have hRpos : 0 < R := by positivity
  obtain ⟨Lb, hLb⟩ := exists_finset_lat_ball hL hRpos.le
  have : IsProbabilityMeasure (U11M3.dgM L σ 0) := U11M3.dgM_prob hL hσ 0
  obtain ⟨hraw0, hrawTop⟩ := U11M3.dgRaw_univ_pos_ne_top hL hσ 0
  have hAmeas : MeasurableSet (Metric.closedBall (0 : En n) R) :=
    Metric.isClosed_closedBall.measurableSet
  have h0in : (0 : En n) ∈ Metric.closedBall (0 : En n) R := by
    simp [Metric.mem_closedBall, hRpos.le]
  have hrawA_pos : 0 < U11M3.dgRaw L σ 0 (Metric.closedBall (0 : En n) R) := by
    have h1 : (1 : ℝ≥0∞) ≤ U11M3.dgRaw L σ 0 (Metric.closedBall (0 : En n) R) := by
      unfold U11M3.dgRaw
      rw [Measure.sum_apply _ hAmeas]
      refine le_trans ?_ (ENNReal.le_tsum (0 : L))
      simp only [Submodule.coe_zero, zero_add, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hAmeas, Set.indicator_of_mem h0in, Pi.one_apply, mul_one]
      simp [U11M3.gw]
    exact lt_of_lt_of_le zero_lt_one h1
  have hμA_pos : 0 < U11M3.dgM L σ 0 (Metric.closedBall (0 : En n) R) := by
    unfold U11M3.dgM
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hrawTop) hrawA_pos.ne'
  have hμA_ne_top : U11M3.dgM L σ 0 (Metric.closedBall (0 : En n) R) ≠ ⊤ :=
    measure_ne_top _ _
  have hcond_prob : IsProbabilityMeasure (condLaw L σ R) := by
    refine ⟨?_⟩
    unfold condLaw
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμA_pos.ne' hμA_ne_top
  have hLb_meas : MeasurableSet (Lb : Set (En n)) := Lb.finite_toSet.measurableSet
  have hsupp : condLaw L σ R (Lb : Set (En n))ᶜ = 0 := by
    unfold condLaw U11M3.dgM
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hLb_meas.compl,
      Measure.smul_apply, smul_eq_mul]
    have hraw_zero : U11M3.dgRaw L σ 0 ((Lb : Set (En n))ᶜ ∩ Metric.closedBall 0 R) = 0 := by
      unfold U11M3.dgRaw
      rw [Measure.sum_apply _ (hLb_meas.compl.inter hAmeas)]
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      simp only [Measure.smul_apply, smul_eq_mul, add_zero]
      rw [Measure.dirac_apply' _ (hLb_meas.compl.inter hAmeas)]
      have hnot : (x : En n) ∉ (Lb : Set (En n))ᶜ ∩ Metric.closedBall 0 R := by
        rintro ⟨hnotLb, hball⟩
        apply hnotLb
        rw [Finset.mem_coe, hLb]
        refine ⟨x.2, ?_⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hball
      simp [Set.indicator_of_notMem hnot]
    rw [Measure.smul_apply, smul_eq_mul, hraw_zero, mul_zero, mul_zero]
  have htail : U11M3.dgM L σ 0 (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal (U11M7.Bfun t ^ n) := by
    have hsub : (Metric.closedBall (0 : En n) R)ᶜ ⊆ {x : En n | R ≤ ‖x‖} := by
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    have hraw_le := (measure_mono hsub).trans (hT n hn L hL σ hσ t ht 0)
    unfold U11M3.dgM
    rw [Measure.smul_apply, smul_eq_mul]
    calc (U11M3.dgRaw L σ 0 Set.univ)⁻¹ * U11M3.dgRaw L σ 0 (Metric.closedBall 0 R)ᶜ
        ≤ (U11M3.dgRaw L σ 0 Set.univ)⁻¹ *
            (ENNReal.ofReal (U11M7.Bfun t ^ n) * U11M3.dgRaw L σ 0 Set.univ) :=
          mul_le_mul' le_rfl hraw_le
      _ = ENNReal.ofReal (U11M7.Bfun t ^ n) *
            ((U11M3.dgRaw L σ 0 Set.univ)⁻¹ * U11M3.dgRaw L σ 0 Set.univ) := by ring
      _ = ENNReal.ofReal (U11M7.Bfun t ^ n) := by
          rw [ENNReal.inv_mul_cancel hraw0 hrawTop, mul_one]
  have hBnn : 0 ≤ U11M7.Bfun t ^ n := by
    apply pow_nonneg
    unfold U11M7.Bfun
    positivity
  have hsd1 : U11M3.sdM (U11M3.dgM L σ 0) (condLaw L σ R) ≤ U11M7.Bfun t ^ n := by
    have h1 := U11N5.sd_cond (U11M3.dgM L σ 0) (Metric.closedBall 0 R) hAmeas hμA_pos
    have h2 : (U11M3.dgM L σ 0 (Metric.closedBall 0 R)ᶜ).toReal ≤ U11M7.Bfun t ^ n := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
      rwa [ENNReal.toReal_ofReal hBnn] at this
    exact h1.trans h2
  refine ⟨Lb, hLb, hsupp, fun N => ?_, htail⟩
  have hpi := U11N5.sd_pi (ι := Fin N) (α := fun _ => En n)
    (fun _ => U11M3.dgM L σ 0) (fun _ => condLaw L σ R)
  calc U11M3.sdM (Measure.pi fun _ : Fin N => U11M3.dgM L σ 0)
        (Measure.pi fun _ : Fin N => condLaw L σ R)
      ≤ ∑ _i : Fin N, U11M3.sdM (U11M3.dgM L σ 0) (condLaw L σ R) := hpi
    _ ≤ ∑ _i : Fin N, U11M7.Bfun t ^ n := Finset.sum_le_sum fun _ _ => hsd1
    _ = (N : ℝ) * U11M7.Bfun t ^ n := by simp

/-! ## Adapters for `I_Fact23b`, `I_Babai`, and `I_Lemma213e` -/

/-- Discharges `I_Fact23b` from `U11E.slot_concentration` and the exponential moment hypothesis
`Fact23cFinite`. -/
theorem adapt_Fact23b {N d : ℕ} [NeZero (N / 2)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : U11Q.DecoderModel (N / 2) F) (evE : M.Err → E)
    (S : Fin (N / 2) → U11E.Slot E d)
    (htn : ∀ e : M.Err, U11Q.tn (M.ev e) = U11E.tripleNorm N S (evE e))
    (hN : 2 ≤ N) (hd : 1 ≤ d) {C1 κ f0 d0 s : ℝ} (hC1 : 2 ≤ C1) (hκ : 1 ≤ κ)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0)
    (hk : Real.log (40 * (N : ℝ) / f0) ≤ κ ^ 2)
    (hs : s = d0 / (C1 * Real.sqrt ((N * d : ℕ) : ℝ) * κ))
    (hF : Fact23cFinite M.ν evE s) :
    I_Fact23b M d0 (f0 / 10) := by
  have hconc := U11E.slot_concentration M.ν M.ν_nonneg evE N d hN hd C1 κ f0 d0 s
    hC1 hκ hf0 hf1 hd0 hk hs S hF
  unfold I_Fact23b U11Q.DecoderModel.Fact23b
  have heq : (∑ e : M.Err, M.ν e * U11Q.ind (d0 < U11Q.tn (M.ev e))) =
      U11E.prob M.ν (fun e => d0 < U11E.tripleNorm N S (evE e)) := by
    unfold U11E.prob U11Q.ind
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [htn e]
    split_ifs <;> ring
  rw [heq]
  exact hconc

/-- Discharges `I_Babai` from `U11N1.np_babai` whenever the model's rounding agrees with `U11N1.np`
under an injective norm-preserving embedding of slot vectors into `En n`. -/
theorem adapt_Babai {n d S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (b : Fin d → En n) (hb : LinearIndependent ℝ b) (hd : 1 ≤ d)
    (M : U11Q.DecoderModel S F) (emb : (Fin S → F) → En n)
    (hinj : Function.Injective emb)
    (hlat : ∀ e : M.Err, emb (M.ev e) ∈ MlweJ.lat b)
    (hnorm : ∀ u v : Fin S → F, ‖emb u - emb v‖ = U11Q.en (u - v))
    (hdec : ∀ e x, emb (M.dec e x) = U11N1.np b (emb x)) :
    I_Babai M (1 / U11N1.minGSNorm b hd) := by
  intro e x hx
  have hdist : ‖emb x - emb (M.ev e)‖ < 1 / (2 * (1 / U11N1.minGSNorm b hd)) := by
    rw [norm_sub_rev, hnorm]
    exact hx
  have hnp := U11N1.np_babai b hb hd (hlat e) hdist
  exact hinj ((hdec e x).trans hnp)

/-- Discharges `I_Lemma213e` from `U11G.SlotModel.lemma5e` and the decodability equivalences of
`U11AD_Dec`. -/
theorem adapt_Lemma213e {n N S : ℕ} [NeZero S]
    {Θs : ℕ → Fin S → (Fin S → U11G.VS n) → ℝ}
    {As : ℕ → Fin S → (Fin S → U11G.VS n) → U11G.VS n}
    {ϖ C m' ε' : ℝ}
    (hn : 16 ≤ n) (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ)
    (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε')
    (hε' : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * U11G.hh N))
    (hmodels : ∀ i j u, U11Q.tn u ≤ 1 →
      ∃ SM : U11G.SlotModel n N,
        SM.Θ = Θs i j u ∧
        U11AD.slotEmb SM SM.A = As i j u ∧
        U11AD.slotEmb SM (SM.Pi SM.u0) = u j ∧
        SM.Prop209b m' ε' ∧
        SM.Prop209c m' ε' ∧
        SM.Smooth ∧
        SM.spanX = ⊤ ∧
        ϖ ≤ |SM.lnF0 (U11G.hh N) - SM.lnF0 0|) :
    I_Lemma213e (U11G.theta0 N ϖ) Θs As := by
  intro i j u hu
  obtain ⟨SM, hΘ, hA, hu0, hb, hc, hsm, hspan, hgap⟩ := hmodels i j u hu
  have hdec := SM.lemma5e hn h2N hN hϖ hC hm' hε0 hε' hb hc hsm hspan hgap
  have hD := (U11AD.decodable_iff_dec SM ϖ).mp hdec
  rw [hΘ, hA, hu0] at hD
  exact (U11AD.dec_Q_iff_D (U11G.theta0 N ϖ) Θs As i j u).mpr hD

/-! ## Next-round sampler and accuracy from Theorem 19.6(b) -/

/-- The sampler of the next round: `q⁻¹ • QSample(U, s, q σ_j)`. -/
def nextSampler {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) (s : ℝ) : U11M3.Sampler X where
  joint N σ := (Q.qs U s N (fun j => (P.q : ℝ) * σ j)).map (fun z j => (P.q : ℝ)⁻¹ • z j)

/-- Scaling a discrete Gaussian on `X.L` of width `q * σ` by `q⁻¹` gives the discrete Gaussian on
`X.Y = q⁻¹ X.L` of width `σ`. -/
theorem dgM_map_inv_q {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (hq : 0 < P.q) {σ : ℝ} (hσ : 0 < σ) :
    (U11M3.dgM X.L ((P.q : ℝ) * σ) 0).map (fun x : En P.n => (P.q : ℝ)⁻¹ • x) =
      U11M3.dgM X.Y σ 0 := by
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast hq
  have hqne : (P.q : ℝ) ≠ 0 := hqpos.ne'
  set f : En P.n → En P.n := fun x => (P.q : ℝ)⁻¹ • x
  have hfmeas : Measurable f := (continuous_const_smul ((P.q : ℝ)⁻¹)).measurable
  have hmem : ∀ x : X.L, f (x : En P.n) ∈ X.Y := fun x =>
    ⟨(x : En P.n), x.2, rfl⟩
  let e : X.L ≃ X.Y :=
    { toFun := fun x => ⟨f (x : En P.n), hmem x⟩
      invFun := fun y => ⟨(P.q : ℝ) • (y : En P.n), by
        obtain ⟨x, hxL, hxy⟩ := y.2
        have hfx : (P.q : ℝ)⁻¹ • x = (y : En P.n) := hxy
        have : (P.q : ℝ) • (y : En P.n) = x := by
          rw [← hfx, smul_smul, mul_inv_cancel₀ hqne, one_smul]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (by simp [f, smul_smul, mul_inv_cancel₀ hqne])
      right_inv := fun y => Subtype.ext (by simp [f, smul_smul, inv_mul_cancel₀ hqne]) }
  have hgw : ∀ x : X.L,
      U11M3.gw ((P.q : ℝ) * σ) (x : En P.n) = U11M3.gw σ (e x : En P.n) := by
    intro x
    unfold U11M3.gw
    congr 2
    change -Real.pi * ‖(x : En P.n)‖ ^ 2 / ((P.q : ℝ) * σ) ^ 2 =
      -Real.pi * ‖(P.q : ℝ)⁻¹ • (x : En P.n)‖ ^ 2 / σ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hqpos.le), mul_pow]
    field_simp
  have hraw : (U11M3.dgRaw X.L ((P.q : ℝ) * σ) 0).map f = U11M3.dgRaw X.Y σ 0 := by
    unfold U11M3.dgRaw
    rw [Measure.map_sum hfmeas.aemeasurable]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    rw [Measure.map_smul _ hfmeas.aemeasurable, Measure.map_dirac' hfmeas]
    simp only [add_zero, Measure.smul_apply, smul_eq_mul]
    rw [hgw x]
    rfl
  have huniv : U11M3.dgRaw X.L ((P.q : ℝ) * σ) 0 Set.univ = U11M3.dgRaw X.Y σ 0 Set.univ := by
    have := congrArg (fun μ : Measure (En P.n) => μ Set.univ) hraw
    rw [Measure.map_apply hfmeas MeasurableSet.univ, Set.preimage_univ] at this
    exact this
  unfold U11M3.dgM
  rw [Measure.map_smul _ hfmeas.aemeasurable, hraw, huniv]

/-- Pointwise accuracy of `nextSampler Q U s` from `Q.thm196b` (`I_Thm196b`) and `U11N5.sd_map`
(`I_sd_map`). -/
theorem accurate_next_of_thm196b {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) {s lo hi : ℝ} {N : ℕ}
    (hq : 0 < P.q) (hs : 0 < s) (hS : 0 < (Q.law U).S (U11M7.groupG X R) s)
    (hlo : 1 / s ≤ (P.q : ℝ) * lo)
    (hDiscr : ∀ σ, lo ≤ σ → σ ≤ hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hbd : 3 * (Q.law U).f (U11M7.groupG X R) s * Real.sqrt (N : ℝ) +
      (N : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 16) :
    U11M3.Accurate X (nextSampler Q U s) lo hi N := by
  intro σ hσ
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast hq
  have hlo_pos : 0 < lo := by
    have h1 : (0 : ℝ) < 1 / s := one_div_pos.2 hs
    nlinarith
  have hσ_pos : ∀ j, 0 < σ j := fun j => lt_of_lt_of_le hlo_pos (hσ j).1
  have hr1 : ∀ j, 1 / s ≤ (P.q : ℝ) * σ j := fun j =>
    hlo.trans (mul_le_mul_of_nonneg_left (hσ j).1 hqpos.le)
  have hrD : ∀ j, U11M7.Discr X R ((P.q : ℝ) * σ j) := fun j =>
    hDiscr (σ j) (hσ j).1 (hσ j).2
  have : IsProbabilityMeasure (Q.qs U s N (fun j => (P.q : ℝ) * σ j)) :=
    Q.qs_prob U s N _
  have : ∀ j, IsProbabilityMeasure (U11M3.dgM X.L ((P.q : ℝ) * σ j) 0) := fun j =>
    U11M3.dgM_prob X.isLat_L (mul_pos hqpos (hσ_pos j)) 0
  have : ∀ j, IsProbabilityMeasure (U11M3.dgM X.Y (σ j) 0) := fun j =>
    U11M3.dgM_prob (X.isLat_Y hq) (hσ_pos j) 0
  have hscale_meas : Measurable (fun x : En P.n => (P.q : ℝ)⁻¹ • x) :=
    (continuous_const_smul ((P.q : ℝ)⁻¹)).measurable
  have hpi_meas : Measurable (fun z : Fin N → En P.n => fun j => (P.q : ℝ)⁻¹ • z j) :=
    (continuous_pi fun j => (continuous_const_smul ((P.q : ℝ)⁻¹)).comp (continuous_apply j)).measurable
  have hmap_pi :
      (Measure.pi fun j : Fin N => U11M3.dgM X.L ((P.q : ℝ) * σ j) 0).map
          (fun z j => (P.q : ℝ)⁻¹ • z j) =
        Measure.pi fun j : Fin N => U11M3.dgM X.Y (σ j) 0 := by
    have : ∀ j : Fin N, SigmaFinite
        ((U11M3.dgM X.L ((P.q : ℝ) * σ j) 0).map (fun x : En P.n => (P.q : ℝ)⁻¹ • x)) := by
      intro j
      rw [dgM_map_inv_q X hq (hσ_pos j)]
      infer_instance
    rw [Measure.pi_map_pi (fun _ => hscale_meas.aemeasurable)]
    congr 1
    funext j
    exact dgM_map_inv_q X hq (hσ_pos j)
  calc U11M3.sdM ((nextSampler Q U s).joint N σ) (Measure.pi fun j => U11M3.dgM X.Y (σ j) 0)
      = U11M3.sdM ((Q.qs U s N (fun j => (P.q : ℝ) * σ j)).map (fun z j => (P.q : ℝ)⁻¹ • z j))
          ((Measure.pi fun j => U11M3.dgM X.L ((P.q : ℝ) * σ j) 0).map
            (fun z j => (P.q : ℝ)⁻¹ • z j)) := by
          rw [hmap_pi]; rfl
    _ ≤ U11M3.sdM (Q.qs U s N (fun j => (P.q : ℝ) * σ j))
          (Measure.pi fun j => U11M3.dgM X.L ((P.q : ℝ) * σ j) 0) :=
        adapt_sd_map _ hpi_meas _ _
    _ ≤ 3 * (Q.law U).f (U11M7.groupG X R) s * Real.sqrt (N : ℝ) +
          (N : ℝ) * ((1 : ℝ) / 2) ^ P.n :=
        adapt_Thm196b X R Q U s N (fun j => (P.q : ℝ) * σ j) hs hS hr1 hrD
    _ ≤ 1 / 16 := hbd

/-! ## Corollary 19.7 probability adapter (`I_C197`) -/

/-- Probability that the Corollary 19.7 keeping procedure on `U` at width `s` produces `i`
linearly independent vectors of `X.L` of norm at most `√(2 n) / s`. -/
def cor197Prob {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) (s : ℝ) (i : ℕ) (ε : ℝ) : ℝ :=
  (Q.qs U s (U11M7.numRuns i ε) (fun _ => Real.sqrt 2 / s)).real
    {y | ∃ v : Fin i → En P.n,
      U11M7.kept i (Real.sqrt (2 * (P.n : ℝ)) / s) (U11M7.numRuns i ε) y = ⟨i, v⟩ ∧
      LinearIndependent ℝ v ∧ ∀ j, v j ∈ X.L ∧ ‖v j‖ ≤ Real.sqrt (2 * (P.n : ℝ)) / s}

lemma cor197Prob_nonneg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) (s : ℝ) (i : ℕ) (ε : ℝ) :
    0 ≤ cor197Prob Q U s i ε :=
  measureReal_nonneg

lemma cor197Prob_le_one {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) (s : ℝ) (i : ℕ) (ε : ℝ) :
    cor197Prob Q U s i ε ≤ 1 := by
  have := Q.qs_prob U s (U11M7.numRuns i ε) (fun _ => Real.sqrt 2 / s)
  exact measureReal_le_one

/-- Lower bound `1 - ε ≤ cor197Prob Q U s i ε` from `U11M7.cor197_chernoff`. -/
theorem cor197Prob_ge (h53 : Lemma53c) (hB : Fact23bTail)
    {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hn : 16 ≤ P.n) (hf : (Q.law U).f (U11M7.groupG X R) s ≤ 0.003)
    (hD : U11M7.Discr X R (Real.sqrt 2 / s)) (i : ℕ) (hi : i ≤ X.r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ cor197Prob Q U s i ε := by
  obtain ⟨M, _, hMsub, hMprob⟩ :=
    U11M7.cor197_chernoff h53 hB Q U hs hR hn hf hD i hi hε0 hε1
  have := Q.qs_prob U s (U11M7.numRuns i ε) (fun _ => Real.sqrt 2 / s)
  unfold cor197Prob
  rw [measureReal_def]
  have hmono : ENNReal.ofReal (1 - ε) ≤
      Q.qs U s (U11M7.numRuns i ε) (fun _ => Real.sqrt 2 / s)
        {y | ∃ v : Fin i → En P.n,
          U11M7.kept i (Real.sqrt (2 * (P.n : ℝ)) / s) (U11M7.numRuns i ε) y = ⟨i, v⟩ ∧
          LinearIndependent ℝ v ∧ ∀ j, v j ∈ X.L ∧ ‖v j‖ ≤ Real.sqrt (2 * (P.n : ℝ)) / s} :=
    hMprob.trans (measure_mono hMsub)
  have htr := ENNReal.toReal_mono (measure_ne_top _ _) hmono
  rwa [ENNReal.toReal_ofReal (by linarith)] at htr

/-! ## Glued decoder-branch round system (`I_R1`, `I_R3`, `I_C197`) -/

/-- Data linking a family of finite decoder models `U11Q.DecoderModel` to realized decoders of a
quantum interface `Q : U11M7.QInterface X R`, forming a concrete `U11N9.RoundSys X`. -/
structure DecoderRoundData (P : MlweC.Par) [NeZero P.N] (X : U11M3.ModLat P)
    (R : ℕ) (Q : U11M7.QInterface X R)
    (S_cnt : ℕ) [NeZero S_cnt] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  step : ℝ → ℝ
  sOf : ℝ → ℝ
  rMin : ℝ
  hi : ℝ
  N : ℕ
  I : ℕ
  N1 : ℕ
  θ0 : ℝ
  d0 : ℝ
  B : ℝ
  q0 : ℝ
  f0 : ℝ
  ε0 : ℝ
  M : ℝ → U11M3.Sampler X → U11Q.DecoderModel S_cnt F
  UOf : ∀ (r : ℝ) (S : U11M3.Sampler X), (M r S).W → Q.UDec
  Θs : ℝ → U11M3.Sampler X → ℕ → Fin S_cnt → (Fin S_cnt → F) → ℝ
  As : ℝ → U11M3.Sampler X → ℕ → Fin S_cnt → (Fin S_cnt → F) → F
  nearP : (Σ (r : ℝ) (S : U11M3.Sampler X),
    (M r S).W × (Fin N1 → (M r S).Err × (M r S).T)) → ℝ
  nearP_nonneg : ∀ g, 0 ≤ nearP g
  nearP_le_one : ∀ g, nearP g ≤ 1

open Classical in
/-- Concrete `U11N9.RoundSys X` built from `DecoderRoundData`: each round draws an outcome from
`(D.M r S).space D.N1`, returning a segment if some repetition triggers `Ret`, and otherwise
returning the realized quantum decoder `(D.UOf r S x.1, D.sOf r)`. -/
def decoderRoundSys {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F) : U11N9.RoundSys X where
  DecT := Q.UDec × ℝ
  SegT := Σ (r : ℝ) (S : U11M3.Sampler X),
    (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)
  Ω r S := (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)
  instFintype _ _ := inferInstance
  μ r S := (D.M r S).space D.N1
  μ_nonneg r S := (D.M r S).space_nonneg D.N1
  μ_sum r S := U11Q.pw_sum D.N1 (D.M r S).μ_sum (D.M r S).kap_sum
  result r S x :=
    if ∃ k : Fin D.N1, (D.M r S).Ret D.d0 D.I x.1 (x.2 k) then
      .inr ⟨r, S, x⟩
    else
      .inl (D.UOf r S x.1, D.sOf r)
  nextS p := nextSampler Q p.1 p.2
  decOK p :=
    (Q.law p.1).f (U11M7.groupG X R) p.2 ≤ D.f0 ∧
    0 < p.2 ∧
    U11M7.Discr X R (Real.sqrt 2 / p.2)
  segBad g :=
    ∀ k : Fin D.N1, (D.M g.1 g.2.1).Ret D.d0 D.I g.2.2.1 (g.2.2.2 k) →
      (D.M g.1 g.2.1).SegND D.θ0 D.d0 D.I (D.Θs g.1 g.2.1) (D.As g.1 g.2.1) g.2.2.1 (g.2.2.2 k)
  nearP := D.nearP
  nearP_nonneg := D.nearP_nonneg
  nearP_le_one := D.nearP_le_one
  lastP p := cor197Prob Q p.1 p.2 X.r D.ε0
  lastP_nonneg p := cor197Prob_nonneg Q p.1 p.2 X.r D.ε0
  lastP_le_one p := cor197Prob_le_one Q p.1 p.2 X.r D.ε0

private lemma prob_N9_eq_Q {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) :
    U11N9.prob w A = U11Q.prob w A := rfl

private lemma one_sub_le_prob_of_bad {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) {Good Bad : Ω → Prop} {ε : ℝ}
    (hcov : ∀ ω, ¬ Bad ω → Good ω) (hbad : U11Q.prob w Bad ≤ ε) :
    1 - ε ≤ U11N9.prob w Good := by
  rw [prob_N9_eq_Q]
  have h1 : (1 : ℝ) ≤ U11Q.prob w Good + U11Q.prob w Bad := by
    rw [← hsum]
    unfold U11Q.prob
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add]
    have hge : 1 ≤ U11Q.ind (Good ω) + U11Q.ind (Bad ω) := by
      unfold U11Q.ind
      by_cases hB : Bad ω
      · simp only [hB, ite_true]
        split_ifs <;> norm_num
      · have hG := hcov ω hB
        simp [hB, hG]
    nlinarith [hw ω]
  linarith

/-- Discharges `I_R1` for `decoderRoundSys D` from `U11Q.DecoderModel.test_decoder`, the
interfaced hypotheses `I_Fact23b`, `I_Babai`, `I_MoMFail`, `I_FailLe`, and `accurate_next_of_thm196b`. -/
theorem adapt_R1_of_test_decoder {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (hq : 0 < P.q)
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1 / 4) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hFail : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_FailLe (D.M r S) (fun a => Q.law (D.UOf r S a)) (U11M7.groupG X R) (D.sOf r) D.d0 D.I) :
    I_R1 (decoderRoundSys D) D.step D.rMin D.hi D.N D.ε0 := by
  intro r hr S hS
  have hbad := (D.M r S).test_decoder hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1
    (hF23b r hr S hS) hq0 (hBab r hr S hS) (hMoM r hr S hS)
  refine one_sub_le_prob_of_bad ((D.M r S).space_nonneg D.N1)
    (U11Q.pw_sum D.N1 (D.M r S).μ_sum (D.M r S).kap_sum) ?_ hbad
  intro x hx
  push Not at hx
  obtain ⟨hdec_case, hseg_case⟩ := hx
  by_cases hret : ∃ k : Fin D.N1, (D.M r S).Ret D.d0 D.I x.1 (x.2 k)
  · right
    refine ⟨⟨r, S, x⟩, ?_, ?_⟩
    · simp only [decoderRoundSys, hret, ite_true]
    · intro k hk
      exact hseg_case k (Finset.mem_univ k) hk
  · left
    have hno : ∀ k : Fin D.N1, ¬ (D.M r S).Ret D.d0 D.I x.1 (x.2 k) := by
      intro k hk; exact hret ⟨k, hk⟩
    have hfail_le : (D.M r S).fail D.d0 D.I x.1 ≤ D.f0 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := hdec_case hlt
      exact hno k hk
    have hf_le : (Q.law (D.UOf r S x.1)).f (U11M7.groupG X R) (D.sOf r) ≤ D.f0 :=
      (hFail r hr S hS x.1).trans hfail_le
    have hSpos : 0 < (Q.law (D.UOf r S x.1)).S (U11M7.groupG X R) (D.sOf r) := by
      unfold U11M2.Decoder.f at hf_le
      linarith
    have hbd : 3 * (Q.law (D.UOf r S x.1)).f (U11M7.groupG X R) (D.sOf r) *
        Real.sqrt (D.N : ℝ) + (D.N : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 16 := by
      have h1 : 3 * (Q.law (D.UOf r S x.1)).f (U11M7.groupG X R) (D.sOf r) *
          Real.sqrt (D.N : ℝ) ≤ 3 * D.f0 * Real.sqrt (D.N : ℝ) := by
        have hsq : 0 ≤ Real.sqrt (D.N : ℝ) := Real.sqrt_nonneg _
        nlinarith
      linarith [hdim.2.2]
    refine ⟨(D.UOf r S x.1, D.sOf r), ?_, ⟨hf_le, hspos r hr, hDiscr_sqrt2 r hr⟩, ?_⟩
    · simp only [decoderRoundSys, hret, ite_false]
    · exact accurate_next_of_thm196b Q (D.UOf r S x.1) hq (hspos r hr) hSpos
        (hlo r hr) (hDiscr_step r hr) hbd

/-- Discharges `I_R3` (smooth case) for `decoderRoundSys D` from
`U11Q.DecoderModel.test_decoder_smooth` and `I_Lemma213e`. -/
theorem adapt_R3_of_test_decoder_smooth {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (HSmooth : ℝ → Prop)
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1 / 4) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hF23b : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Lemma213e D.θ0 (D.Θs r S) (D.As r S)) :
    I_R3 (decoderRoundSys D) HSmooth D.rMin D.hi D.N D.ε0 := by
  intro r hr hsm S hS
  have hbad := (D.M r S).test_decoder_smooth hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1
    (hF23b r hr hsm S hS) hq0 (hBab r hr hsm S hS) (hMoM r hr hsm S hS)
    (hL213e r hr hsm S hS)
  rw [prob_N9_eq_Q]
  refine (U11Q.prob_mono ((D.M r S).space_nonneg D.N1) fun x hx => ?_).trans hbad
  right
  obtain ⟨g, hg⟩ := hx
  by_cases hret : ∃ k : Fin D.N1, (D.M r S).Ret D.d0 D.I x.1 (x.2 k)
  · obtain ⟨k, hk⟩ := hret
    exact ⟨k, Finset.mem_univ k, hk⟩
  · simp only [decoderRoundSys, hret, ite_false] at hg
    cases hg

/-- Discharges `I_C197` for `decoderRoundSys D` from `U11M7.cor197_chernoff` using `Lemma53c` and
`Fact23bTail`. -/
theorem adapt_C197_decoderRoundSys (h53 : Lemma53c) (hB : Fact23bTail)
    {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (hR : 0 < R) (hn : 16 ≤ P.n) (hf0 : D.f0 ≤ 0.003) (hε0 : 0 < D.ε0) (hε1 : D.ε0 < 1) :
    I_C197 (decoderRoundSys D) D.ε0 := by
  intro p hp
  obtain ⟨hf_le, hs_pos, hD_sqrt2⟩ := hp
  exact cor197Prob_ge h53 hB Q p.1 hs_pos hR hn (hf_le.trans hf0) hD_sqrt2 X.r le_rfl hε0 hε1

/-! ## Spherical-to-box noise transfer via Corollary 4 (`U11K.cor4_slots`) -/

/-- Spherical-to-box statistical distance bound and success-probability transfer from
`U11K.cor4_slots`: at any slot rates within the perturbation factor
`√(1 + rho (m' * 2M) δ)` of the spherical rate `α`, the statistical distance between the
perturbed and spherical Gaussian noise laws is at most `δ / 100`, so any event whose probability
changes by at most that statistical distance retains success probability at least `0.99 * δ`. -/
theorem solves_of_solvesSph_transfer {m' M : ℕ} (hm : 1 ≤ m') (hM : 1 ≤ M)
    {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (a : Fin M → ℝ)
    (ha : ∀ j, α ≤ a j ∧ a j ≤ α * Real.sqrt (1 + U11K.rho (m' * ((2 * M : ℕ) : ℝ)) δ))
    (hP : U11K.PinskerIneq (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α)))
    (hG : U11K.GaussianKLFormula
      (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)) (fun _ => α))
    {pSph pBox : ℝ} (hsph : δ ≤ pSph)
    (hdiff : |pSph - pBox| ≤
      U11K.sd (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
        (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α))) :
    0.99 * δ ≤ pBox := by
  have hb := U11K.cor4_slots hm hM hδ hδ' hα a ha hP hG
  have hsd : U11K.sd (U11K.noise (U11K.repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (U11K.noise (fun _ : Fin m' × (Fin M × Fin 2) => α)) ≤ δ / 100 := hb.2.2.2.2
  have hle : pSph - pBox ≤ δ / 100 := (le_abs_self _).trans (hdiff.trans hsd)
  linarith

end U11N12

end
