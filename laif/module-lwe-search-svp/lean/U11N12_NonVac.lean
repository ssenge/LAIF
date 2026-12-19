import Mathlib
import U11N12_Slot
import U11N12_Adapters
import U11M3_Main
import U11M7_NonVac
import U11N9_NonVac
import U11Z_Main

/-!
# Examples and failing cases for the assembled one-round reduction

Provides:

* `qIdeal`, the ideal quantum-sampling interface for every module lattice `X` and integer `R`;
* `idealRoundSys`, an instance of the full round-and-iteration chain on `U11M3.stdLat` backed by
  `qIdeal`, where all one-round hypotheses hold and `Reach = 1`;
* `H221_satisfiable` and `prop22_components_nonvac`, component-level examples for the one-round
  theorem (components only; no joint instance at real reduction parameters is constructed);
* failing cases: `round_needs_small_f` (using the thresholded interface `qCut` and a decoder
  with `0 < S` and `f >= 1/2`), `reach_needs_segment_bound`, `const_solver_not_solves`, and
  `const_test_not_decodable`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace U11N12

/-! ## General decoder bounds and ideal quantum interface `qIdeal` -/

/-- Every coset-invariant decoder has success probability at most `1`. -/
theorem decoder_S_le_one {m : ℕ} {Λ : AddSubgroup (U11M2.Eu m)} (D : U11M2.Decoder Λ)
    (G : AddSubgroup (U11M2.Eu m)) (s : ℝ) :
    D.S G s ≤ 1 := by
  unfold U11M2.Decoder.S U11M2.Decoder.SE U11M2.successProb U11M2.dGauss
  have hle : (∑' e : G, U11M2.rhoE s e.1 / U11M2.rhoMass s G * D.pE e.1) ≤ 1 := by
    have h1 : (∑' e : G, U11M2.rhoE s e.1 / U11M2.rhoMass s G * D.pE e.1) ≤
        ∑' e : G, U11M2.rhoE s e.1 * (U11M2.rhoMass s G)⁻¹ := by
      refine ENNReal.tsum_le_tsum fun e => ?_
      rw [div_eq_mul_inv]
      have hp : D.pE e.1 ≤ 1 := by
        have := D.prob e.1
        unfold U11M2.Decoder.pE
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      calc U11M2.rhoE s e.1 * (U11M2.rhoMass s G)⁻¹ * D.pE e.1
          ≤ U11M2.rhoE s e.1 * (U11M2.rhoMass s G)⁻¹ * 1 := mul_le_mul' le_rfl hp
        _ = U11M2.rhoE s e.1 * (U11M2.rhoMass s G)⁻¹ := mul_one _
    refine h1.trans ?_
    rw [ENNReal.tsum_mul_right]
    change U11M2.rhoMass s G * (U11M2.rhoMass s G)⁻¹ ≤ 1
    by_cases htop : U11M2.rhoMass s G = ⊤
    · rw [htop]; simp
    · exact (ENNReal.mul_inv_cancel (U11M2.rhoMass_ne_zero s G) htop).le
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Every coset-invariant decoder has nonnegative failure probability. -/
theorem decoder_f_nonneg {m : ℕ} {Λ : AddSubgroup (U11M2.Eu m)} (D : U11M2.Decoder Λ)
    (G : AddSubgroup (U11M2.Eu m)) (s : ℝ) :
    0 ≤ D.f G s := by
  unfold U11M2.Decoder.f
  linarith [decoder_S_le_one D G s]

/-- Discrete Gaussian on `X.L` at positive width `σ`, and the point mass at `0` otherwise. -/
def dgMpX {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (σ : ℝ) : Measure (En P.n) :=
  if 0 < σ then U11M3.dgM X.L σ 0 else Measure.dirac 0

instance dgMpX_prob {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (σ : ℝ) :
    IsProbabilityMeasure (dgMpX X σ) := by
  unfold dgMpX
  split_ifs with h
  · exact U11M3.dgM_prob X.isLat_L h 0
  · infer_instance

lemma dgMpX_mem {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (σ : ℝ) :
    ∀ᵐ x ∂(dgMpX X σ), x ∈ X.L := by
  unfold dgMpX
  split_ifs with h
  · rw [ae_iff]
    have hm : MeasurableSet {x : En P.n | ¬ x ∈ X.L} := (U11M7.lat_measurable X).compl
    have h0 : U11M3.dgRaw X.L σ 0 {x : En P.n | ¬ x ∈ X.L} = 0 := by
      unfold U11M3.dgRaw
      rw [Measure.sum_apply _ hm]
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      simp only [Measure.smul_apply, smul_eq_mul, add_zero]
      rw [Measure.dirac_apply' _ hm]
      simp [Set.indicator, x.2]
    unfold U11M3.dgM
    simp [h0]
  · exact (ae_dirac_iff (p := fun x : En P.n => x ∈ X.L) (U11M7.lat_measurable X)).2 X.L.zero_mem

lemma dgMpX_eq {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) {σ : ℝ} (h : 0 < σ) :
    dgMpX X σ = U11M3.dgM X.L σ 0 := by
  unfold dgMpX; simp only [h, ite_true]

/-- The ideal quantum-sampling interface for any module lattice `X` and integer `R`: every
coset-invariant decoder is realized identically, and `qs` outputs exact independent discrete
Gaussian samples on `X.L`. -/
def qIdeal {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) :
    U11M7.QInterface X R where
  UDec := U11M2.Decoder (U11M7.dualX X)
  law := id
  IsAlg _ := True
  realize D _ := ⟨D, rfl⟩
  qs _ _ N r := Measure.pi fun j => dgMpX X (r j)
  qs_prob _ _ N r := inferInstance
  qs_mem _ _ N r := by
    refine ae_all_iff.2 fun j => ?_
    exact (measurePreserving_eval (fun j : Fin N => dgMpX X (r j)) j).quasiMeasurePreserving.ae
      (dgMpX_mem X (r j))
  indep _ _ N r _ _ _ _ := by
    congr 1
    funext j
    exact (measurePreserving_eval (fun _ : Fin 1 => dgMpX X (r j)) 0).map_eq.symm
  thm196b U s N r hs _ h1 _ := by
    have hr : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (one_div_pos.2 hs) (h1 j)
    have hpi : (Measure.pi fun j => dgMpX X (r j)) =
        Measure.pi fun j => U11M3.dgM X.L (r j) 0 := by
      congr 1; funext j; exact dgMpX_eq X (hr j)
    change U11M3.sdM (Measure.pi fun j => dgMpX X (r j))
        (Measure.pi fun j => U11M3.dgM X.L (r j) 0) ≤
      3 * U.f (U11M7.groupG X R) s * Real.sqrt (N : ℝ) + (N : ℝ) * ((1 : ℝ) / 2) ^ P.n
    rw [hpi, U11M3.sdM_self]
    have hf := decoder_f_nonneg U (U11M7.groupG X R) s
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hf) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))

/-- The zero decoder on any module lattice `X`. -/
def zeroDec {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) :
    U11M2.Decoder (U11M7.dualX X) where
  out _ := Measure.dirac 0
  prob _ := inferInstance
  coset _ _ _ := rfl

/-- The quantum interface is satisfiable for every module lattice `X` and integer `R`. -/
theorem qIdeal_spec {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) :
    ∃ Q : U11M7.QInterface X R, Nonempty Q.UDec :=
  ⟨qIdeal X R, ⟨zeroDec X⟩⟩

/-- The next-round sampler produced by `qIdeal X R` is accurate at every positive width interval
with statistical distance `0`. -/
theorem accurate_next_qIdeal {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ)
    (U : (qIdeal X R).UDec) (s : ℝ) (hq : 0 < P.q) {lo hi : ℝ} (hlo : 0 < lo) (N : ℕ) :
    U11M3.Accurate X (nextSampler (qIdeal X R) U s) lo hi N := by
  intro σ hσ
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast hq
  have hσ_pos : ∀ j, 0 < σ j := fun j => lt_of_lt_of_le hlo (hσ j).1
  have hscale_meas : Measurable (fun x : En P.n => (P.q : ℝ)⁻¹ • x) :=
    (continuous_const_smul ((P.q : ℝ)⁻¹)).measurable
  have hpi : (Measure.pi fun j : Fin N => dgMpX X ((P.q : ℝ) * σ j)) =
      Measure.pi fun j : Fin N => U11M3.dgM X.L ((P.q : ℝ) * σ j) 0 := by
    congr 1; funext j; exact dgMpX_eq X (mul_pos hqpos (hσ_pos j))
  have : ∀ j : Fin N, IsProbabilityMeasure (U11M3.dgM X.Y (σ j) 0) := fun j =>
    U11M3.dgM_prob (X.isLat_Y hq) (hσ_pos j) 0
  have : ∀ j : Fin N, SigmaFinite
      ((U11M3.dgM X.L ((P.q : ℝ) * σ j) 0).map (fun x : En P.n => (P.q : ℝ)⁻¹ • x)) := by
    intro j
    rw [dgM_map_inv_q X hq (hσ_pos j)]
    infer_instance
  change U11M3.sdM ((Measure.pi fun j : Fin N => dgMpX X ((P.q : ℝ) * σ j)).map
      (fun z j => (P.q : ℝ)⁻¹ • z j))
    (Measure.pi fun j : Fin N => U11M3.dgM X.Y (σ j) 0) ≤ 1 / 16
  rw [hpi, Measure.pi_map_pi (fun _ => hscale_meas.aemeasurable)]
  have hmap : (Measure.pi fun j : Fin N =>
      (U11M3.dgM X.L ((P.q : ℝ) * σ j) 0).map (fun x : En P.n => (P.q : ℝ)⁻¹ • x)) =
      Measure.pi fun j : Fin N => U11M3.dgM X.Y (σ j) 0 := by
    congr 1; funext j; exact dgM_map_inv_q X hq (hσ_pos j)
  rw [hmap, U11M3.sdM_self]
  norm_num

/-! ## Full chain in the rank-2 world `U11M3.stdLat` with `qIdeal` -/

/-- The zero decoder on `U11M3.stdLat`. -/
def zeroDecStd : U11M2.Decoder (U11M7.dualX U11M3.stdLat) where
  out _ := Measure.dirac 0
  prob _ := inferInstance
  coset _ _ _ := rfl

/-- One-point round system on `U11M3.stdLat` backed by the ideal quantum interface
`qIdeal U11M3.stdLat 1` and `nextSampler`. -/
def idealRoundSys : U11N9.RoundSys U11M3.stdLat where
  DecT := Unit
  SegT := Unit
  Ω := fun _ _ => Unit
  instFintype := fun _ _ => inferInstance
  μ := fun _ _ _ => 1
  μ_nonneg := fun _ _ _ => zero_le_one
  μ_sum := fun _ _ => by simp
  result := fun _ _ _ => .inl ()
  nextS := fun _ => nextSampler (qIdeal U11M3.stdLat 1) zeroDecStd 1
  decOK := fun _ => True
  segBad := fun _ => False
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl
  lastP := fun _ => 1
  lastP_nonneg := fun _ => zero_le_one
  lastP_le_one := fun _ => le_rfl

/-- In the `qIdeal` world on `U11M3.stdLat`, all one-round hypotheses `I_R1`, `I_R2`, `I_R3`,
`I_C197` hold for every `ε0 >= 0` and every positive step function, and `Reach = 1`. -/
theorem ideal_world_chain (step : ℝ → ℝ) (rMin hi : ℝ) (N : ℕ) (HSmooth : ℝ → Prop)
    (hstep : ∀ r, rMin ≤ r → 0 < step r) {ε0 : ℝ} (hε0 : 0 ≤ ε0) :
    I_R1 idealRoundSys step rMin hi N ε0 ∧
    I_R2 idealRoundSys ε0 ∧
    I_R3 idealRoundSys HSmooth rMin hi N ε0 ∧
    I_C197 idealRoundSys ε0 ∧
    (∀ j r S, U11N9.Reach idealRoundSys step j r S = 1) := by
  have hR1 : I_R1 idealRoundSys step rMin hi N ε0 := by
    intro r hr S _
    unfold U11N9.prob
    change 1 - ε0 ≤ ∑ _ : Unit, (1 : ℝ) *
      U11N9.ind ((∃ U : Unit, (Sum.inl () : Unit ⊕ Unit) = .inl U ∧ True ∧
          U11M3.Accurate U11M3.stdLat (nextSampler (qIdeal U11M3.stdLat 1) zeroDecStd 1)
            (step r / (U11M3.P0.q : ℝ)) hi N) ∨
        (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ False))
    rw [Fintype.sum_unique]
    have hq : 0 < U11M3.P0.q := by norm_num [U11M3.P0]
    have hlo : 0 < step r / (U11M3.P0.q : ℝ) := div_pos (hstep r hr) (by exact_mod_cast hq)
    have hacc : U11M3.Accurate U11M3.stdLat
        (nextSampler (qIdeal U11M3.stdLat 1) zeroDecStd 1)
        (step r / (U11M3.P0.q : ℝ)) hi N :=
      accurate_next_qIdeal U11M3.stdLat 1 zeroDecStd 1 hq hlo N
    have hcond :
        (∃ U : Unit, (Sum.inl () : Unit ⊕ Unit) = .inl U ∧ True ∧
          U11M3.Accurate U11M3.stdLat (nextSampler (qIdeal U11M3.stdLat 1) zeroDecStd 1)
            (step r / (U11M3.P0.q : ℝ)) hi N) ∨
        (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ False) :=
      Or.inl ⟨(), rfl, trivial, hacc⟩
    rw [U11N9.ind_pos hcond, mul_one]
    linarith
  have hR2 : I_R2 idealRoundSys ε0 := by
    intro _ _; show 1 - ε0 ≤ 1; linarith
  have hR3 : I_R3 idealRoundSys HSmooth rMin hi N ε0 := by
    intro r _ _ S _
    unfold U11N9.prob
    change ∑ _ : Unit, (1 : ℝ) *
      U11N9.ind (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g) ≤ ε0
    rw [Fintype.sum_unique]
    have hno : ¬ ∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g := by
      rintro ⟨_, hg⟩; cases hg
    rw [U11N9.ind_neg hno, mul_zero]
    exact hε0
  have hC197 : I_C197 idealRoundSys ε0 := by
    intro _ _; show 1 - ε0 ≤ 1; linarith
  have hReach : ∀ j r S, U11N9.Reach idealRoundSys step j r S = 1 := by
    intro j
    induction j with
    | zero =>
      intro r S
      unfold U11N9.Reach
      rw [← idealRoundSys.μ_sum r S]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hres : idealRoundSys.result r S ω = .inl () := rfl
      have hlast : idealRoundSys.lastP () = 1 := rfl
      have hok : idealRoundSys.decOK () := trivial
      rw [hres]; dsimp only
      simp only [hok, ite_true, hlast, mul_one]
    | succ j ih =>
      intro r S
      unfold U11N9.Reach
      rw [← idealRoundSys.μ_sum r S]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hres : idealRoundSys.result r S ω = .inl () := rfl
      have hok : idealRoundSys.decOK () := trivial
      rw [hres]; dsimp only
      simp only [hok, ite_true, ih, mul_one]
  exact ⟨hR1, hR2, hR3, hC197, hReach⟩

/-! ## Component-level examples and satisfiability of `H221` -/

/-- The dimension condition `H221 n N f0` is satisfiable for every batch size `N` and every
positive threshold `f0`, for sufficiently large `n`. -/
theorem H221_satisfiable (N : ℕ) {f0 : ℝ} (hf0 : 0 < f0) :
    ∃ n : ℕ, H221 n N f0 := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.18)
    (by norm_num : (0.18 : ℝ) < 1)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    (by norm_num : ((1 : ℝ) / 2) < 1)
  obtain ⟨n1, hn1⟩ := (Metric.tendsto_atTop.1 h1 (f0 / 2) (by positivity))
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨n2, hn2⟩ := (Metric.tendsto_atTop.1 h2 (1 / (32 * ((N : ℝ) + 1))) (by positivity))
  refine ⟨max 16 (max n1 n2), le_max_left _ _, ?_, ?_⟩
  · have hge : n1 ≤ max 16 (max n1 n2) := (le_max_left _ _).trans (le_max_right _ _)
    have hlt := hn1 (max 16 (max n1 n2)) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at hlt
    exact hlt.le
  · have hge : n2 ≤ max 16 (max n1 n2) := (le_max_right _ _).trans (le_max_right _ _)
    have hlt := hn2 (max 16 (max n1 n2)) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at hlt
    have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hpow_nn : 0 ≤ ((1 : ℝ) / 2) ^ max 16 (max n1 n2) := pow_nonneg (by norm_num) _
    calc (N : ℝ) * ((1 : ℝ) / 2) ^ max 16 (max n1 n2)
        ≤ ((N : ℝ) + 1) * ((1 : ℝ) / 2) ^ max 16 (max n1 n2) :=
          mul_le_mul_of_nonneg_right hle hpow_nn
      _ ≤ ((N : ℝ) + 1) * (1 / (32 * ((N : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hlt.le hNpos.le
      _ = 1 / 32 := by field_simp

/-- Concrete numerical instance of `H221`: `n = 16`, `N = 1`, `f0 = 1 / 1000`. -/
theorem H221_concrete : H221 16 1 (1 / 1000) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> norm_num

/-- Component-level examples for the one-round assembly: combines the examples for the box
solver test (`U11Z.lemma2_nonvacuous`), the ideal quantum interface (`qIdeal_spec` and
`U11M7.ideal_hyps`), the slot-segment decodability theorem (`U11G.lemma5e_nonvacuous`), the finite
decoder test (`U11Q.nonvac_test_decoder`), the dimension condition (`H221_concrete`), and the
assembled slot model (`slotModel_exExpNonConst_t_pos`). Constructing a joint instance at real
reduction parameters requires a solver with advantage `delta >= exp(-n / (2 Ce))`, which is not
constructed here. -/
theorem prop22_components_nonvac :
    (U11Z.Solves U11Z.zeroGuess (1 / 2) (1 / 4)) ∧
    (∃ Q : U11M7.QInterface U11M3.stdLat 1, Nonempty Q.UDec) ∧
    (16 ≤ U11M7.P16.n ∧ (U11M7.idealQI.law ()).f (U11M7.groupG U11M7.X16 1) 1 ≤ 0.003) ∧
    (∃ (M : U11G.SlotModel 16 2) (ϖ : ℝ), 0 < ϖ ∧ M.Decodable ϖ) ∧
    (U11Q.prob (U11Q.M0.space 24) (fun x =>
      ((1 / 4 : ℝ) < U11Q.M0.fail 1 3 x.1 ∧ ∀ k, ¬ U11Q.M0.Ret 1 3 x.1 (x.2 k)) ∨
      ∃ k ∈ (Finset.univ : Finset (Fin 24)),
        U11Q.M0.Ret 1 3 x.1 (x.2 k) ∧ ¬ U11Q.M0.SegND 1 1 3 U11Q.Θ0 U11Q.A0 x.1 (x.2 k)) ≤
      1 / 4) ∧
    H221 16 1 (1 / 1000) ∧
    0 < slotModel_exExpNonConst.t 0 := by
  obtain ⟨M, ϖ, _, _, _, hϖ, _, _, _, _, _, _, _, _, _, hdec⟩ := U11G.lemma5e_nonvacuous
  exact ⟨U11Z.lemma2_nonvacuous.1, qIdeal_spec U11M3.stdLat 1,
    ⟨U11M7.ideal_hyps.1, U11M7.ideal_hyps.2.2.1⟩,
    ⟨M, ϖ, hϖ, hdec⟩,
    U11Q.nonvac_test_decoder,
    H221_concrete, slotModel_exExpNonConst_t_pos⟩

/-! ## Failing cases -/

private lemma pi_dirac_const {α : Type*} [MeasurableSpace α] (N : ℕ) (x : α) :
    Measure.pi (fun _ : Fin N => Measure.dirac x) = Measure.dirac (fun _ : Fin N => x) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i : Fin N, x ∈ s i
  · have hmem : (fun _ : Fin N => x) ∈ Set.pi Set.univ s := fun i _ => h i
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h i)]
    rfl
  · push Not at h
    obtain ⟨i0, hi0⟩ := h
    have hnot : (fun _ : Fin N => x) ∉ Set.pi Set.univ s :=
      fun hm => hi0 (hm i0 (Set.mem_univ _))
    rw [Set.indicator_of_notMem hnot]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [Measure.dirac_apply' _ (hs i0), Set.indicator_of_notMem hi0]

/-- Thresholded quantum interface `qCut`: outputs exact independent discrete Gaussians when
`f < 1 / 3`, and outputs the point mass at `0` when `f >= 1 / 3`. Every field of `QInterface`
(including `indep` and `thm196b`) holds. -/
def qCut {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ) :
    U11M7.QInterface X R where
  UDec := U11M2.Decoder (U11M7.dualX X)
  law := id
  IsAlg _ := True
  realize D _ := ⟨D, rfl⟩
  qs U s N r :=
    if U.f (U11M7.groupG X R) s < 1 / 3 then
      Measure.pi fun j => dgMpX X (r j)
    else
      Measure.dirac (fun _ => 0)
  qs_prob U s N r := by
    split_ifs <;> infer_instance
  qs_mem U s N r := by
    split_ifs
    · refine ae_all_iff.2 fun j => ?_
      exact (measurePreserving_eval (fun j : Fin N => dgMpX X (r j)) j).quasiMeasurePreserving.ae
        (dgMpX_mem X (r j))
    · refine ae_all_iff.2 fun j => ?_
      exact (ae_dirac_iff (p := fun z : Fin N → En P.n => z j ∈ X.L)
        ((measurable_pi_apply j) (U11M7.lat_measurable X))).2 X.L.zero_mem
  indep U s N r _ _ _ _ := by
    by_cases hlt : U.f (U11M7.groupG X R) s < 1 / 3
    · simp only [hlt, ite_true]
      congr 1
      funext j
      exact (measurePreserving_eval (fun _ : Fin 1 => dgMpX X (r j)) 0).map_eq.symm
    · simp only [hlt, ite_false]
      have hmap : (Measure.dirac (fun _ : Fin 1 => (0 : En P.n))).map
          (fun y : Fin 1 → En P.n => y 0) = Measure.dirac (0 : En P.n) :=
        Measure.map_dirac' (measurable_pi_apply (0 : Fin 1)) (fun _ : Fin 1 => (0 : En P.n))
      calc Measure.dirac (fun _ : Fin N => (0 : En P.n))
          = Measure.pi (fun _ : Fin N => Measure.dirac (0 : En P.n)) :=
            (pi_dirac_const N (0 : En P.n)).symm
        _ = Measure.pi (fun _ : Fin N =>
              (Measure.dirac (fun _ : Fin 1 => (0 : En P.n))).map (fun y => y 0)) := by
            congr 1; funext j; exact hmap.symm
  thm196b U s N r hs _ h1 _ := by
    by_cases hlt : U.f (U11M7.groupG X R) s < 1 / 3
    · simp only [hlt, ite_true]
      have hr : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (one_div_pos.2 hs) (h1 j)
      have hpi : (Measure.pi fun j => dgMpX X (r j)) =
          Measure.pi fun j => U11M3.dgM X.L (r j) 0 := by
        congr 1; funext j; exact dgMpX_eq X (hr j)
      change U11M3.sdM (Measure.pi fun j => dgMpX X (r j))
          (Measure.pi fun j => U11M3.dgM X.L (r j) 0) ≤
        3 * U.f (U11M7.groupG X R) s * Real.sqrt (N : ℝ) + (N : ℝ) * ((1 : ℝ) / 2) ^ P.n
      rw [hpi, U11M3.sdM_self]
      have hf := decoder_f_nonneg U (U11M7.groupG X R) s
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hf) (Real.sqrt_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
    · simp only [hlt, ite_false]
      push Not at hlt
      have hr : ∀ j, 0 < r j := fun j => lt_of_lt_of_le (one_div_pos.2 hs) (h1 j)
      have : ∀ j : Fin N, IsProbabilityMeasure (U11M3.dgM X.L (r j) 0) := fun j =>
        U11M3.dgM_prob X.isLat_L (hr j) 0
      cases N with
      | zero =>
        have hsd0 : U11M3.sdM (Measure.dirac (fun _ : Fin 0 => (0 : En P.n)))
            (Measure.pi fun j : Fin 0 => U11M3.dgM X.L (r j) 0) = 0 := by
          have heq : (Measure.pi fun j : Fin 0 => U11M3.dgM X.L (r j) 0) =
              Measure.dirac (fun _ : Fin 0 => (0 : En P.n)) :=
            Measure.pi_of_empty (fun j : Fin 0 => U11M3.dgM X.L (r j) 0) (fun _ => 0)
          rw [heq, U11M3.sdM_self]
        change U11M3.sdM (Measure.dirac (fun _ : Fin 0 => (0 : En P.n)))
            (Measure.pi fun j : Fin 0 => U11M3.dgM X.L (r j) 0) ≤ _
        rw [hsd0]; simp
      | succ k =>
        have h1le : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
        have hsd1 : U11M3.sdM (Measure.dirac (fun _ : Fin (k + 1) => (0 : En P.n)))
            (Measure.pi fun j : Fin (k + 1) => U11M3.dgM X.L (r j) 0) ≤ 1 :=
          U11M3.sdM_le_one _ _
        have h3f : (1 : ℝ) ≤ 3 * U.f (U11M7.groupG X R) s := by linarith
        have hmul : (1 : ℝ) ≤ 3 * U.f (U11M7.groupG X R) s * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ (3 * U.f (U11M7.groupG X R) s) * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul h3f h1le zero_le_one (by linarith)
        have hpow : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ P.n := by positivity
        change U11M3.sdM (Measure.dirac (fun _ : Fin (k + 1) => (0 : En P.n)))
            (Measure.pi fun j : Fin (k + 1) => U11M3.dgM X.L (r j) 0) ≤
          3 * U.f (U11M7.groupG X R) s * Real.sqrt ((k + 1 : ℕ) : ℝ) +
            ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ P.n
        linarith

/-- Vector `(1/2, 0)` outside `stdLat* = Z^2`. -/
def vHalfStd : En U11M3.P0.n := (1 / 2 : ℝ) • EuclideanSpace.single U11M3.i0 (1 : ℝ)

lemma vHalfStd_ne_zero : vHalfStd ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : En U11M3.P0.n => x U11M3.i0) h
  simp [vHalfStd] at h0

lemma vHalfStd_not_mem_groupG : vHalfStd ∉ U11M7.groupG U11M3.stdLat 1 := by
  intro h
  have h1 : (((1 : ℕ) : ℝ) • vHalfStd) ∈ U11M7.dualSub U11M3.stdLat.L := h
  simp only [Nat.cast_one, one_smul] at h1
  have hmem : (EuclideanSpace.single U11M3.i0 (1 : ℝ) : En U11M3.P0.n) ∈ U11M3.stdLat.L :=
    Submodule.subset_span ⟨U11M3.i0, rfl⟩
  obtain ⟨z, hz⟩ := (U11M7.mem_dualSub.mp h1).2 _ hmem
  have hinner : inner ℝ vHalfStd (EuclideanSpace.single U11M3.i0 (1 : ℝ)) = 1 / 2 := by
    unfold vHalfStd
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  rw [hinner] at hz
  have h2z : (2 * z : ℤ) = 1 := by
    have : ((2 * z : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

lemma groupG_stdLat_le_L :
    ∀ y ∈ U11M7.groupG U11M3.stdLat 1, y ∈ U11M3.stdLat.L := by
  intro y hy
  have h1 : (((1 : ℕ) : ℝ) • y) ∈ U11M7.dualSub U11M3.stdLat.L := hy
  simp only [Nat.cast_one, one_smul] at h1
  change y ∈ MlweJ.lat (fun i : Fin U11M3.P0.n => (EuclideanSpace.single i (1 : ℝ) : En U11M3.P0.n))
  rw [U11M3.mem_lat_single]
  intro i
  have hmem : (EuclideanSpace.single i (1 : ℝ) : En U11M3.P0.n) ∈ U11M3.stdLat.L :=
    Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨z, hz⟩ := (U11M7.mem_dualSub.mp h1).2 _ hmem
  refine ⟨z, ?_⟩
  have hinner : inner ℝ y (EuclideanSpace.single i (1 : ℝ)) = y i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  linarith

lemma rhoMass_groupG_stdLat_ne_top :
    U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1) ≠ ⊤ := by
  have hs := U11M3.summable_gauss_lat U11M3.stdLat.isLat_L Real.pi Real.pi_pos
  have htsum_L : (∑' x : U11M3.stdLat.L, U11M2.rhoE 1 (x : En U11M3.P0.n)) ≠ ⊤ := by
    have hterm : ∀ x : U11M3.stdLat.L,
        U11M2.rhoE 1 (x : En U11M3.P0.n) = ENNReal.ofReal (Real.exp (-Real.pi * ‖(x : En U11M3.P0.n)‖ ^ 2)) := by
      intro x
      unfold U11M2.rhoE U11M2.rho
      simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
    exact ENNReal.ofReal_ne_top
  let emb : U11M7.groupG U11M3.stdLat 1 → U11M3.stdLat.L :=
    fun y => ⟨y.1, groupG_stdLat_le_L y.1 y.2⟩
  have hinj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (fun x : U11M3.stdLat.L => (x : En U11M3.P0.n)) h)
  have hle : U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1) ≤
      ∑' x : U11M3.stdLat.L, U11M2.rhoE 1 (x : En U11M3.P0.n) :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj (fun x => U11M2.rhoE 1 (x : En U11M3.P0.n))
  exact ne_top_of_le_ne_top htsum_L hle

/-- Decoder on `U11M3.stdLat` outputting `0` with probability `1/2` and `vHalfStd ∉ stdLat*` with
probability `1/2`. It has `0 < S <= 1/2`, hence `1/2 <= f < 1`. -/
def halfDecStd : U11M2.Decoder (U11M7.dualX U11M3.stdLat) where
  out _ := ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac vHalfStd
  prob _ := by
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  coset _ _ _ := rfl

lemma halfDecStd_SE :
    halfDecStd.SE (U11M7.groupG U11M3.stdLat 1) 1 =
      (U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1))⁻¹ * ENNReal.ofReal (1 / 2) := by
  unfold U11M2.Decoder.SE U11M2.successProb
  rw [tsum_eq_single (0 : U11M7.groupG U11M3.stdLat 1)]
  · change (U11M2.rhoE 1 0 / U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1)) *
        halfDecStd.out 0 {0} = _
    rw [U11M2.rhoE_zero, one_div]
    congr 1
    change (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : En U11M3.P0.n) +
      ENNReal.ofReal (1 / 2) • Measure.dirac vHalfStd) {0} = ENNReal.ofReal (1 / 2)
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by simp [vHalfStd_ne_zero])]
    simp
  · intro e he
    have hne0 : (e : En U11M3.P0.n) ≠ 0 := fun h => he (Subtype.ext h)
    have hneHalf : (e : En U11M3.P0.n) ≠ vHalfStd := fun h =>
      vHalfStd_not_mem_groupG (h ▸ e.2)
    have hp0 : halfDecStd.pE (e : En U11M3.P0.n) = 0 := by
      unfold U11M2.Decoder.pE
      change (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : En U11M3.P0.n) +
        ENNReal.ofReal (1 / 2) • Measure.dirac vHalfStd) {(e : En U11M3.P0.n)} = 0
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [hne0.symm]),
        Set.indicator_of_notMem (by simp [hneHalf.symm])]
      simp
    simp [hp0]

lemma halfDecStd_S_pos_le :
    0 < halfDecStd.S (U11M7.groupG U11M3.stdLat 1) 1 ∧
      halfDecStd.S (U11M7.groupG U11M3.stdLat 1) 1 ≤ 1 / 2 := by
  unfold U11M2.Decoder.S
  rw [halfDecStd_SE, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  have h1 : 1 ≤ U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1) := U11M2.one_le_rhoMass 1 _
  have htop := rhoMass_groupG_stdLat_ne_top
  have htr_ge : 1 ≤ (U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1)).toReal := by
    simpa using ENNReal.toReal_mono htop h1
  have hinv_pos : 0 < ((U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1)).toReal)⁻¹ := by
    positivity
  have hinv_le : ((U11M2.rhoMass 1 (U11M7.groupG U11M3.stdLat 1)).toReal)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ htr_ge
  constructor <;> nlinarith

/-- Failing case for small failure probability in `I_R1`: under `qCut` on `U11M3.stdLat`, the
decoder `halfDecStd` has strictly positive success probability `S > 0`, failure probability
`f >= 1/2 > 1/4`, and its next-round sampler is not accurate at width `1`. -/
theorem round_needs_small_f (lo hi : ℝ) (h1 : lo ≤ 1) (h2 : 1 ≤ hi) :
    ∃ (Q : U11M7.QInterface U11M3.stdLat 1) (U : Q.UDec),
      0 < (Q.law U).S (U11M7.groupG U11M3.stdLat 1) 1 ∧
      1 / 4 < (Q.law U).f (U11M7.groupG U11M3.stdLat 1) 1 ∧
      ¬ U11M3.Accurate U11M3.stdLat (nextSampler Q U 1) lo hi 1 := by
  refine ⟨qCut U11M3.stdLat 1, halfDecStd, halfDecStd_S_pos_le.1, ?_, ?_⟩
  · change 1 / 4 < halfDecStd.f (U11M7.groupG U11M3.stdLat 1) 1
    unfold U11M2.Decoder.f
    linarith [halfDecStd_S_pos_le.2]
  · intro hacc
    have hf_ge : ¬ (halfDecStd.f (U11M7.groupG U11M3.stdLat 1) 1 < 1 / 3) := by
      unfold U11M2.Decoder.f
      linarith [halfDecStd_S_pos_le.2]
    have hjoint : (nextSampler (qCut U11M3.stdLat 1) halfDecStd 1).joint 1 (fun _ => 1) =
        (U11M3.zeroS U11M3.stdLat).joint 1 (fun _ => 1) := by
      unfold nextSampler U11M3.zeroS
      dsimp only [qCut]
      simp only [hf_ge, ite_false]
      have hmeas : Measurable (fun z : Fin 1 → En U11M3.P0.n => fun j => (U11M3.P0.q : ℝ)⁻¹ • z j) :=
        (continuous_pi fun j =>
          (continuous_const_smul ((U11M3.P0.q : ℝ)⁻¹)).comp (continuous_apply j)).measurable
      rw [Measure.map_dirac' hmeas]
      congr 1
      funext j
      simp
    have hsd := hacc (fun _ => 1) (fun _ => ⟨h1, h2⟩)
    rw [hjoint] at hsd
    have hge := U11M3.zeroS_sd_ge
    linarith

/-- Failing case for dropping the segment bound `I_R2`: re-exports `U11N9.failing_drop_R2`. -/
theorem reach_needs_segment_bound (step : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    ∃ (sys : U11N9.RoundSys U11M3.stdLat),
      I_R1 sys step 0 10 1 0 ∧
      I_C197 sys 0 ∧
      ¬ I_R2 sys 0 ∧
      U11N9.Reach sys step j r (U11M3.exactS U11M3.stdLat) ≤ 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := U11N9.failing_drop_R2 step j r
  exact ⟨_, h1, h2, h3, h4⟩

/-- Failing case for replacing `Solves` by a constant solver: `U11Z.zeroGuess` succeeds with
probability `1/4` on the 4-key space, so it fails `U11Z.Solves` at `δ = 1/2`. -/
theorem const_solver_not_solves :
    ¬ U11Z.Solves U11Z.zeroGuess (1 / 2) (1 / 2) := by
  intro h
  have hb : U11Z.InBox (1 / 2) (fun _ : Fin 1 => 1 / 2) := U11Z.lemma2_nonvacuous.2.1
  have hge := h (fun _ => 1 / 2) hb
  rw [U11Z.zeroGuess_success] at hge
  have hc : Fintype.card (U11Z.Key 1 1 2) = 4 := by
    unfold U11Z.Key
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
    norm_num [Fintype.card_fin]
  rw [measureReal_def, U11Z.keyLaw,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, hc] at hge
  norm_num at hge

/-- Failing case for a constant acceptance test (`Φ0 ≡ 1`): the slot segment has `t = 0` and
`Θ = 0`, so it is not decodable for any positive gap `ϖ`, leaving only the segment branch. -/
theorem const_test_not_decodable {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ¬ slotModel_exExp.Decodable ϖ :=
  slotModel_exExp_not_decodable hϖ

end U11N12

end
