import U02C6_Iface

/-!
# Auxiliary lemmas for the expected cost of `listProg` and `listProgP`

This module proves:
1. Unconditional support monotonicity (`z.D ⊆ y.D` and `y.fin = true → z.fin = true`) for
   `findLoop`, `stage`, `findLoopP`, and `stageP`.
2. Monotonicity and initial bounds for the telescoping potential `pot`.
3. Worst-case expected cost bounds (`stage_expCost_worst`, `stageP_expCost_worst`) on any state
   with `y.D ⊆ D₀` under `LevelSound`.
4. Preservation of `RemInv` and safety of `stageP` under `AllTwo`.
5. General chain-with-potential accounting (`chain_pot_expCost`) combining `expCost_bind`,
   `lawOut_bind`, and `lawOut_chain_fail`.
-/

namespace U02C6

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

section Arith

theorem pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp [Nat.clog_one_right]
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hlt
    have hpred : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self (by norm_num) hlt
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem pow_Ist_le {N r : ℕ} : 2 ^ Ist N r ≤ 64 * N + 4 := by
  unfold Ist
  have hle : 16 * N / r + 1 ≤ 16 * N + 1 := by
    have := Nat.div_le_self (16 * N) r
    omega
  have hc : Nat.clog 2 (16 * N / r + 1) ≤ Nat.clog 2 (16 * N + 1) := Nat.clog_mono_right 2 hle
  have h1 : 2 ^ Nat.clog 2 (16 * N / r + 1) ≤ 2 ^ Nat.clog 2 (16 * N + 1) :=
    Nat.pow_le_pow_right (by norm_num) hc
  have h2 : 2 ^ Nat.clog 2 (16 * N + 1) ≤ 2 * (16 * N + 1) := pow_clog_le_two_mul (by omega)
  rw [pow_succ]
  omega

theorem pow_stage_le {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ Nat.clog 2 N) : 2 ^ i ≤ 2 * N := by
  calc 2 ^ i ≤ 2 ^ Nat.clog 2 N := Nat.pow_le_pow_right (by norm_num) hi
    _ ≤ 2 * N := pow_clog_le_two_mul hN

theorem rN_bounds_nat {N i : ℕ} (hN : 12 ≤ N) (hlt : (2 ^ i) ^ 3 < N ^ 2) :
    2 ≤ rN N i ∧ 4 * rN N i ≤ N := by
  have hlt' := pow_lt_rpow hlt
  have hrN := rN_cast hN hlt'
  have hrg := rg_bounds (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (by exact_mod_cast hN)
    (one_le_pow₀ (by norm_num)) hlt'
  constructor
  · have := hrg.1; rw [← hrN] at this; exact_mod_cast this
  · have := hrg.2.1; rw [← hrN] at this
    have h4 : (4 * rN N i : ℝ) ≤ N := by linarith
    exact_mod_cast h4

end Arith

section ChainPotential

variable {Q : Type} {R : Q → Type} {σ τ : Type}

theorem tsum_lawOut_bind (ans : (q : Q) → PMF (R q)) (p : Prog Q R σ) (k : σ → Prog Q R τ)
    (Φ : τ → ℝ≥0∞) :
    ∑' z, lawOut ans (p.bind k) z * Φ z =
      ∑' y, lawOut ans p y * ∑' z, lawOut ans (k y) z * Φ z := by
  rw [lawOut_bind]
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  ring

theorem chain_support_sub (ans : (q : Q) → PMF (R q)) (step : ℕ → σ → Prog Q R σ)
    (Sub : σ → Prop) (x : σ) (n : ℕ) (hsub0 : Sub x)
    (hsub : ∀ i < n, ∀ y, Sub y → ∀ z ∈ (lawOut ans (step i y)).support, Sub z) :
    ∀ z ∈ (lawOut ans (chain step x n)).support, Sub z := by
  induction n with
  | zero =>
    intro z hz
    simp only [chain, lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | succ n ih =>
    intro z hz
    rw [chain, lawOut_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz'⟩ := hz
    exact hsub n (Nat.lt_succ_self n) y (ih (fun i hi => hsub i (by omega)) y hy) z hz'

/-- Expected cost plus expected final potential along a chain of stages, splitting each stage into
an invariant set (with sharp bound `b i + e i`) and its complement (with crude bound `W`, weighted
by failure probability `fail i`). -/
theorem chain_pot_expCost (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (step : ℕ → σ → Prog Q R σ) (Φ : σ → ℝ≥0∞) (Sub : σ → Prop) (Inv : ℕ → σ → Prop)
    (x : σ) (n : ℕ) (b e fail : ℕ → ℝ≥0∞) (W : ℝ≥0∞)
    (hsub0 : Sub x)
    (hsub : ∀ i < n, ∀ y, Sub y → ∀ z ∈ (lawOut ans (step i y)).support, Sub z)
    (hmono : ∀ i < n, ∀ y, Sub y → ∀ z ∈ (lawOut ans (step i y)).support, Φ z ≤ Φ y)
    (hgood : ∀ i < n, ∀ y, Inv i y →
      expCost ans cost (step i y) + ∑' z, lawOut ans (step i y) z * Φ z ≤ Φ y + b i + e i)
    (hworst : ∀ i < n, ∀ y, Sub y → expCost ans cost (step i y) ≤ W)
    (hfail : ∀ i < n, (lawOut ans (chain step x i)).toOuterMeasure {y | ¬ Inv i y} ≤ fail i) :
    expCost ans cost (chain step x n) + ∑' z, lawOut ans (chain step x n) z * Φ z ≤
      Φ x + ∑ i ∈ Finset.range n, (b i + e i + fail i * W) := by
  classical
  induction n with
  | zero =>
    simp only [chain, expCost_pure, zero_add, lawOut, PMF.pure_apply, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [tsum_eq_single x]
    · simp
    · intro z hz; simp [hz]
  | succ n ih =>
    have hprev := ih
      (fun i hi => hsub i (by omega))
      (fun i hi => hmono i (by omega))
      (fun i hi => hgood i (by omega))
      (fun i hi => hworst i (by omega))
      (fun i hi => hfail i (by omega))
    have hsupp := chain_support_sub ans step Sub x n hsub0 (fun i hi => hsub i (by omega))
    set p := chain step x n with hp
    rw [chain, expCost_bind, tsum_lawOut_bind]
    have hcomb :
        (expCost ans cost p + ∑' y, lawOut ans p y * expCost ans cost (step n y)) +
          ∑' y, lawOut ans p y * ∑' z, lawOut ans (step n y) z * Φ z =
        expCost ans cost p +
          ∑' y, lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z) := by
      rw [add_assoc, ← ENNReal.tsum_add]
      congr 1
      refine tsum_congr fun y => ?_
      rw [← mul_add]
    rw [hcomb]
    have hterm : ∀ y,
        lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z) ≤
          lawOut ans p y * (Φ y + (b n + e n)) +
            Set.indicator {y | ¬ Inv n y} (fun y => lawOut ans p y * W) y := by
      intro y
      by_cases hy : y ∈ (lawOut ans p).support
      · have hsy : Sub y := hsupp y hy
        by_cases hinv : Inv n y
        · simp only [Set.indicator_of_notMem (show y ∉ {y | ¬ Inv n y} from fun h => h hinv),
            add_zero]
          refine mul_le_mul' le_rfl ?_
          simpa [add_assoc] using hgood n (Nat.lt_succ_self n) y hinv
        · simp only [Set.indicator_of_mem (show y ∈ {y | ¬ Inv n y} from hinv)]
          have hΦle : ∑' z, lawOut ans (step n y) z * Φ z ≤ Φ y := by
            calc ∑' z, lawOut ans (step n y) z * Φ z
                ≤ ∑' z, lawOut ans (step n y) z * Φ y := by
                  refine ENNReal.tsum_le_tsum fun z => ?_
                  by_cases hz : z ∈ (lawOut ans (step n y)).support
                  · exact mul_le_mul' le_rfl (hmono n (Nat.lt_succ_self n) y hsy z hz)
                  · have hz0 : lawOut ans (step n y) z = 0 := by simpa [PMF.mem_support_iff] using hz
                    simp [hz0]
              _ = Φ y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          have hw : expCost ans cost (step n y) ≤ W := hworst n (Nat.lt_succ_self n) y hsy
          calc lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z)
              ≤ lawOut ans p y * (W + Φ y) := mul_le_mul' le_rfl (add_le_add hw hΦle)
            _ = lawOut ans p y * Φ y + lawOut ans p y * W := by rw [mul_add, add_comm]
            _ ≤ lawOut ans p y * (Φ y + (b n + e n)) + lawOut ans p y * W :=
                add_le_add (mul_le_mul' le_rfl le_self_add) le_rfl
      · have hy0 : lawOut ans p y = 0 := by simpa [PMF.mem_support_iff] using hy
        simp [hy0]
    have hsum_step :
        ∑' y, lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z) ≤
          (∑' y, lawOut ans p y * Φ y) + (b n + e n) + fail n * W := by
      calc ∑' y, lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z)
          ≤ ∑' y, (lawOut ans p y * (Φ y + (b n + e n)) +
              Set.indicator {y | ¬ Inv n y} (fun y => lawOut ans p y * W) y) :=
            ENNReal.tsum_le_tsum hterm
        _ = (∑' y, lawOut ans p y * (Φ y + (b n + e n))) +
              ∑' y, Set.indicator {y | ¬ Inv n y} (fun y => lawOut ans p y * W) y :=
            ENNReal.tsum_add
        _ = ((∑' y, lawOut ans p y * Φ y) + (b n + e n)) +
              (lawOut ans p).toOuterMeasure {y | ¬ Inv n y} * W := by
            congr 1
            · simp_rw [mul_add]
              rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_mul]
            · rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
              refine tsum_congr fun y => ?_
              by_cases hinv : ¬ Inv n y <;> simp [Set.indicator, hinv]
        _ ≤ (∑' y, lawOut ans p y * Φ y) + (b n + e n) + fail n * W :=
            add_le_add le_rfl (mul_le_mul' (hfail n (Nat.lt_succ_self n)) le_rfl)
    calc expCost ans cost p +
          ∑' y, lawOut ans p y * (expCost ans cost (step n y) + ∑' z, lawOut ans (step n y) z * Φ z)
        ≤ expCost ans cost p + ((∑' y, lawOut ans p y * Φ y) + (b n + e n) + fail n * W) :=
          add_le_add le_rfl hsum_step
      _ = (expCost ans cost p + ∑' y, lawOut ans p y * Φ y) + (b n + e n + fail n * W) := by ring
      _ ≤ (Φ x + ∑ i ∈ Finset.range n, (b i + e i + fail i * W)) + (b n + e n + fail n * W) :=
          add_le_add hprev le_rfl
      _ = Φ x + ∑ i ∈ Finset.range (n + 1), (b i + e i + fail i * W) := by
          rw [Finset.sum_range_succ, add_assoc]

end ChainPotential

section SupportAndPot

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem findLoop_support_sub (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i r I : ℕ) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ),
      ∀ z ∈ (lawOut ans (findLoop f N i r I fuel y s)).support, z.D ⊆ y.D := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s z hz
    simp only [findLoop, lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | succ fuel ih =>
    intro y s z hz
    rw [findLoop, lawOut_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    cases o with
    | none =>
      simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | some X =>
      simp only [lawOut, PMF.mem_support_bind_iff] at hz
      obtain ⟨T, -, hz⟩ := hz
      split_ifs at hz with hA hB
      · simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        exact Finset.empty_subset _
      · simp only [lawOut, PMF.mem_support_bind_iff] at hz
        obtain ⟨_, -, hz⟩ := hz
        exact (ih _ _ z hz).trans Finset.sdiff_subset
      · exact (ih _ _ z hz).trans Finset.sdiff_subset

theorem findLoopP_support_sub (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i r I : ℕ) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ),
      ∀ z ∈ (lawOut ans (findLoopP f N i r I fuel y s)).support, z.D ⊆ y.D := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s z hz
    simp only [findLoopP, lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | succ fuel ih =>
    intro y s z hz
    rw [findLoopP, lawOut_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨o, -, hz⟩ := hz
    cases o with
    | none =>
      simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | some X =>
      simp only [Prog.bind] at hz
      split_ifs at hz with hA hB
      · simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        exact Finset.empty_subset _
      · simp only [lawOut, PMF.mem_support_bind_iff] at hz
        obtain ⟨_, -, hz⟩ := hz
        exact (ih _ _ z hz).trans Finset.sdiff_subset
      · exact (ih _ _ z hz).trans Finset.sdiff_subset

theorem stage_support_mono (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i : ℕ) (y : St α β) :
    ∀ z ∈ (lawOut ans (stage f N i y)).support, z.D ⊆ y.D ∧ (y.fin = true → z.fin = true) := by
  intro z hz
  unfold stage at hz
  split_ifs at hz with hfin hscan
  · simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨subset_rfl, fun h => h⟩
  · simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨Finset.empty_subset _, fun _ => rfl⟩
  · simp only [lawOut, PMF.mem_support_bind_iff] at hz
    obtain ⟨ok, -, hz⟩ := hz
    split_ifs at hz with hok
    · simp only [lawOut, PMF.mem_support_bind_iff] at hz
      obtain ⟨_, -, hz⟩ := hz
      exact ⟨findLoop_support_sub ans f N i _ _ _ y _ z hz, fun h => absurd h hfin⟩
    · simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨subset_rfl, fun h => h⟩

theorem stageP_support_mono (ans : (q : GQ α β) → PMF (GR α β q))
    (f : α → β) (N i : ℕ) (y : St α β) :
    ∀ z ∈ (lawOut ans (stageP f N i y)).support, z.D ⊆ y.D ∧ (y.fin = true → z.fin = true) := by
  intro z hz
  unfold stageP at hz
  split_ifs at hz with hfin hscan
  · simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨subset_rfl, fun h => h⟩
  · simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨Finset.empty_subset _, fun _ => rfl⟩
  · simp only [lawOut, PMF.mem_support_bind_iff] at hz
    obtain ⟨ok, -, hz⟩ := hz
    split_ifs at hz with hok
    · simp only [lawOut, PMF.mem_support_bind_iff] at hz
      obtain ⟨_, -, hz⟩ := hz
      exact ⟨findLoopP_support_sub ans f N i _ _ _ y _ z hz, fun h => absurd h hfin⟩
    · simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact ⟨subset_rfl, fun h => h⟩

theorem classes_subset_of_subset {D E : Finset α} (h : D ⊆ E) (f : α → β) :
    classes D f ⊆ classes E f := by
  intro u hu
  rw [mem_classes_iff] at hu ⊢
  obtain ⟨⟨x, hx, rfl⟩, hc⟩ := hu
  exact ⟨⟨x, h hx, rfl⟩, hc.trans (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩

theorem remRoot_nonneg (f : α → β) (y : St α β) : 0 ≤ remRoot f y :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem remMass_nonneg (f : α → β) (y : St α β) : 0 ≤ remMass f y :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem scanPot_nonneg (f : α → β) (D₀ : Finset α) (N : ℕ) (y : St α β) :
    0 ≤ scanPot f D₀ N y := by
  unfold scanPot
  split_ifs <;> positivity

theorem pot_nonneg (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (groverOn : Bool) (y : St α β) :
    0 ≤ pot f D₀ N P groverOn y := by
  unfold pot
  have h1 := remRoot_nonneg f y
  have h2 := remMass_nonneg f y
  have h3 := scanPot_nonneg f D₀ N y
  split_ifs <;> positivity

theorem remRoot_mono {f : α → β} {y z : St α β} (h : z.D ⊆ y.D) :
    remRoot f z ≤ remRoot f y := by
  unfold remRoot
  calc ∑ u ∈ classes z.D f, Real.sqrt ((cls z.D f u).card : ℝ)
      ≤ ∑ u ∈ classes z.D f, Real.sqrt ((cls y.D f u).card : ℝ) := by
        refine Finset.sum_le_sum fun u _ => Real.sqrt_le_sqrt ?_
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)
    _ ≤ ∑ u ∈ classes y.D f, Real.sqrt ((cls y.D f u).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_of_subset h f)
          fun _ _ _ => Real.sqrt_nonneg _

theorem remMass_mono {f : α → β} {y z : St α β} (h : z.D ⊆ y.D) :
    remMass f z ≤ remMass f y := by
  unfold remMass
  calc ∑ u ∈ classes z.D f, ((cls z.D f u).card : ℝ)
      ≤ ∑ u ∈ classes z.D f, ((cls y.D f u).card : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)
    _ ≤ ∑ u ∈ classes y.D f, ((cls y.D f u).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (classes_subset_of_subset h f)
          fun _ _ _ => Nat.cast_nonneg _

theorem scanPot_mono {f : α → β} {D₀ : Finset α} {N : ℕ} {y z : St α β}
    (hfin : y.fin = true → z.fin = true) :
    scanPot f D₀ N z ≤ scanPot f D₀ N y := by
  unfold scanPot
  split_ifs with hz hy
  · exact le_rfl
  · exfalso
    apply hy
    refine ⟨?_, hz.2⟩
    cases h : y.fin
    · rfl
    · exact absurd (hfin h) (by simp [hz.1])
  · exact Nat.cast_nonneg N
  · exact le_rfl

theorem pot_mono {f : α → β} {D₀ : Finset α} {N : ℕ} {P : Prm} {groverOn : Bool}
    {y z : St α β} (hsub : z.D ⊆ y.D) (hfin : y.fin = true → z.fin = true) :
    pot f D₀ N P groverOn z ≤ pot f D₀ N P groverOn y := by
  unfold pot
  have h1 := remRoot_mono (f := f) hsub
  have h2 := remMass_mono (f := f) hsub
  have h3 := scanPot_mono (f := f) (D₀ := D₀) (N := N) hfin
  split_ifs
  · gcongr
  · gcongr

theorem remMass_init_le_card (f : α → β) (D₀ : Finset α) :
    remMass f (St.init D₀ : St α β) ≤ (D₀.card : ℝ) := by
  have hcard : D₀.card = ∑ u ∈ D₀.image f, (cls D₀ f u).card := by
    simpa [cls] using Finset.card_eq_sum_card_image f D₀
  have hsub : classes D₀ f ⊆ D₀.image f := Finset.filter_subset _ _
  have hnat : ∑ u ∈ classes D₀ f, (cls D₀ f u).card ≤ D₀.card := by
    rw [hcard]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  unfold remMass St.init
  exact_mod_cast hnat

theorem remMass_init_le_two_K (f : α → β) (D₀ : Finset α) :
    remMass f (St.init D₀ : St α β) ≤ 2 * (Kc f D₀ : ℝ) := by
  unfold remMass St.init Kc
  exact_mod_cast classElems_le D₀ f

theorem remMass_init_bound {f : α → β} {D₀ : Finset α} (hN : 1 ≤ D₀.card) :
    remMass f (St.init D₀ : St α β) ≤
      2 * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  set N : ℝ := (D₀.card : ℝ)
  set K : ℝ := (Kc f D₀ : ℝ)
  set M : ℝ := remMass f (St.init D₀ : St α β)
  have hN1 : 1 ≤ N := Nat.one_le_cast.2 hN
  have hN0 : 0 ≤ N := by linarith
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := remMass_nonneg f _
  have hMN : M ≤ N := remMass_init_le_card f D₀
  have hMK : M ≤ 2 * K := remMass_init_le_two_K f D₀
  have hM_K : M ≤ 2 * Real.sqrt N * K ^ ((3 : ℝ) / 4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    have h4 : (2 * Real.sqrt N * K ^ ((3 : ℝ) / 4)) ^ 4 = 16 * N ^ 2 * K ^ 3 := by
      rw [mul_pow, mul_pow, Targets.rpow_three_quarters_pow4 hK0]
      have hs4 : Real.sqrt N ^ 4 = N ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hN0]
      rw [hs4]
      ring
    rw [h4]
    have hpow : M ^ 4 ≤ N * (2 * K) ^ 3 := by
      calc M ^ 4 = M * M ^ 3 := by ring
        _ ≤ N * (2 * K) ^ 3 :=
          mul_le_mul hMN (pow_le_pow_left₀ hM0 hMK 3) (by positivity) hN0
    have hN2 : N ≤ N ^ 2 := by nlinarith
    have hK3 : 0 ≤ K ^ 3 := by positivity
    nlinarith
  have hrp : K ^ ((3 : ℝ) / 4) ≤ (K + 1) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hK0 (by linarith) (by norm_num)
  exact hM_K.trans (mul_le_mul_of_nonneg_left hrp (by positivity))

theorem scanPot_init_bound {f : α → β} {D₀ : Finset α} (hN : 12 ≤ D₀.card) :
    scanPot f D₀ D₀.card (St.init D₀ : St α β) ≤
      2 * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  unfold scanPot
  split_ifs with h
  · have hN' : (12 : ℝ) ≤ (D₀.card : ℝ) := by exact_mod_cast hN
    have hlt : (D₀.card : ℝ) / 2 < 2 * (Kc f D₀ : ℝ) := by
      have h4 : (D₀.card : ℝ) < 4 * (Kc f D₀ : ℝ) := by exact_mod_cast h.2
      linarith
    have hsd := Targets.scan_domain hN' hlt le_rfl
    have hrp : (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4) ≤ ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
    exact hsd.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  · positivity

theorem pot_init_bound {f : α → β} {D₀ : Finset α} {P : Prm} {R B₀ : ℕ}
    (hN : 12 ≤ D₀.card) (hRad : P.C₁ ≤ R) (hB : P.B ≤ B₀) :
    pot f D₀ D₀.card P true (St.init D₀ : St α β) ≤
      (4 * (R : ℝ) + 2) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) +
        3 * (B₀ : ℝ) * Real.sqrt (D₀.card : ℝ) *
          ∑ u ∈ classes D₀ f, Real.sqrt ((cls D₀ f u).card : ℝ) := by
  unfold pot
  simp only [if_true]
  have h1 := remMass_init_bound (f := f) (D₀ := D₀) (by omega)
  have h2 := scanPot_init_bound (f := f) (D₀ := D₀) hN
  have hR : (P.C₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad
  have hB' : (P.B : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB
  have hr0 : 0 ≤ remRoot f (St.init D₀ : St α β) := remRoot_nonneg f _
  have hm0 : 0 ≤ remMass f (St.init D₀ : St α β) := remMass_nonneg f _
  have hroot :
      3 * (P.B : ℝ) * Real.sqrt (D₀.card : ℝ) * remRoot f (St.init D₀ : St α β) ≤
        3 * (B₀ : ℝ) * Real.sqrt (D₀.card : ℝ) *
          ∑ u ∈ classes D₀ f, Real.sqrt ((cls D₀ f u).card : ℝ) := by
    unfold remRoot St.init
    gcongr
  have hmass :
      2 * (P.C₁ : ℝ) * remMass f (St.init D₀ : St α β) ≤
        4 * (R : ℝ) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    calc 2 * (P.C₁ : ℝ) * remMass f (St.init D₀ : St α β)
        ≤ 2 * (R : ℝ) * (2 * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4)) := by
          gcongr
      _ = 4 * (R : ℝ) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by ring
  linarith

theorem pot_init_bound_promise {f : α → β} {D₀ : Finset α} {P : Prm} {R : ℕ}
    (hN : 12 ≤ D₀.card) (hRad : P.C₁ ≤ R) :
    pot f D₀ D₀.card P false (St.init D₀ : St α β) ≤
      (4 * (R : ℝ) + 2) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  unfold pot
  simp only [Bool.false_eq_true, if_false, zero_add]
  have h1 := remMass_init_bound (f := f) (D₀ := D₀) (by omega)
  have h2 := scanPot_init_bound (f := f) (D₀ := D₀) hN
  have hR : (P.C₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad
  have hm0 : 0 ≤ remMass f (St.init D₀ : St α β) := remMass_nonneg f _
  have hmass :
      2 * (P.C₁ : ℝ) * remMass f (St.init D₀ : St α β) ≤
        4 * (R : ℝ) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    calc 2 * (P.C₁ : ℝ) * remMass f (St.init D₀ : St α β)
        ≤ 2 * (R : ℝ) * (2 * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4)) := by
          gcongr
      _ = 4 * (R : ℝ) * Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4) := by ring
  linarith

end SupportAndPot

section QueryHelpers

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem expCost_query_pot {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (Φ : σ → ℝ≥0∞)
    (q : Q) (k : R q → Prog Q R σ) :
    expCost ans cost (Prog.query q k) + ∑' z, lawOut ans (Prog.query q k) z * Φ z =
      (cost q : ℝ≥0∞) +
        ∑' r, ans q r * (expCost ans cost (k r) + ∑' z, lawOut ans (k r) z * Φ z) := by
  rw [expCost_query]
  have h1 : ∑' r, ans q r * ((cost q : ℝ≥0∞) + expCost ans cost (k r)) =
      (cost q : ℝ≥0∞) + ∑' r, ans q r * expCost ans cost (k r) := by
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 : ∑' z, lawOut ans (Prog.query q k) z * Φ z =
      ∑' r, ans q r * ∑' z, lawOut ans (k r) z * Φ z := by
    rw [lawOut_query]
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun r => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    ring
  rw [h1, h2, add_assoc, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun r => ?_
  rw [← mul_add]

theorem expCost_query_lvl {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (q : LQ α) (k : GR α β (GQ.lvl q) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.lvl q) k) =
      ∑' r : Option (Finset α), aL q r *
        ((levelCost P.κ q : ℝ≥0∞) + expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k r)) := by
  rw [expCost_query]; rfl

theorem expCost_query_cert {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (s I : ℕ) (k : GR α β (GQ.cert D s I) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.cert D s I) k) =
      ∑' r : Option (Finset α), certLaw (aL ⟨D, s, I⟩) mC r *
        (((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) +
          expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k r)) := by
  rw [expCost_query]; rfl

theorem expCost_query_setup {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (i : ℕ) (k : GR α β (GQ.setup D i) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.setup D i) k) =
      ((P.C₁ * rr i : ℕ) : ℝ≥0∞) +
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k ()) := by
  rw [expCost_query]
  change ∑' u : Unit, (PMF.pure () : PMF Unit) u *
      (((P.C₁ * rr i : ℕ) : ℝ≥0∞) +
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k u)) = _
  rw [tsum_eq_single ()]
  · simp
  · intro u hu; cases u; exact absurd rfl hu

theorem expCost_query_read {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (k : GR α β (GQ.read D) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.read D) k) =
      (D.card : ℝ≥0∞) +
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k (table D f)) := by
  rw [expCost_query]
  change ∑' T : Finset (β × Finset α), (PMF.pure (table D f)) T *
      ((D.card : ℝ≥0∞) +
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k T)) = _
  rw [tsum_eq_single (table D f)]
  · simp
  · intro T hT; simp [PMF.pure_apply, hT]

theorem expCost_scanP
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (y : St α β) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (scanP y) = (y.D.card : ℝ≥0∞) := by
  rw [scanP, expCost_query_read, expCost_pure, add_zero]

theorem expCost_query_test {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (i : ℕ) (k : Bool → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.test D i) k) =
      ∑' ok : Bool, testLaw (markedFrac f D (rr i)) mT ok *
        (((mT * (P.T₁ * rr i) : ℕ) : ℝ≥0∞) +
          expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k ok)) :=
  expCost_query (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (GQ.test D i) k

theorem expCost_query_grover {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (U : Finset β) (k : GR α β (GQ.grover D U) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.grover D U) k) =
      ∑' T : Finset (β × Finset α), aG D U T *
        ((gcost f P mT mC rr (GQ.grover D U) : ℝ≥0∞) +
          expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k T)) := by
  rw [expCost_query]; rfl

theorem expCost_query_test_pot {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (Φ : γ → ℝ≥0∞)
    (D : Finset α) (i : ℕ) (k : Bool → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.test D i) k) +
        ∑' z, lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.test D i) k) z * Φ z =
      ((mT * (P.T₁ * rr i) : ℕ) : ℝ≥0∞) +
        ∑' ok : Bool, testLaw (markedFrac f D (rr i)) mT ok *
          (expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k ok) +
            ∑' z, lawOut (ansG f aL aG rr mT mC) (k ok) z * Φ z) :=
  expCost_query_pot (ansG f aL aG rr mT mC) (gcost f P mT mC rr) Φ (GQ.test D i) k

theorem expCost_query_setup_pot {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (Φ : γ → ℝ≥0∞)
    (D : Finset α) (i : ℕ) (k : GR α β (GQ.setup D i) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.setup D i) k) +
        ∑' z, lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.setup D i) k) z * Φ z =
      ((P.C₁ * rr i : ℕ) : ℝ≥0∞) +
        (expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k ()) +
          ∑' z, lawOut (ansG f aL aG rr mT mC) (k ()) z * Φ z) := by
  rw [expCost_query_pot]
  change ((P.C₁ * rr i : ℕ) : ℝ≥0∞) +
      ∑' u : Unit, (PMF.pure () : PMF Unit) u *
        (expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k u) +
          ∑' z, lawOut (ansG f aL aG rr mT mC) (k u) z * Φ z) = _
  rw [tsum_eq_single ()]
  · simp
  · intro u hu; cases u; exact absurd rfl hu

theorem expCost_query_grover_pot {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (Φ : γ → ℝ≥0∞)
    (D : Finset α) (U : Finset β) (k : GR α β (GQ.grover D U) → GProg α β γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.query (GQ.grover D U) k) +
        ∑' z, lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.grover D U) k) z * Φ z =
      (gcost f P mT mC rr (GQ.grover D U) : ℝ≥0∞) +
        ∑' T : Finset (β × Finset α), aG D U T *
          (expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (k T) +
            ∑' z, lawOut (ansG f aL aG rr mT mC) (k T) z * Φ z) := by
  rw [expCost_query_pot]; rfl

theorem lawOut_query_lvl {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (mT mC : ℕ) (rr : ℕ → ℕ)
    (q : LQ α) (k : GR α β (GQ.lvl q) → GProg α β γ) :
    lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.lvl q) k) =
      (aL q).bind fun r : Option (Finset α) => lawOut (ansG f aL aG rr mT mC) (k r) := rfl

theorem lawOut_query_cert {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (s I : ℕ) (k : GR α β (GQ.cert D s I) → GProg α β γ) :
    lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.cert D s I) k) =
      (certLaw (aL ⟨D, s, I⟩) mC).bind fun r : Option (Finset α) =>
        lawOut (ansG f aL aG rr mT mC) (k r) := rfl

theorem lawOut_query_setup {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (i : ℕ) (k : GR α β (GQ.setup D i) → GProg α β γ) :
    lawOut (ansG f aL aG rr mT mC) (Prog.query (GQ.setup D i) k) =
      lawOut (ansG f aL aG rr mT mC) (k ()) := by
  change (PMF.pure () : PMF Unit).bind (fun u => lawOut (ansG f aL aG rr mT mC) (k u)) = _
  simp

theorem expCost_embed {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (p : Prog (LQ α) (LR α) γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (embed p : GProg α β γ) =
      expCost aL (levelCost P.κ) p := by
  induction p with
  | pure a => simp [embed, expCost_pure]
  | query q k ih =>
    simp only [embed]
    rw [expCost_query_lvl, expCost_query]
    refine tsum_congr fun r => ?_
    rw [ih r]

theorem lawOut_embed {γ : Type}
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (mT mC : ℕ) (rr : ℕ → ℕ) (p : Prog (LQ α) (LR α) γ) :
    lawOut (ansG f aL aG rr mT mC) (embed p : GProg α β γ) =
      lawOut aL p := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    simp only [embed]
    rw [lawOut_query_lvl, lawOut_query]
    congr 1
    funext r
    exact ih r

theorem tsum_pure_mul {γ : Type} (a : γ) (g : γ → ℝ≥0∞) :
    ∑' o, (PMF.pure a) o * g o = g a := by
  rw [tsum_eq_single a]
  · simp
  · intro o ho; simp [PMF.pure_apply, ho]

end QueryHelpers

section WorstCase

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem embed_searchLoop_expCost_le
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (D : Finset α) (s : ℕ) :
    ∀ (fuel j : ℕ),
      expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
          (embed (searchLoop D s j fuel) : GProg α β _) +
        ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) ≤
      ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ (j + fuel) : ℕ) : ℝ≥0∞) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j
    simp only [expCost_embed, searchLoop, expCost_pure, zero_add, Nat.add_zero]
    exact le_rfl
  | succ fuel ih =>
    intro j
    rw [expCost_embed, searchLoop_step]
    have hp : aL ⟨D, s, j⟩ none ≤ 1 := PMF.coe_le_one _ _
    have hstep :
        (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) + aL ⟨D, s, j⟩ none *
            ((levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) + aL ⟨D, s, j⟩ none *
              expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel)) ≤
          ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) +
            expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel) := by
      have h1 : aL ⟨D, s, j⟩ none *
          ((levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) + aL ⟨D, s, j⟩ none *
            expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel)) ≤
          (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) +
            expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel) := by
        calc _ ≤ 1 * ((levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) +
              1 * expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel)) :=
              mul_le_mul' hp (add_le_add le_rfl (mul_le_mul' hp le_rfl))
          _ = _ := by simp
      have h2 : (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) + (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) =
          ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) := by
        unfold levelCost
        push_cast
        ring
      calc _ ≤ (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) +
            ((levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) +
              expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel)) :=
            add_le_add le_rfl h1
        _ = ((levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞) + (levelCost P.κ ⟨D, s, j⟩ : ℝ≥0∞)) +
            expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel) := (add_assoc _ _ _).symm
        _ = _ := by rw [h2]
    have hih := ih (j + 1)
    rw [expCost_embed, show j + 1 + fuel = j + (fuel + 1) by omega] at hih
    have heq : ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ (j + 1) : ℕ) : ℝ≥0∞) =
        ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) +
          ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) := by
      rw [pow_succ]
      push_cast
      ring
    calc _ ≤ (((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) +
            expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel)) +
            ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) :=
          add_le_add hstep le_rfl
      _ = expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel) +
            (((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞) +
              ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞)) := by
          rw [add_comm ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ j : ℕ) : ℝ≥0∞), add_assoc]
      _ = expCost aL (levelCost P.κ) (searchLoop D s (j + 1) fuel) +
            ((2 * P.κ * (Nat.sqrt s + 1) * 2 ^ (j + 1) : ℕ) : ℝ≥0∞) := by rw [heq]
      _ ≤ _ := hih

theorem searchP_expCost_le
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (D : Finset α) (s I : ℕ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      (((4 + mC) * P.κ * 2 ^ I * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) := by
  unfold searchP
  refine (bind_expCost_le _ _ _ _ ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) ?_).trans ?_
  · intro o
    cases o with
    | some X => simp [expCost_pure]
    | none =>
      rw [expCost_query_cert]
      simp only [expCost_pure, add_zero]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · have hloop : expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
        (embed (searchLoop D s 1 I) : GProg α β _) ≤
        ((4 * P.κ * 2 ^ I * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) := by
      have h1 := le_trans le_self_add (embed_searchLoop_expCost_le f aL aG P mT mC rr D s I 1)
      refine h1.trans (le_of_eq ?_)
      rw [show 1 + I = I + 1 by omega, pow_succ]
      push_cast
      ring
    refine (add_le_add hloop le_rfl).trans (le_of_eq ?_)
    unfold levelCost
    push_cast
    ring

theorem searchP_support_sound
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {rr : ℕ → ℕ} {mT mC : ℕ} (hlev : LevelSound f aL) (D : Finset α) (s I : ℕ) :
    ∀ X, some X ∈ (lawOut (ansG f aL aG rr mT mC) (searchP D s I)).support → Sound f D s X := by
  have hloop : ∀ (fuel j : ℕ) (X : Finset α),
      some X ∈ (lawOut aL (searchLoop D s j fuel)).support → Sound f D s X := by
    intro fuel
    induction fuel with
    | zero =>
      intro j X hX
      simp [searchLoop, lawOut, PMF.support_pure] at hX
    | succ fuel ih =>
      intro j X hX
      simp only [searchLoop, lawOut, PMF.mem_support_bind_iff] at hX
      obtain ⟨r1, hr1, hX⟩ := hX
      cases r1 with
      | some Y =>
        simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hX
        subst hX
        exact hlev ⟨D, s, j⟩ X ((PMF.mem_support_iff _ _).1 hr1)
      | none =>
        simp only [lawOut, PMF.mem_support_bind_iff] at hX
        obtain ⟨r2, hr2, hX⟩ := hX
        cases r2 with
        | some Y =>
          simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hX
          subst hX
          exact hlev ⟨D, s, j⟩ X ((PMF.mem_support_iff _ _).1 hr2)
        | none => exact ih (j + 1) X hX
  intro X hX
  rw [searchP, lawOut_bind, lawOut_embed, PMF.mem_support_bind_iff] at hX
  obtain ⟨o, ho, hX⟩ := hX
  cases o with
  | some Y =>
    simp only [lawOut, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hX
    subst hX
    exact hloop I 1 X ho
  | none =>
    rw [lawOut_query_cert, PMF.mem_support_bind_iff] at hX
    obtain ⟨r, hr, hrx⟩ := hX
    simp only [lawOut_pure, PMF.support_pure, Set.mem_singleton_iff] at hrx
    subst hrx
    have hne : certLaw (aL ⟨D, s, I⟩) mC (some X) ≠ 0 := (PMF.mem_support_iff _ _).1 hr
    exact hlev ⟨D, s, I⟩ X (certLaw_some _ _ X hne)

theorem grover_cost_le {f : α → β} {P : Prm} {mT mC N : ℕ} {rr : ℕ → ℕ}
    {D X : Finset α} (hD : D.card ≤ N) (hXD : X ⊆ D) :
    gcost f P mT mC rr (GQ.grover D (X.image f)) ≤ P.B * (N * N + N + 1) := by
  unfold gcost
  refine Nat.mul_le_mul_left P.B ?_
  have hsqD : Nat.sqrt D.card ≤ N := (Nat.sqrt_le_self _).trans hD
  have hsum : ∑ u ∈ X.image f, Nat.sqrt (D.card * (cls D f u).card) ≤ N * N := by
    calc ∑ u ∈ X.image f, Nat.sqrt (D.card * (cls D f u).card)
        ≤ ∑ _u ∈ X.image f, N := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hcu : (cls D f u).card ≤ N := (Finset.card_filter_le _ _).trans hD
          have hmul : D.card * (cls D f u).card ≤ N * N := Nat.mul_le_mul hD hcu
          exact (Nat.sqrt_le_sqrt hmul).trans (by rw [Nat.sqrt_eq])
      _ = (X.image f).card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right N ((Finset.card_image_le.trans (Finset.card_le_card hXD)).trans hD)
  omega

theorem findLoop_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i r : ℕ} (hNeq : D₀.card = N) (hlev : LevelSound f aL)
    (hr : r ≤ N) (hrN : rN N i ≤ N) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ), y.D ⊆ D₀ → s ≤ N →
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (findLoop f N i r (Ist N r) fuel y s) ≤ ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _
    simp [findLoop, expCost_pure]
  | succ fuel ih =>
    intro y s hyD hsN
    rw [findLoop, expCost_bind]
    have hDcard : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hyD
    have hsearch : expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (searchP y.D s (Ist N r)) ≤
        (((4 + mC) * P.κ * (64 * N + 4) * (N + 1) : ℕ) : ℝ≥0∞) := by
      refine (searchP_expCost_le f aL aG P mT mC (rN N) y.D s (Ist N r)).trans ?_
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left _ pow_Ist_le)
        (Nat.add_le_add_right ((Nat.sqrt_le_self s).trans hsN) 1)
    have hcont : ∀ o ∈ (lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r))).support,
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (match o with
           | none => Prog.pure { y with fin := true }
           | some X => Prog.query (GQ.grover y.D (X.image f)) fun T =>
               if 2 * (y.D \ T.biUnion Prod.snd).card < N then
                 scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
               else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
                 Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                   findLoop f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
               else findLoop f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)) ≤
        ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      intro o ho
      cases o with
      | none => simp [expCost_pure]
      | some X =>
        have hsound : Sound f y.D s X := searchP_support_sound hlev y.D s (Ist N r) X ho
        rw [expCost_query_grover]
        have hg : gcost f P mT mC (rN N) (GQ.grover y.D (X.image f)) ≤ P.B * (N * N + N + 1) :=
          grover_cost_le hDcard hsound.1
        calc ∑' T : Finset (β × Finset α), aG y.D (X.image f) T *
              ((gcost f P mT mC (rN N) (GQ.grover y.D (X.image f)) : ℝ≥0∞) + _)
            ≤ ∑' T : Finset (β × Finset α), aG y.D (X.image f) T *
              ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
              refine ENNReal.tsum_le_tsum fun T => mul_le_mul' le_rfl ?_
              have hsub' : y.D \ T.biUnion Prod.snd ⊆ D₀ := Finset.sdiff_subset.trans hyD
              have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N := by
                rw [← hNeq]; exact Finset.card_le_card hsub'
              split_ifs with hA hB
              · rw [expCost_scanP]
                have hread : (y.D \ T.biUnion Prod.snd).card ≤ (P.C₁ + 1) * N := by nlinarith
                calc (gcost f P mT mC (rN N) (GQ.grover y.D (X.image f)) : ℝ≥0∞) +
                      ((y.D \ T.biUnion Prod.snd).card : ℝ≥0∞)
                    ≤ ((P.B * (N * N + N + 1) : ℕ) : ℝ≥0∞) + (((P.C₁ + 1) * N : ℕ) : ℝ≥0∞) :=
                      add_le_add (by exact_mod_cast hg) (by exact_mod_cast hread)
                  _ = ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N : ℕ) : ℝ≥0∞) := by push_cast; rfl
                  _ ≤ _ := by
                      exact_mod_cast (by omega : P.B * (N * N + N + 1) + (P.C₁ + 1) * N ≤
                        P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC)
              · rw [expCost_query_setup]
                have hsetup : P.C₁ * rN N i ≤ (P.C₁ + 1) * N := by
                  have := Nat.mul_le_mul_left P.C₁ hrN
                  nlinarith
                have hrec := ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hsub' hr
                calc _ ≤ ((P.B * (N * N + N + 1) : ℕ) : ℝ≥0∞) +
                      ((((P.C₁ + 1) * N : ℕ) : ℝ≥0∞) + ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞)) :=
                      add_le_add (by exact_mod_cast hg) (add_le_add (by exact_mod_cast hsetup) hrec)
                  _ = _ := by push_cast; ring
              · have hrec := ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
                  hsub' (by omega)
                calc _ ≤ ((P.B * (N * N + N + 1) : ℕ) : ℝ≥0∞) + ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
                      add_le_add (by exact_mod_cast hg) hrec
                  _ = ((P.B * (N * N + N + 1) + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
                      push_cast; rfl
                  _ ≤ _ := by
                      exact_mod_cast (by omega : P.B * (N * N + N + 1) + fuel * stepWorst P N mC ≤
                        P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC)
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hrest : ∑' o, lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r)) o *
          expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
            (match o with
             | none => Prog.pure { y with fin := true }
             | some X => Prog.query (GQ.grover y.D (X.image f)) fun T =>
                 if 2 * (y.D \ T.biUnion Prod.snd).card < N then
                   scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
                 else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
                   Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                     findLoop f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
                 else findLoop f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)) ≤
        ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      calc _ ≤ ∑' o, lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r)) o *
            ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
            refine ENNReal.tsum_le_tsum fun o => ?_
            by_cases ho : o ∈ (lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r))).support
            · exact mul_le_mul' le_rfl (hcont o ho)
            · have h0 : lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r)) o = 0 := by
                simpa [PMF.mem_support_iff] using ho
              simp [h0]
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine (add_le_add hsearch hrest).trans (le_of_eq ?_)
    unfold stepWorst
    push_cast
    ring

theorem findLoopP_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i r : ℕ} (hNeq : D₀.card = N) (hr : r ≤ N) (hrN : rN N i ≤ N) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ), y.D ⊆ D₀ → s ≤ N →
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (findLoopP f N i r (Ist N r) fuel y s) ≤ ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _
    simp [findLoopP, expCost_pure]
  | succ fuel ih =>
    intro y s hyD hsN
    rw [findLoopP, expCost_bind]
    have hsearch : expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (searchP y.D s (Ist N r)) ≤
        (((4 + mC) * P.κ * (64 * N + 4) * (N + 1) : ℕ) : ℝ≥0∞) := by
      refine (searchP_expCost_le f aL aG P mT mC (rN N) y.D s (Ist N r)).trans ?_
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left _ pow_Ist_le)
        (Nat.add_le_add_right ((Nat.sqrt_le_self s).trans hsN) 1)
    have hcont : ∀ o,
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (match o with
           | none => Prog.pure { y with fin := true }
           | some X => (Prog.pure (extractedTable f X) : GProg α β _).bind fun T =>
               if 2 * (y.D \ T.biUnion Prod.snd).card < N then
                 scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
               else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
                 Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                   findLoopP f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
               else findLoopP f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)) ≤
        ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      intro o
      cases o with
      | none => simp [expCost_pure]
      | some X =>
        simp only [Prog.bind]
        set T := extractedTable f X
        have hsub' : y.D \ T.biUnion Prod.snd ⊆ D₀ := Finset.sdiff_subset.trans hyD
        have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N := by
          rw [← hNeq]; exact Finset.card_le_card hsub'
        split_ifs with hA hB
        · rw [expCost_scanP]
          have hread : (y.D \ T.biUnion Prod.snd).card ≤ (P.C₁ + 1) * N := by nlinarith
          have h1 : ((y.D \ T.biUnion Prod.snd).card : ℝ≥0∞) ≤ (((P.C₁ + 1) * N : ℕ) : ℝ≥0∞) := by
            exact_mod_cast hread
          refine h1.trans ?_
          exact_mod_cast (by omega : (P.C₁ + 1) * N ≤
            P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC)
        · rw [expCost_query_setup]
          have hsetup : P.C₁ * rN N i ≤ (P.C₁ + 1) * N := by
            have := Nat.mul_le_mul_left P.C₁ hrN
            nlinarith
          have hrec := ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hsub' hr
          calc _ ≤ (((P.C₁ + 1) * N : ℕ) : ℝ≥0∞) + ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
                add_le_add (by exact_mod_cast hsetup) hrec
            _ = (((P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by push_cast; rfl
            _ ≤ _ := by
                exact_mod_cast (by omega : (P.C₁ + 1) * N + fuel * stepWorst P N mC ≤
                  P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC)
        · have hrec := ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
            hsub' (by omega)
          refine hrec.trans ?_
          exact_mod_cast (by omega : fuel * stepWorst P N mC ≤
            P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC)
    have hrest : ∑' o, lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r)) o *
          expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
            (match o with
             | none => Prog.pure { y with fin := true }
             | some X => (Prog.pure (extractedTable f X) : GProg α β _).bind fun T =>
                 if 2 * (y.D \ T.biUnion Prod.snd).card < N then
                   scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
                 else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
                   Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
                     findLoopP f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
                 else findLoopP f N i r (Ist N r) fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)) ≤
        ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      calc _ ≤ ∑' o, lawOut (ansG f aL aG (rN N) mT mC) (searchP y.D s (Ist N r)) o *
            ((P.B * (N * N + N + 1) + (P.C₁ + 1) * N + fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
            ENNReal.tsum_le_tsum fun o => mul_le_mul' le_rfl (hcont o)
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine (add_le_add hsearch hrest).trans (le_of_eq ?_)
    unfold stepWorst
    push_cast
    ring

theorem setup_findLoop_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i : ℕ} (hNeq : D₀.card = N) (hN : 12 ≤ N)
    (hi : i ≤ Nat.clog 2 N) (hlt : (2 ^ i) ^ 3 < N ^ 2)
    (hlev : LevelSound f aL) {y : St α β} (hyD : y.D ⊆ D₀) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
      (Prog.query (GQ.setup y.D i) fun _ =>
        findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) ≤
      (stageWorst P N mT mC : ℝ≥0∞) := by
  have hr4 := (rN_bounds_nat hN hlt).2
  have hrN : rN N i ≤ N := by omega
  have hpow : 2 * 2 ^ i ≤ 4 * N := by
    have := pow_stage_le (by omega : 1 ≤ N) hi
    omega
  rw [expCost_query_setup]
  have hrec := findLoop_expCost_worst (aG := aG) (P := P) (mT := mT) (mC := mC) (i := i)
    hNeq hlev hrN hrN (2 * 2 ^ i) y (rN N i) hyD hrN
  have hsetup : P.C₁ * rN N i ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
  calc _ ≤ ((P.C₁ * N : ℕ) : ℝ≥0∞) + ((2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
        add_le_add (by exact_mod_cast hsetup) hrec
    _ = ((P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
        unfold stageWorst
        have : 2 * 2 ^ i * stepWorst P N mC ≤ 4 * N * stepWorst P N mC :=
          Nat.mul_le_mul_right _ hpow
        exact_mod_cast (by omega : P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC ≤
          mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)

theorem setup_findLoopP_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i : ℕ} (hNeq : D₀.card = N) (hN : 12 ≤ N)
    (hi : i ≤ Nat.clog 2 N) (hlt : (2 ^ i) ^ 3 < N ^ 2) {y : St α β} (hyD : y.D ⊆ D₀) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
      (Prog.query (GQ.setup y.D i) fun _ =>
        findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) ≤
      (stageWorst P N mT mC : ℝ≥0∞) := by
  have hr4 := (rN_bounds_nat hN hlt).2
  have hrN : rN N i ≤ N := by omega
  have hpow : 2 * 2 ^ i ≤ 4 * N := by
    have := pow_stage_le (by omega : 1 ≤ N) hi
    omega
  rw [expCost_query_setup]
  have hrec := findLoopP_expCost_worst (f := f) (aL := aL) (aG := aG) (P := P) (mT := mT) (mC := mC)
    (i := i) hNeq hrN hrN (2 * 2 ^ i) y (rN N i) hyD hrN
  have hsetup : P.C₁ * rN N i ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
  calc _ ≤ ((P.C₁ * N : ℕ) : ℝ≥0∞) + ((2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
        add_le_add (by exact_mod_cast hsetup) hrec
    _ = ((P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
        unfold stageWorst
        have : 2 * 2 ^ i * stepWorst P N mC ≤ 4 * N * stepWorst P N mC :=
          Nat.mul_le_mul_right _ hpow
        exact_mod_cast (by omega : P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC ≤
          mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)

theorem stage_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i : ℕ} (hNeq : D₀.card = N) (hN : 12 ≤ N)
    (hi : i ≤ Nat.clog 2 N) (hlev : LevelSound f aL) {y : St α β} (hyD : y.D ⊆ D₀) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N)) (stage f N i y) ≤
      (stageWorst P N mT mC : ℝ≥0∞) := by
  unfold stage
  split_ifs with hfin hscan
  · simp [expCost_pure]
  · rw [expCost_scanP]
    have hcard : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hyD
    unfold stageWorst
    exact_mod_cast (by omega : y.D.card ≤ mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)
  · have hlt : (2 ^ i) ^ 3 < N ^ 2 := by omega
    have hr4 := (rN_bounds_nat hN hlt).2
    have hrN : rN N i ≤ N := by omega
    have hpow : 2 * 2 ^ i ≤ 4 * N := by
      have := pow_stage_le (by omega : 1 ≤ N) hi
      omega
    rw [expCost_query_test]
    have htest : mT * (P.T₁ * rN N i) ≤ mT * P.T₁ * N := by
      have := Nat.mul_le_mul_left P.T₁ hrN
      have := Nat.mul_le_mul_left mT this
      simpa [Nat.mul_assoc] using this
    have hbranch : ∀ ok : Bool,
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
              findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
           else Prog.pure y) ≤
        ((P.C₁ * N + 4 * N * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      intro ok
      cases ok with
      | false => simp [expCost_pure]
      | true =>
        simp only [↓reduceIte]
        rw [expCost_query_setup]
        have hrec := findLoop_expCost_worst (aG := aG) (P := P) (mT := mT) (mC := mC) (i := i)
          hNeq hlev hrN hrN (2 * 2 ^ i) y (rN N i) hyD hrN
        have hsetup : P.C₁ * rN N i ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
        calc _ ≤ ((P.C₁ * N : ℕ) : ℝ≥0∞) + ((2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
              add_le_add (by exact_mod_cast hsetup) hrec
          _ = ((P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) := by push_cast; rfl
          _ ≤ _ := by
              have : 2 * 2 ^ i * stepWorst P N mC ≤ 4 * N * stepWorst P N mC :=
                Nat.mul_le_mul_right _ hpow
              exact_mod_cast (by omega : P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC ≤
                P.C₁ * N + 4 * N * stepWorst P N mC)
    calc _ ≤ ∑' ok : Bool, testLaw (markedFrac f y.D (rN N i)) mT ok *
          (((mT * P.T₁ * N : ℕ) : ℝ≥0∞) + ((P.C₁ * N + 4 * N * stepWorst P N mC : ℕ) : ℝ≥0∞)) :=
          ENNReal.tsum_le_tsum fun ok =>
            mul_le_mul' le_rfl (add_le_add (by exact_mod_cast htest) (hbranch ok))
      _ = ((mT * P.T₁ * N + (P.C₁ * N + 4 * N * stepWorst P N mC) : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; push_cast; rfl
      _ ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
          unfold stageWorst
          exact_mod_cast (by omega : mT * P.T₁ * N + (P.C₁ * N + 4 * N * stepWorst P N mC) ≤
            mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)

theorem stageP_expCost_worst
    {f : α → β} {D₀ : Finset α} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i : ℕ} (hNeq : D₀.card = N) (hN : 12 ≤ N)
    (hi : i ≤ Nat.clog 2 N) {y : St α β} (hyD : y.D ⊆ D₀) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N)) (stageP f N i y) ≤
      (stageWorst P N mT mC : ℝ≥0∞) := by
  unfold stageP
  split_ifs with hfin hscan
  · simp [expCost_pure]
  · rw [expCost_scanP]
    have hcard : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hyD
    unfold stageWorst
    exact_mod_cast (by omega : y.D.card ≤ mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)
  · have hlt : (2 ^ i) ^ 3 < N ^ 2 := by omega
    have hr4 := (rN_bounds_nat hN hlt).2
    have hrN : rN N i ≤ N := by omega
    have hpow : 2 * 2 ^ i ≤ 4 * N := by
      have := pow_stage_le (by omega : 1 ≤ N) hi
      omega
    rw [expCost_query_test]
    have htest : mT * (P.T₁ * rN N i) ≤ mT * P.T₁ * N := by
      have := Nat.mul_le_mul_left P.T₁ hrN
      have := Nat.mul_le_mul_left mT this
      simpa [Nat.mul_assoc] using this
    have hbranch : ∀ ok : Bool,
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
              findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
           else Prog.pure y) ≤
        ((P.C₁ * N + 4 * N * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
      intro ok
      cases ok with
      | false => simp [expCost_pure]
      | true =>
        simp only [↓reduceIte]
        rw [expCost_query_setup]
        have hrec := findLoopP_expCost_worst (f := f) (aL := aL) (aG := aG) (P := P) (mT := mT)
          (mC := mC) (i := i) hNeq hrN hrN (2 * 2 ^ i) y (rN N i) hyD hrN
        have hsetup : P.C₁ * rN N i ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
        calc _ ≤ ((P.C₁ * N : ℕ) : ℝ≥0∞) + ((2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
              add_le_add (by exact_mod_cast hsetup) hrec
          _ = ((P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC : ℕ) : ℝ≥0∞) := by push_cast; rfl
          _ ≤ _ := by
              have : 2 * 2 ^ i * stepWorst P N mC ≤ 4 * N * stepWorst P N mC :=
                Nat.mul_le_mul_right _ hpow
              exact_mod_cast (by omega : P.C₁ * N + 2 * 2 ^ i * stepWorst P N mC ≤
                P.C₁ * N + 4 * N * stepWorst P N mC)
    calc _ ≤ ∑' ok : Bool, testLaw (markedFrac f y.D (rN N i)) mT ok *
          (((mT * P.T₁ * N : ℕ) : ℝ≥0∞) + ((P.C₁ * N + 4 * N * stepWorst P N mC : ℕ) : ℝ≥0∞)) :=
          ENNReal.tsum_le_tsum fun ok =>
            mul_le_mul' le_rfl (add_le_add (by exact_mod_cast htest) (hbranch ok))
      _ = ((mT * P.T₁ * N + (P.C₁ * N + 4 * N * stepWorst P N mC) : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; push_cast; rfl
      _ ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
          unfold stageWorst
          exact_mod_cast (by omega : mT * P.T₁ * N + (P.C₁ * N + 4 * N * stepWorst P N mC) ≤
            mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N)

end WorstCase

section SafetyHelpers

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem SafeWithin.and {Q : Type} {R : Q → Type} {σ : Type} {good : (q : Q) → R q → Prop}
    {P P' : σ → Prop} {p : Prog Q R σ} {m : ℕ}
    (h1 : SafeWithin good P p m) (h2 : SafeWithin good P' p m) :
    SafeWithin good (fun a => P a ∧ P' a) p m := by
  induction h1 with
  | pure a ha m =>
    cases h2 with
    | pure _ ha' _ => exact SafeWithin.pure a ⟨ha, ha'⟩ m
  | query q k m hk ih =>
    cases h2 with
    | query _ _ _ hk' => exact SafeWithin.query q k m fun r hr => ih r hr (hk' r hr)

theorem remInv_init (f : α → β) (D₀ : Finset α) : RemInv f D₀ (St.init D₀ : St α β) :=
  fun _ _ hxD hnx => absurd hxD hnx

theorem remInv_step {f : α → β} {D₀ : Finset α} {y : St α β} {s : ℕ} {X : Finset α}
    (hsat : SatInv f D₀ y) (hrem : RemInv f D₀ y) (hfin : y.fin = false) (hX : Sound f y.D s X) :
    RemInv f D₀ (stepState f y X) := by
  intro _ x hxD hnx
  by_cases hxy : x ∈ y.D
  · have hfx : f x ∈ X.image f := by
      by_contra hnf
      exact hnx (mem_stepD.2 ⟨hxy, hnf⟩)
    exact (classes_sub hsat (X_classes hX hfx)).1
  · exact hrem hfin x hxD hxy

theorem findLoop_safe_rem {f : α → β} {D₀ : Finset α} {N r I i : ℕ} {rr : ℕ → ℕ} :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ), SatInv f D₀ y → RemInv f D₀ y → y.fin = false →
      SafeWithin (goodG f N rr) (RemInv f D₀) (findLoop f N i r I fuel y s) (fuel * (2 * I + 4)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ hrem _
    exact SafeWithin.pure y hrem _
  | succ fuel ih =>
    intro y s hsat hrem hfin
    refine SafeWithin.mono' (m := (2 + fuel * (2 * I + 4)) + (1 + 2 * I)) ?_ (by ring_nf; omega)
    rw [findLoop]
    refine bind_safe (searchP_safe y.D s I) fun o ho => ?_
    cases o with
    | none =>
      exact SafeWithin.pure _ (fun h => by simp at h) _
    | some X =>
      have hX : Sound f y.D s X := ho.1 X rfl
      dsimp only
      rw [show 2 + fuel * (2 * I + 4) = (1 + fuel * (2 * I + 4)) + 1 by ring]
      refine SafeWithin.query (GQ.grover y.D (X.image f)) _ (1 + fuel * (2 * I + 4)) fun T hT => ?_
      have hT' : T = groverAns y.D f (X.image f) := hT
      subst hT'
      have hsat' := stepState_inv hsat hX
      have hrem' := remInv_step hsat hrem hfin hX
      by_cases hA : 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N
      · rw [if_pos hA]
        refine SafeWithin.mono' (m := 0 + 1) ?_ (by omega)
        refine SafeWithin.query (GQ.read _) _ 0 fun _ _ => ?_
        exact SafeWithin.pure _ (fun h => by simp at h) _
      · rw [if_neg hA]
        by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
        · rw [if_pos hB]
          refine SafeWithin.mono' (m := fuel * (2 * I + 4) + 1) ?_ (by omega)
          refine SafeWithin.query (GQ.setup _ i) _ (fuel * (2 * I + 4)) fun _ _ => ?_
          exact ih (stepState f y X) r hsat' hrem' rfl
        · rw [if_neg hB]
          exact SafeWithin.mono' (ih (stepState f y X) (s - X.card) hsat' hrem' rfl) (by omega)

theorem stage_safe_rem {f : α → β} {D₀ : Finset α} {N : ℕ} (i : ℕ) (y : St α β)
    (hsat : SatInv f D₀ y) (hrem : RemInv f D₀ y) :
    SafeWithin (goodG f N (rN N)) (RemInv f D₀) (stage f N i y) (stageCount N i) := by
  by_cases hfin : y.fin = true
  · rw [stage, if_pos hfin]
    exact SafeWithin.pure y hrem _
  · have hfin' : y.fin = false := by simpa using hfin
    rw [stage, if_neg hfin]
    by_cases hscan : N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2)
    · rw [if_pos hscan]
      refine SafeWithin.mono' (m := 0 + 1) ?_ (by unfold stageCount; omega)
      refine SafeWithin.query (GQ.read y.D) _ 0 fun _ _ => ?_
      exact SafeWithin.pure _ (fun h => by simp at h) _
    · rw [if_neg hscan]
      set F := (2 * 2 ^ i) * (2 * Ist N (rN N i) + 4)
      have hcount : stageCount N i = (1 + F) + 1 := by unfold stageCount; omega
      rw [hcount]
      refine SafeWithin.query (GQ.test y.D i) _ (1 + F) fun ok _ => ?_
      cases ok with
      | false =>
        rw [if_neg (by simp)]
        exact SafeWithin.pure y hrem _
      | true =>
        rw [if_pos rfl, show 1 + F = F + 1 by ring]
        refine SafeWithin.query (GQ.setup y.D i) _ F fun _ _ => ?_
        exact findLoop_safe_rem (2 * 2 ^ i) y (rN N i) hsat hrem hfin'

theorem stage_safe_full {f : α → β} {D₀ : Finset α} {N : ℕ}
    (hNeq : D₀.card = N) (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r) (i : ℕ) (y : St α β)
    (hy : StageInv f D₀ N i y ∧ RemInv f D₀ y) :
    SafeWithin (goodG f N (rN N)) (fun z => StageInv f D₀ N (i + 1) z ∧ RemInv f D₀ z)
      (stage f N i y) (stageCount N i) :=
  SafeWithin.and (stage_safe hNeq hna i y hy.1) (stage_safe_rem i y hy.1.1 hy.2)

theorem extractedTable_eq_groverAns {f : α → β} {D₀ : Finset α} {y : St α β} {s : ℕ} {X : Finset α}
    (h2 : AllTwo f D₀) (hsat : SatInv f D₀ y) (hX : Sound f y.D s X) :
    extractedTable f X = groverAns y.D f (X.image f) := by
  unfold extractedTable groverAns
  refine Finset.image_congr fun u hu => ?_
  congr 1
  have huD : u ∈ classes y.D f := X_classes hX hu
  have hu0 := classes_sub hsat huD
  have hcard2 : (cls y.D f u).card = 2 := by rw [hu0.2]; exact h2 u hu0.1
  have hsub : X.filter (fun x => f x = u) ⊆ cls y.D f u := by
    intro x hx
    simp only [Finset.mem_filter, cls] at hx ⊢
    exact ⟨hX.1 hx.1, hx.2⟩
  have hge2 : 2 ≤ (X.filter (fun x => f x = u)).card := by
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨x', hx'X, hne, hfeq⟩ := hX.2.1.2 x hxX
    have hpair : ({x, x'} : Finset α) ⊆ X.filter (fun z => f z = f x) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hxX, rfl⟩
      · exact Finset.mem_filter.2 ⟨hx'X, hfeq⟩
    have := Finset.card_le_card hpair
    rwa [Finset.card_pair hne.symm] at this
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

theorem findLoopP_safe {f : α → β} {D₀ : Finset α} {N r I i : ℕ} {Dst : Finset α} {rr : ℕ → ℕ}
    (h2 : AllTwo f D₀) (c : Ctx f D₀ N r I Dst) (fuel : ℕ) :
    ∀ (y : St α β) (s : ℕ), LoopInv f D₀ N r I Dst y s → RemInv f D₀ y →
      SafeWithin (goodG f N rr) (fun z => LoopPost f D₀ N y fuel z ∧ RemInv f D₀ z)
        (findLoopP f N i r I fuel y s) (fuel * (2 * I + 4)) := by
  induction fuel with
  | zero =>
    intro y s h hrem
    exact SafeWithin.pure y ⟨⟨h.sat, fun _ => ⟨h.big, le_rfl⟩⟩, hrem⟩ _
  | succ fuel ih =>
    intro y s h hrem
    have hcert := certApp_of_inv c h
    refine SafeWithin.mono' (m := (1 + fuel * (2 * I + 4)) + (1 + 2 * I)) ?_ (by ring_nf; omega)
    rw [findLoopP]
    refine bind_safe (searchP_safe y.D s I) fun o ho => ?_
    cases o with
    | none =>
      have hc0 : (classes y.D f).card = 0 := by
        rcases ho.2 rfl with h0 | h0
        · exact h0
        · exact absurd hcert h0
      refine SafeWithin.pure _
        ⟨⟨⟨h.sat.sub, h.sat.sat, h.sat.outT, h.sat.comp, h.sat.disj, fun _ => Finset.card_eq_zero.1 hc0⟩,
          fun h' => by simp at h'⟩, fun h' => by simp at h'⟩ _
    | some X =>
      have hX : Sound f y.D s X := ho.1 X rfl
      have hTeq : extractedTable f X = groverAns y.D f (X.image f) :=
        extractedTable_eq_groverAns h2 h.sat hX
      simp only [Prog.bind, hTeq]
      have hinv := stepState_inv h.sat hX
      have hrem' := remInv_step h.sat hrem h.nf hX
      have hcard := stepState_out_card h.sat hX
      have hpost : ∀ z, (LoopPost f D₀ N (stepState f y X) fuel z ∧ RemInv f D₀ z) →
          (LoopPost f D₀ N y (fuel + 1) z ∧ RemInv f D₀ z) := by
        intro z hz
        refine ⟨⟨hz.1.1, fun hf => ?_⟩, hz.2⟩
        obtain ⟨h1, h2'⟩ := hz.1.2 hf
        exact ⟨h1, by omega⟩
      by_cases hA : 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N
      · rw [if_pos hA]
        refine SafeWithin.mono' (m := 0 + 1) ?_ (by omega)
        refine SafeWithin.query (GQ.read _) _ 0 fun T' hT' => ?_
        have hT'' : T' = table (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd) f := hT'
        subst hT''
        exact SafeWithin.pure _ ⟨⟨satInv_scan hinv, fun h' => by simp at h'⟩, fun h' => by simp at h'⟩ _
      · rw [if_neg hA]
        have hbig : N ≤ 2 * (stepState f y X).D.card := by
          have : ¬ 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N := hA
          simp only [stepState]; omega
        have hsub : (stepState f y X).D ⊆ Dst := fun x hx => h.subD (mem_stepD.1 hx).1
        have hXs : X.card ≤ s := hX.2.2
        by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
        · rw [if_pos hB]
          refine SafeWithin.mono' (m := fuel * (2 * I + 4) + 1) ?_ (by omega)
          refine SafeWithin.query (GQ.setup _ i) _ (fuel * (2 * I + 4)) fun _ _ => ?_
          exact SafeWithin.imp'
            (ih (stepState f y X) r ⟨hinv, hsub, hbig, rfl, c.hr2, le_rfl, by omega⟩ hrem') hpost
        · rw [if_neg hB]
          push_neg at hB
          have := ih (stepState f y X) (s - X.card)
            ⟨hinv, hsub, hbig, rfl, hB.1, by have := h.hsr; omega, hB.2⟩ hrem'
          exact SafeWithin.mono' (SafeWithin.imp' this hpost) (by omega)

theorem stageP_safe_full {f : α → β} {D₀ : Finset α} {N : ℕ}
    (hNeq : D₀.card = N) (h2 : AllTwo f D₀) (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (i : ℕ) (y : St α β) (hy : StageInv f D₀ N i y ∧ RemInv f D₀ y) :
    SafeWithin (goodG f N (rN N)) (fun z => StageInv f D₀ N (i + 1) z ∧ RemInv f D₀ z)
      (stageP f N i y) (stageCount N i) := by
  by_cases hfin : y.fin = true
  · rw [stageP, if_pos hfin]
    exact SafeWithin.pure y ⟨⟨hy.1.1, fun h => by simp [hfin] at h, fun _ _ => hfin⟩, hy.2⟩ _
  · have hfin' : y.fin = false := by simpa using hfin
    rw [stageP, if_neg hfin]
    by_cases hscan : N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2)
    · rw [if_pos hscan]
      refine SafeWithin.mono' (m := 0 + 1) ?_ (by unfold stageCount; omega)
      refine SafeWithin.query (GQ.read y.D) _ 0 fun T hT => ?_
      have hT' : T = table y.D f := hT
      subst hT'
      exact SafeWithin.pure _ ⟨⟨satInv_scan hy.1.1, fun h => by simp at h, fun _ _ => rfl⟩,
        fun h => by simp at h⟩ _
    · rw [if_neg hscan]
      have hN12 : 12 ≤ N := by omega
      have hlt : (2 ^ i) ^ 3 < N ^ 2 := by omega
      have hlt' := pow_lt_rpow hlt
      have hrN := rN_cast hN12 hlt'
      obtain ⟨hbig, -⟩ := hy.1.2.1 hfin'
      have ⟨hr2, hr4⟩ := rN_bounds_nat hN12 hlt
      set F := (2 * 2 ^ i) * (2 * Ist N (rN N i) + 4)
      have hcount : stageCount N i = (1 + F) + 1 := by unfold stageCount; omega
      rw [hcount]
      refine SafeWithin.query (GQ.test y.D i) _ (1 + F) fun ok hok => ?_
      cases ok with
      | false =>
        have hfail : 1 / 1500 < markedFrac f y.D (rN N i) := hok.2 rfl
        have hK : pairCount y.D f ≤ (Kc f D₀ : ℝ) := by
          have h1 := pairCount_mono hy.1.1.sub f
          rw [pairCount_eq_card D₀ f] at h1
          exact h1
        have hbig' : (N : ℝ) / 2 ≤ y.D.card := by
          have : (N : ℝ) ≤ 2 * y.D.card := by exact_mod_cast hbig
          linarith
        have hg := failed_test_bound (D := y.D) (f := f) (N := (N : ℝ)) (g := (2 : ℝ) ^ i)
          (K := (Kc f D₀ : ℝ)) (η := 1 / 1500) (r := rN N i) (by exact_mod_cast hN12)
          (one_le_pow₀ (by norm_num)) hlt' hbig' hrN hK (by norm_num) hfail
        have hnext := next_guess_bound (K := (Kc f D₀ : ℝ)) (g := (2 : ℝ) ^ i) (Nat.cast_nonneg _) (Or.inl hg)
        have h2i : 2 ^ (i + 1) ≤ 96000 * Kc f D₀ := by
          have h' : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ ((96000 * Kc f D₀ : ℕ) : ℝ) := by
            push_cast; rw [pow_succ]; linarith
          exact_mod_cast h'
        rw [if_neg (by simp)]
        exact SafeWithin.pure y ⟨⟨hy.1.1, fun _ => ⟨hbig, Or.inr h2i⟩, fun _ h => absurd h hscan⟩, hy.2⟩ _
      | true =>
        have hmark : markedFrac f y.D (rN N i) ≤ 2 * (1 / 1500) := hok.1 rfl
        rw [if_pos rfl, show 1 + F = F + 1 by ring]
        refine SafeWithin.query (GQ.setup y.D i) _ F fun _ _ => ?_
        have hctx : Ctx f D₀ N (rN N i) (Ist N (rN N i)) y.D :=
          ⟨hN12, hNeq, hr2, hr4, Ist_spec (by omega), hy.1.1.sub, hbig, hmark, hna y.D hy.1.1.sub _⟩
        have hloop := findLoopP_safe (rr := rN N) (i := i) h2 hctx (2 * 2 ^ i) y (rN N i)
          ⟨hy.1.1, fun _ h => h, hbig, hfin', hr2, le_rfl, by omega⟩ hy.2
        refine SafeWithin.imp' hloop fun z hz => ?_
        refine ⟨⟨hz.1.1, fun hzf => ?_, fun _ h => absurd h hscan⟩, hz.2⟩
        obtain ⟨h1, h2'⟩ := hz.1.2 hzf
        have h3 := out_card_le hz.1.1
        refine ⟨h1, Or.inr ?_⟩
        rw [pow_succ]
        omega

end SafetyHelpers

end U02C6
