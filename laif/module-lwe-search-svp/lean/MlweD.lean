import Mathlib
import MlweB
import MlweC
import MlweConstants


/-!
# Lemma 8 (search from decision) and Theorem 7


## Statements

* `Lemma8Cond N m q α δ` : `(2/π)(N ln 5 + ln(20m/δ) + 1) ≤ α² q²`.
* `T8 N k q δ = ⌈128 N² δ⁻² ln(16 N k q)⌉`, `M8 m N k q δ = m N k q T`,
  `pOut p m N A α δ = p + ⌈log₂(200 m N² A/(α δ))⌉`.
* Lemma 8, step by step: `smoothing_param_of_cond` (condition gives `π α²q² ≥ 2(N ln 5 +
  ln(1/ε_u) + 1)`, `ε_u = δ/(20m)`), `tail_sum_le` (shell count: tail sum `≤ ε_u`),
  `hybrid_sd_arith`, `hybrid_sum_gap`, `hybrid_gap_step` (`Σ|v(S_{i-1}) - v(S_i)| ≥ 0.975 δ`),
  `choice_of_hybrid` (`γ ≥ 0.685 δ/N`), `hoeffding_avg`, `estimate_prob` (every estimate within
  `η₁ = δ/(16N) + δ/(100N)` except with probability `1/(8Nkq)`), `trunc_prob`, `residue_class`
  (exactly the class of `s_l` is declared), `crt_recover`, `union_prob` (probability `≥ 3/4`),
  `lemma8_resources` (`(N+1+Nkq)T` runs, `M = mNkqT` samples), and `lemma8_core`: in the model
  `Lemma8Model` (the two distribution identities of the step "One residue" are the field `hpv`, the
  smoothing bound of the step "Hybrids" is the field `hclose`), `W` finds the secret with
  probability at least `3/4`.
* Theorem 7: `theorem7` (reduction to Corollary 6 with `M` in place of `m` and `3/4` in place of
  `δ`; factor `(C n κ/α)(M₁N)^{1/4}`; bound `(M₁N)^{1/4} ≤ 4N(mkq ln(16Nkq))^{1/4} δ^{-1/2}`),
  with the numerical steps in `thm7_numbers`, `eps_compare`, `totient_ge_two`, `div_sqrt34`.
* Hypotheses: `Cor6Spec` (Corollary 6 of the module `MlweC`), `Lemma8Stmt` (Lemma 8 as a statement
  about distinguishers and solvers; its lattice and ring part is not formalized, only the model
  `Lemma8Model`), `OutMono` (monotonicity of the smoothing parameter, classical).
* Non-vacuity: `lemma8Model_nonempty`, `theorem7_hyps_satisfiable` (numerical hypotheses with
  `q = 100003`), `interface_hyps_satisfiable`, `tail_hyps_satisfiable`.
-/

open Real MeasureTheory ProbabilityTheory MlweConstants

namespace MlweD

/-! ## Parameters of Lemma 8 -/

/-- `T = ⌈128 N² δ⁻² ln(16 N k q)⌉`, the number of runs per estimate in Lemma 8. -/
noncomputable def T8 (N k q : ℕ) (δ : ℝ) : ℕ :=
  ⌈128 * (N : ℝ) ^ 2 / δ ^ 2 * log (16 * N * k * q)⌉₊

/-- `M = m N k q T`, the number of samples of the solver of Lemma 8. -/
noncomputable def M8 (m N k q : ℕ) (δ : ℝ) : ℕ := m * N * k * q * T8 N k q δ

/-- The condition `α² q² ≥ (2/π)(N ln 5 + ln(20 m/δ) + 1)` of Lemma 8. -/
def Lemma8Cond (N m : ℕ) (q α δ : ℝ) : Prop :=
  2 / π * (N * log 5 + log (20 * m / δ) + 1) ≤ α ^ 2 * q ^ 2

/-- The number `p' = p + ⌈log₂(200 m N² A/(α δ))⌉` of binary digits read by the solver. -/
noncomputable def pOut (p m : ℕ) (N A α δ : ℝ) : ℕ :=
  p + ⌈logb 2 (200 * m * N ^ 2 * A / (α * δ))⌉₊

/-- The accuracy `η₁ = δ/(16N) + δ/(100N)` of every estimate in Lemma 8. -/
noncomputable def eta1 (N : ℕ) (δ : ℝ) : ℝ := δ / (16 * N) + δ / (100 * N)

/-! ## Step "Hybrids": the smoothing tail -/

/-- The condition of Lemma 8 gives `π α² q² ≥ 2 (N ln 5 + ln(1/ε_u) + 1)` for `ε_u = δ/(20 m)`. -/
theorem smoothing_param_of_cond {N m : ℕ} {q α δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (h : Lemma8Cond N m q α δ) :
    2 * (N * log 5 + log (1 / (δ / (20 * m))) + 1) ≤ π * (α ^ 2 * q ^ 2) := by
  have e : 1 / (δ / (20 * (m : ℝ))) = 20 * m / δ := one_div_div _ _
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h pi_pos.le
  have e2 : π * (2 / π * (N * log 5 + log (20 * m / δ) + 1)) =
      2 * (N * log 5 + log (20 * m / δ) + 1) := by field_simp
  linarith

/-- Shell counting: if the points of `F` have norm at least 1 and at most `(2t+1)^N` of them have
norm at most `t`, then the Gaussian tail sum is at most `exp (-L)`. -/
theorem tail_sum_le {W : Type*} (nrm : W → ℝ) (N : ℕ) {P L : ℝ} (hL : 0 ≤ L)
    (hP : 2 * (N * log 5 + L + 1) ≤ P) (F : Finset W) (hF : ∀ w ∈ F, 1 ≤ nrm w)
    (hcount : ∀ t : ℝ, 0 ≤ t → ((F.filter (fun w => nrm w ≤ t)).card : ℝ) ≤ (2 * t + 1) ^ N) :
    ∑ w ∈ F, exp (-(P * nrm w ^ 2)) ≤ exp (-L) := by
  classical
  have hP0 : 0 ≤ P := by
    have : 0 ≤ (N : ℝ) * log 5 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    linarith
  let j : W → ℕ := fun w => Nat.log 2 ⌊nrm w⌋₊
  have hfl : ∀ w ∈ F, ⌊nrm w⌋₊ ≠ 0 := fun w hw => by
    have := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ nrm w by simpa using hF w hw)
    omega
  have hj1 : ∀ w ∈ F, (2 : ℝ) ^ (j w) ≤ nrm w := fun w hw => by
    have h1 : 2 ^ (j w) ≤ ⌊nrm w⌋₊ := Nat.pow_log_le_self 2 (hfl w hw)
    have h2 : ((2 ^ (j w) : ℕ) : ℝ) ≤ (⌊nrm w⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊nrm w⌋₊ : ℝ) ≤ nrm w := Nat.floor_le (by linarith [hF w hw])
    simpa using h2.trans h3
  have hj2 : ∀ w ∈ F, nrm w < (2 : ℝ) ^ (j w + 1) := fun w hw => by
    have h1 : ⌊nrm w⌋₊ < 2 ^ (j w).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ((⌊nrm w⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (j w + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : nrm w < (⌊nrm w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast at h2
    linarith
  have hmaps : ∀ w ∈ F, j w ∈ Finset.range (F.sup j + 1) := fun w hw =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hw))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (smoothing_sum N hL hP (F.sup j + 1))
  have hsub : F.filter (fun w => j w = i) ⊆ F.filter (fun w => nrm w ≤ 2 ^ (i + 1)) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, by have := hj2 w hw.1; rw [hw.2] at this; exact this.le⟩
  have hcard : ((F.filter (fun w => j w = i)).card : ℝ) ≤ (5 * 2 ^ i) ^ N := by
    refine le_trans (by exact_mod_cast Finset.card_le_card hsub) ((hcount _ (by positivity)).trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    have := shell_count i
    exact_mod_cast this
  have hterm : ∀ w ∈ F.filter (fun w => j w = i), exp (-(P * nrm w ^ 2)) ≤ exp (-(P * 4 ^ i)) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    apply exp_le_exp.2
    have h1 : (2 : ℝ) ^ i ≤ nrm w := by have := hj1 w hw.1; rwa [hw.2] at this
    have h2 : (4 : ℝ) ^ i ≤ nrm w ^ 2 := by
      have : (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  calc ∑ w ∈ F.filter (fun w => j w = i), exp (-(P * nrm w ^ 2))
      ≤ ∑ w ∈ F.filter (fun w => j w = i), exp (-(P * 4 ^ i)) := Finset.sum_le_sum hterm
    _ = ((F.filter (fun w => j w = i)).card : ℝ) * exp (-(P * 4 ^ i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * 2 ^ i) ^ N * exp (-(P * 4 ^ i)) :=
        mul_le_mul_of_nonneg_right hcard (exp_pos _).le

/-- `m` independent samples, each within `ε_u/2` of uniform, are within `δ/40` of uniform. -/
theorem hybrid_sd_arith {m : ℕ} {δ : ℝ} (hm : 0 < m) :
    (m : ℝ) * (δ / (20 * m) / 2) = δ / 40 := by
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Sum of the hybrid gaps: a `δ`-distinguisher and `H(U)` within `δ/40` of uniform give
`Σ_i |v(S_{i-1}) - v(S_i)| ≥ 0.975 δ`. -/
theorem hybrid_sum_gap (v : ℕ → ℝ) (u δ : ℝ) (N : ℕ) (hd : δ ≤ |v 0 - u|)
    (hc : |v N - u| ≤ δ / 40) :
    0.975 * δ ≤ ∑ i ∈ Finset.range N, |v i - v (i + 1)| := by
  have h1 : 0.975 * δ ≤ |v 0 - v N| := by
    have := abs_sub_abs_le_abs_sub (v 0 - u) (v N - u)
    have e : (v 0 - u) - (v N - u) = v 0 - v N := by ring
    rw [e] at this
    norm_num; linarith
  have h2 : |v 0 - v N| ≤ ∑ i ∈ Finset.range N, |v i - v (i + 1)| := by
    rw [← Finset.sum_range_sub']
    exact Finset.abs_sum_le_sum_abs _ _
  linarith

/-- Some consecutive pair of hybrids has gap at least `0.975 δ / N`. -/
theorem hybrid_gap_step (v : ℕ → ℝ) (u δ : ℝ) {N : ℕ} (hN : 0 < N) (hd : δ ≤ |v 0 - u|)
    (hc : |v N - u| ≤ δ / 40) : ∃ i < N, 0.975 * δ / N ≤ |v i - v (i + 1)| := by
  have h1 : 0.975 * δ ≤ |v 0 - v N| := by
    have := abs_sub_abs_le_abs_sub (v 0 - u) (v N - u)
    have e : (v 0 - u) - (v N - u) = v 0 - v N := by ring
    rw [e] at this
    norm_num; linarith
  exact telescope v hN h1

/-- Choice of the hybrid: the index maximizing the estimated gap has true gap at least
`0.685 δ / N`. -/
theorem choice_of_hybrid (v vh : ℕ → ℝ) (u δ : ℝ) {N : ℕ} (hN : 0 < N) (hd : δ ≤ |v 0 - u|)
    (hc : |v N - u| ≤ δ / 40) (hest : ∀ i ≤ N, |vh i - v i| ≤ eta1 N δ) {i0 : ℕ} (hi0 : i0 < N)
    (hmax : ∀ i < N, |vh i - vh (i + 1)| ≤ |vh i0 - vh (i0 + 1)|) :
    0.685 * δ / N ≤ |v i0 - v (i0 + 1)| := by
  obtain ⟨istar, hstar, hgap⟩ := hybrid_gap_step v u δ hN hd hc
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key := select_gap (fun i => |v i - v (i + 1)|) (fun i => |vh i - vh (i + 1)|)
    (e := 2 * eta1 N δ) (c := 0.975 * δ / N) (N := N) (i0 := i0) (istar := istar)
    (fun i hi => by
      have h1 := hest i hi.le
      have h2 := hest (i + 1) hi
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      have : (vh i - vh (i + 1)) - (v i - v (i + 1)) = (vh i - v i) - (vh (i + 1) - v (i + 1)) := by
        ring
      rw [this]
      calc _ ≤ |vh i - v i| + |vh (i + 1) - v (i + 1)| := abs_sub _ _
        _ ≤ 2 * eta1 N δ := by linarith) hi0 hstar hmax hgap
  have := (gap_constants (δ := δ) hN').1
  unfold eta1 at key
  have e2 : 0.975 * δ / N - 2 * (2 * (δ / (16 * N) + δ / (100 * N))) = 0.685 * δ / N := by
    rw [← this]; ring
  linarith

/-- One residue: if the acceptance probabilities `pv g` equal `vS` for the true class and `vSj`
otherwise, and all estimates are within `η` with `4 η < γ ≤ |vS - vSj|`, then the declared class
(the `g` whose estimate is closer to that of `vS`) is exactly the true class. -/
theorem residue_class {G : Type*} [DecidableEq G] (gstar : G) {vS vSj vSh vSjh η γ : ℝ} (ph pv : G → ℝ)
    (hγ : γ ≤ |vS - vSj|) (h4 : 4 * η < γ) (h1 : |vSh - vS| ≤ η) (h2 : |vSjh - vSj| ≤ η)
    (hp : ∀ g, |ph g - pv g| ≤ η) (hpv : ∀ g, pv g = if g = gstar then vS else vSj) :
    ∀ g, |ph g - vSh| < |ph g - vSjh| ↔ g = gstar := by
  intro g
  have hd := decision (ph := ph g) (pv := pv g) hγ h4 h1 h2 (hp g)
  constructor
  · intro hlt
    by_contra hg
    have := hd.2 (by simp [hpv, hg])
    linarith
  · intro hg
    exact hd.1 (by simp [hpv, hg])

/-- Chinese remainder step: if the residues determine the secret (injectivity of the residue map,
`R^⋆/qR^⋆ ≅ ⊕_u R^⋆/q_u R^⋆`), a family of correctly declared residues determines the secret. -/
theorem crt_recover {S : Type*} {ι : Type*} {R : ι → Type*} (res : S → ∀ i, R i)
    (hinj : Function.Injective res) (s s' : S) (h : res s' = res s) : s' = s := hinj h

/-- Union bound: `N + 1 + N k q` events, each of probability at most `1/(8 N k q)`, all fail with
probability at most `1/4`, so the good event has probability at least `3/4`. -/
theorem union_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N k q : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = N + 1 + N * k * q) (Bad : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (Bad i)) (hb : ∀ i, μ.real (Bad i) ≤ 1 / (8 * N * k * q)) :
    3 / 4 ≤ μ.real (⋃ i, Bad i)ᶜ := by
  have hU : MeasurableSet (⋃ i, Bad i) := MeasurableSet.iUnion hm
  rw [measureReal_compl hU, probReal_univ]
  have h1 : μ.real (⋃ i, Bad i) ≤ ∑ i, μ.real (Bad i) := measureReal_iUnion_fintype_le (μ := μ) Bad
  have h2 : ∑ i : ι, μ.real (Bad i) ≤
      ((N + 1 + N * k * q : ℕ) : ℝ) * (1 / (8 * N * k * q)) := by
    calc _ ≤ ∑ _i : ι, 1 / (8 * (N : ℝ) * k * q) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have h3 := union_bound hN hk hq
  have h4 : ((N + 1 + N * k * q : ℕ) : ℝ) * (1 / (8 * N * k * q)) ≤ 1 / 4 := by
    rw [← div_eq_mul_one_div]; exact h3
  linarith

/-- Hoeffding for averages of `T` independent `[0,1]`-valued variables (two-sided), from the
sub-Gaussian Hoeffding inequality of Mathlib. -/
theorem hoeffding_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 0 < T) (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i ∈ Finset.range T, (X i ω - μ[X i])) / T|} ≤ 2 * exp (-2 * T * t ^ 2) := by
  set Y : ℕ → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂μ with hY
  have hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all _ (hb i))
  have hindY : iIndepFun Y μ :=
    hind.comp (fun i x => x - ∫ ω', X i ω' ∂μ) (fun i => measurable_id.sub_const _)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp; norm_num
  have hTt : 0 ≤ (T : ℝ) * t := by positivity
  have hpos := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindY (n := T) (fun i _ => hsub i) hTt
  have hneg := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (hindY.comp (fun _ x => -x) (fun _ => measurable_neg)) (n := T)
    (fun i _ => (hsub i).neg) hTt
  have hexp : exp (-((T : ℝ) * t) ^ 2 / (2 * T * (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ))) =
      exp (-2 * T * t ^ 2) := by
    rw [hc]; congr 1; field_simp; ring
  rw [hexp] at hpos hneg
  have hneg' : μ.real {ω | (T : ℝ) * t ≤ ∑ i ∈ Finset.range T, (-Y i ω)} ≤ exp (-2 * T * t ^ 2) :=
    hneg
  have hsubset : {ω | t ≤ |(∑ i ∈ Finset.range T, Y i ω) / T|} ⊆
      {ω | (T : ℝ) * t ≤ ∑ i ∈ Finset.range T, Y i ω} ∪
      {ω | (T : ℝ) * t ≤ ∑ i ∈ Finset.range T, (-Y i ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rw [abs_div, abs_of_pos hTpos, le_div_iff₀ hTpos] at hω
    rcases le_abs'.1 (by rw [mul_comm]; exact hω : (T : ℝ) * t ≤ |∑ i ∈ Finset.range T, Y i ω|) with h | h
    · right; simp only [Finset.sum_neg_distrib]; linarith
    · left; exact h
  calc μ.real {ω | t ≤ |(∑ i ∈ Finset.range T, (X i ω - μ[X i])) / T|}
      ≤ μ.real ({ω | (T : ℝ) * t ≤ ∑ i ∈ Finset.range T, Y i ω} ∪
      {ω | (T : ℝ) * t ≤ ∑ i ∈ Finset.range T, (-Y i ω)}) := measureReal_mono hsubset
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith [hpos, hneg'])

theorem T8_pos {N k q : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    0 < T8 N k q δ := by
  unfold T8
  apply Nat.ceil_pos.2
  have h1 : (1 : ℝ) < 16 * N * k * q := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ N * k := one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)
    have : (1 : ℝ) ≤ N * k * q := one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)
    nlinarith
  have := log_pos h1
  positivity

/-- Every estimate is within `η₁` of its target with probability at least `1 - 1/(8 N k q)`:
the average of `T` independent `[0,1]`-valued runs is within `δ/(16N)` of its mean (Hoeffding), and
the mean is within `δ/(100 N)` of the target (digit truncation). -/
theorem estimate_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N k q : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 1 ≤ q) (hδ : 0 < δ)
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun X μ) (target : ℝ)
    (htrunc : |(∑ i ∈ Finset.range (T8 N k q δ), ∫ ω, X i ω ∂μ) / (T8 N k q δ : ℝ) - target| ≤
      δ / (100 * N)) :
    μ.real {ω | eta1 N δ <
      |(∑ i ∈ Finset.range (T8 N k q δ), X i ω) / (T8 N k q δ : ℝ) - target|} ≤
      1 / (8 * N * k * q) := by
  have hT := T8_pos hN hk hq hδ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {ω | eta1 N δ <
      |(∑ i ∈ Finset.range (T8 N k q δ), X i ω) / (T8 N k q δ : ℝ) - target|} ⊆
      {ω | δ / (16 * N) ≤
        |(∑ i ∈ Finset.range (T8 N k q δ), (X i ω - ∫ ω', X i ω' ∂μ)) / (T8 N k q δ : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have e : (∑ i ∈ Finset.range (T8 N k q δ), (X i ω - ∫ ω', X i ω' ∂μ)) / (T8 N k q δ : ℝ) =
        (∑ i ∈ Finset.range (T8 N k q δ), X i ω) / (T8 N k q δ : ℝ) -
        (∑ i ∈ Finset.range (T8 N k q δ), ∫ ω', X i ω' ∂μ) / (T8 N k q δ : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div]
    rw [e]
    have h1 := abs_sub_le ((∑ i ∈ Finset.range (T8 N k q δ), X i ω) / (T8 N k q δ : ℝ))
      ((∑ i ∈ Finset.range (T8 N k q δ), ∫ ω', X i ω' ∂μ) / (T8 N k q δ : ℝ)) target
    unfold eta1 at hω
    linarith [abs_sub_comm ((∑ i ∈ Finset.range (T8 N k q δ), ∫ ω', X i ω' ∂μ) /
      (T8 N k q δ : ℝ)) target]
  refine (measureReal_mono hsub).trans ((hoeffding_avg hT X hm hb hind (by positivity)).trans ?_)
  have := hoeffding_T (N := (N : ℝ)) (k := k) (q := q) (δ := δ) (by exact_mod_cast hN)
    (by exact_mod_cast hk) (by exact_mod_cast hq) hδ
  unfold T8
  convert this using 3
  ring

/-- Digit truncation: the probability that the truncation to `p` digits differs is at most
`δ/(100 N)`. -/
theorem trunc_prob {m N A α δ : ℝ} (hm : 0 < m) (hN : 0 < N) (hA : 0 < A) (hα : 0 < α)
    (hδ : 0 < δ) (p : ℕ) :
    m * N * 2 ^ (p + 1) * A / 2 ^ (p + ⌈logb 2 (200 * m * N ^ 2 * A / (α * δ))⌉₊ + 1) * (2 / α) ≤
      δ / (100 * N) := trunc_bound hm hN hA hα hδ p

/-- Resources of the circuit `W`: `(N + 1 + N k q) T` runs of `D`, of which `N k q T` runs on `m`
fresh input samples, i.e. `M = m N k q T` input samples in total. -/
theorem lemma8_resources (m N k q : ℕ) (δ : ℝ) :
    (N * k * q * T8 N k q δ) * m = M8 m N k q δ ∧
      (N + 1 + N * k * q) * T8 N k q δ = (N + 1) * T8 N k q δ + N * k * q * T8 N k q δ := by
  unfold M8
  constructor <;> ring

/-! ## Lemma 8: the circuit `W` in an abstract probabilistic model -/

/-- Model of the circuit `W` of Lemma 8 (hybrids, choice of the hybrid, one residue per pair
`(u, l)`).  Data: `v i` is the acceptance probability of `D` on `H(S_i)` for `0 ≤ i ≤ N`, `u` that
on `m` uniform samples; `vh` are the estimates of the `v i`; `i0` is the index with the largest
estimated gap; `cls s u l` is the class of the `l`-th coordinate of the secret `s` modulo `q_u R^⋆`
(the map `cls` is injective by the Chinese remainder theorem); `ph u l g` is the estimate of the
acceptance probability of `D` on the instances built for the class `g`, and `pv u l g` its true value.
The two distributional claims of the step "One residue" (`D` sees `H(S)` for the class of `s_l` and
`H(S ∪ {j})` for every other class) are the field `hpv`; the statistical-distance bound of the
step "Hybrids" is the field `hclose`; every estimate fails with probability at most `1/(8 N k q)`
(fields `hbadV`, `hbadP`, supplied by `estimate_prob`). -/
structure Lemma8Model (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (N k q m : ℕ) (δ : ℝ)
    (S G : Type*) [Fintype G] [DecidableEq G] where
  v : ℕ → ℝ
  u : ℝ
  hdist : δ ≤ |v 0 - u|
  hclose : |v N - u| ≤ m * (δ / (20 * m) / 2)
  vh : Ω → ℕ → ℝ
  i0 : Ω → ℕ
  hi0 : ∀ ω, i0 ω < N ∧ ∀ i < N, |vh ω i - vh ω (i + 1)| ≤ |vh ω (i0 ω) - vh ω (i0 ω + 1)|
  secret : S
  cls : S → Fin N → Fin k → G
  cls_inj : Function.Injective cls
  hG : Fintype.card G = q
  ph : Ω → Fin N → Fin k → G → ℝ
  pv : Ω → Fin N → Fin k → G → ℝ
  hpv : ∀ ω a l g, pv ω a l g = if g = cls secret a l then v (i0 ω) else v (i0 ω + 1)
  out : Ω → S
  hout : ∀ ω s', (∀ a l g, |ph ω a l g - vh ω (i0 ω)| < |ph ω a l g - vh ω (i0 ω + 1)| ↔
    g = cls s' a l) → out ω = s'
  hbadV : ∀ i : Fin (N + 1), MeasurableSet {ω | eta1 N δ < |vh ω i - v i|} ∧
    μ.real {ω | eta1 N δ < |vh ω i - v i|} ≤ 1 / (8 * N * k * q)
  hbadP : ∀ (a : Fin N) (l : Fin k) (g : G),
    MeasurableSet {ω | eta1 N δ < |ph ω a l g - pv ω a l g|} ∧
    μ.real {ω | eta1 N δ < |ph ω a l g - pv ω a l g|} ≤ 1 / (8 * N * k * q)

/-- **Lemma 8, core** (all steps of the proof that are not about rings of integers): in the model
above, the circuit `W` outputs the secret with probability at least `3/4`. -/
theorem lemma8_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N k q m : ℕ} {δ : ℝ} {S G : Type*} [Fintype G] [DecidableEq G]
    (M : Lemma8Model Ω μ N k q m δ S G) (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q) (hm : 0 < m)
    (hδ : 0 < δ) : 3 / 4 ≤ μ.real {ω | M.out ω = M.secret} := by
  classical
  let ι := Fin (N + 1) ⊕ (Fin N × Fin k × G)
  let Bad : ι → Set Ω := Sum.elim (fun i => {ω | eta1 N δ < |M.vh ω i - M.v i|})
    (fun x => {ω | eta1 N δ < |M.ph ω x.1 x.2.1 x.2.2 - M.pv ω x.1 x.2.1 x.2.2|})
  have hcard : Fintype.card ι = N + 1 + N * k * q := by
    simp [ι, M.hG]; ring
  have h34 := union_prob μ hN hk hq hcard Bad
    (by rintro (i | x)
        · exact (M.hbadV i).1
        · exact (M.hbadP x.1 x.2.1 x.2.2).1)
    (by rintro (i | x)
        · exact (M.hbadV i).2
        · exact (M.hbadP x.1 x.2.1 x.2.2).2)
  refine h34.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
  have hV : ∀ i ≤ N, |M.vh ω i - M.v i| ≤ eta1 N δ := fun i hi => by
    have := hω (Sum.inl ⟨i, Nat.lt_succ_of_le hi⟩)
    simpa [Bad] using this
  have hP : ∀ a l g, |M.ph ω a l g - M.pv ω a l g| ≤ eta1 N δ := fun a l g => by
    have := hω (Sum.inr (a, l, g))
    simpa [Bad] using this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hclose : |M.v N - M.u| ≤ δ / 40 := by
    have := M.hclose; rwa [hybrid_sd_arith hm] at this
  obtain ⟨hi0lt, hmax⟩ := M.hi0 ω
  have hgap := choice_of_hybrid M.v (M.vh ω) M.u δ (by omega) M.hdist hclose hV hi0lt hmax
  have h4 : 4 * eta1 N δ < 0.685 * δ / N := decision_example hδ hN'
  have key := residue_class (G := G)
  have hcls : ∀ a l g, |M.ph ω a l g - M.vh ω (M.i0 ω)| < |M.ph ω a l g - M.vh ω (M.i0 ω + 1)| ↔
      g = M.cls M.secret a l := fun a l g =>
    residue_class (M.cls M.secret a l) (M.ph ω a l) (M.pv ω a l) hgap h4
      (hV _ hi0lt.le) (hV _ hi0lt) (hP a l) (fun g' => M.hpv ω a l g') g
  exact M.hout ω M.secret hcls

/-! ## Theorem 7 -/

/-- Abstract interface of the problems in Lemma 8 and Theorem 7 (conductor `c`, rank `d`, `k`, `q`,
`α`, `m`, `δ`): `Dist c k q α m δ` says that a `δ`-distinguisher for `MLWE^c_{k,m,q,α}` is given,
`Solv c k q α m δ` that a `δ`-solver for it is given, and `Out c d ε f` that the algorithm of
Theorem 5 outputs linearly independent vectors `v_i` with
`L' ⊆ span{v_i : ‖v_i‖ ≤ f η_ε(L')}` for every sublattice `L' ≠ 0`. -/
structure MlweInterface where
  Dist : ℕ → ℕ → ℕ → ℝ → ℕ → ℝ → Prop
  Solv : ℕ → ℕ → ℕ → ℝ → ℕ → ℝ → Prop
  Out : ℕ → ℕ → ℝ → ℝ → Prop

/-- The smoothing parameter `η_ε` decreases as `ε` grows, so the conclusion `Out` weakens when `ε`
decreases and the factor increases. (Classical: monotonicity of the smoothing parameter.) -/
def OutMono (I : MlweInterface) : Prop :=
  ∀ (c d : ℕ) (ε₁ ε₂ f₁ f₂ : ℝ), ε₁ ≤ ε₂ → f₁ ≤ f₂ → I.Out c d ε₂ f₁ → I.Out c d ε₁ f₂

/-- **Corollary 6** (spherical noise, conductor `c`), taken as a hypothesis (result of the module
`MlweC`): with the constant `C₆`, a `δ`-solver for `MLWE^c_{k,m,q,α}` gives the output with the
factor `(C₆ n κ/α)(m₁N)^{1/4} δ^{-1/2}`, `m₁ = m + ln(2/δ)`, `ε = (δ/(n m ln(2/α)))^{C₆}`,
`κ = (ln(1/ε) + ln ℓ)^{1/2}`, when `α q ≥ C₆ n^{1/2} κ (m₁N)^{1/4} δ^{-1/2}`. -/
def Cor6Spec (I : MlweInterface) (C₆ : ℝ) : Prop :=
  ∀ (c N d k m q : ℕ) (α δ ε κ ℓ : ℝ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m →
    2 ≤ q → 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
    ε = (δ / ((N * d : ℕ) * m * log (2 / α))) ^ C₆ → κ = sqrt (log (1 / ε) + log ℓ) →
    C₆ * sqrt (N * d : ℕ) * κ * ((m + log (2 / δ)) * N) ^ ((1 : ℝ) / 4) / sqrt δ ≤ α * q →
    I.Solv c k q α m δ →
    I.Out c d ε (C₆ * (N * d : ℕ) * κ / α * ((m + log (2 / δ)) * N) ^ ((1 : ℝ) / 4) / sqrt δ)

/-- **Lemma 8** (search from decision), as an input of Theorem 7: for a prime `q ≡ 1 mod c` and
`α² q² ≥ (2/π)(N ln 5 + ln(20 m/δ) + 1)`, a `δ`-distinguisher gives a `3/4`-solver for
`MLWE^c_{k,M,q,α}` with `M = m N k q T`. Its proof is modelled in `lemma8_core`, `tail_sum_le`,
`estimate_prob`; the ring-theoretic distribution identities of the step "One residue" are the field
`hpv` of `Lemma8Model`. -/
def Lemma8Stmt (I : MlweInterface) : Prop :=
  ∀ (c N k m q : ℕ) (α δ : ℝ), 3 ≤ c → N = Nat.totient c → q.Prime → q ≡ 1 [MOD c] → 1 ≤ k →
    1 ≤ m → 0 < α → α ≤ 1 → 0 < δ → δ ≤ 1 → Lemma8Cond N m q α δ →
    I.Dist c k q α m δ → I.Solv c k q α (M8 m N k q δ) (3 / 4)

theorem totient_ge_two {c : ℕ} (hc : 3 ≤ c) : 2 ≤ Nat.totient c := by
  have hev := Nat.totient_even (by omega : 2 < c)
  have hpos := Nat.totient_pos.2 (by omega : 0 < c)
  obtain ⟨r, hr⟩ := hev
  omega

/-- `ε = X^{-C}` is at most the `ε` of Corollary 6 for `δ = 3/4`, `X = n M ln(2/α) ≥ 4/3`. -/
theorem eps_compare {X C C₆ : ℝ} (hX : 4 / 3 ≤ X) (hC6 : 1 ≤ C₆) (hC : 2 * C₆ ≤ C) :
    X ^ (-C) ≤ ((3 / 4) / X) ^ C₆ := by
  have hX0 : 0 < X := by linarith
  have h1 : (3 / 4 : ℝ) / X = (4 / 3 * X)⁻¹ := by field_simp
  rw [h1, Real.inv_rpow (by positivity), Real.rpow_neg hX0.le]
  apply inv_anti₀ (by positivity)
  have h2 : 4 / 3 * X ≤ X ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  calc (4 / 3 * X) ^ C₆ ≤ (X ^ (2 : ℝ)) ^ C₆ := Real.rpow_le_rpow (by positivity) h2 (by linarith)
    _ = X ^ (2 * C₆) := by rw [← Real.rpow_mul hX0.le]
    _ ≤ X ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC

/-- Numerical facts of the proof of Theorem 7 (`κ² ≥ ln(1/ε) ≥ ln M ≥ ln(20m/δ)`, `N ≥ 2`, ...). -/
theorem thm7_numbers {C : ℝ} (hC : 2 ≤ C) {N d k m q : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hq : 2 ≤ q) {α δ ε κ ℓ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hℓ : 1 ≤ ℓ)
    (hε : ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C))
    (hκ : κ = sqrt (log (1 / ε) + log ℓ)) :
    (1 ≤ (M8 m N k q δ : ℝ)) ∧ 4 / 3 ≤ ((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α) ∧
      0 < ε ∧ 0 ≤ κ ∧ log (20 * m / δ) ≤ κ ^ 2 ∧ 1 ≤ log (20 * m / δ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ ((N * d : ℕ) : ℝ) := by
    have : 2 ≤ N * d := by nlinarith
    exact_mod_cast this
  have hL : (1 : ℝ) ≤ log (16 * N * k * q) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have : (32 : ℝ) ≤ 16 * N * k * q := by
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : (1 : ℝ) ≤ N * k := one_le_mul_of_one_le_of_one_le hN1 hk1
      have : (1 : ℝ) ≤ N * k * q := one_le_mul_of_one_le_of_one_le this hq1
      nlinarith
    linarith
  have hTge : 128 * (N : ℝ) ^ 2 / δ ^ 2 * log (16 * N * k * q) ≤ (T8 N k q δ : ℝ) :=
    Nat.le_ceil _
  have hTpos : (1 : ℝ) ≤ (T8 N k q δ : ℝ) := by
    have := T8_pos (N := N) (k := k) (q := q) (by omega) hk (by omega) hδ0
    exact_mod_cast this
  have hMeq : (M8 m N k q δ : ℝ) = m * N * k * q * (T8 N k q δ : ℝ) := by
    unfold M8; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (M8 m N k q δ : ℝ) := by
    rw [hMeq]
    have : (1 : ℝ) ≤ m * N * k * q := by
      have := one_le_mul_of_one_le_of_one_le hm1 hN1
      have := one_le_mul_of_one_le_of_one_le this hk1
      exact one_le_mul_of_one_le_of_one_le this hq1
    exact one_le_mul_of_one_le_of_one_le this hTpos
  have hMge : 20 * (m : ℝ) / δ ≤ (M8 m N k q δ : ℝ) := by
    rw [hMeq]; exact M_ge hm1 hN1 hk1 hq1 hδ0 hδ1 hL hTge
  have hX43 := eps_cond hn2 hM1 hα0 hα1
  have hlog2 : (1 / 2 : ℝ) ≤ log (2 / α) := by
    have h1 : log 2 ≤ log (2 / α) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; nlinarith)
    have := Real.log_two_gt_d9
    linarith
  have hXM : (M8 m N k q δ : ℝ) ≤ ((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α) := by
    have : (1 : ℝ) ≤ ((N * d : ℕ) : ℝ) * log (2 / α) := by nlinarith
    nlinarith
  have hX0 : 0 < ((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α) := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hlogε : log (1 / ε) = C * log (((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α)) := by
    rw [hε, one_div, Real.log_inv, Real.log_rpow hX0]; ring
  have hlogM : log (20 * m / δ) ≤ log ((M8 m N k q δ : ℝ)) :=
    Real.log_le_log (by positivity) hMge
  have hlogX : log (M8 m N k q δ : ℝ) ≤
      log (((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α)) :=
    Real.log_le_log (by linarith) hXM
  have hlogX0 : 0 ≤ log (((N * d : ℕ) : ℝ) * (M8 m N k q δ : ℕ) * log (2 / α)) :=
    Real.log_nonneg (by linarith)
  have hlogℓ : 0 ≤ log ℓ := Real.log_nonneg hℓ
  have hkap : 0 ≤ log (1 / ε) + log ℓ := by
    rw [hlogε]; positivity
  have hκ2 : κ ^ 2 = log (1 / ε) + log ℓ := by rw [hκ]; exact Real.sq_sqrt hkap
  refine ⟨hM1, hX43, hε0, by rw [hκ]; exact Real.sqrt_nonneg _, ?_,
    log_ratio_ge_one hm1 hδ0 hδ1⟩
  rw [hκ2, hlogε]
  nlinarith

theorem div_sqrt34 {X : ℝ} (hX : 0 ≤ X) : X / sqrt (3 / 4 : ℝ) ≤ 2 * X := by
  have h : (1 / 2 : ℝ) ≤ sqrt (3 / 4 : ℝ) := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hX (by linarith : 0 ≤ 2 * sqrt (3 / 4 : ℝ) - 1)]

set_option maxHeartbeats 1600000 in
/-- **Theorem 7** (approximate search SVP on module lattices reduces to decision Module-LWE), the
reduction part: from Lemma 8 and Corollary 6 (as hypotheses `hL8`, `hCor6`), a `δ`-distinguisher for
`MLWE^c_{k,m,q,α}` gives the output of Theorem 5 with the factor
`(C n κ/α)(M₁N)^{1/4}`, `M₁ = M + 1`, `M = m N k q T`, `ε = (n M ln(2/α))^{-C}`,
`κ = (ln(1/ε) + ln ℓ)^{1/2}`, under `α q ≥ C n^{1/2} κ (M₁N)^{1/4}`, and
`(M₁N)^{1/4} ≤ 4N (m k q ln(16Nkq))^{1/4} δ^{-1/2}`. -/
theorem theorem7 (I : MlweInterface) {C₆ C : ℝ} (hC6 : 1 ≤ C₆) (hC : 2 * C₆ ≤ C)
    (hCor6 : Cor6Spec I C₆) (hL8 : Lemma8Stmt I) (hmono : OutMono I)
    (c N d k m q : ℕ) (hc : 3 ≤ c) (hN : N = Nat.totient c) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hm : 1 ≤ m) (hq : q.Prime) (hqc : q ≡ 1 [MOD c]) (α δ ε κ ℓ : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : 1 ≤ ℓ)
    (hε : ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C))
    (hκ : κ = sqrt (log (1 / ε) + log ℓ))
    (hcond : C * sqrt (N * d : ℕ) * κ * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q)
    (hD : I.Dist c k q α m δ) :
    I.Out c d ε (C * (N * d : ℕ) * κ / α * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4)) ∧
      (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
        4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ := by
  have hN2 : 2 ≤ N := hN ▸ totient_ge_two hc
  have hk : 1 ≤ k := hd.trans hdk
  have hq2 : 2 ≤ q := hq.two_le
  have hC2 : 2 ≤ C := by linarith
  obtain ⟨hM1, hX43, hε0, hκ0, hκL, hL1⟩ :=
    thm7_numbers hC2 hN2 hd hk hm hq2 hα0 hα1 hδ0 hδ1 hℓ hε hκ
  set Mn : ℕ := M8 m N k q δ with hMn
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnN : (N : ℝ) ≤ ((N * d : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right N hd
  have hR1 : (1 : ℝ) ≤ (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) := by
    apply Real.one_le_rpow _ (by norm_num)
    nlinarith
  -- Lemma 8 hypothesis
  have hpos : 0 < α * q := by positivity
  have hsq : 2 * sqrt (N : ℝ) * κ ≤ α * q := by
    refine le_trans ?_ hcond
    have h1 : sqrt (N : ℝ) ≤ sqrt ((N * d : ℕ) : ℝ) := Real.sqrt_le_sqrt hnN
    have h2 := mul_le_mul h1 hR1 (by norm_num) (Real.sqrt_nonneg _)
    rw [mul_one] at h2
    have h4 : 2 * sqrt (N : ℝ) * κ ≤ 2 * (sqrt ((N * d : ℕ) : ℝ) *
        (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4)) * κ :=
      mul_le_mul_of_nonneg_right (by linarith) hκ0
    have h5 : 2 * (sqrt ((N * d : ℕ) : ℝ) * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4)) * κ ≤
        C * (sqrt ((N * d : ℕ) : ℝ) * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4)) * κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) hκ0
    calc 2 * sqrt (N : ℝ) * κ ≤ _ := h4
      _ ≤ _ := h5
      _ = _ := by ring
  have hcond8 : Lemma8Cond N m q α δ := by
    unfold Lemma8Cond
    have h1 := lemma8_cond hN1 hL1
    have h2 : (2 * sqrt (N : ℝ) * κ) ^ 2 ≤ (α * q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsq 2
    have h3 : (2 * sqrt (N : ℝ) * κ) ^ 2 = 4 * N * κ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have : 4 * (N : ℝ) * log (20 * m / δ) ≤ 4 * N * κ ^ 2 :=
      mul_le_mul_of_nonneg_left hκL (by positivity)
    nlinarith
  have hsolv := hL8 c N k m q α δ hc hN hq hqc hk hm hα0 hα1.le hδ0 hδ1 hcond8 hD
  -- Corollary 6 with M in place of m and 3/4 in place of δ
  set X : ℝ := ((N * d : ℕ) : ℝ) * (Mn : ℕ) * log (2 / α) with hX
  have hX0 : 0 < X := by linarith
  set ε6 : ℝ := ((3 / 4 : ℝ) / X) ^ C₆ with hε6
  set κ6 : ℝ := sqrt (log (1 / ε6) + log ℓ) with hκ6
  have hεle : ε ≤ ε6 := by rw [hε, hε6]; exact eps_compare hX43 hC6 hC
  have hε60 : 0 < ε6 := by rw [hε6]; positivity
  have hκ6le : κ6 ≤ κ := by
    rw [hκ6, hκ]
    apply Real.sqrt_le_sqrt
    have : log (1 / ε6) ≤ log (1 / ε) := by
      apply Real.log_le_log (by positivity)
      exact one_div_le_one_div_of_le hε0 hεle
    linarith
  have hκ60 : 0 ≤ κ6 := Real.sqrt_nonneg _
  have hm1le : (Mn : ℝ) + log (2 / (3 / 4 : ℝ)) ≤ (Mn : ℝ) + 1 := by
    have : (2 : ℝ) / (3 / 4) = 8 / 3 := by norm_num
    rw [this]; exact m1_le _
  have hlog0 : 0 ≤ log (2 / (3 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
  have hR6 : (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) ≤
      (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hm1le (by positivity))
      (by norm_num)
  have hR60 : 0 ≤ (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) := by positivity
  have hn0 : 0 ≤ sqrt (((N * d : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hC60 : 0 ≤ C₆ := by linarith
  have hcond6 : C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ6 *
      (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) / sqrt (3 / 4 : ℝ) ≤ α * q := by
    refine le_trans ?_ hcond
    have h1 : C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ6 *
        (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) ≤
        C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) := by
      gcongr
    have h2 : 0 ≤ C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ6 *
        (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) := by positivity
    have h3 : 0 ≤ sqrt (((N * d : ℕ) : ℝ)) * κ * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) := by
      positivity
    calc _ ≤ 2 * (C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ6 *
          (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4)) := div_sqrt34 h2
      _ ≤ 2 * (C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4)) := by
          linarith
      _ ≤ C * sqrt (((N * d : ℕ) : ℝ)) * κ * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) := by
          have := mul_le_mul_of_nonneg_right hC h3
          nlinarith
  have hout6 := hCor6 c N d k Mn q α (3 / 4) ε6 κ6 ℓ hc hN hd hdk (Nat.one_le_cast.1 hM1) hq2 hα0 hα1
    (by norm_num) (by norm_num) hℓ (by rw [hε6, hX]) (by rw [hκ6]) hcond6 hsolv
  refine ⟨?_, ?_⟩
  · refine hmono c d ε ε6 _ _ hεle ?_ hout6
    have hnR : 0 ≤ ((N * d : ℕ) : ℝ) := by positivity
    have hA : 0 ≤ C₆ * ((N * d : ℕ) : ℝ) * κ6 / α *
        (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4) := by positivity
    calc _ ≤ 2 * (C₆ * ((N * d : ℕ) : ℝ) * κ6 / α *
          (((Mn : ℝ) + log (2 / (3 / 4 : ℝ))) * N) ^ ((1 : ℝ) / 4)) := div_sqrt34 hA
      _ ≤ 2 * (C₆ * ((N * d : ℕ) : ℝ) * κ / α * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4)) := by
          have : C₆ * ((N * d : ℕ) : ℝ) * κ6 / α ≤ C₆ * ((N * d : ℕ) : ℝ) * κ / α := by
            apply div_le_div_of_nonneg_right _ hα0.le
            exact mul_le_mul_of_nonneg_left hκ6le (by positivity)
          have h2 := mul_le_mul this hR6 hR60 (by positivity)
          linarith
      _ ≤ C * ((N * d : ℕ) : ℝ) * κ / α * (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4) := by
          have h3 : 2 * (C₆ * ((N * d : ℕ) : ℝ) * κ / α) ≤ C * ((N * d : ℕ) : ℝ) * κ / α := by
            have : 2 * (C₆ * ((N * d : ℕ) : ℝ) * κ) ≤ C * ((N * d : ℕ) : ℝ) * κ := by
              have h := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ ((N * d : ℕ) : ℝ) * κ)
              calc 2 * (C₆ * ((N * d : ℕ) : ℝ) * κ) = 2 * C₆ * (((N * d : ℕ) : ℝ) * κ) := by ring
                _ ≤ C * (((N * d : ℕ) : ℝ) * κ) := h
                _ = C * ((N * d : ℕ) : ℝ) * κ := by ring
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right this hα0.le
          have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤
            (((Mn : ℝ) + 1) * N) ^ ((1 : ℝ) / 4))
          linarith
  · have hT0 : (0 : ℝ) ≤ (T8 N k q δ : ℝ) := Nat.cast_nonneg _
    have hL : (1 : ℝ) ≤ log (16 * N * k * q) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h1 := Real.exp_one_lt_d9
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have : (1 : ℝ) ≤ N * k := one_le_mul_of_one_le_of_one_le hN1 hk1
      have : (1 : ℝ) ≤ N * k * q := one_le_mul_of_one_le_of_one_le this hq1
      nlinarith
    have hTle : (T8 N k q δ : ℝ) ≤ 128 * (N : ℝ) ^ 2 / δ ^ 2 * log (16 * N * k * q) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith))).le
    have := M_bound_root hm1 hN1 hk1 hq1 hδ0 hδ1 hL hT0 hTle
    have e : ((Mn : ℝ) + 1) * N = (m * N * k * q * (T8 N k q δ : ℝ) + 1) * N := by
      rw [hMn]; unfold M8; push_cast; ring
    rw [e]; exact this

/-! ## Non-vacuity -/

theorem exp_pow_le (n : ℕ) : (2.7 : ℝ) ^ n ≤ exp n := by
  have h : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  calc (2.7 : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp n := by rw [← Real.exp_nat_mul]; simp

theorem log_le_nat {x : ℝ} (n : ℕ) (hx0 : 0 < x) (hx : x ≤ 2.7 ^ n) : log x ≤ n :=
  (Real.log_le_iff_le_exp hx0).2 (hx.trans (exp_pow_le n))

/-- **Non-vacuity of Theorem 7**: the numerical hypotheses hold together (`c = 3`, `N = 2`,
`d = k = m = 1`, `q = 100003`, `α = 1/2`, `δ = 1`, `ℓ = 1`, `C = 2`, `C₆ = 1`). -/
theorem theorem7_hyps_satisfiable :
    ∃ (c N d k m q : ℕ) (α δ ε κ ℓ C C₆ : ℝ), 3 ≤ c ∧ N = Nat.totient c ∧ 1 ≤ d ∧ d ≤ k ∧
      1 ≤ m ∧ q.Prime ∧ q ≡ 1 [MOD c] ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ ℓ ∧ 1 ≤ C₆ ∧
      2 * C₆ ≤ C ∧ ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) ∧
      κ = sqrt (log (1 / ε) + log ℓ) ∧
      C * sqrt (N * d : ℕ) * κ * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q := by
  set Mn : ℕ := M8 1 2 1 100003 1 with hMn
  set X : ℝ := ((2 * 1 : ℕ) : ℝ) * (Mn : ℝ) * log (2 / (1 / 2 : ℝ)) with hX
  set ε : ℝ := X ^ (-(2 : ℝ)) with hε
  set κ : ℝ := sqrt (log (1 / ε) + log 1) with hκ
  have hlogT : log (3200096 : ℝ) ≤ 20 := by
    have := log_le_nat 20 (x := 3200096) (by norm_num) (by norm_num)
    simpa using this
  have hT : T8 2 1 100003 (1 : ℝ) ≤ 10240 := by
    unfold T8
    apply Nat.ceil_le.2
    push_cast
    have e : (16 * 2 * 1 * 100003 : ℝ) = 3200096 := by norm_num
    rw [e]
    nlinarith [hlogT]
  have hMnle : Mn ≤ 2048061440 := by
    have : Mn = 200006 * T8 2 1 100003 1 := by rw [hMn]; unfold M8; ring
    rw [this]; omega
  have hMnR : (Mn : ℝ) ≤ 2048061440 := by exact_mod_cast hMnle
  have hMn1 : (1 : ℝ) ≤ Mn := by
    have : 0 < Mn := by
      have h := T8_pos (N := 2) (k := 1) (q := 100003) (by norm_num) le_rfl (by norm_num)
        (δ := 1) (by norm_num)
      have : Mn = 200006 * T8 2 1 100003 1 := by rw [hMn]; unfold M8; ring
      rw [this]; omega
    exact_mod_cast this
  have hlog4 : log (2 / (1 / 2 : ℝ)) ≤ 3 := by
    have : (2 : ℝ) / (1 / 2) = 4 := by norm_num
    rw [this]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hlog4' : 0 < log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have hX0 : 0 < X := by rw [hX]; push_cast; positivity
  have hXle : X ≤ 2.7 ^ 24 := by
    rw [hX]; push_cast
    have h1 : (2 : ℝ) * Mn * log (2 / (1 / 2)) ≤ 2 * 2048061440 * 3 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hMnR (by norm_num : (0:ℝ) ≤ 2)) hlog4
        hlog4'.le (by norm_num)
      linarith
    refine h1.trans ?_; norm_num
  have hlogX : log X ≤ 24 := by exact_mod_cast log_le_nat 24 hX0 hXle
  have hlogε : log (1 / ε) = 2 * log X := by
    rw [hε, one_div, Real.log_inv, Real.log_rpow hX0]; ring
  have hκle : κ ≤ 7 := by
    rw [hκ, Real.sqrt_le_left (by norm_num)]
    rw [hlogε, Real.log_one]; nlinarith
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hR : (((Mn : ℝ) + 1) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤ 300 := by
    have h1 : (((Mn : ℝ) + 1) * ((2 : ℕ) : ℝ)) ≤ (300 : ℝ) ^ 4 := by push_cast; nlinarith
    calc _ ≤ ((300 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 300 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs2 : sqrt (((2 * 1 : ℕ) : ℝ)) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; push_cast; norm_num
  refine ⟨3, 2, 1, 1, 1, 100003, 1 / 2, 1, ε, κ, 1, 2, 1, by norm_num, ?_, le_rfl, le_rfl,
    le_rfl, by norm_num, ?_, by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, by norm_num,
    by norm_num, hε, hκ, ?_⟩
  · decide
  · decide
  · have hRR : 0 ≤ (((Mn : ℝ) + 1) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by norm_num : (0:ℝ) ≤ 2)) hκle
      hκ0 (by norm_num)) hR hRR (by positivity)
    calc _ ≤ 2 * (3 / 2) * 7 * 300 := this
      _ ≤ 1 / 2 * ((100003 : ℕ) : ℝ) := by norm_num

/-- **Non-vacuity of Lemma 8 (model)**: a concrete model with two distinct hybrid values,
`N = k = m = 1`, `q = 2`, `δ = 1`, over a one-point probability space. -/
theorem lemma8Model_nonempty :
    Nonempty (Lemma8Model Unit (Measure.dirac ()) 1 1 2 1 1 Unit (Fin 2)) := by
  have hη : 0 < eta1 1 (1 : ℝ) := by unfold eta1; norm_num
  refine ⟨{
    v := fun i => if i = 0 then 1 else 0
    u := 0
    hdist := by norm_num
    hclose := by norm_num
    vh := fun _ i => if i = 0 then 1 else 0
    i0 := fun _ => 0
    hi0 := fun _ => ⟨by norm_num, fun i hi => by
      have : i = 0 := by omega
      subst this; exact le_rfl⟩
    secret := ()
    cls := fun _ _ _ => 0
    cls_inj := fun _ _ _ => Subsingleton.elim _ _
    hG := by simp
    ph := fun _ _ _ g => if g = 0 then 1 else 0
    pv := fun _ _ _ g => if g = 0 then 1 else 0
    hpv := fun _ _ _ g => by simp
    out := fun _ => ()
    hout := fun _ s' _ => Subsingleton.elim _ _
    hbadV := fun i => by simp [hη.le.not_gt, not_lt.2 hη.le]
    hbadP := fun a l g => by simp [not_lt.2 hη.le] }⟩

/-- The interface hypotheses (`Cor6Spec`, `Lemma8Stmt`, `OutMono`) are satisfiable. -/
theorem interface_hyps_satisfiable (C₆ : ℝ) :
    ∃ I : MlweInterface, Cor6Spec I C₆ ∧ Lemma8Stmt I ∧ OutMono I :=
  ⟨⟨fun _ _ _ _ _ _ => True, fun _ _ _ _ _ _ => True, fun _ _ _ _ => True⟩,
    by unfold Cor6Spec; intros; exact trivial, by unfold Lemma8Stmt; intros; exact trivial,
    by unfold OutMono; intros; exact trivial⟩

/-- Non-vacuity of the shell-counting hypotheses of `tail_sum_le`: `F = {-1, 1} ⊂ ℤ` with the
absolute value and `N = 1`. -/
theorem tail_hyps_satisfiable :
    ∃ F : Finset ℤ, F.Nonempty ∧ (∀ w ∈ F, 1 ≤ |(w : ℝ)|) ∧
      ∀ t : ℝ, 0 ≤ t → ((F.filter (fun w : ℤ => |(w : ℝ)| ≤ t)).card : ℝ) ≤ (2 * t + 1) ^ 1 := by
  refine ⟨{-1, 1}, ⟨1, by simp⟩, fun w hw => ?_, fun t ht => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp
  · by_cases h1 : 1 ≤ t
    · have : ((({-1, 1} : Finset ℤ).filter (fun w : ℤ => |(w : ℝ)| ≤ t)).card : ℝ) ≤ 2 := by
        have := Finset.card_filter_le ({-1, 1} : Finset ℤ) (fun w : ℤ => |(w : ℝ)| ≤ t)
        have h2 : ({-1, 1} : Finset ℤ).card = 2 := by decide
        exact_mod_cast this.trans h2.le
      linarith
    · have : (({-1, 1} : Finset ℤ).filter (fun w : ℤ => |(w : ℝ)| ≤ t)) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp <;> linarith
      rw [this]; simp; linarith

end MlweD

#print axioms MlweD.lemma8_core
#print axioms MlweD.theorem7
#print axioms MlweD.tail_sum_le
#print axioms MlweD.estimate_prob
#print axioms MlweD.choice_of_hybrid
#print axioms MlweD.residue_class
#print axioms MlweD.union_prob
#print axioms MlweD.lemma8Model_nonempty
#print axioms MlweD.theorem7_hyps_satisfiable
#print axioms MlweD.interface_hyps_satisfiable
#print axioms MlweD.tail_hyps_satisfiable
