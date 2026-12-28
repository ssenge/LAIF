import SynapseEnvelope.Main

/-!
# The memory of a synapse with a given number of states

* `snr_le_states`: `snr t ≤ √(2 log M (1 - exp (-t)) / t)` for every synapse with `M` states and every `t > 0`.
* `lifetime_le`: if `N` synapses with `M` states have a signal-to-noise ratio of at least `1` at time `t`, then
  `t ≤ 2 N log M`.

`nu k z` is the mean of the centred sign of the event of age `k` on the event that the state is `z`, and `chi k` is the
second moment of its conditional mean. `chi` decreases with the age (`chi_succ_le`), and the sum of `chi` over all ages is at
most `2 log M` (`sum_chi_le`), by an exponential moment bound for the signs.
-/

noncomputable section

namespace SynapseEnvelope

open Matrix Finset MeasureTheory ProbabilityTheory

/-- The exponential moment of a centred random sign. -/
theorem two_point {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ) :
    p * Real.exp (c * (2 * (1 - p))) + (1 - p) * Real.exp (-(c * (2 * p))) ≤ Real.exp (c ^ 2 / 2) := by
  have h1' : 0 ≤ 1 - p := sub_nonneg.2 h1
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.ofReal_add h0 h1']⟩
  have hI : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = p * f true + (1 - p) * f false := fun f => by
    rw [integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1', smul_eq_mul, smul_eq_mul]
  let X : Bool → ℝ := fun ω => if ω then 1 else -1
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := -1) (b := 1)
    (measurable_of_finite X).aemeasurable (ae_of_all _ fun ω => by cases ω <;> simp [X])).mgf_le c
  rw [mgf, hI, hI] at h
  have e1 : c * (X true - (p * X true + (1 - p) * X false)) = c * (2 * (1 - p)) := by
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
    ring
  have e2 : c * (X false - (p * X true + (1 - p) * X false)) = -(c * (2 * p)) := by
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hn : (((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 := by
    push_cast
    norm_num
  rw [e1, e2, hn, one_mul] at h
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Synapse

variable (s : Synapse ι)

theorem q_nonneg : 0 ≤ 1 - s.p := sub_nonneg.2 s.p_le_one

theorem P_nonneg (i j : ι) : 0 ≤ s.P i j := nonneg_of_mem_rowStochastic s.P_mem

theorem D_nonneg (i j : ι) : 0 ≤ s.D i j := nonneg_of_mem_rowStochastic s.D_mem

theorem T_nonneg (i j : ι) : 0 ≤ s.T i j := nonneg_of_mem_rowStochastic s.T_mem

theorem T_apply (i j : ι) : s.T i j = s.p * s.P i j + (1 - s.p) * s.D i j := by
  simp [T]

theorem sum_π_T (z : ι) : ∑ i, s.π i * s.T i z = s.π z := congrFun s.stationary z

/-- The mean of the centred sign of the event of age `k` on the event that the state is `z`. -/
def nu (k : ℕ) (z : ι) : ℝ := 2 * s.p * (1 - s.p) * (s.π ᵥ* ((s.P - s.D) * s.T ^ k)) z

theorem cov_eq (k : ℕ) : s.cov k = ∑ z, s.nu k z * s.w z := by
  rw [cov, val_apply, dotProduct_mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [nu]; ring

theorem nu_zero (z : ι) : s.nu 0 z = 2 * s.p * (1 - s.p) * ∑ i, s.π i * (s.P i z - s.D i z) := by
  simp [nu, vecMul, dotProduct]

theorem nu_succ (k : ℕ) (z : ι) : s.nu (k + 1) z = ∑ i, s.nu k i * s.T i z := by
  rw [nu, pow_succ, ← mul_assoc, ← vecMul_vecMul]
  change _ * ∑ i, _ * _ = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [nu]; ring

theorem abs_nu_le (k : ℕ) (z : ι) : |s.nu k z| ≤ 2 * s.π z := by
  induction k generalizing z with
  | zero =>
    have hp := s.p_nonneg
    have hq := s.q_nonneg
    have hP : 0 ≤ ∑ i, s.π i * s.P i z := Finset.sum_nonneg fun i _ => mul_nonneg (s.π_nonneg i) (s.P_nonneg i z)
    have hD : 0 ≤ ∑ i, s.π i * s.D i z := Finset.sum_nonneg fun i _ => mul_nonneg (s.π_nonneg i) (s.D_nonneg i z)
    have h1 : s.π z = s.p * ∑ i, s.π i * s.P i z + (1 - s.p) * ∑ i, s.π i * s.D i z := by
      rw [← s.sum_π_T z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [T_apply]; ring
    rw [nu_zero]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    have a1 := mul_nonneg hp hP
    have a2 := mul_nonneg hq hD
    have a3 := mul_le_mul_of_nonneg_right (sub_le_self 1 hp) a1
    have a4 := mul_le_mul_of_nonneg_right s.p_le_one a2
    have a5 := mul_nonneg hq a1
    have a6 := mul_nonneg hp a2
    rw [abs_le]
    constructor <;> nlinarith
  | succ k ih =>
    rw [nu_succ, ← s.sum_π_T z, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (s.T_nonneg i z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih i) (s.T_nonneg i z)

theorem nu_eq_zero (k : ℕ) {z : ι} (hz : s.π z = 0) : s.nu k z = 0 := by
  have := s.abs_nu_le k z
  rw [hz, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The second moment of the conditional mean of the centred sign of the event of age `k`, given the state. -/
def chi (k : ℕ) : ℝ := ∑ z, s.nu k z ^ 2 / s.π z

/-- What the state knows about an event decreases with its age. -/
theorem chi_succ_le (k : ℕ) : s.chi (k + 1) ≤ s.chi k := by
  have h1 : ∀ z, s.nu (k + 1) z ^ 2 / s.π z ≤ ∑ i, s.nu k i ^ 2 / s.π i * s.T i z := fun z => by
    have h0 : 0 ≤ ∑ i, s.nu k i ^ 2 / s.π i * s.T i z :=
      Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (s.π_nonneg i)) (s.T_nonneg i z)
    rcases (s.π_nonneg z).eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact h0
    · rw [div_le_iff₀ hz, nu_succ, ← s.sum_π_T z]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (s.π_nonneg i)) (s.T_nonneg i z))
        (fun i _ => mul_nonneg (s.π_nonneg i) (s.T_nonneg i z)) fun i _ => le_of_eq ?_
      rcases (s.π_nonneg i).eq_or_lt with hi | hi
      · rw [s.nu_eq_zero k hi.symm]
        simp
      · field_simp
  calc s.chi (k + 1) ≤ ∑ z, ∑ i, s.nu k i ^ 2 / s.π i * s.T i z := Finset.sum_le_sum fun z _ => h1 z
    _ = s.chi k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic s.T_mem, mul_one]

theorem chi_antitone : Antitone s.chi := antitone_nat_of_succ_le s.chi_succ_le

theorem sq_cov_le (k : ℕ) : s.cov k ^ 2 ≤ s.chi k := by
  have h1 : (∑ z, s.nu k z * s.w z) ^ 2 ≤ (∑ z, s.nu k z ^ 2 / s.π z) * ∑ z, s.π z * s.w z ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => div_nonneg (sq_nonneg _) (s.π_nonneg z))
      (fun z _ => mul_nonneg (s.π_nonneg z) (sq_nonneg _)) fun z _ => le_of_eq ?_
    rcases (s.π_nonneg z).eq_or_lt with hz | hz
    · rw [s.nu_eq_zero k hz.symm]
      simp
    · field_simp
  have h2 : ∑ z, s.π z * s.w z ^ 2 ≤ 1 := by
    rw [← s.π_sum]
    refine Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (s.π_nonneg z) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (s.abs_w_le z)
  rw [cov_eq]
  exact h1.trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (s.π_nonneg z)) h2)

/-- The mean of `exp (∑ k < n, c k * σ k)` on the event that the state is `z`, for the centred signs `σ k` of the last
`n` events. -/
def tilt : (ℕ → ℝ) → ℕ → ι → ℝ
  | _, 0 => s.π
  | c, n + 1 => fun z => ∑ i, tilt (fun k => c (k + 1)) n i *
      (s.p * Real.exp (c 0 * (2 * (1 - s.p))) * s.P i z + (1 - s.p) * Real.exp (-(c 0 * (2 * s.p))) * s.D i z)

theorem step_nonneg (a b : ℝ) (i z : ι) :
    0 ≤ s.p * Real.exp a * s.P i z + (1 - s.p) * Real.exp b * s.D i z :=
  add_nonneg (mul_nonneg (mul_nonneg s.p_nonneg (Real.exp_pos _).le) (s.P_nonneg i z))
    (mul_nonneg (mul_nonneg s.q_nonneg (Real.exp_pos _).le) (s.D_nonneg i z))

theorem tilt_nonneg (n : ℕ) (c : ℕ → ℝ) (z : ι) : 0 ≤ s.tilt c n z := by
  induction n generalizing c z with
  | zero => exact s.π_nonneg z
  | succ n ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (ih _ i) (s.step_nonneg _ _ i z)

theorem sum_tilt_le (n : ℕ) (c : ℕ → ℝ) : ∑ z, s.tilt c n z ≤ Real.exp ((∑ k ∈ range n, c k ^ 2) / 2) := by
  induction n generalizing c with
  | zero => simp [tilt, s.π_sum]
  | succ n ih =>
    have h1 : ∑ z, s.tilt c (n + 1) z = (∑ i, s.tilt (fun k => c (k + 1)) n i) *
        (s.p * Real.exp (c 0 * (2 * (1 - s.p))) + (1 - s.p) * Real.exp (-(c 0 * (2 * s.p)))) := by
      simp only [tilt]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_row_of_mem_rowStochastic s.P_mem, sum_row_of_mem_rowStochastic s.D_mem, mul_one, mul_one]
    rw [h1, Finset.sum_range_succ', add_div, Real.exp_add]
    exact mul_le_mul (ih _) (two_point s.p_nonneg s.p_le_one _)
      (add_nonneg (mul_nonneg s.p_nonneg (Real.exp_pos _).le) (mul_nonneg s.q_nonneg (Real.exp_pos _).le))
      (Real.exp_pos _).le

/-- A lower bound for `tilt`, by the tangent of the exponential function at `y`. -/
theorem le_tilt (n : ℕ) (c : ℕ → ℝ) (y : ℝ) (z : ι) :
    Real.exp y * ((1 - y) * s.π z + ∑ k ∈ range n, c k * s.nu k z) ≤ s.tilt c n z := by
  induction n generalizing c y z with
  | zero =>
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp y * (1 - y) ≤ 1 := by
      calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [tilt, Finset.sum_range_zero, add_zero]
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (s.π_nonneg z) h2
  | succ n ih =>
    set a := c 0 * (2 * (1 - s.p)) with ha
    set b := -(c 0 * (2 * s.p)) with hb
    set Y : ι → ℝ := fun i => ∑ k ∈ range n, c (k + 1) * s.nu k i with hY
    have h1 : ∀ i, Real.exp y * (((1 - y + a) * s.π i + Y i) * (s.p * s.P i z) +
        ((1 - y + b) * s.π i + Y i) * ((1 - s.p) * s.D i z)) ≤ s.tilt (fun k => c (k + 1)) n i *
          (s.p * Real.exp a * s.P i z + (1 - s.p) * Real.exp b * s.D i z) := fun i => by
      have e : ∀ x, Real.exp y * ((1 - y + x) * s.π i + Y i) ≤ s.tilt (fun k => c (k + 1)) n i * Real.exp x :=
        fun x => by
        have h2 := mul_le_mul_of_nonneg_right (ih (fun k => c (k + 1)) (y - x) i) (Real.exp_pos x).le
        have h3 : Real.exp y = Real.exp (y - x) * Real.exp x := by rw [← Real.exp_add, sub_add_cancel]
        rw [h3]
        refine le_trans (le_of_eq ?_) h2
        ring
      have h4 := mul_le_mul_of_nonneg_right (e a) (mul_nonneg s.p_nonneg (s.P_nonneg i z))
      have h5 := mul_le_mul_of_nonneg_right (e b) (mul_nonneg s.q_nonneg (s.D_nonneg i z))
      refine le_trans (le_of_eq ?_) ((add_le_add h4 h5).trans (le_of_eq ?_)) <;> ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h1 i)
    rw [← Finset.mul_sum]
    congr 1
    have h6 : ∑ k ∈ range (n + 1), c k * s.nu k z = ∑ i, Y i * s.T i z + c 0 * s.nu 0 z := by
      rw [Finset.sum_range_succ']
      congr 1
      simp only [hY, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [nu_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h6, nu_zero, ← s.sum_π_T z, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T_apply, ha, hb]
    ring

/-- For one state: the conditional means of the signs of the last `n` events. -/
theorem sum_sq_nu_le (n : ℕ) (z : ι) :
    ∑ k ∈ range n, s.nu k z ^ 2 / s.π z ≤ 2 * (s.π z * -Real.log (s.π z)) := by
  rcases (s.π_nonneg z).eq_or_lt with hz | hz
  · simp [← hz]
  set Y := ∑ k ∈ range n, (s.nu k z / s.π z) ^ 2 with hY
  have h1 := s.le_tilt n (fun k => s.nu k z / s.π z) Y z
  have h2 : ∑ k ∈ range n, s.nu k z / s.π z * s.nu k z = Y * s.π z := by
    rw [hY, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have h3 : s.tilt (fun k => s.nu k z / s.π z) n z ≤ Real.exp (Y / 2) :=
    (Finset.single_le_sum (fun i _ => s.tilt_nonneg n _ i) (mem_univ z)).trans (s.sum_tilt_le n _)
  have h4 : Real.exp Y * s.π z ≤ Real.exp (Y / 2) := by
    refine le_trans (le_of_eq ?_) (h1.trans h3)
    rw [h2]
    ring
  have h5 : Y + Real.log (s.π z) ≤ Y / 2 := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hz]
    exact h4
  have h6 : ∑ k ∈ range n, s.nu k z ^ 2 / s.π z = s.π z * Y := by
    rw [hY, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  rw [h6]
  nlinarith

include s in
theorem card_pos : 0 < (Fintype.card ι : ℝ) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := s.π_sum
    simp at this
  exact_mod_cast Fintype.card_pos

/-- The entropy of the state is at most the logarithm of the number of states. -/
theorem entropy_le : ∑ z, s.π z * -Real.log (s.π z) ≤ Real.log (Fintype.card ι) := by
  have hM := s.card_pos
  set M : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have h1 : ∀ z, s.π z * -Real.log (s.π z) ≤ s.π z * Real.log M + (1 / M - s.π z) := fun z => by
    rcases (s.π_nonneg z).eq_or_lt with hz | hz
    · rw [← hz]
      simp [hM.le]
    · have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (M * s.π z) by positivity)
      rw [one_div, Real.log_inv, Real.log_mul hM.ne' hz.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hz.le
      have h4 : s.π z * ((M * s.π z)⁻¹ - 1) = 1 / M - s.π z := by field_simp
      rw [h4] at h3
      linarith
  refine (Finset.sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, s.π_sum, Finset.sum_const, card_univ,
    nsmul_eq_mul]
  change 1 * Real.log M + (M * (1 / M) - 1) = Real.log M
  field_simp
  ring

/-- What the state knows about all events together. -/
theorem sum_chi_le (n : ℕ) : ∑ k ∈ range n, s.chi k ≤ 2 * Real.log (Fintype.card ι) := by
  simp only [chi]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun z _ => s.sum_sq_nu_le n z).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left s.entropy_le zero_le_two

/-- The covariance of the weight with the event of age `k`. -/
theorem sq_cov_le_log (k : ℕ) : s.cov k ^ 2 ≤ 2 * Real.log (Fintype.card ι) * (1 / (k + 1)) := by
  have h1 : ((k + 1 : ℕ) : ℝ) * s.chi k ≤ ∑ j ∈ range (k + 1), s.chi j := by
    rw [← nsmul_eq_mul, ← card_range (k + 1), ← Finset.sum_const, card_range]
    exact Finset.sum_le_sum fun j hj => s.chi_antitone (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h2 := h1.trans (s.sum_chi_le (k + 1))
  have h3 : (0 : ℝ) < k + 1 := by positivity
  rw [mul_one_div, le_div_iff₀ h3]
  push_cast at h2
  nlinarith [s.sq_cov_le k]

theorem hasSum_pois_div {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => pois t k * (1 / (k + 1))) ((1 - Real.exp (-t)) / t) := by
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_pois t)
  rw [Finset.sum_range_one, pois_zero] at h1
  refine (h1.div_const t).congr_fun fun k => ?_
  simp only [pois, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The bound for a given number of states.** -/
theorem snr_le_states {t : ℝ} (ht : 0 < t) :
    s.snr t ≤ √(2 * Real.log (Fintype.card ι) * ((1 - Real.exp (-t)) / t)) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h1 := ((hasSum_pois t).mul_right (s.snr t ^ 2)).add
    ((hasSum_pois_div ht).mul_left (2 * Real.log (Fintype.card ι)))
  have h2 := hasSum_le (fun k => ?_) ((s.hasSum_snr t).mul_left (2 * s.snr t)) h1
  · nlinarith
  · have h3 := mul_le_mul_of_nonneg_left
      (show 2 * s.snr t * s.cov k ≤ s.snr t ^ 2 + 2 * Real.log (Fintype.card ι) * (1 / (k + 1)) by
        nlinarith [s.sq_cov_le_log k, sq_nonneg (s.snr t - s.cov k)]) (pois_nonneg ht.le k)
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring

/-- **The lifetime of a memory** in `N` synapses, counted in mean intervals between events. -/
theorem lifetime_le {t N : ℝ} (ht : 0 < t) (hN : 0 ≤ N) (h : 1 ≤ √N * s.snr t) :
    t ≤ 2 * N * Real.log (Fintype.card ι) := by
  have h1 := h.trans (mul_le_mul_of_nonneg_left (s.snr_le_states ht) (Real.sqrt_nonneg N))
  rw [← Real.sqrt_mul hN, Real.one_le_sqrt] at h1
  have hL : 0 ≤ Real.log (Fintype.card ι) := by
    have := s.sum_chi_le 0
    simp only [Finset.sum_range_zero] at this
    linarith
  have h2 : (1 - Real.exp (-t)) / t ≤ 1 / t :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-t)]) ht.le
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hN)
  have h4 : N * (2 * Real.log (Fintype.card ι) * (1 / t)) = 2 * N * Real.log (Fintype.card ι) / t := by ring
  rw [h4, le_div_iff₀ ht, one_mul] at h3
  exact h3

end Synapse

end SynapseEnvelope
