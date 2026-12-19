import U11N6_Trunc

/-!
# Truncation of the discrete Gaussian: main statements

From the Gaussian tail bound, the mass of `D_{L,σ}` outside the ball of radius `t √n σ` is at
most `B(t)^n`; conditioning on the ball moves the law by at most that much, and `N`
independent draws by at most `N` times that much.
-/

open MeasureTheory Real

namespace U11N6

open U11M3

lemma Bf_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Bf t := by
  unfold Bf
  positivity

lemma radius_nonneg {n : ℕ} {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) : 0 ≤ t * √(n : ℝ) * σ := by
  positivity

/-- The coset form of the tail bound at `c = 0` gives the probability form under `dgM`. -/
theorem tail_prob_of_mass (hT : Fact23bTail) {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 1 / √(2 * π) ≤ t) :
    dgM L σ 0 {x | t * √(n : ℝ) * σ ≤ ‖x‖} ≤ ENNReal.ofReal (Bf t ^ n) := by
  obtain ⟨h0, htop⟩ := dgRaw_univ_pos_ne_top hL hσ (0 : En n)
  have hm : MeasurableSet {x : En n | t * √(n : ℝ) * σ ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hU : dgRaw L σ 0 Set.univ = ∑' x : L, gw σ (x : En n) := by
    rw [dgRaw_univ]; simp
  have hA : dgRaw L σ 0 {x | t * √(n : ℝ) * σ ≤ ‖x‖} =
      ∑' x : L, (if t * √(n : ℝ) * σ ≤ ‖(x : En n) + 0‖ then gw σ ((x : En n) + 0) else 0) := by
    rw [dgRaw_apply L σ 0 hm]
    refine tsum_congr fun x => ?_
    by_cases h : t * √(n : ℝ) * σ ≤ ‖(x : En n) + 0‖
    · rw [if_pos h, Set.indicator_of_mem (show (x : En n) + 0 ∈ {x : En n | t * √(n : ℝ) * σ ≤ ‖x‖} from h)]
      simp
    · rw [if_neg h, Set.indicator_of_notMem (show (x : En n) + 0 ∉ {x : En n | t * √(n : ℝ) * σ ≤ ‖x‖} from h)]
      simp
  have h1 := hT L hL hσ ht (0 : En n)
  rw [← hA, ← hU] at h1
  rw [dgM_apply]
  calc (dgRaw L σ 0 Set.univ)⁻¹ * dgRaw L σ 0 {x | t * √(n : ℝ) * σ ≤ ‖x‖}
      ≤ (dgRaw L σ 0 Set.univ)⁻¹ * (ENNReal.ofReal (Bf t ^ n) * dgRaw L σ 0 Set.univ) :=
        mul_le_mul_right h1 _
    _ = ENNReal.ofReal (Bf t ^ n) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- The bucket outside the ball: mass of `D_{L,σ}` outside radius `t √n σ`. -/
theorem err_bucket (hT : Fact23bTail) {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L)
    {s t : ℝ} (hs : 0 < s) (ht : 1 / √(2 * π) ≤ t) :
    dgM L s 0 (Metric.closedBall 0 (t * √(n : ℝ) * s))ᶜ ≤ ENNReal.ofReal (Bf t ^ n) := by
  refine le_trans (measure_mono ?_) (tail_prob_of_mass hT hL hs ht)
  intro x hx
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact le_of_lt hx

/-- Distance bounds from a tail bound of the mass outside the ball. -/
theorem trunc_of_tail (hcond : I_sd_cond) (hpi : I_sd_pi) {n : ℕ} {L : Submodule ℤ (En n)}
    (hL : IsLat L) {σ ρ β : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (htail : dgM L σ 0 (Metric.closedBall 0 ρ)ᶜ ≤ ENNReal.ofReal β) :
    sdM (dgM L σ 0) (condLaw L σ ρ) ≤ β ∧
    ∀ N : ℕ, sdM (Measure.pi fun _ : Fin N => dgM L σ 0)
      (Measure.pi fun _ : Fin N => condLaw L σ ρ) ≤ N * β := by
  haveI := dgM_prob hL hσ (0 : En n)
  haveI := condLaw_prob hL hσ hρ
  have h1 : sdM (dgM L σ 0) (condLaw L σ ρ) ≤ β := by
    have := hcond (dgM L σ 0) (Metric.closedBall 0 ρ) Metric.isClosed_closedBall.measurableSet
      (dgM_ball_pos hL hσ hρ)
    refine le_trans this ?_
    exact ENNReal.toReal_le_of_le_ofReal hβ htail
  refine ⟨h1, fun N => ?_⟩
  refine le_trans (hpi (fun _ : Fin N => dgM L σ 0) (fun _ : Fin N => condLaw L σ ρ)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)

/-- The truncation statement of the interface, from the tail bound and the toolkit statements. -/
theorem trunc_spec (hcond : I_sd_cond) (hpi : I_sd_pi) : I_Trunc := by
  intro hT n L hL σ t hσ ht
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hρ := radius_nonneg (n := n) hσ ht0
  have hB := err_bucket hT hL hσ ht
  obtain ⟨h1, h2⟩ := trunc_of_tail hcond hpi hL hσ hρ (pow_nonneg (Bf_nonneg ht0) n) hB
  refine ⟨fun x hx => (mem_ballFin hL _).mp hx, condLaw_supp hL _ _, h1, h2, hB⟩

end U11N6
