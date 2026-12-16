import Mathlib
import U01C4_Num
import U01C4_Choice
import U01C4_Multi
import U01C4_Upper
import U01C4_Mode
import U01C4_Lower
import U01C4_Entropy

/-!
# Claim C4: 3-set packing, base `2.804`

Setting: a `p`-packing of 3-sets in a universe of size `n`, parameters `p0 + p1 + p2 = p`
(`p_j` members meeting the random part in `j` points), `X = p1 + 2 p2`, `L = 3 p0 + 2 p1 + p2`,
and `n1` the size of the random part. `Pprob` is the exact probability that the packing is a
`(p0,p1,p2)`-packing, `Lexp` the exponent of the run cost.

* (upper) for every `p ≥ 1`, `n ≥ 3 p` there are admissible parameters with
  `2^L / sqrt P ≤ sqrt ((3p+1)(p+1)(p+2)/2) * (8 sqrt Phistar)^p`, and `8 sqrt Phistar < 2.804`;
* (lower) every admissible parameter choice has `2^L / sqrt P ≥ (8 sqrt Phistar)^p / sqrt (3p+1)`;
* (optimum) the exponent function `G` on the simplex of fractions is minimal exactly at
  `β* = ((73 - 42 √3)/37, (60 √3 - 99)/37, (63 - 18 √3)/37)`, with minimum
  `ln (8 sqrt Phistar)`, and `β*_1 ≈ 0.1331`, `β*_2 ≈ 0.8601`.
-/

namespace U01C4

/-- The base `8 sqrt Phistar = 2.80384...`. -/
noncomputable def base : ℝ := 8 * √Phistar

theorem base_lt_2804 : base < 2.804 := U01C4.base_lt

theorem base_gt : (2.8038 : ℝ) < base := by
  have h := s3_bounds.2
  have hP : ((2.8038 : ℝ) / 8) ^ 2 < Phistar := by unfold Phistar; nlinarith
  have : (2.8038 : ℝ) / 8 < √Phistar := by
    apply Real.lt_sqrt_of_sq_lt; exact hP
  unfold base; linarith

theorem exp_Gstar : Real.exp Gstar = base := by
  unfold Gstar base
  have hpos : 0 < 64 * Phistar := by have := Phistar_pos; positivity
  have : (1 / 2 : ℝ) * Real.log (64 * Phistar) = Real.log (√(64 * Phistar)) := by
    rw [Real.log_sqrt hpos.le]; ring
  rw [this, Real.exp_log (Real.sqrt_pos.2 hpos)]
  rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem bstar1_approx : |bstar1 - 0.1331| < 0.00005 := by
  have h := s3_bounds
  unfold bstar1; rw [abs_lt]; constructor <;> nlinarith [h.1, h.2]

theorem bstar2_approx : |bstar2 - 0.8601| < 0.00005 := by
  have h := s3_bounds
  unfold bstar2; rw [abs_lt]; constructor <;> nlinarith [h.1, h.2]

/-- Claim C4 for 3-sets: the exponent base is `2.8038... < 2.804`, it is reached up to a
polynomial factor by admissible parameters, no admissible parameters do better than a
polynomial factor, and the optimal fractions are unique. -/
theorem claim_C4 :
    -- (upper)
    (∀ p n : ℕ, 1 ≤ p → 3 * p ≤ n →
      ∃ p0 p1 p2 n1 : ℕ, p0 + p1 + p2 = p ∧ p1 + 2 * p2 ≤ n1 ∧
        n1 - (p1 + 2 * p2) ≤ n - 3 * p ∧ 0 < Pprob n n1 p0 p1 p2 ∧
        (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) ≤
          √((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * base ^ p ∧
        base ^ p ≤ 2.804 ^ p) ∧
    -- (lower)
    (∀ p n p0 p1 p2 n1 : ℕ, 1 ≤ p → p0 + p1 + p2 = p → 3 * p ≤ n → p1 + 2 * p2 ≤ n1 →
      n1 - (p1 + 2 * p2) ≤ n - 3 * p →
        base ^ p / √(3 * p + 1) ≤ (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2)) ∧
    -- (optimum of the fractions)
    (∀ b0 b1 b2 : ℝ, 0 ≤ b0 → 0 ≤ b1 → 0 ≤ b2 → b0 + b1 + b2 = 1 →
      Real.exp (Gfun b0 b1 b2) ≥ base ∧
        (Real.exp (Gfun b0 b1 b2) = base → b0 = bstar0 ∧ b1 = bstar1 ∧ b2 = bstar2)) ∧
    Real.exp (Gfun bstar0 bstar1 bstar2) = base ∧
    base < 2.804 ∧ 2.8038 < base ∧
    |bstar1 - 0.1331| < 0.00005 ∧ |bstar2 - 0.8601| < 0.00005 := by
  refine ⟨?_, ?_, ?_, ?_, base_lt_2804, base_gt, bstar1_approx, bstar2_approx⟩
  · intro p n hp hn
    obtain ⟨p0, p1, p2, n1, h1, h2, h3, h4, h5⟩ := upper_bound hp hn (u := ustar) ustar_pos
    refine ⟨p0, p1, p2, n1, h1, h2, h3, h4, ?_, ?_⟩
    · rw [Phistar_eq] at h5; exact h5
    · exact pow_le_pow_left₀ (show (0 : ℝ) ≤ 8 * √Phistar from by positivity) base_lt_2804.le p
  · intro p n p0 p1 p2 n1 hp hs hn h1 h2
    exact lower_bound hp hs hn h1 h2
  · intro b0 b1 b2 h0 h1 h2 hs
    obtain ⟨hge, heq⟩ := G_ge h0 h1 h2 hs
    refine ⟨?_, ?_⟩
    · rw [← exp_Gstar]; exact Real.exp_le_exp.2 hge
    · intro h
      apply heq
      rw [← exp_Gstar] at h
      exact Real.exp_injective h
  · rw [G_bstar, exp_Gstar]

/-! ### Non-vacuity -/

/-- A concrete instance: one triple, universe of size 3, `(p0,p1,p2) = (0,0,1)`, `n1 = 2`. -/
theorem instance_P : Pprob 3 2 0 0 1 = 1 := by
  norm_num [Pprob, mult, Nat.choose]

theorem instance_value : (2 : ℝ) ^ (Lexp 0 0 1) / √(Pprob 3 2 0 0 1) = 2 := by
  rw [instance_P]; norm_num [Lexp]

/-- The hypotheses of the lower bound hold at the instance, and the bound is non-trivial. -/
theorem instance_lower :
    base ^ 1 / √(3 * (1 : ℕ) + 1) ≤ (2 : ℝ) ^ (Lexp 0 0 1) / √(Pprob 3 2 0 0 1) :=
  lower_bound (p := 1) (n := 3) (p0 := 0) (p1 := 0) (p2 := 1) (n1 := 2) le_rfl rfl
    (by norm_num) (by norm_num) (by norm_num) |>.trans' (by
      have : √((3 : ℝ) * (1 : ℕ) + 1) = 2 := by
        rw [show ((3 : ℝ) * (1 : ℕ) + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      unfold base; rw [this])

/-- Dropping the hypothesis `n1 - X ≤ n - 3p` the lower bound fails: the probability is `0`. -/
theorem lower_fails_without_range :
    Pprob 3 3 0 0 1 = 0 ∧ ¬ (base ^ 1 / √(3 * (1 : ℕ) + 1) ≤
      (2 : ℝ) ^ (Lexp 0 0 1) / √(Pprob 3 3 0 0 1)) := by
  have hP : Pprob 3 3 0 0 1 = 0 := by norm_num [Pprob, mult, Nat.choose]
  refine ⟨hP, ?_⟩
  rw [hP]
  simp only [Real.sqrt_zero, div_zero, not_le]
  have hb : (0 : ℝ) < base := mul_pos (by norm_num) (Real.sqrt_pos.2 Phistar_pos)
  exact div_pos (by simpa using hb) (Real.sqrt_pos.2 (by norm_num))

/-- The upper bound needs `u > 0`: for `u = -1` the right side is `0` (for `p ≥ 1`). -/
theorem upper_fails_without_pos (p0 p1 p2 n n1 : ℕ) (hp : 1 ≤ p0 + p1 + p2)
    (h : 0 < Pprob n n1 p0 p1 p2) :
    ¬ ((2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) ≤
      √((3 * (p0 + p1 + p2 : ℕ) + 1) * ((((p0 + p1 + p2 : ℕ) + 1) * ((p0 + p1 + p2 : ℕ) + 2) : ℝ) / 2)) *
        (8 * √(Phi (-1))) ^ (p0 + p1 + p2)) := by
  have hphi : Phi (-1) = 0 := by unfold Phi; norm_num
  rw [hphi]
  intro hle
  have hpos : 0 < (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) := by
    have := Real.sqrt_pos.2 h; positivity
  simp [Real.sqrt_zero, zero_pow (by omega : p0 + p1 + p2 ≠ 0)] at hle
  linarith

/-- The optimum statement is non-vacuous: the minimizer satisfies the hypotheses, and the
boundary point `(1,0,0)` has a strictly larger exponent. -/
theorem optimum_instance :
    0 ≤ bstar0 ∧ 0 ≤ bstar1 ∧ 0 ≤ bstar2 ∧ bstar0 + bstar1 + bstar2 = 1 ∧
      Gfun bstar0 bstar1 bstar2 = Gstar ∧ Gstar < Gfun 1 0 0 := by
  have hp := bstar_pos
  refine ⟨hp.1.le, hp.2.1.le, hp.2.2.le, bstar_sum, G_bstar, ?_⟩
  have hG : Gfun 1 0 0 = 3 * Real.log 2 := by
    unfold Gfun Hent hbin; simp
  rw [hG]
  unfold Gstar
  have hPhi1 : Phistar < 1 := by
    have := s3_bounds.1; unfold Phistar; nlinarith
  have : Real.log (64 * Phistar) < Real.log 64 :=
    Real.log_lt_log (by have := Phistar_pos; positivity) (by nlinarith)
  rw [log64] at this; linarith

end U01C4
