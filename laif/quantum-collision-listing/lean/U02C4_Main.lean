import U02C4_Iface

/-!
# Expected cost of one search (`searchP`)

Establishes the expected cost of `CollListG.searchP D s I` under `ansG` and `gcost`:
* `embed_expCost` and `embed_lawOut`: embedding level programs preserves expected cost and output law.
* `searchLoop_lawOut_none` and `searchP_expCost_eq`: exact decomposition of `searchP` into the
  level loop and the certification branch.
* `searchP_expCost` (realizing `I_Search`): upper bound from `I_Level`, combining `search_expCost`
  for the levels with the exponential decay `(2/3)^(2 (I + 1 - searchThreshold f D s))` on the
  certification branch.
* `searchP_findRate` and `searchP_total_findRate`: `findRate` bounds via Lemma 2 and
  `find_rate_bound`.
* `searchP_costLE` and `searchP_expCost_worst`: deterministic worst-case bound under `gcost` for
  arbitrary answer laws (used on the failure branch and empty searches).
* Concrete deterministic and probabilistic non-vacuity instances, and failing cases when `I_Level`
  or `markedFrac ≤ 1/2` is dropped.
-/

namespace U02C4

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

section Core

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Embedding a level program into `GProg` preserves expected cost under `ansG` and `gcost`. -/
theorem embed_expCost {γ : Type} (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (p : Prog (LQ α) (LR α) γ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (embed p : GProg α β γ) =
      expCost aL (levelCost P.κ) p := by
  induction p with
  | pure a => simp [embed, expCost_pure]
  | query q k ih =>
    rw [embed, expCost_query, expCost_query]
    exact tsum_congr fun (r : Option (Finset α)) => by
      change aL q r * ((levelCost P.κ q : ℝ≥0∞) +
        expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (embed (k r))) =
        aL q r * ((levelCost P.κ q : ℝ≥0∞) + expCost aL (levelCost P.κ) (k r))
      rw [ih r]

/-- Embedding a level program into `GProg` preserves its output law under `ansG`. -/
theorem embed_lawOut {γ : Type} (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (rr : ℕ → ℕ) (mT mC : ℕ)
    (p : Prog (LQ α) (LR α) γ) :
    lawOut (ansG f aL aG rr mT mC) (embed p : GProg α β γ) = lawOut aL p := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    simp only [embed, lawOut, ansG]
    congr 1
    funext r
    exact ih r

omit [DecidableEq α] in
/-- Exact probability that `searchLoop D s i fuel` returns `none`: the product of the squared
`none`-masses over the `fuel` levels `i, i + 1, ..., i + fuel - 1`. -/
theorem searchLoop_lawOut_none (aL : LQ α → PMF (Option (Finset α)))
    (D : Finset α) (s : ℕ) :
    ∀ (fuel i : ℕ),
      lawOut aL (searchLoop D s i fuel) none =
        ∏ j ∈ Finset.range fuel, (aL ⟨D, s, i + j⟩ none) ^ 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i
    simp [searchLoop, lawOut]
  | succ fuel ih =>
    intro i
    rw [searchLoop, lawOut_query, PMF.bind_apply, tsum_eq_single none]
    · simp only
      rw [lawOut_query, PMF.bind_apply, tsum_eq_single none]
      · simp only [ih (i + 1), Finset.prod_range_succ', add_zero]
        have hprod : ∏ j ∈ Finset.range fuel, (aL ⟨D, s, i + (j + 1)⟩ none) ^ 2 =
            ∏ j ∈ Finset.range fuel, (aL ⟨D, s, i + 1 + j⟩ none) ^ 2 :=
          Finset.prod_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
        rw [hprod]
        ring
      · intro r2 hr2
        cases r2 with
        | none => exact absurd rfl hr2
        | some X => simp [lawOut_pure]
    · intro r1 hr1
      cases r1 with
      | none => exact absurd rfl hr1
      | some X => simp [lawOut_pure]

/-- Exact decomposition of the expected cost of `searchP D s I` into the expected cost of the
level loop `searchLoop D s 1 I` and the certification branch cost weighted by the probability
that all `I` levels return `none`. -/
theorem searchP_expCost_eq (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (D : Finset α) (s I : ℕ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) =
      expCost aL (levelCost P.κ) (searchLoop D s 1 I) +
        lawOut aL (searchLoop D s 1 I) none * ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) := by
  unfold searchP
  rw [expCost_bind, embed_expCost, embed_lawOut]
  congr 1
  rw [tsum_eq_single none]
  · simp only
    congr 1
    rw [expCost_query]
    change ∑' r : Option (Finset α),
        certLaw (aL ⟨D, s, I⟩) mC r *
          (((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) +
            expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (Prog.pure r)) =
      ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞)
    simp_rw [expCost_pure, add_zero]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some X => simp [expCost_pure]

theorem natSqrt_le_realSqrt (s : ℕ) : (Nat.sqrt s : ℝ) ≤ Real.sqrt s := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' s

open Classical in
theorem searchThreshold_spec {f : α → β} {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) :
    (1 / 2 : ℝ) ^ (searchThreshold f D s) <
      Real.arcsin (Real.sqrt (markedFrac f D s)) / 4 := by
  unfold searchThreshold
  simp only [hε0, ↓reduceDIte]
  exact Nat.find_spec
    (p := fun i => (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4)
    (exists_pow_lt_of_lt_one
      (div_pos (Real.arcsin_pos.2 (Real.sqrt_pos.2 hε0)) (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 / 2 : ℝ) < 1))

theorem searchThreshold_le_of_lt {f : α → β} {D : Finset α} {s i : ℕ}
    (hε0 : 0 < markedFrac f D s)
    (hi : (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4) :
    searchThreshold f D s ≤ i := by
  unfold searchThreshold
  simp only [hε0, ↓reduceDIte]
  exact Nat.find_min' _ hi

theorem searchThreshold_min {f : α → β} {D : Finset α} {s m : ℕ}
    (hε0 : 0 < markedFrac f D s) (hm : m < searchThreshold f D s) :
    Real.arcsin (Real.sqrt (markedFrac f D s)) / 4 ≤ (1 / 2 : ℝ) ^ m := by
  unfold searchThreshold at hm
  simp only [hε0, ↓reduceDIte] at hm
  exact le_of_not_gt (Nat.find_min _ hm)

/-- When `0 < ε ≤ 1/2`, `arcsin(√ε) ≤ π/4 ≤ 1`, so `arcsin(√ε)/4 ≤ 1/4 = 2^{-2}` and
the threshold level satisfies `3 ≤ searchThreshold f D s`. -/
theorem searchThreshold_ge_three {f : α → β} {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) :
    3 ≤ searchThreshold f D s := by
  have hsq : Real.sqrt (markedFrac f D s) ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hθ : Real.arcsin (Real.sqrt (markedFrac f D s)) ≤ 1 := by
    have h1 := Real.arcsin_le_arcsin hsq
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    linarith [Real.pi_le_four]
  have hspec := searchThreshold_spec hε0
  by_contra hlt
  have hle2 : searchThreshold f D s ≤ 2 := by omega
  have h2 : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ (searchThreshold f D s) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hle2
  have hq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  linarith

/-- Upper bound `2^{i₁} ≤ 8 / √ε` on the threshold level `i₁ = searchThreshold f D s`. -/
theorem searchThreshold_pow_le {f : α → β} {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) :
    (2 : ℝ) ^ (searchThreshold f D s) ≤ 8 / Real.sqrt (markedFrac f D s) := by
  set ε := markedFrac f D s
  set θ := Real.arcsin (Real.sqrt ε)
  set i₁ := searchThreshold f D s
  have hge3 : 3 ≤ i₁ := searchThreshold_ge_three hε0 hε1
  have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hsq1 : Real.sqrt ε ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hθpos : 0 < θ := Real.arcsin_pos.2 hsq0
  have hθge : Real.sqrt ε ≤ θ := by
    have hsin := Real.sin_le hθpos.le
    rwa [Real.sin_arcsin (by linarith) hsq1] at hsin
  have hmin : θ / 4 ≤ (1 / 2 : ℝ) ^ (i₁ - 1) :=
    searchThreshold_min hε0 (by omega : i₁ - 1 < i₁)
  have h2pow : (2 : ℝ) ^ i₁ = 2 * (2 : ℝ) ^ (i₁ - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : (1 / 2 : ℝ) ^ (i₁ - 1) = 1 / (2 : ℝ) ^ (i₁ - 1) := by rw [one_div_pow]
  rw [h1, le_div_iff₀ (by positivity)] at hmin
  have h8θ : (2 : ℝ) ^ i₁ ≤ 8 / θ := by
    rw [h2pow, le_div_iff₀ hθpos]
    nlinarith
  exact h8θ.trans (div_le_div_of_nonneg_left (by norm_num) hsq0 hθge)

/-- Under `PhaseSearchSpec`, the probability that all `I` levels of `searchLoop D s 1 I` return
`none` is at most `(2/3)^(2 (I + 1 - i₁))`, where `i₁ = searchThreshold f D s`. -/
theorem searchLoop_lawOut_none_le {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    (hph : PhaseSearchSpec f aL) {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) (I : ℕ) :
    lawOut aL (searchLoop D s 1 I) none ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s))) := by
  rw [searchLoop_lawOut_none]
  set i₁ := searchThreshold f D s
  have hi1 : 3 ≤ i₁ := searchThreshold_ge_three hε0 hε1
  have hlate : ∀ k, i₁ ≤ k → aL ⟨D, s, k⟩ none ≤ 2 / 3 := by
    intro k hk
    refine hph D s k hε0 hε1 ?_
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt (searchThreshold_spec hε0)
  have h23 : (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  induction I with
  | zero =>
    have hsub : 0 + 1 - i₁ = 0 := by omega
    rw [Finset.prod_range_zero, hsub]
    simp
  | succ I ih =>
    rw [Finset.prod_range_succ]
    by_cases hlt : I + 1 < i₁
    · have hsub1 : I + 1 + 1 - i₁ = 0 := by omega
      have hsub0 : I + 1 - i₁ = 0 := by omega
      rw [hsub1]
      rw [hsub0] at ih
      calc (∏ j ∈ Finset.range I, (aL ⟨D, s, 1 + j⟩ none) ^ 2) * (aL ⟨D, s, 1 + I⟩ none) ^ 2
          ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * 0)) * (1 : ℝ≥0∞) ^ 2 := by
            gcongr
            exact PMF.coe_le_one _ _
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * 0)) := by simp
    · have hge : i₁ ≤ I + 1 := by omega
      have hsub : I + 1 + 1 - i₁ = (I + 1 - i₁) + 1 := by omega
      have hstep : aL ⟨D, s, 1 + I⟩ none ≤ ENNReal.ofReal (2 / 3 : ℝ) := by
        rw [← h23]
        exact hlate (1 + I) (by omega)
      calc (∏ j ∈ Finset.range I, (aL ⟨D, s, 1 + j⟩ none) ^ 2) * (aL ⟨D, s, 1 + I⟩ none) ^ 2
          ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * (I + 1 - i₁))) * (ENNReal.ofReal (2 / 3 : ℝ)) ^ 2 := by
            gcongr
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * (I + 1 - i₁)) * (2 / 3 : ℝ) ^ 2) := by
            rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * (I + 1 + 1 - i₁))) := by
            rw [hsub, ← pow_add, Nat.mul_succ]

/-- The exponential decay `(2/3)^(2 (I + 1 - i₁))` cancels the geometric growth `2^I` above the
threshold `i₁`, yielding `(2/3)^(2 (I + 1 - i₁)) * 2^I ≤ 8 / √ε` for all `I`. -/
theorem cert_decay_le {f : α → β} {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) (I : ℕ) :
    (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) * (2 : ℝ) ^ I ≤
      8 / Real.sqrt (markedFrac f D s) := by
  set i₁ := searchThreshold f D s
  have hpow := searchThreshold_pow_le hε0 hε1
  by_cases hlt : I < i₁
  · have hsub : I + 1 - i₁ = 0 := by omega
    rw [hsub, mul_zero, pow_zero, one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : I ≤ i₁)).trans hpow
  · have hge : i₁ ≤ I := by omega
    set k := I - i₁
    have hI : I = i₁ + k := by omega
    have hsub : I + 1 - i₁ = k + 1 := by omega
    rw [hsub, hI, pow_add]
    have hident : (2 / 3 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ k) =
        ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by
      have h1 : (2 / 3 : ℝ) ^ (2 * (k + 1)) = (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ k := by
        rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, pow_mul]
        norm_num
      rw [h1]
      have h2 : (4 / 9 : ℝ) ^ k * (2 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      calc (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ k * ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ k)
          = (4 / 9 : ℝ) * ((4 / 9 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by ring
        _ = ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by rw [h2]
    rw [hident]
    have hfac : (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k ≤ 1 := by
      have hk : (8 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁
        ≤ 1 * (2 : ℝ) ^ i₁ := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 : ℝ) ^ i₁ := one_mul _
      _ ≤ 8 / Real.sqrt (markedFrac f D s) := hpow

/-- Expected cost bound for `searchP D s I` keeping the exact `none`-mass of the `I` levels
in the certification term. -/
theorem searchP_expCost_noneMass (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (hL : I_Level f aL)
    (D : Finset α) (s I : ℕ)
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal
        (136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) +
          (lawOut aL (searchLoop D s 1 I) none).toReal *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1)) := by
  rw [searchP_expCost_eq]
  have hsq : (Nat.sqrt s : ℝ) ≤ Real.sqrt s := natSqrt_le_realSqrt s
  have h1 : expCost aL (levelCost P.κ) (searchLoop D s 1 I) ≤
      ENNReal.ofReal (136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s)) := by
    refine (search_expCost hL.1 P.κ D s hε0 hε1 I).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    rw [← mul_assoc (136 : ℝ)]
    gcongr
  have hne : lawOut aL (searchLoop D s 1 I) none ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hp0 : 0 ≤ (lawOut aL (searchLoop D s 1 I) none).toReal := ENNReal.toReal_nonneg
  have h2 : lawOut aL (searchLoop D s 1 I) none * ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((lawOut aL (searchLoop D s 1 I) none).toReal *
        (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp0]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold levelCost
    push_cast
    calc (lawOut aL (searchLoop D s 1 I) none).toReal *
            ((mC : ℝ) * ((P.κ : ℝ) * (2 : ℝ) ^ I * ((Nat.sqrt s : ℝ) + 1)))
        = (lawOut aL (searchLoop D s 1 I) none).toReal *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * ((Nat.sqrt s : ℝ) + 1) := by ring
      _ ≤ (lawOut aL (searchLoop D s 1 I) none).toReal *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1) := by gcongr
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

/-- **Main search expected-cost bound (`I_Search`).** Under `I_Level`, the expected cost of
`searchP D s I` is at most the level bound `136 κ (√s + 1) / √ε` plus the certification branch
bound `(2/3)^(2 (I + 1 - i₁)) mC κ 2^I (√s + 1)`. -/
theorem searchP_expCost (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (hL : I_Level f aL) :
    I_Search f aL aG P rr mT mC := by
  intro D s I _ _ hε0 hε1
  rw [searchP_expCost_eq]
  have hsq : (Nat.sqrt s : ℝ) ≤ Real.sqrt s := natSqrt_le_realSqrt s
  have h1 : expCost aL (levelCost P.κ) (searchLoop D s 1 I) ≤
      ENNReal.ofReal (136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s)) := by
    refine (search_expCost hL.1 P.κ D s hε0 hε1 I).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    rw [← mul_assoc (136 : ℝ)]
    gcongr
  have h2 : lawOut aL (searchLoop D s 1 I) none * ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
        (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1)) := by
    refine (mul_le_mul' (searchLoop_lawOut_none_le hL.1 hε0 hε1 I) le_rfl).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold levelCost
    push_cast
    calc (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            ((mC : ℝ) * ((P.κ : ℝ) * (2 : ℝ) ^ I * ((Nat.sqrt s : ℝ) + 1)))
        = (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * ((Nat.sqrt s : ℝ) + 1) := by ring
      _ ≤ (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1) := by gcongr
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

/-- Collapsed bound independent of `I`: combining `searchP_expCost` with `cert_decay_le` shows
the total expected cost of `searchP D s I` is at most `(136 + 8 mC) κ (√s + 1) / √ε`. -/
theorem searchP_expCost_collapsed (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (hL : I_Level f aL)
    (D : Finset α) (s I : ℕ)
    (hs2 : 2 ≤ s) (hsD : s ≤ D.card)
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal
        ((136 + 8 * (mC : ℝ)) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s)) := by
  refine (searchP_expCost f aL aG P rr mT mC hL D s I hs2 hsD hε0 hε1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hdec := cert_decay_le hε0 hε1 I
  have hcert : (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
      (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1) ≤
      8 * (mC : ℝ) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) := by
    calc (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1)
        = (mC : ℝ) * (P.κ : ℝ) * (Real.sqrt s + 1) *
            ((2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) * (2 : ℝ) ^ I) := by ring
      _ ≤ (mC : ℝ) * (P.κ : ℝ) * (Real.sqrt s + 1) * (8 / Real.sqrt (markedFrac f D s)) := by
            gcongr
      _ = 8 * (mC : ℝ) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) := by ring
  linarith [show (136 + 8 * (mC : ℝ)) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) =
    136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) +
      8 * (mC : ℝ) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) by ring]

/-- Chaining Lemma 2 with `find_rate_bound`: when `0 < r`, `r / 2 ≤ s`, and at least `l + 1`
classes remain in `D`, `0 < markedFrac f D s` and `√r / √ε ≤ 4 * findRate N r (l + 1)`. -/
theorem markedFrac_findRate_bound (f : α → β) (D : Finset α) (s : ℕ) {N r : ℝ} {l : ℕ}
    (hN : (D.card : ℝ) ≤ N) (hs2 : 2 ≤ s) (hsD : s ≤ D.card)
    (hr0 : 0 < r) (hlo : r / 2 ≤ s) (hlD : l + 1 ≤ (classes D f).card) :
    0 < markedFrac f D s ∧
      Real.sqrt r / Real.sqrt (markedFrac f D s) ≤ 4 * findRate N r ((l : ℝ) + 1) := by
  have hL : 1 ≤ (classes D f).card := by omega
  have hD0 : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hN0 : 0 < N := hD0.trans_le hN
  have hl0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hq : r ^ 2 / (8 * N ^ 2) ≤ pairProb D.card s := by
    calc r ^ 2 / (8 * N ^ 2)
        = (r / 2) ^ 2 / (2 * N ^ 2) := by ring
      _ ≤ (s : ℝ) ^ 2 / (2 * (D.card : ℝ) ^ 2) := by gcongr
      _ ≤ pairProb D.card s := pairProb_ge hs2 hsD
  have hlD' : ((l : ℝ) + 1) ≤ (classes D f).card := by exact_mod_cast hlD
  have hmark : min 1 (((l : ℝ) + 1) * (r ^ 2 / (8 * N ^ 2))) / 2 ≤ markedFrac f D s := by
    refine le_trans ?_ (lemma2 (f := f) hs2 hsD hL)
    exact div_le_div_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul hlD' hq (by positivity) (by positivity))) (by norm_num)
  exact find_rate_bound hN0 hr0 hl0 hmark

/-- **Level part in `findRate` units.** Under `I_Level`, `r / 2 ≤ s ≤ r`, `l + 1 ≤ #classes D`,
and `markedFrac f D s ≤ 1 / 2`, the embedded level loop of `searchP` has expected cost at most
`1088 * P.κ * findRate N r (l + 1)` (matching `CollListMain.find_expCost`). -/
theorem searchP_findRate (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (hL : I_Level f aL)
    (D : Finset α) (s I : ℕ) {N r : ℝ} {l : ℕ}
    (hN : (D.card : ℝ) ≤ N) (hs2 : 2 ≤ s) (hsD : s ≤ D.card)
    (hlo : r / 2 ≤ s) (hhi : (s : ℝ) ≤ r)
    (hlD : l + 1 ≤ (classes D f).card) (he : markedFrac f D s ≤ 1 / 2) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
      (embed (searchLoop D s 1 I) : GProg α β (Option (Finset α))) ≤
      ENNReal.ofReal (1088 * (P.κ : ℝ) * findRate N r ((l : ℝ) + 1)) := by
  rw [embed_expCost]
  exact find_expCost hL.1 P.κ (fun _ => le_rfl) D s I hN hs2 hsD hlo hhi
    (by exact_mod_cast Nat.succ_pos l : (1 : ℝ) ≤ (l : ℝ) + 1)
    (by exact_mod_cast hlD) he

/-- **Total `searchP` cost in `findRate` units.** Including the certification branch, the expected
cost of `searchP D s I` is at most `(1088 + 64 mC) * P.κ * findRate N r (l + 1)`. -/
theorem searchP_total_findRate (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (hL : I_Level f aL)
    (D : Finset α) (s I : ℕ) {N r : ℝ} {l : ℕ}
    (hN : (D.card : ℝ) ≤ N) (hs2 : 2 ≤ s) (hsD : s ≤ D.card)
    (hlo : r / 2 ≤ s) (hhi : (s : ℝ) ≤ r)
    (hlD : l + 1 ≤ (classes D f).card) (he : markedFrac f D s ≤ 1 / 2) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal ((1088 + 64 * (mC : ℝ)) * (P.κ : ℝ) * findRate N r ((l : ℝ) + 1)) := by
  have hs2' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hr0 : 0 < r := by linarith
  obtain ⟨hε0, hrate⟩ := markedFrac_findRate_bound f D s hN hs2 hsD hr0 hlo hlD
  have h1r : (1 : ℝ) ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by linarith)
  have hsr : Real.sqrt (s : ℝ) + 1 ≤ 2 * Real.sqrt r := by
    have := Real.sqrt_le_sqrt hhi
    linarith
  refine (searchP_expCost_collapsed f aL aG P rr mT mC hL D s I hs2 hsD hε0 he).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc (136 + 8 * (mC : ℝ)) * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s)
      ≤ (136 + 8 * (mC : ℝ)) * (P.κ : ℝ) * (2 * Real.sqrt r) / Real.sqrt (markedFrac f D s) := by
        gcongr
    _ = ((272 + 16 * (mC : ℝ)) * (P.κ : ℝ)) * (Real.sqrt r / Real.sqrt (markedFrac f D s)) := by
        ring
    _ ≤ ((272 + 16 * (mC : ℝ)) * (P.κ : ℝ)) * (4 * findRate N r ((l : ℝ) + 1)) := by
        gcongr
    _ = (1088 + 64 * (mC : ℝ)) * (P.κ : ℝ) * findRate N r ((l : ℝ) + 1) := by ring

/-- Exact worst-case cost bound (`CostLE`) for the embedded search loop under `gcost`, valid for
every run regardless of the answer laws. -/
theorem embed_searchLoop_costLE (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (s : ℕ) :
    ∀ (fuel i : ℕ),
      CostLE (gcost f P mT mC rr)
        (embed (searchLoop D s i fuel) : GProg α β (Option (Finset α)))
        (2 * (P.κ * (Nat.sqrt s + 1)) * (2 ^ (i + fuel) - 2 ^ i)) := by
  intro fuel
  set c := P.κ * (Nat.sqrt s + 1)
  induction fuel with
  | zero =>
    intro i
    exact CostLE.pure none _
  | succ fuel ih =>
    intro i
    have hg : gcost f P mT mC rr (GQ.lvl ⟨D, s, i⟩) = c * 2 ^ i := by
      simp only [gcost, levelCost, c]
      ring
    have hpow : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + fuel) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2i : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
    have hsub : 2 ^ (i + (fuel + 1)) - 2 ^ i = (2 ^ (i + 1 + fuel) - 2 ^ (i + 1)) + 2 ^ i := by
      have hidx : i + (fuel + 1) = i + 1 + fuel := by omega
      rw [hidx]
      have hle1 : 2 ^ i ≤ 2 ^ (i + 1 + fuel) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : (2 ^ (i + 1 + fuel) - 2 ^ i) + 2 ^ i = 2 ^ (i + 1 + fuel) :=
        Nat.sub_add_cancel hle1
      have h2 : (2 ^ (i + 1 + fuel) - 2 ^ (i + 1)) + 2 ^ (i + 1) = 2 ^ (i + 1 + fuel) :=
        Nat.sub_add_cancel hpow
      have h3 : (2 ^ (i + 1 + fuel) - 2 ^ (i + 1) + 2 ^ i) + 2 ^ i = 2 ^ (i + 1 + fuel) := by
        rw [Nat.add_assoc, ← h2i, h2]
      exact Nat.add_right_cancel (h1.trans h3.symm)
    have hbud : 2 * c * (2 ^ (i + (fuel + 1)) - 2 ^ i) =
        2 * c * (2 ^ (i + 1 + fuel) - 2 ^ (i + 1)) + c * 2 ^ i + c * 2 ^ i := by
      rw [hsub]
      ring
    simp only [searchLoop, embed]
    refine CostLE.query (GQ.lvl ⟨D, s, i⟩) _ _ (by rw [hg, hbud]; omega) fun r1 => ?_
    cases r1 with
    | some X => exact CostLE.pure (some X) _
    | none =>
      simp only [embed]
      have hrem1 : 2 * c * (2 ^ (i + (fuel + 1)) - 2 ^ i) - gcost f P mT mC rr (GQ.lvl ⟨D, s, i⟩) =
          2 * c * (2 ^ (i + 1 + fuel) - 2 ^ (i + 1)) + c * 2 ^ i := by
        rw [hg, hbud]
        omega
      refine CostLE.query (GQ.lvl ⟨D, s, i⟩) _ _ (by rw [hrem1, hg]; omega) fun r2 => ?_
      cases r2 with
      | some X => exact CostLE.pure (some X) _
      | none =>
        have hrem2 : 2 * c * (2 ^ (i + (fuel + 1)) - 2 ^ i) -
            gcost f P mT mC rr (GQ.lvl ⟨D, s, i⟩) - gcost f P mT mC rr (GQ.lvl ⟨D, s, i⟩) =
            2 * c * (2 ^ (i + 1 + fuel) - 2 ^ (i + 1)) := by
          rw [hrem1, hg]
          omega
        rw [hrem2]
        exact ih (i + 1)

/-- Worst-case cost bound (`CostLE`) for `searchP D s I` under `gcost`: every run costs at most
`(4 + mC) * levelCost P.κ ⟨D, s, I⟩`. -/
theorem searchP_costLE (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (D : Finset α) (s I : ℕ) :
    CostLE (gcost f P mT mC rr) (searchP D s I) ((4 + mC) * levelCost P.κ ⟨D, s, I⟩) := by
  have hloop : CostLE (gcost f P mT mC rr)
      (embed (searchLoop D s 1 I) : GProg α β (Option (Finset α)))
      (4 * levelCost P.κ ⟨D, s, I⟩) := by
    refine (embed_searchLoop_costLE f P mT mC rr D s I 1).mono _ ?_
    have h1 : 2 ^ (1 + I) - 2 ^ 1 ≤ 2 * 2 ^ I := by
      have : 2 ^ (1 + I) = 2 * 2 ^ I := by rw [add_comm, pow_succ]; ring
      omega
    have h2 : 4 * levelCost P.κ ⟨D, s, I⟩ = 2 * (P.κ * (Nat.sqrt s + 1)) * (2 * 2 ^ I) := by
      unfold levelCost
      ring
    rw [h2]
    exact Nat.mul_le_mul_left _ h1
  have hcert : ∀ o : Option (Finset α), CostLE (gcost f P mT mC rr)
      ((match o with
        | some X => Prog.pure (some X)
        | none => Prog.query (GQ.cert D s I) fun r => Prog.pure r) : GProg α β (Option (Finset α)))
      (mC * levelCost P.κ ⟨D, s, I⟩) := by
    intro o
    cases o with
    | some X => exact CostLE.pure (some X) _
    | none =>
      refine CostLE.query (GQ.cert D s I) _ _ (by simp [gcost]) fun (r : Option (Finset α)) =>
        CostLE.pure r _
  have hbind := costLE_bind (gcost f P mT mC rr) hloop hcert
  rwa [show 4 * levelCost P.κ ⟨D, s, I⟩ + mC * levelCost P.κ ⟨D, s, I⟩ =
    (4 + mC) * levelCost P.κ ⟨D, s, I⟩ by ring] at hbind

/-- Worst-case expected cost bound for `searchP D s I` under `gcost`, holding without any
hypothesis on `aL` or `markedFrac` (for the failure branch and empty searches). -/
theorem searchP_expCost_worst (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ)
    (D : Finset α) (s I : ℕ) :
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      (((4 + mC) * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) :=
  expCost_le_of_costLE _ _ (searchP_costLE f P mT mC rr D s I)

end Core

section NonVacuity

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem exists_marked_of_markedFrac_pos {f : α → β} {D : Finset α} {s : ℕ}
    (hε0 : 0 < markedFrac f D s) :
    ∃ S ∈ D.powersetCard s, Marked f S := by
  classical
  have hpos : 0 < markedCount D f s := by
    by_contra h0
    have hzero : markedCount D f s = 0 := by omega
    unfold markedFrac at hε0
    rw [hzero] at hε0
    simp at hε0
  unfold markedCount at hpos
  obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
  exact ⟨S, (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2⟩

theorem sound_xset_of_mem_powersetCard {f : α → β} {D S : Finset α} {s : ℕ}
    (hS : S ∈ D.powersetCard s) (hM : Marked f S) :
    Sound f D s (xset f S) := by
  obtain ⟨hSD, hSc⟩ := Finset.mem_powersetCard.1 hS
  have hxS : xset f S ⊆ S := Finset.filter_subset _ _
  refine ⟨hxS.trans hSD, xset_admissible hM, ?_⟩
  exact (Finset.card_le_card hxS).trans hSc.le

open Classical in
/-- Canonical extraction from a marked `s`-subset of `D`, or `∅` when none exists. -/
noncomputable def chosenExt (f : α → β) (D : Finset α) (s : ℕ) : Finset α :=
  if h : ∃ S ∈ D.powersetCard s, Marked f S then xset f h.choose else ∅

theorem chosenExt_sound {f : α → β} {D : Finset α} {s : ℕ}
    (h : ∃ S ∈ D.powersetCard s, Marked f S) :
    Sound f D s (chosenExt f D s) := by
  unfold chosenExt
  simp only [h, ↓reduceDIte]
  exact sound_xset_of_mem_powersetCard h.choose_spec.1 h.choose_spec.2

open Classical in
/-- Deterministic sound level law: returns `some (chosenExt f D s)` whenever a marked `s`-subset
of `D` exists, and `none` otherwise. -/
noncomputable def detLaw (f : α → β) (q : LQ α) : PMF (Option (Finset α)) :=
  if ∃ S ∈ q.D.powersetCard q.s, Marked f S then
    PMF.pure (some (chosenExt f q.D q.s))
  else
    PMF.pure none

theorem detLaw_I_Level (f : α → β) : I_Level f (detLaw f) := by
  constructor
  · intro D s i hε0 _ _
    have hex := exists_marked_of_markedFrac_pos hε0
    unfold detLaw
    simp only [hex, ↓reduceIte]
    simp
  · intro q X hX
    unfold detLaw at hX
    by_cases hex : ∃ S ∈ q.D.powersetCard q.s, Marked f S
    · simp only [hex, ↓reduceIte] at hX
      have hEq : X = chosenExt f q.D q.s := by
        by_contra hne
        apply hX
        simp [PMF.pure_apply, hne]
      subst hEq
      exact chosenExt_sound hex
    · simp only [hex, ↓reduceIte] at hX
      simp at hX

/-- Two-point law assigning probability `2/3` to `none` and `1/3` to `some X`. -/
noncomputable def twoThirdsPMF (X : Finset α) : PMF (Option (Finset α)) :=
  (PMF.ofFintype (fun b : Bool => if b then (1 : ℝ≥0∞) / 3 else (2 : ℝ≥0∞) / 3) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [show (1 : ℝ≥0∞) / 3 = ENNReal.ofReal (1 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
        show (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)).map (fun b => if b then some X else none)

omit [DecidableEq α] in
theorem twoThirdsPMF_none (X : Finset α) : twoThirdsPMF X none = 2 / 3 := by
  unfold twoThirdsPMF
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp

omit [DecidableEq α] in
theorem twoThirdsPMF_some_self (X : Finset α) : twoThirdsPMF X (some X) = 1 / 3 := by
  unfold twoThirdsPMF
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp

theorem twoThirdsPMF_some_eq (X Y : Finset α) (h : twoThirdsPMF X (some Y) ≠ 0) : Y = X := by
  by_contra hne
  apply h
  unfold twoThirdsPMF
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hne]

open Classical in
/-- Genuinely probabilistic sound level law: returns `none` with probability `1` below level `2`
(or when no marked subset exists), and returns `none` with probability `2/3` and
`some (chosenExt f D s)` with probability `1/3` at levels `i ≥ 2`. -/
noncomputable def probLaw (f : α → β) (q : LQ α) : PMF (Option (Finset α)) :=
  if 2 ≤ q.i ∧ ∃ S ∈ q.D.powersetCard q.s, Marked f S then
    twoThirdsPMF (chosenExt f q.D q.s)
  else
    PMF.pure none

theorem probLaw_I_Level (f : α → β) : I_Level f (probLaw f) := by
  constructor
  · intro D s i hε0 hε1 hi
    have hex := exists_marked_of_markedFrac_pos hε0
    have hge3 : 3 ≤ searchThreshold f D s := searchThreshold_ge_three hε0 hε1
    have hle : searchThreshold f D s ≤ i := searchThreshold_le_of_lt hε0 hi
    have hcond : 2 ≤ i ∧ ∃ S ∈ D.powersetCard s, Marked f S := ⟨by omega, hex⟩
    unfold probLaw
    simp only [hcond, and_self, ↓reduceIte, twoThirdsPMF_none]
    exact le_refl (2 / 3 : ℝ≥0∞)
  · intro q X hX
    unfold probLaw at hX
    by_cases hcond : 2 ≤ q.i ∧ ∃ S ∈ q.D.powersetCard q.s, Marked f S
    · simp only [hcond, and_self, ↓reduceIte] at hX
      have hEq := twoThirdsPMF_some_eq _ _ hX
      subst hEq
      exact chosenExt_sound hcond.2
    · simp only [hcond, ↓reduceIte] at hX
      simp at hX

/-- Helper: `markedFrac (fun x => x / 2) (Finset.range 4) 2 = 1 / 3`. -/
theorem markedFrac_half_range4 :
    markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 = 1 / 3 := by
  unfold markedFrac
  rw [markedCount_half]
  simp [Nat.choose]
  norm_num

/-- Helper: `(classes (Finset.range 4) (fun x => x / 2)).card = 2`. -/
theorem classes_half_range4 :
    (classes (Finset.range 4) (fun x : ℕ => x / 2)).card = 2 := by
  decide +kernel

/-- Helper: for `D = Finset.range 4`, `f x = x / 2`, `s = 2`, `P.κ = 1`, `mC = 1`, the bound
of `searchP_expCost` is at most `720` (for every `I`). -/
theorem bound_half_range4_le (I : ℕ) :
    136 * ((1 : ℕ) : ℝ) * (Real.sqrt (2 : ℕ) + 1) /
        Real.sqrt (markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2) +
      (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold (fun x : ℕ => x / 2) (Finset.range 4) 2)) *
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ I * (Real.sqrt (2 : ℕ) + 1) ≤ 720 := by
  have hmf := markedFrac_half_range4
  have hε0 : 0 < markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 := by rw [hmf]; norm_num
  have hε1 : markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 ≤ 1 / 2 := by rw [hmf]; norm_num
  have hdec := cert_decay_le hε0 hε1 I
  rw [hmf] at hdec ⊢
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  have hsq2 : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq3 : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 3) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h1 : 136 * (Real.sqrt 2 + 1) / Real.sqrt (1 / 3) ≤ 680 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold (fun x : ℕ => x / 2) (Finset.range 4) 2)) *
      (2 : ℝ) ^ I * (Real.sqrt 2 + 1) ≤ 40 := by
    have h8 : 8 / Real.sqrt (1 / 3) ≤ 16 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hmul : (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold (fun x : ℕ => x / 2) (Finset.range 4) 2)) *
        (2 : ℝ) ^ I ≤ 16 := hdec.trans h8
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  linarith

/-- **Non-vacuity (deterministic sound instance).** On `D = range 4`, `f x = x / 2`, `s = 2`,
`I = 5`, `detLaw f` satisfies `I_Level`, `searchP_expCost` holds with bound at most `720 < ⊤`,
and the exact expected cost is `4`. -/
theorem searchP_expCost_det_instance :
    let f : ℕ → ℕ := fun x => x / 2
    let D : Finset ℕ := Finset.range 4
    let P : Prm := ⟨1, 1, 1, 1⟩
    let aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)) := fun _ _ => PMF.pure ∅
    let rr : ℕ → ℕ := fun _ => 2
    I_Level f (detLaw f) ∧
      expCost (ansG f (detLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 5) = 4 ∧
      expCost (ansG f (detLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 5) ≤
        ENNReal.ofReal
          (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
            (2 / 3 : ℝ) ^ (2 * (5 + 1 - searchThreshold f D 2)) *
              ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 5 * (Real.sqrt (2 : ℕ) + 1)) ∧
      ENNReal.ofReal
        (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
          (2 / 3 : ℝ) ^ (2 * (5 + 1 - searchThreshold f D 2)) *
            ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 5 * (Real.sqrt (2 : ℕ) + 1)) ≤
        ENNReal.ofReal 720 := by
  intro f D P aG rr
  have hmf : markedFrac f D 2 = 1 / 3 := markedFrac_half_range4
  have hε0 : 0 < markedFrac f D 2 := by rw [hmf]; norm_num
  have hε1 : markedFrac f D 2 ≤ 1 / 2 := by rw [hmf]; norm_num
  have hL : I_Level f (detLaw f) := detLaw_I_Level f
  have hcard : 2 ≤ D.card := by simp [D]
  have hex : ∃ S ∈ D.powersetCard 2, Marked f S := exists_marked_of_markedFrac_pos hε0
  have hnone0 : detLaw f ⟨D, 2, 1⟩ none = 0 := by
    unfold detLaw
    simp only [hex, ↓reduceIte]
    simp
  have heval : expCost (ansG f (detLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 5) = 4 := by
    change expCost (ansG f (detLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 (4 + 1)) = 4
    rw [searchP_expCost_eq, searchLoop_step, hnone0, searchLoop_lawOut_none, Finset.prod_range_succ']
    simp only [add_zero, hnone0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
    have hsqrt2 : Nat.sqrt 2 = 1 := by decide +kernel
    simp [levelCost, P, hsqrt2]
  refine ⟨hL, heval, searchP_expCost f (detLaw f) aG P rr 1 1 hL D 2 5 le_rfl hcard hε0 hε1, ?_⟩
  exact ENNReal.ofReal_le_ofReal (bound_half_range4_le 5)

/-- **Non-vacuity (genuinely probabilistic instance).** On `D = range 4`, `f x = x / 2`, `s = 2`,
`I = 5`, `probLaw f` returns `none` with probability `1` at level `1`, and returns `none` with
probability `2/3` and a sound extraction with probability `1/3` at level `2`; it satisfies
`I_Level` and `searchP_expCost` with finite bound at most `720`. -/
theorem searchP_expCost_prob_instance :
    let f : ℕ → ℕ := fun x => x / 2
    let D : Finset ℕ := Finset.range 4
    let P : Prm := ⟨1, 1, 1, 1⟩
    let aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)) := fun _ _ => PMF.pure ∅
    let rr : ℕ → ℕ := fun _ => 2
    I_Level f (probLaw f) ∧
      probLaw f ⟨D, 2, 1⟩ none = 1 ∧
      probLaw f ⟨D, 2, 2⟩ none = 2 / 3 ∧
      probLaw f ⟨D, 2, 2⟩ (some (chosenExt f D 2)) = 1 / 3 ∧
      Sound f D 2 (chosenExt f D 2) ∧
      expCost (ansG f (probLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 5) ≤
        ENNReal.ofReal
          (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
            (2 / 3 : ℝ) ^ (2 * (5 + 1 - searchThreshold f D 2)) *
              ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 5 * (Real.sqrt (2 : ℕ) + 1)) ∧
      ENNReal.ofReal
        (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
          (2 / 3 : ℝ) ^ (2 * (5 + 1 - searchThreshold f D 2)) *
            ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 5 * (Real.sqrt (2 : ℕ) + 1)) ≤
        ENNReal.ofReal 720 := by
  intro f D P aG rr
  have hmf : markedFrac f D 2 = 1 / 3 := markedFrac_half_range4
  have hε0 : 0 < markedFrac f D 2 := by rw [hmf]; norm_num
  have hε1 : markedFrac f D 2 ≤ 1 / 2 := by rw [hmf]; norm_num
  have hL : I_Level f (probLaw f) := probLaw_I_Level f
  have hcard : 2 ≤ D.card := by simp [D]
  have hex : ∃ S ∈ D.powersetCard 2, Marked f S := exists_marked_of_markedFrac_pos hε0
  have hp1 : probLaw f ⟨D, 2, 1⟩ none = 1 := by
    have hnot : ¬ (2 ≤ (1 : ℕ)) := by omega
    simp only [probLaw, hnot, false_and, ↓reduceIte, PMF.pure_apply_self]
  have hcond2 : 2 ≤ (2 : ℕ) ∧ ∃ S ∈ D.powersetCard 2, Marked f S := ⟨le_rfl, hex⟩
  have hp2n : probLaw f ⟨D, 2, 2⟩ none = 2 / 3 := by
    unfold probLaw
    simp only [hcond2, and_self, ↓reduceIte, twoThirdsPMF_none]
  have hp2s : probLaw f ⟨D, 2, 2⟩ (some (chosenExt f D 2)) = 1 / 3 := by
    unfold probLaw
    simp only [hcond2, and_self, ↓reduceIte, twoThirdsPMF_some_self]
  refine ⟨hL, hp1, hp2n, hp2s, chosenExt_sound hex,
    searchP_expCost f (probLaw f) aG P rr 1 1 hL D 2 5 le_rfl hcard hε0 hε1,
    ENNReal.ofReal_le_ofReal (bound_half_range4_le 5)⟩

/-- **Non-vacuity of `searchP_findRate` and `searchP_total_findRate`.** On `D = range 4`,
`f x = x / 2`, `s = 2`, `N = 4`, `r = 2`, `l = 1` (two classes), both bounds apply to `probLaw f`. -/
theorem searchP_findRate_instance :
    let f : ℕ → ℕ := fun x => x / 2
    let D : Finset ℕ := Finset.range 4
    let P : Prm := ⟨1, 1, 1, 1⟩
    let aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)) := fun _ _ => PMF.pure ∅
    let rr : ℕ → ℕ := fun _ => 2
    expCost (ansG f (probLaw f) aG rr 1 1) (gcost f P 1 1 rr)
      (embed (searchLoop D 2 1 5) : GProg ℕ ℕ (Option (Finset ℕ))) ≤
        ENNReal.ofReal (1088 * (P.κ : ℝ) * findRate 4 2 ((1 : ℕ) + 1)) ∧
      expCost (ansG f (probLaw f) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 5) ≤
        ENNReal.ofReal ((1088 + 64 * (1 : ℝ)) * (P.κ : ℝ) * findRate 4 2 ((1 : ℕ) + 1)) := by
  intro f D P aG rr
  have hN : (D.card : ℝ) ≤ 4 := by simp [D]
  have hcard : 2 ≤ D.card := by simp [D]
  have hcls : 1 + 1 ≤ (classes D f).card := by rw [classes_half_range4]
  have he : markedFrac f D 2 ≤ 1 / 2 := by rw [markedFrac_half_range4]; norm_num
  have hL : I_Level f (probLaw f) := probLaw_I_Level f
  refine ⟨searchP_findRate f (probLaw f) aG P rr 1 1 hL D 2 5 (N := 4) (r := 2) (l := 1)
      hN le_rfl hcard (by norm_num) (by norm_num) hcls he, ?_⟩
  simpa using searchP_total_findRate f (probLaw f) aG P rr 1 1 hL D 2 5 (N := 4) (r := 2) (l := 1)
    hN le_rfl hcard (by norm_num) (by norm_num) hcls he

/-- Helper: exact expected cost of `searchP (Finset.range 4) 2 10` under `aL = fun _ => PMF.pure none`,
`P.κ = 1`, `mC = 1` equals `10232`. -/
theorem searchP_pure_none_cost (f : ℕ → ℕ)
    (aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ))) (rr : ℕ → ℕ) (mT : ℕ) :
    expCost (ansG f (fun _ => PMF.pure none) aG rr mT 1)
      (gcost f ⟨1, 1, 1, 1⟩ mT 1 rr) (searchP (Finset.range 4) 2 10) = 10232 := by
  rw [searchP_expCost_eq, searchLoop_never, searchLoop_lawOut_none]
  have hprod : (∏ j ∈ Finset.range 10,
      ((fun _ : LQ ℕ => (PMF.pure none : PMF (Option (Finset ℕ))))
        ⟨Finset.range 4, 2, 1 + j⟩ none) ^ 2) = 1 := by
    simp
  rw [hprod, one_mul]
  have hsqrt2 : Nat.sqrt 2 = 1 := by decide +kernel
  have hsum : (∑ j ∈ Finset.range 10, 2 * ((levelCost 1 ⟨Finset.range 4, 2, 1 + j⟩ : ℕ) : ℝ≥0∞)) =
      8184 := by
    simp [Finset.sum_range_succ, levelCost, hsqrt2]
    norm_num
  have hcert : ((1 * levelCost 1 ⟨Finset.range 4, 2, 10⟩ : ℕ) : ℝ≥0∞) = 2048 := by
    simp [levelCost, hsqrt2]
  rw [hsum, hcert]
  norm_num

/-- **Failing case 1 (`I_Level` fails for `PMF.pure none`).** -/
theorem pure_none_not_I_Level :
    ¬ I_Level (fun x : ℕ => x / 2) (fun _ => PMF.pure none) := by
  intro h
  have hmf := markedFrac_half_range4
  have hε0 : 0 < markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 := by rw [hmf]; norm_num
  have hε1 : markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 ≤ 1 / 2 := by rw [hmf]; norm_num
  have hle := h.1 (Finset.range 4) 2
    (searchThreshold (fun x : ℕ => x / 2) (Finset.range 4) 2) hε0 hε1 (searchThreshold_spec hε0)
  simp only [PMF.pure_apply_self] at hle
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by norm_num)]
    simpa using hle
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-- **Failing case 1 (`searchP_expCost` requires `I_Level`).** On `D = range 4`, `f x = x / 2`,
`s = 2`, `I = 10`, with `aL = fun _ => PMF.pure none`, the expected cost of `searchP` is `10232`,
exceeding the bound of `searchP_expCost` (which is at most `720`). -/
theorem searchP_expCost_needs_I_Level :
    let f : ℕ → ℕ := fun x => x / 2
    let D : Finset ℕ := Finset.range 4
    let P : Prm := ⟨1, 1, 1, 1⟩
    let aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)) := fun _ _ => PMF.pure ∅
    let rr : ℕ → ℕ := fun _ => 2
    ¬ (expCost (ansG f (fun _ => PMF.pure none) aG rr 1 1) (gcost f P 1 1 rr) (searchP D 2 10) ≤
        ENNReal.ofReal
          (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
            (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f D 2)) *
              ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 10 * (Real.sqrt (2 : ℕ) + 1))) := by
  intro f D P aG rr h
  rw [searchP_pure_none_cost f aG rr 1] at h
  have hrhs : ENNReal.ofReal
      (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f D 2) +
        (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f D 2)) *
          ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 10 * (Real.sqrt (2 : ℕ) + 1)) ≤
      ENNReal.ofReal 720 :=
    ENNReal.ofReal_le_ofReal (bound_half_range4_le 10)
  have hle : ((10232 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal 720 := by
    refine le_trans (by exact_mod_cast h) hrhs
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle

/-- For the constant function `f₀ x = 0`, every `s`-subset of `D` with `2 ≤ s ≤ D.card` is marked,
so `markedFrac f₀ D s` is either `0` or `1`. -/
theorem markedFrac_const_zero_cases (D : Finset ℕ) (s : ℕ) :
    markedFrac (fun _ : ℕ => (0 : ℕ)) D s = 0 ∨ markedFrac (fun _ : ℕ => (0 : ℕ)) D s = 1 := by
  by_cases hs2 : s < 2
  · left
    have hmc : markedCount D (fun _ : ℕ => (0 : ℕ)) s = 0 := by
      rw [markedCount_eq', Finset.filter_false_of_mem, Finset.card_empty]
      intro S hS ⟨x, hx, y, hy, hxy, _⟩
      have hcard : 1 < S.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
      rw [(Finset.mem_powersetCard.1 hS).2] at hcard
      omega
    unfold markedFrac
    rw [hmc]
    simp
  · by_cases hsD : D.card < s
    · left
      unfold markedFrac
      rw [Nat.choose_eq_zero_of_lt hsD]
      simp
    · right
      have hmc : markedCount D (fun _ : ℕ => (0 : ℕ)) s = D.card.choose s := by
        rw [markedCount_eq', Finset.filter_true_of_mem, Finset.card_powersetCard]
        intro S hS
        have hcard : 1 < S.card := by
          rw [(Finset.mem_powersetCard.1 hS).2]
          omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
        exact ⟨x, hx, y, hy, hxy, rfl⟩
      have hpos : (0 : ℝ) < (D.card.choose s : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : s ≤ D.card)
      unfold markedFrac
      rw [hmc, div_self hpos.ne']

theorem markedFrac_const_zero_range4 :
    markedFrac (fun _ : ℕ => (0 : ℕ)) (Finset.range 4) 2 = 1 := by
  have hmc : markedCount (Finset.range 4) (fun _ : ℕ => (0 : ℕ)) 2 = 6 := by
    rw [markedCount_eq']
    decide +kernel
  unfold markedFrac
  rw [hmc]
  simp only [Finset.card_range]
  norm_num [Nat.choose]

/-- **Failing case 2 (`markedFrac ≤ 1/2` cannot be dropped).** For the constant function
`f₀ x = 0` on `D = range 4`, `s = 2`, `I = 10`, all `2`-subsets are marked (`ε = 1 > 1/2`),
`I_Level f₀ (fun _ => PMF.pure none)` holds, yet the expected cost `10232` exceeds the
`searchP_expCost` bound formula evaluated at `ε = 1` (at most `343`). -/
theorem searchP_expCost_needs_markedFrac_le_half :
    let f₀ : ℕ → ℕ := fun _ => 0
    let D : Finset ℕ := Finset.range 4
    let P : Prm := ⟨1, 1, 1, 1⟩
    let aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)) := fun _ _ => PMF.pure ∅
    let rr : ℕ → ℕ := fun _ => 2
    I_Level f₀ (fun _ => PMF.pure none) ∧
      markedFrac f₀ D 2 = 1 ∧
      ¬ (markedFrac f₀ D 2 ≤ 1 / 2) ∧
      ¬ (expCost (ansG f₀ (fun _ => PMF.pure none) aG rr 1 1) (gcost f₀ P 1 1 rr) (searchP D 2 10) ≤
        ENNReal.ofReal
          (136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f₀ D 2) +
            (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f₀ D 2)) *
              ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 10 * (Real.sqrt (2 : ℕ) + 1))) := by
  intro f₀ D P aG rr
  have hL : I_Level f₀ (fun _ => PMF.pure none) := by
    constructor
    · intro D' s' i' h0 h1 _
      rcases markedFrac_const_zero_cases D' s' with hz | ho <;> linarith
    · intro q X hX
      simp at hX
  have hmf : markedFrac f₀ D 2 = 1 := markedFrac_const_zero_range4
  refine ⟨hL, hmf, by rw [hmf]; norm_num, ?_⟩
  intro h
  rw [searchP_pure_none_cost f₀ aG rr 1] at h
  have hi2 : searchThreshold f₀ D 2 ≤ 2 := by
    refine searchThreshold_le_of_lt (by rw [hmf]; norm_num) ?_
    rw [hmf, Real.sqrt_one, Real.arcsin_one]
    have hpi := Real.pi_gt_three
    norm_num
    linarith
  have hsub : 18 ≤ 2 * (10 + 1 - searchThreshold f₀ D 2) := by omega
  have hpow : (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f₀ D 2)) ≤ (2 / 3 : ℝ) ^ 18 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
  have hdec : (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f₀ D 2)) * (2 : ℝ) ^ 10 ≤ 1 := by
    calc (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f₀ D 2)) * (2 : ℝ) ^ 10
        ≤ (2 / 3 : ℝ) ^ 18 * (2 : ℝ) ^ 10 := by gcongr
      _ ≤ 1 := by norm_num
  have hsq2 : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hrhs_real : 136 * (P.κ : ℝ) * (Real.sqrt (2 : ℕ) + 1) / Real.sqrt (markedFrac f₀ D 2) +
      (2 / 3 : ℝ) ^ (2 * (10 + 1 - searchThreshold f₀ D 2)) *
        ((1 : ℕ) : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ 10 * (Real.sqrt (2 : ℕ) + 1) ≤ 343 := by
    rw [hmf, Real.sqrt_one, div_one]
    simp only [P, Nat.cast_one, Nat.cast_ofNat, mul_one]
    nlinarith [Real.sqrt_nonneg (2 : ℝ), hdec, hsq2]
  have hle : ((10232 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal 343 :=
    le_trans (by exact_mod_cast h) (ENNReal.ofReal_le_ofReal hrhs_real)
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle

end NonVacuity

end U02C4
