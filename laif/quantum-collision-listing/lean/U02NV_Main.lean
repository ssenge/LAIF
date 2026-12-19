import U02C10_Glue
import U02NV_NegAssoc

/-!
# Joint non-vacuity instance for the main collision-listing theorem

Constructs a single concrete parameter point at `N = 512`, `M = 512`:
* `f512 = U02C10.fOne512 : Fin 512 → Fin 512`, which has a single collision class `{0, 1}` of size
  `2` and satisfies `U02C2.Promised 1 f512`.
* `P0 = ⟨1, 1, 1, 1⟩`, `R0 = 1`, `B0 = 1`, `mT0 = 2400000`, `mC0 = 300`, `τ0 = 0`,
  `C_F0 = (1088 + 136 * 300) * 1 = 41888`, `δ0 = ENNReal.ofReal ((1 / 2) ^ 100)`.
* `aL_exact512`, the exact phase-estimation level answer law on `Fin 512` whose `none` probability
  equals `U02C10.levelNone (markedFrac f512 D s) i` everywhere.
* `aG_exact512 = U02C10.aG_fOne512`, the exact preimage search law on `Fin 512`.
* `revealEnvC10`, the adaptive reveal environment corresponding to `U02C9.revealEnv` via
  `U02C10.toC9Env`.

Proves:
1. `listing_main_instance`: every hypothesis of `U02C10.listing_main` holds simultaneously at this
   concrete point, yielding the full conclusion of `U02C10.listing_main` with a strictly nontrivial
   failure-probability bound `numStages 512 * stageBound 512 * δ0 < 1` and active promise branch at
   `K = 1`.
2. `listing_main_glue_instance`: every hypothesis of `U02C10.listing_main_glue` holds simultaneously
   at the same concrete point, yielding its full conclusion with failure-probability bound `< 1`.
3. `large_delta_bound_trivial` and `large_delta_failing_case`: for `δ` sufficiently large
   (`1 / 348180 ≤ δ`, in particular at `mT = 1, mC = 1, δ = exp (-1 / 24000)`),
   `1 ≤ numStages 512 * stageBound 512 * δ`, so the failure-probability bound holds trivially for
   every probability mass function (including an always-failing output law) and the side condition
   `badCoeff * δ ≤ 1` fails.
-/

namespace U02NV

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-! ### 1. Concrete parameter point -/

section Parameters

/-- Concrete function `Fin 512 → Fin 512` with a single two-element collision class `{0, 1}`. -/
abbrev f512 : Fin 512 → Fin 512 := U02C10.fOne512

/-- The unique colliding pair `{0, 1}` in `Fin 512`. -/
def pair01 : Finset (Fin 512) := {⟨0, by decide⟩, ⟨1, by decide⟩}

/-- Unit query pricing parameters. -/
def P0 : U02C10.Prm := ⟨1, 1, 1, 1⟩

/-- Radix-tree cost bound. -/
def R0 : ℕ := 1

/-- Preimage-search cost factor bound. -/
def B0 : ℕ := 1

/-- Test sample count. -/
def mT0 : ℕ := 2400000

/-- Certification repetition count. -/
def mC0 : ℕ := 300

/-- Additive phase-estimation error parameter. -/
def τ0 : ℝ := 0

/-- Walk-cost constant matching `U02C10.listing_main_glue` at `P0, mC0`. -/
def C_F0 : ℝ := (1088 + 136 * (mC0 : ℝ)) * (P0.κ : ℝ)

/-- Per-query failure-probability parameter. -/
noncomputable def δ0 : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)

/-- Exact phase-estimation level answer law on `Fin 512`: returns `none` with probability
`U02C10.levelNone (markedFrac f512 q.D q.s) q.i` and `some {0, 1}` with the complementary
probability whenever `{0, 1} ⊆ q.D` and `2 ≤ q.s`, and `PMF.pure none` otherwise. -/
noncomputable def aL_exact512 (q : LQ (Fin 512)) : PMF (Option (Finset (Fin 512))) :=
  if pair01 ⊆ q.D ∧ 2 ≤ q.s then
    U02C8.twoPointPMF (U02C8.levelNone (markedFrac f512 q.D q.s) q.i)
      (U02C8L.levelNone_nonneg _ _) (U02C8L.levelNone_le_one _ _) pair01
  else PMF.pure none

/-- Exact preimage-search answer law on `Fin 512`. -/
noncomputable abbrev aG_exact512 :
    Finset (Fin 512) → Finset (Fin 512) → PMF (Finset (Fin 512 × Finset (Fin 512))) :=
  U02C10.aG_fOne512

/-- Program execution environment matching `U02C9.revealEnv` under `U02C10.toC9Env`. -/
noncomputable def revealEnvC10 : U02C10.ProgEnv :=
  ⟨U02C9.revealEnv.ans, U02C9.revealEnv.cost, U02C9.revealEnv.zero_indep⟩

theorem toC9Env_revealEnvC10 : U02C10.toC9Env revealEnvC10 = U02C9.revealEnv := rfl

end Parameters

/-! ### 2. Verification of every hypothesis at the concrete parameter point -/

section Hypotheses

private theorem pair01_subset_of_marked {S : Finset (Fin 512)} (hM : Marked f512 S) :
    pair01 ⊆ S := by
  obtain ⟨x, hxS, y, hyS, hxy, hfeq⟩ := hM
  have hcases : (x = ⟨0, by decide⟩ ∧ y = ⟨1, by decide⟩) ∨
      (x = ⟨1, by decide⟩ ∧ y = ⟨0, by decide⟩) := by
    unfold f512 U02C10.fOne512 at hfeq
    by_cases hx1 : x.val = 1 <;> by_cases hy1 : y.val = 1
    · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
    · simp only [hx1, hy1, ↓reduceIte] at hfeq
      exact Or.inr ⟨Fin.ext hx1, hfeq.symm⟩
    · simp only [hx1, hy1, ↓reduceIte] at hfeq
      exact Or.inl ⟨hfeq, Fin.ext hy1⟩
    · simp only [hx1, hy1, ↓reduceIte] at hfeq
      exact absurd hfeq hxy
  intro z hz
  simp only [pair01, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> assumption

/-- Whenever `{0, 1} ⊆ D ∧ 2 ≤ s` fails, `f512` has marked fraction `0` on `s`-subsets of `D`. -/
theorem markedFrac_f512_eq_zero {D : Finset (Fin 512)} {s : ℕ}
    (h : ¬ (pair01 ⊆ D ∧ 2 ≤ s)) :
    markedFrac f512 D s = 0 := by
  classical
  have hcnt : markedCount D f512 s = 0 := by
    by_contra hne
    have hpos : 0 < markedCount D f512 s := Nat.pos_of_ne_zero hne
    obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
    have hSmem := (Finset.mem_filter.1 hS).1
    have hSmark : Marked f512 S := (Finset.mem_filter.1 hS).2
    obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.1 hSmem
    have h01 : pair01 ⊆ S := pair01_subset_of_marked hSmark
    have hsub : pair01 ⊆ D := h01.trans hSD
    have hs2 : 2 ≤ s := by
      have hc := Finset.card_le_card h01
      dsimp only [pair01] at hc
      rw [Finset.card_pair (by decide), hScard] at hc
      exact hc
    exact h ⟨hsub, hs2⟩
  unfold markedFrac
  rw [hcnt, Nat.cast_zero, zero_div]

/-- Exact `none` probability of `aL_exact512` on every query. -/
theorem aL_exact512_none (D : Finset (Fin 512)) (s i : ℕ) :
    aL_exact512 ⟨D, s, i⟩ none = ENNReal.ofReal (U02C10.levelNone (markedFrac f512 D s) i) := by
  unfold aL_exact512
  dsimp only
  split_ifs with h
  · rw [U02C8.twoPointPMF_none, U02C10.levelNone_eq_C8]
  · rw [markedFrac_f512_eq_zero h, U02C10.levelNone_eq_C8, U02C8L.levelNone_zero,
      ENNReal.ofReal_one, PMF.pure_apply_self]

/-- Soundness of every non-`none` extraction returned by `aL_exact512`. -/
theorem levelSound_aL_exact512 : LevelSound f512 aL_exact512 := by
  intro q X hne
  unfold aL_exact512 at hne
  split_ifs at hne with h
  · rw [U02C8.twoPointPMF_some] at hne
    by_cases hX : X = pair01
    · subst hX
      exact U02C10.sound_pair01_fOne512 h.1 h.2
    · simp [hX] at hne
  · simp [PMF.pure_apply] at hne

/-- `aL_exact512` satisfies `U02C10.H_Level` with exact law `U02C10.levelNone` for every `τ ≥ 0`. -/
theorem hLevel_aL_exact512 {τ : ℝ} (hτ0 : 0 ≤ τ) :
    U02C10.H_Level f512 aL_exact512 τ U02C10.levelNone := by
  refine ⟨levelSound_aL_exact512, fun D s i => ?_⟩
  rw [aL_exact512_none]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem hRadix_P0 : U02C10.H_Radix P0 R0 := ⟨le_rfl, le_rfl⟩

theorem hBBHT_P0 : U02C10.H_BBHT f512 aG_exact512 P0 B0 δ0 :=
  ⟨U02C10.groverSpec_aG_fOne512 δ0, le_rfl⟩

theorem hT_δ0 : ENNReal.ofReal (Real.exp (-(mT0 : ℝ) / 24000)) ≤ δ0 := by
  simpa [mT0, δ0] using U02C6.exp_neg100_le

theorem hC_δ0 : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC0) ≤ δ0 := by
  simpa [mC0, δ0] using U02C6.two_thirds_300_le

theorem clog_512 : Nat.clog 2 512 = 9 := by
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num]
  exact Nat.clog_pow 2 9 (by norm_num)

theorem clog_8193 : Nat.clog 2 (16 * 512 + 1) = 14 := by
  have h1 : Nat.clog 2 (16 * 512 + 1) ≤ 14 := Nat.clog_le_of_le_pow (by norm_num)
  have h2 : 13 < Nat.clog 2 (16 * 512 + 1) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by norm_num)
  omega

theorem numStages_512 : numStages 512 = 10 := by
  unfold numStages
  rw [clog_512]

theorem stageBound_512 : stageBound 512 = 34818 := by
  unfold stageBound
  rw [clog_512, clog_8193]
  norm_num

/-- Strict nontriviality of the failure-probability bound at `N = 512`, `δ = (1/2)^100`:
`numStages 512 * stageBound 512 * δ0 = 348180 / 2^100 < 1`. -/
theorem failBound_lt_one :
    ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 < 1 := by
  rw [numStages_512, stageBound_512]
  unfold δ0
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ?_
  calc ((10 * 34818 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 100
      < (2 : ℝ) ^ 100 * (1 / 2 : ℝ) ^ 100 :=
        mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Verification of the bad-branch side condition of `U02C10.listing_main_glue` at `N = 512`,
`P0`, `mT0`, `mC0`, `δ0`. -/
theorem badCoeff_glue_le_one :
    ((U02C10.badCoeff P0 512 mT0 mC0 (U02C10.glueWF P0 mC0 512) : ℕ) : ℝ≥0∞) * δ0 ≤ 1 := by
  have hbc : U02C10.badCoeff P0 512 mT0 mC0 (U02C10.glueWF P0 mC0 512) ≤ 2 ^ 100 := by
    unfold U02C10.badCoeff U02C10.glueWF U02C10.stageWorst U02C10.stepWorst P0 mT0 mC0
    dsimp only
    rw [numStages_512, stageBound_512, clog_8193]
    norm_num
  have hle : ((U02C10.badCoeff P0 512 mT0 mC0 (U02C10.glueWF P0 mC0 512) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 100) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbc)
  unfold δ0
  calc ((U02C10.badCoeff P0 512 mT0 mC0 (U02C10.glueWF P0 mC0 512) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ 100) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) :=
        mul_le_mul' hle le_rfl
    _ = ENNReal.ofReal (((2 : ℝ) ^ 100) * ((1 / 2 : ℝ) ^ 100)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = 1 := by rw [← mul_pow]; norm_num

theorem hLZ_revealEnvC10 : U02C10.H_LZ (U02C10.ProgAdm revealEnvC10) :=
  U02C9.H_LZ_revealEnv

theorem hLow_revealEnvC10 : U02C10.I_Lower revealEnvC10 :=
  (U02C10.I_Lower_iff_C9 revealEnvC10).2
    (U02C9.i_lower_prog U02C9.revealEnv U02C9.H_LZ_revealEnv)

/-- The set of colliding pairs of `f512` on `Finset.univ` is the singleton `{{0, 1}}`. -/
theorem collPairs_f512 : collPairs (Finset.univ : Finset (Fin 512)) f512 = {pair01} := by
  classical
  ext S
  simp only [collPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hSc⟩, hM⟩
    have h01 : pair01 ⊆ S := pair01_subset_of_marked hM
    exact (Finset.eq_of_subset_of_card_le h01 (by
      rw [hSc]; unfold pair01; exact (Finset.card_pair (by decide)).ge)).symm
  · rintro rfl
    refine ⟨⟨Finset.subset_univ _, by unfold pair01; exact Finset.card_pair (by decide)⟩,
      ⟨0, by decide⟩, by simp [pair01], ⟨1, by decide⟩, by simp [pair01], by decide,
      by unfold f512; simp [U02C10.fOne512]⟩

/-- `Kc f512 Finset.univ = 1`. -/
theorem Kc_f512 : Kc f512 (Finset.univ : Finset (Fin 512)) = 1 := by
  unfold Kc
  rw [collPairs_f512, Finset.card_singleton]

/-- `f512` satisfies the `1`-promise `U02C2.Promised 1 f512`. -/
theorem promised_1_f512 : U02C2.Promised 1 f512 := by
  classical
  refine ⟨?_, ?_⟩
  · intro c hc
    unfold U02C2.classes at hc
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨⟨v, _, rfl⟩, h2⟩
    by_cases hv0 : v = ⟨0, by decide⟩
    · subst hv0
      have hflt : Finset.univ.filter (fun x : Fin 512 => f512 x = ⟨0, by decide⟩) = pair01 := by
        ext x
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, pair01, Finset.mem_insert, Finset.mem_singleton]
        unfold f512 U02C10.fOne512
        by_cases hx1 : x.val = 1
        · simp only [hx1, ↓reduceIte]
          exact ⟨fun _ => Or.inr (Fin.ext hx1), fun _ => trivial⟩
        · simp only [hx1, ↓reduceIte]
          constructor
          · intro hx0; exact Or.inl hx0
          · rintro (hx0 | hx1')
            · exact hx0
            · exact absurd (congrArg Fin.val hx1') hx1
      rw [hflt]
      unfold pair01
      exact Finset.card_pair (by decide)
    · have hsub : Finset.univ.filter (fun x : Fin 512 => f512 x = v) ⊆ {v} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hfx : f512 x = v := hx.2
        unfold f512 U02C10.fOne512 at hfx
        rw [Finset.mem_singleton]
        by_cases hx1 : x.val = 1
        · simp only [hx1, ↓reduceIte] at hfx
          exact absurd hfx.symm hv0
        · simp only [hx1, ↓reduceIte] at hfx
          exact hfx
      have hc1 : (Finset.univ.filter (fun x : Fin 512 => f512 x = v)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
  · have hZ : U02C2.Z f512 = 1 := by
      have h := U02C10.kc_eq_Z f512
      rw [Kc_f512] at h
      exact_mod_cast h.symm
    omega

/-- Expected-cost interface `U02C10.I_Run` holds at the concrete parameter point. -/
theorem hRun_instance :
    U02C10.I_Run f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
      P0 R0 B0 mT0 mC0 C_F0 :=
  (U02C10.listing_main_glue f512 (by norm_num) (hLevel_aL_exact512 (τ := τ0) le_rfl)
    (by unfold τ0; norm_num) (negAssocSample_univ 512) hRadix_P0 hBBHT_P0 hT_δ0 hC_δ0
    badCoeff_glue_le_one hLZ_revealEnvC10).2.1

/-- Promise-version expected-cost interface `U02C10.I_RunP` holds at the concrete parameter point
for every `K` such that `U02C2.Promised K f512`. -/
theorem hRunP_instance :
    ∀ K : ℕ, U02C2.Promised K f512 →
      U02C10.I_RunP f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
        P0 R0 mT0 mC0 C_F0 := by
  intro _ hp
  have hcard : (Finset.univ : Finset (Fin 512)).card = 512 := by simp
  have hCF_eq : C_F0 = U02C5.walkConst (U02C10.toC5Prm P0) mC0 := rfl
  have hCF : 0 ≤ C_F0 := by unfold C_F0 P0 mC0; positivity
  have hL : U02C10.I_Level f512 aL_exact512 :=
    U02C10.i_level_of_exact (hLevel_aL_exact512 (τ := 0) le_rfl) (by norm_num)
  have h2 : U02C6.AllTwo f512 (Finset.univ : Finset (Fin 512)) := by
    intro u hu
    have hall := U02CM.all_pairs_of_promised hp u
    have hge : 2 ≤ (cls Finset.univ f512 u).card := (mem_classes_iff.1 hu).2
    have hle : (cls Finset.univ f512 u).card ≤ 2 := by simpa [cls] using hall
    omega
  have hFP : U02C6.I_FindsP f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
      (U02C10.toC6Prm P0) mT0 mC0 δ0 C_F0 (U02C10.glueWF P0 mC0 512) := by
    have := U02C10.i_findsP_C6_of_level (D₀ := (Finset.univ : Finset (Fin 512))) P0 mT0 mC0
      (by rw [hcard]; norm_num) h2 hL hBBHT_P0.1 hT_δ0 hC_δ0
    simpa [hcard, hCF_eq] using this
  have hgen := U02C6.listProgP_expCost_general (D₀ := (Finset.univ : Finset (Fin 512)))
    (by rw [hcard]; norm_num) hCF h2 (negAssocSample_univ 512)
    ((U02C10.I_Level_iff_C6 f512 aL_exact512).1 hL)
    ((U02C10.H_Radix_iff_C6 P0 R0).1 hRadix_P0) hBBHT_P0.1 hT_δ0 hC_δ0 hFP
    (by rw [hcard, ← U02C10.badCoeff_eq_C6]; exact badCoeff_glue_le_one)
  unfold U02C10.I_RunP
  rw [U02C10.gcost_eq_C6, U02C10.listProgP_eq_C6]
  exact hgen

end Hypotheses

/-! ### 3. Joint non-vacuity of `U02C10.listing_main` and `U02C10.listing_main_glue` -/

section JointInstances

/-- **Joint non-vacuity instance of `U02C10.listing_main`.**
At the single concrete parameter point `(N = 512, M = 512, f512, aL_exact512, aG_exact512, P0,
R0, B0, mT0, mC0, τ0, C_F0, δ0, revealEnvC10)`:
1. Every hypothesis of `U02C10.listing_main` holds simultaneously.
2. The full conclusion of `U02C10.listing_main` holds at this point.
3. The failure-probability bound `numStages 512 * stageBound 512 * δ0` is strictly less than `1`.
4. The promise condition `U02C2.Promised 1 f512` and range inequality `1 ≤ 512^(2/5)` hold, so the
   promise branch (part (iii)) applies nontrivially at `K = 1`. -/
theorem listing_main_instance :
    (12 ≤ (512 : ℕ) ∧
      0 ≤ C_F0 ∧
      U02C10.H_Level f512 aL_exact512 τ0 U02C10.levelNone ∧
      τ0 ≤ 1 / 20 ∧
      U02C10.I_Fejer20 U02C10.levelNone ∧
      (∀ D ⊆ (Finset.univ : Finset (Fin 512)), ∀ r, NegAssocSample D r) ∧
      U02C10.H_Radix P0 R0 ∧
      U02C10.H_BBHT f512 aG_exact512 P0 B0 δ0 ∧
      ENNReal.ofReal (Real.exp (-(mT0 : ℝ) / 24000)) ≤ δ0 ∧
      ENNReal.ofReal ((2 / 3 : ℝ) ^ mC0) ≤ δ0 ∧
      U02C10.I_Run f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
        P0 R0 B0 mT0 mC0 C_F0 ∧
      (∀ K : ℕ, U02C2.Promised K f512 →
        U02C10.I_RunP f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
          P0 R0 mT0 mC0 C_F0) ∧
      U02C10.I_Lower revealEnvC10) ∧
    ((lawOut (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
          (listProg f512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
          {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} ≤
        ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 ∧
      U02C10.I_Run f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
        P0 R0 B0 mT0 mC0 C_F0 ∧
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) → U02C2.Promised K f512 →
        Targets.AllPairs f512 ∧
        U02CM.target f512 false true ≤ 4 * U02CM.scale 512 K ∧
        expCost (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
            (U02C10.gcost f512 P0 mT0 mC0 (rN 512))
            (U02C10.listProgP f512 (Finset.univ : Finset (Fin 512))) ≤
          ENNReal.ofReal (4 * U02C10.runConst R0 mT0 C_F0 * U02CM.scale 512 K)) ∧
      U02C2.Cor2Lower (U02C10.ProgAdm revealEnvC10)) ∧
    ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 < 1 ∧
    (U02C2.Promised 1 f512 ∧
      ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) ∧
      Targets.AllPairs f512 ∧
      U02CM.target f512 false true ≤ 4 * U02CM.scale 512 1 ∧
      expCost (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
          (U02C10.gcost f512 P0 mT0 mC0 (rN 512))
          (U02C10.listProgP f512 (Finset.univ : Finset (Fin 512))) ≤
        ENNReal.ofReal (4 * U02C10.runConst R0 mT0 C_F0 * U02CM.scale 512 1)) := by
  have hN : 12 ≤ (512 : ℕ) := by norm_num
  have hCF : 0 ≤ C_F0 := by unfold C_F0 P0 mC0; positivity
  have hH : U02C10.H_Level f512 aL_exact512 τ0 U02C10.levelNone := hLevel_aL_exact512 le_rfl
  have hτ : τ0 ≤ 1 / 20 := by unfold τ0; norm_num
  have hFejer : U02C10.I_Fejer20 U02C10.levelNone := U02C10.i_fejer20_exact
  have hna : ∀ D ⊆ (Finset.univ : Finset (Fin 512)), ∀ r, NegAssocSample D r :=
    negAssocSample_univ 512
  have hmain := U02C10.listing_main f512 hN hCF hH hτ hFejer hna
    hRadix_P0 hBBHT_P0 hT_δ0 hC_δ0 hRun_instance hRunP_instance hLow_revealEnvC10
  have hK1 : ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hprom := hmain.2.2.1 1 le_rfl hK1 promised_1_f512
  exact ⟨⟨hN, hCF, hH, hτ, hFejer, hna, hRadix_P0, hBBHT_P0, hT_δ0, hC_δ0,
      hRun_instance, hRunP_instance, hLow_revealEnvC10⟩,
    hmain, failBound_lt_one, ⟨promised_1_f512, hK1, hprom⟩⟩

/-- **Joint non-vacuity instance of `U02C10.listing_main_glue`.**
At the same concrete parameter point, every hypothesis of `U02C10.listing_main_glue` holds
simultaneously, yielding its full conclusion (including the correctness bound for `listProgP`
at `K = 1`) with failure-probability bound strictly less than `1`. -/
theorem listing_main_glue_instance :
    (12 ≤ (512 : ℕ) ∧
      U02C10.H_Level f512 aL_exact512 τ0 U02C10.levelNone ∧
      τ0 ≤ 1 / 20 ∧
      (∀ D ⊆ (Finset.univ : Finset (Fin 512)), ∀ r, NegAssocSample D r) ∧
      U02C10.H_Radix P0 R0 ∧
      U02C10.H_BBHT f512 aG_exact512 P0 B0 δ0 ∧
      ENNReal.ofReal (Real.exp (-(mT0 : ℝ) / 24000)) ≤ δ0 ∧
      ENNReal.ofReal ((2 / 3 : ℝ) ^ mC0) ≤ δ0 ∧
      ((U02C10.badCoeff P0 512 mT0 mC0 (U02C10.glueWF P0 mC0 512) : ℕ) : ℝ≥0∞) * δ0 ≤ 1 ∧
      U02C10.H_LZ (U02C10.ProgAdm revealEnvC10)) ∧
    ((lawOut (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
          (listProg f512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
          {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} ≤
        ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 ∧
      U02C10.I_Run f512 (Finset.univ : Finset (Fin 512)) aL_exact512 aG_exact512
        P0 R0 B0 mT0 mC0 C_F0 ∧
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) → U02C2.Promised K f512 →
        Targets.AllPairs f512 ∧
        U02CM.target f512 false true ≤ 4 * U02CM.scale 512 K ∧
        (lawOut (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
            (U02C10.listProgP f512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
            {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} ≤
          ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 ∧
        expCost (ansG f512 aL_exact512 aG_exact512 (rN 512) mT0 mC0)
            (U02C10.gcost f512 P0 mT0 mC0 (rN 512))
            (U02C10.listProgP f512 (Finset.univ : Finset (Fin 512))) ≤
          ENNReal.ofReal (4 * U02C10.runConst R0 mT0 C_F0 * U02CM.scale 512 K)) ∧
      U02C2.Cor2Lower (U02C10.ProgAdm revealEnvC10)) ∧
    ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ0 < 1 := by
  have hN : 12 ≤ (512 : ℕ) := by norm_num
  have hH : U02C10.H_Level f512 aL_exact512 τ0 U02C10.levelNone := hLevel_aL_exact512 le_rfl
  have hτ : τ0 ≤ 1 / 20 := by unfold τ0; norm_num
  have hna : ∀ D ⊆ (Finset.univ : Finset (Fin 512)), ∀ r, NegAssocSample D r :=
    negAssocSample_univ 512
  have hglue := U02C10.listing_main_glue f512 hN hH hτ hna
    hRadix_P0 hBBHT_P0 hT_δ0 hC_δ0 badCoeff_glue_le_one hLZ_revealEnvC10
  exact ⟨⟨hN, hH, hτ, hna, hRadix_P0, hBBHT_P0, hT_δ0, hC_δ0,
      badCoeff_glue_le_one, hLZ_revealEnvC10⟩,
    hglue, failBound_lt_one⟩

end JointInstances

/-! ### 4. Failing case: trivial failure-probability bound for large `δ` -/

section LargeDeltaFailing

/-- Every event under any `PMF` has outer measure at most `1`. -/
private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 := by
  calc μ.toOuterMeasure S
      = ∑' x, S.indicator μ x := PMF.toOuterMeasure_apply μ S
    _ ≤ ∑' x, μ x := ENNReal.tsum_le_tsum fun x => Set.indicator_apply_le fun _ => le_rfl
    _ = 1 := PMF.tsum_coe μ

/-- Whenever `δ ≥ 1 / 348180` at `N = 512`, `numStages 512 * stageBound 512 * δ ≥ 1`, so the
failure-probability bound of `U02C10.listing_main` is satisfied trivially by every probability
mass function on every event. -/
theorem large_delta_bound_trivial {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal (1 / 348180 : ℝ) ≤ δ) :
    1 ≤ ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ ∧
    ∀ (μ : PMF (St (Fin 512) (Fin 512))) (S : Set (St (Fin 512) (Fin 512))),
      μ.toOuterMeasure S ≤ ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ := by
  have hge : 1 ≤ ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ := by
    rw [numStages_512, stageBound_512]
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal (((10 * 34818 : ℕ) : ℝ) * (1 / 348180 : ℝ)) := by norm_num
      _ = ENNReal.ofReal ((10 * 34818 : ℕ) : ℝ) * ENNReal.ofReal (1 / 348180 : ℝ) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ((10 * 34818 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 348180 : ℝ) := by
          rw [ENNReal.ofReal_natCast]
      _ ≤ ((10 * 34818 : ℕ) : ℝ≥0∞) * δ := mul_le_mul' le_rfl hδ
  exact ⟨hge, fun μ S => (pmf_toOuterMeasure_le_one μ S).trans hge⟩

/-- **Concrete failing case for large `δ`:** at `N = 512`, `mT = 1`, `mC = 1`, taking the smallest
`δ` permitted by `hT`, namely `δ = ENNReal.ofReal (Real.exp (-1 / 24000))`:
1. `hT`, `hC`, and `H_BBHT` hold.
2. `1 ≤ numStages 512 * stageBound 512 * δ`, so the conclusion's failure-probability bound is
   trivial and is even satisfied by the always-failing distribution `PMF.pure (St.init Finset.univ)`
   (whose failure probability is `1`).
3. The side condition `badCoeff P0 512 1 1 (glueWF P0 1 512) * δ ≤ 1` of `U02C10.listing_main_glue`
   fails. -/
theorem large_delta_failing_case :
    let δ_big : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 : ℝ) / 24000))
    ENNReal.ofReal (Real.exp (-((1 : ℕ) : ℝ) / 24000)) ≤ δ_big ∧
    ENNReal.ofReal ((2 / 3 : ℝ) ^ (1 : ℕ)) ≤ δ_big ∧
    U02C10.H_BBHT f512 aG_exact512 P0 B0 δ_big ∧
    1 ≤ ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ_big ∧
    (PMF.pure (St.init (Finset.univ : Finset (Fin 512)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} = 1 ∧
    (PMF.pure (St.init (Finset.univ : Finset (Fin 512)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} ≤
      ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ_big ∧
    ¬ (((U02C10.badCoeff P0 512 1 1 (U02C10.glueWF P0 1 512) : ℕ) : ℝ≥0∞) * δ_big ≤ 1) := by
  intro δ_big
  have hexp_ge : (23999 / 24000 : ℝ) ≤ Real.exp (-(1 : ℝ) / 24000) := by
    have h := Real.add_one_le_exp (-(1 : ℝ) / 24000)
    linarith
  have hT : ENNReal.ofReal (Real.exp (-((1 : ℕ) : ℝ) / 24000)) ≤ δ_big := by
    simp [δ_big]
  have hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ (1 : ℕ)) ≤ δ_big := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_one]
    linarith
  have hδ_ge : ENNReal.ofReal (1 / 348180 : ℝ) ≤ δ_big := by
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have htriv := large_delta_bound_trivial hδ_ge
  have hfail1 : (PMF.pure (St.init (Finset.univ : Finset (Fin 512)))).toOuterMeasure
      {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) f512)} = 1 := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp [St.init]
  have hnot_bad : ¬ (((U02C10.badCoeff P0 512 1 1 (U02C10.glueWF P0 1 512) : ℕ) : ℝ≥0∞) * δ_big ≤ 1) := by
    intro hle
    have hbc_gt : 2 < U02C10.badCoeff P0 512 1 1 (U02C10.glueWF P0 1 512) := by
      unfold U02C10.badCoeff U02C10.glueWF U02C10.stageWorst U02C10.stepWorst P0
      dsimp only
      rw [numStages_512, stageBound_512, clog_8193]
      norm_num
    have hbc_r : (2 : ℝ) < (U02C10.badCoeff P0 512 1 1 (U02C10.glueWF P0 1 512) : ℝ) := by
      exact_mod_cast hbc_gt
    dsimp only [δ_big] at hle
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
    nlinarith
  exact ⟨hT, hC, ⟨U02C10.groverSpec_aG_fOne512 δ_big, le_rfl⟩, htriv.1, hfail1,
    htriv.2 _ _, hnot_bad⟩

end LargeDeltaFailing

end U02NV
