import U02C10_Main
import U02C8L_Link
import U02C4_Main
import U02C5_Main
import U02C6_Main
import U02C9_Main
import U02C3_Main

/-!
# Glue assembly of the main collision-listing theorem

This module connects the decoupled interface definitions in `U02C10_Iface` to the concrete
definitions and proved theorems across `U02C8L_Link`, `U02C4_Main`, `U02C5_Main`, `U02C6_Main`,
`U02C9_Main`, and `U02C3_Main`:
1. Proves exact equalities (`rfl` / `Iff.rfl`, plus nominal structure conversions for `Prm` and
   `ProgEnv`) between the local interfaces and their concrete counterparts.
2. Bridges `U02C8L.level_of_pub_exact` -> `U02C4` -> `U02C5.I_Search` -> `U02C6.I_Finds` /
   `U02C6.I_FindsP` -> `U02C6.listProg_expCost` / `U02C6.listProgP_expCost_general` /
   `U02C6.listProgP_correct`, and `U02C9.i_lower_prog`.
3. Plugs all proved components into `U02C10.listing_main`, `U02C10.cor2_upper_nonfree`, and
   `U02C10.alternate_min`, obtaining `listing_main_glue`, `cor2_upper_nonfree_glue`, and
   `alternate_min_glue` solely from the named published-result hypotheses (`H_Level`,
   `NegAssocSample`, `H_Radix`, `H_BBHT`, `H_LZ`, and `H_AlgB` for alternation).
4. Collects the componentwise non-vacuity witnesses (`component_nonvac`) and the zero-query
   failing case (`glue_failing_zeroQuery`).
-/

namespace U02C10

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-! ### 1. Exact interface equivalences -/

section IfaceEquiv

/-- Convert `U02C10.Prm` to `U02C4.Prm`. -/
def toC4Prm (P : Prm) : U02C4.Prm := ⟨P.κ, P.B, P.C₁, P.T₁⟩

/-- Convert `U02C10.Prm` to `U02C5.Prm`. -/
def toC5Prm (P : Prm) : U02C5.Prm := ⟨P.κ, P.B, P.C₁, P.T₁⟩

/-- Convert `U02C10.Prm` to `U02C6.Prm`. -/
def toC6Prm (P : Prm) : U02C6.Prm := ⟨P.κ, P.B, P.C₁, P.T₁⟩

/-- Convert `U02C10.ProgEnv` to `U02C9.ProgEnv`. -/
def toC9Env (E : ProgEnv) : U02C9.ProgEnv := ⟨E.ans, E.cost, E.zero_indep⟩

theorem gcost_eq_C4 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) :
    gcost f P mT mC rr = U02C4.gcost f (toC4Prm P) mT mC rr := by
  funext q; cases q <;> rfl

theorem gcost_eq_C5 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) :
    gcost f P mT mC rr = U02C5.gcost f (toC5Prm P) mT mC rr := by
  funext q; cases q <;> rfl

theorem gcost_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) :
    gcost f P mT mC rr = U02C6.gcost f (toC6Prm P) mT mC rr := by
  funext q; cases q <;> rfl

theorem levelAmp_eq_C8 : levelAmp = U02C8.levelAmp := rfl

theorem levelNone_eq_C8 : levelNone = U02C8.levelNone := rfl

theorem levelNone_eq_C7 : levelNone = U02C7.levelNone := U02C8L.levelNone_eq

theorem I_Level_iff_C8 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) :
    I_Level f aL ↔ U02C8.I_Level f aL := Iff.rfl

theorem I_Level_iff_C4 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) :
    I_Level f aL ↔ U02C4.I_Level f aL := Iff.rfl

theorem I_Level_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) :
    I_Level f aL ↔ U02C6.I_Level f aL := Iff.rfl

theorem H_Level_iff_C8 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) (τ : ℝ) (ln : ℝ → ℕ → ℝ) :
    H_Level f aL τ ln ↔ U02C8.H_Level f aL τ ln := Iff.rfl

theorem H_Radix_iff_C6 (P : Prm) (R : ℕ) :
    H_Radix P R ↔ U02C6.H_Radix (toC6Prm P) R := Iff.rfl

theorem H_BBHT_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (B₀ : ℕ) (δ : ℝ≥0∞) :
    H_BBHT f aG P B₀ δ ↔ U02C6.H_BBHT f aG (toC6Prm P) B₀ δ := Iff.rfl

theorem searchThreshold_eq_C4 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D : Finset α) (s : ℕ) :
    searchThreshold f D s = U02C4.searchThreshold f D s := rfl

theorem I_Search_iff_C4 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ) :
    I_Search f aL aG P rr mT mC ↔ U02C4.I_Search f aL aG (toC4Prm P) rr mT mC := by
  unfold I_Search U02C4.I_Search
  rw [gcost_eq_C4]
  rfl

theorem RemInv_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) (y : St α β) :
    RemInv f D₀ y ↔ U02C6.RemInv f D₀ y := Iff.rfl

theorem remRoot_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : St α β) :
    remRoot f y = U02C6.remRoot f y := rfl

theorem remMass_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : St α β) :
    remMass f y = U02C6.remMass f y := rfl

theorem scanPot_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) (N : ℕ) (y : St α β) :
    scanPot f D₀ N y = U02C6.scanPot f D₀ N y := rfl

theorem pot_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (groverOn : Bool) (y : St α β) :
    pot f D₀ N P groverOn y = U02C6.pot f D₀ N (toC6Prm P) groverOn y := rfl

theorem extractedTable_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (X : Finset α) :
    extractedTable f X = U02C6.extractedTable f X := rfl

theorem findLoopP_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (N i r I fuel : ℕ) (y : St α β) (s : ℕ) :
    findLoopP f N i r I fuel y s = U02C6.findLoopP f N i r I fuel y s := by
  induction fuel generalizing y s with
  | zero => rfl
  | succ fuel ih =>
    unfold findLoopP U02C6.findLoopP
    congr 1
    funext o
    cases o with
    | none => rfl
    | some X =>
      dsimp only
      rw [extractedTable_eq_C6]
      congr 1
      funext T
      split_ifs
      · rfl
      · congr 1
        funext u
        exact ih _ _
      · exact ih _ _

theorem stageP_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (N i : ℕ) (y : St α β) :
    stageP f N i y = U02C6.stageP f N i y := by
  unfold stageP U02C6.stageP
  split_ifs with h1 h2
  · rfl
  · rfl
  · congr 1
    funext ok
    split_ifs
    · congr 1
      funext u
      exact findLoopP_eq_C6 f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
    · rfl

theorem listProgP_eq_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) :
    listProgP f D₀ = U02C6.listProgP f D₀ := by
  unfold listProgP U02C6.listProgP
  have hstep : (fun i y => stageP f D₀.card i y) = (fun i y => U02C6.stageP f D₀.card i y) := by
    funext i y
    exact stageP_eq_C6 f D₀.card i y
  rw [hstep]

theorem AllTwo_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) :
    AllTwo f D₀ ↔ U02C6.AllTwo f D₀ := Iff.rfl

theorem stageConst_eq_C6 (R mT : ℕ) (C_F : ℝ) :
    stageConst R mT C_F = U02C6.stageConst R mT C_F := rfl

theorem runConst_eq_C6 (R mT : ℕ) (C_F : ℝ) :
    runConst R mT C_F = U02C6.runConst R mT C_F := rfl

theorem stepWorst_eq_C6 (P : Prm) (N mC : ℕ) :
    stepWorst P N mC = U02C6.stepWorst (toC6Prm P) N mC := rfl

theorem stageWorst_eq_C6 (P : Prm) (N mT mC : ℕ) :
    stageWorst P N mT mC = U02C6.stageWorst (toC6Prm P) N mT mC := rfl

theorem badCoeff_eq_C6 (P : Prm) (N mT mC W_F : ℕ) :
    badCoeff P N mT mC W_F = U02C6.badCoeff (toC6Prm P) N mT mC W_F := rfl

theorem I_Finds_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (δ : ℝ≥0∞) (C_F : ℝ) (W_F : ℕ) :
    I_Finds f D₀ aL aG P mT mC δ C_F W_F ↔
      U02C6.I_Finds f D₀ aL aG (toC6Prm P) mT mC δ C_F W_F := by
  unfold I_Finds U02C6.I_Finds
  rw [gcost_eq_C6]
  rfl

theorem I_FindsP_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (δ : ℝ≥0∞) (C_F : ℝ) (W_F : ℕ) :
    I_FindsP f D₀ aL aG P mT mC δ C_F W_F ↔
      U02C6.I_FindsP f D₀ aL aG (toC6Prm P) mT mC δ C_F W_F := by
  unfold I_FindsP U02C6.I_FindsP
  rw [gcost_eq_C6]
  have hfl : ∀ i y,
      findLoopP f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) (2 * 2 ^ i) y (rN D₀.card i) =
      U02C6.findLoopP f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) (2 * 2 ^ i) y (rN D₀.card i) :=
    fun i y => findLoopP_eq_C6 _ _ _ _ _ _ _ _
  constructor
  · intro h i y hlt hctx hlinv hrem
    rw [← hfl i y]
    exact h i y hlt hctx hlinv hrem
  · intro h i y hlt hctx hlinv hrem
    rw [hfl i y]
    exact h i y hlt hctx hlinv hrem

theorem I_Run_iff_C6 {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (R B₀ mT mC : ℕ) (C_F : ℝ) :
    I_Run f D₀ aL aG P R B₀ mT mC C_F ↔
      U02C6.I_Run f D₀ aL aG (toC6Prm P) R B₀ mT mC C_F := by
  unfold I_Run U02C6.I_Run
  rw [gcost_eq_C6]
  rfl

theorem ProgAdm_eq_C9 (E : ProgEnv) : ProgAdm E = U02C9.ProgAdm (toC9Env E) := rfl

theorem H_LZ_iff_C9 (Adm : U02C2.AlgModel) : H_LZ Adm ↔ U02C9.H_LZ Adm := Iff.rfl

theorem I_Lower_iff_C9 (E : ProgEnv) : I_Lower E ↔ U02C9.I_Lower (toC9Env E) := Iff.rfl

theorem I_Lower_ex_iff_C9 : I_Lower_ex ↔ U02C9.I_Lower_ex := Iff.rfl

end IfaceEquiv

/-! ### 2. Exact-law Fejer bound and level specification -/

section LevelBridge

/-- The exact finite-sum phase-estimation law `levelNone` satisfies `I_Fejer20` (via `U02C7.fejer_ok`). -/
theorem i_fejer20_exact : I_Fejer20 levelNone := by
  intro ε i hε0 hε1 hi
  rw [levelNone_eq_C7]
  exact U02C7.fejer_ok ε i hε0 hε1 hi

/-- Combined level specification from `H_Level f aL τ levelNone` with `τ ≤ 1 / 20`
(via `U02C8L.level_of_pub_exact`). -/
theorem i_level_of_exact {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) :
    I_Level f aL :=
  U02C8L.level_of_pub_exact hH hτ

end LevelBridge

/-! ### 3. Bridge from `U02C4` search bounds to `U02C5.I_Search` -/

section SearchBridge

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Under `CertApp f N D s I` and `1 ≤ (classes D f).card`, the marked fraction is strictly
positive and the level threshold satisfies `U02C4.searchThreshold f D s ≤ I`. -/
theorem certApp_threshold_le {f : α → β} {N : ℕ} {D : Finset α} {s I : ℕ}
    (hcert : CertApp f N D s I) (hL : 1 ≤ (classes D f).card) :
    0 < markedFrac f D s ∧ U02C4.searchThreshold f D s ≤ I := by
  obtain ⟨hs2, hsD, hDN, hi, hε1⟩ := hcert
  have hl2 := lemma2 (f := f) hs2 hsD hL
  have hq := pairProb_ge hs2 hsD
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hD0 : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hN : (s : ℝ) ≤ N := by exact_mod_cast hsD.trans hDN
  have hN0 : (0 : ℝ) < N := by linarith
  set ε := markedFrac f D s with hε
  have hqq : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ pairProb D.card s := by
    refine le_trans ?_ hq
    have hDN' : (D.card : ℝ) ≤ N := by exact_mod_cast hDN
    gcongr
  have hLq : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ ((classes D f).card : ℝ) * pairProb D.card s := by
    have : (1 : ℝ) ≤ (classes D f).card := by exact_mod_cast hL
    have hp0 : 0 ≤ pairProb D.card s := le_trans (by positivity) hq
    nlinarith
  have hsmall : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hmin : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ min 1 (((classes D f).card : ℝ) * pairProb D.card s) :=
    le_min hsmall hLq
  have hεlow : (s : ℝ) ^ 2 / (4 * N ^ 2) ≤ ε := by
    have h2 : (s : ℝ) ^ 2 / (2 * N ^ 2) / 2 ≤
        min 1 (((classes D f).card : ℝ) * pairProb D.card s) / 2 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    refine le_trans (le_of_eq ?_) (h2.trans hl2)
    field_simp
    ring
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεlow
  have hsq : (s : ℝ) / (2 * N) ≤ Real.sqrt ε := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow]
    refine le_trans (le_of_eq ?_) hεlow
    field_simp
    ring
  have hθ : Real.sqrt ε ≤ Real.arcsin (Real.sqrt ε) := by
    have hpos := Real.arcsin_pos.2 (Real.sqrt_pos.2 hε0)
    have := Real.sin_le hpos.le
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε])
      (by rw [Real.sqrt_le_one]; linarith)] at this
  have hI_lt : (1 / 2 : ℝ) ^ I < Real.arcsin (Real.sqrt ε) / 4 := by
    have h2i : (1 / 2 : ℝ) ^ I = 1 / 2 ^ I := by rw [one_div_pow]
    rw [h2i]
    have hpow : (0 : ℝ) < 2 ^ I := by positivity
    have h1 : 1 / (2 : ℝ) ^ I < (s : ℝ) / (8 * N) := by
      rw [div_lt_div_iff₀ hpow (by positivity)]
      nlinarith
    have h3 : (s : ℝ) / (8 * N) = (s : ℝ) / (2 * N) / 4 := by field_simp; ring
    have h4 := hsq.trans hθ
    rw [h3] at h1
    linarith
  exact ⟨hε0, U02C4.searchThreshold_le_of_lt hε0 hI_lt⟩

/-- Above the threshold level (`searchThreshold f D s ≤ I`), the certification decay factor
satisfies `(2/3)^(2 (I + 1 - i₁)) * 2^I ≤ 4 / √ε`. -/
theorem cert_decay_le_four {f : α → β} {D : Finset α} {s I : ℕ}
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2)
    (hle : U02C4.searchThreshold f D s ≤ I) :
    (2 / 3 : ℝ) ^ (2 * (I + 1 - U02C4.searchThreshold f D s)) * (2 : ℝ) ^ I ≤
      4 / Real.sqrt (markedFrac f D s) := by
  set i₁ := U02C4.searchThreshold f D s
  set k := I - i₁
  have hI : I = i₁ + k := by omega
  have hsub : I + 1 - i₁ = k + 1 := by omega
  have hpow := U02C4.searchThreshold_pow_le hε0 hε1
  rw [hsub, hI, pow_add]
  have hident : (2 / 3 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ k) =
      ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by
    have h1 : (2 / 3 : ℝ) ^ (2 * (k + 1)) = (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ k := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, pow_mul]
      norm_num
    rw [h1]
    have h2 : (4 / 9 : ℝ) ^ k * (2 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    calc (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ k * ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ k)
        = (4 / 9 : ℝ) * ((4 / 9 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by ring
      _ = ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁ := by rw [h2]
  rw [hident]
  have hk : (8 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfac : (4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k ≤ 4 / 9 := by linarith
  have hsq0 : 0 < Real.sqrt (markedFrac f D s) := Real.sqrt_pos.2 hε0
  calc ((4 / 9 : ℝ) * (8 / 9 : ℝ) ^ k) * (2 : ℝ) ^ i₁
      ≤ (4 / 9 : ℝ) * (2 : ℝ) ^ i₁ := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ ≤ (4 / 9 : ℝ) * (8 / Real.sqrt (markedFrac f D s)) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (32 / 9 : ℝ) / Real.sqrt (markedFrac f D s) := by ring
    _ ≤ 4 / Real.sqrt (markedFrac f D s) :=
        div_le_div_of_nonneg_right (by norm_num) hsq0.le

/-- Derives `U02C5.I_Search` from `I_Level` using `U02C4.searchP_expCost_eq`,
`U02C4.searchLoop_lawOut_none_le`, and `cert_decay_le_four`. -/
theorem i_search_C5_of_level {f : α → β}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    (P : Prm) (rr : ℕ → ℕ) (mT mC N : ℕ)
    (hL : I_Level f aL) :
    U02C5.I_Search f aL aG (toC5Prm P) rr mT mC N := by
  intro D s I hcert hLcard
  obtain ⟨hε0, hle⟩ := certApp_threshold_le hcert hLcard
  have hε1 : markedFrac f D s ≤ 1 / 2 := hcert.2.2.2.2
  have hgcost : U02C5.gcost f (toC5Prm P) mT mC rr = U02C4.gcost f (toC4Prm P) mT mC rr := by
    rw [← gcost_eq_C5, gcost_eq_C4]
  rw [hgcost, U02C4.searchP_expCost_eq]
  have h1 : expCost aL (levelCost P.κ) (searchLoop D s 1 I) ≤
      ENNReal.ofReal (136 * ((P.κ * (Nat.sqrt s + 1) : ℕ) : ℝ) / Real.sqrt (markedFrac f D s)) :=
    search_expCost hL.1 P.κ D s hε0 hε1 I
  have hdec := cert_decay_le_four hε0 hε1 hle
  have h2 : lawOut aL (searchLoop D s 1 I) none * ((mC * levelCost P.κ ⟨D, s, I⟩ : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (4 * (mC : ℝ) * ((P.κ * (Nat.sqrt s + 1) : ℕ) : ℝ) /
        Real.sqrt (markedFrac f D s)) := by
    refine (mul_le_mul' (U02C4.searchLoop_lawOut_none_le hL.1 hε0 hε1 I) le_rfl).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold levelCost
    push_cast
    calc (2 / 3 : ℝ) ^ (2 * (I + 1 - U02C4.searchThreshold f D s)) *
            ((mC : ℝ) * ((P.κ : ℝ) * (2 : ℝ) ^ I * ((Nat.sqrt s : ℝ) + 1)))
        = ((mC : ℝ) * ((P.κ : ℝ) * ((Nat.sqrt s : ℝ) + 1))) *
            ((2 / 3 : ℝ) ^ (2 * (I + 1 - U02C4.searchThreshold f D s)) * (2 : ℝ) ^ I) := by ring
      _ ≤ ((mC : ℝ) * ((P.κ : ℝ) * ((Nat.sqrt s : ℝ) + 1))) *
            (4 / Real.sqrt (markedFrac f D s)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = 4 * (mC : ℝ) * ((P.κ : ℝ) * ((Nat.sqrt s : ℝ) + 1)) /
            Real.sqrt (markedFrac f D s) := by ring
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [toC5Prm]
  push_cast
  ring

end SearchBridge

/-! ### 4. Bridge from `U02C5` to `U02C6.I_Finds` and `U02C6.I_FindsP` -/

section FindsBridge

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Query cost charging only classical domain scans `GQ.read D`. -/
def readCost : GQ α β → ℕ
  | .read D => D.card
  | _       => 0

private theorem expTotal_query_pure {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (φ : σ → ℝ≥0∞)
    (q : Q) (k : R q → Prog Q R σ) (a : R q)
    (hq : ans q = PMF.pure a) :
    U02C5.expTotal ans cost φ (Prog.query q k) =
      (cost q : ℝ≥0∞) + U02C5.expTotal ans cost φ (k a) := by
  rw [U02C5.expTotal_query, hq, tsum_eq_single a]
  · rw [PMF.pure_apply_self, one_mul]
  · intro b hb; rw [PMF.pure_apply_of_ne _ _ hb, zero_mul]

/-- Additivity of `expCost` in the query cost function. -/
theorem expCost_add_cost {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (c₁ c₂ : Q → ℕ) (p : Prog Q R σ) :
    expCost ans (fun q => c₁ q + c₂ q) p = expCost ans c₁ p + expCost ans c₂ p := by
  induction p with
  | pure a => simp [expCost_pure]
  | query q k ih =>
    simp only [expCost_query]
    have hstep : ∀ r, ans q r * ((((c₁ q + c₂ q : ℕ) : ℝ≥0∞)) +
          expCost ans (fun q' => c₁ q' + c₂ q') (k r)) =
        ans q r * ((c₁ q : ℝ≥0∞) + expCost ans c₁ (k r)) +
        ans q r * ((c₂ q : ℝ≥0∞) + expCost ans c₂ (k r)) := by
      intro r
      rw [ih r, Nat.cast_add]
      ring
    simp_rw [hstep]
    rw [ENNReal.tsum_add]

omit [DecidableEq α] in
theorem gcost_eq_gen_false_add_read (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) :
    U02C6.gcost f (toC6Prm P) mT mC rr =
      fun q => U02C5.gcostGen f (toC5Prm P) mT mC rr false q + readCost q := by
  funext q
  cases q <;> simp [U02C6.gcost, U02C5.gcostGen, readCost, toC6Prm, toC5Prm]

omit [DecidableEq α] in
theorem pot_eq_remPot_add_scanPot (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (y : St α β) :
    U02C6.pot f D₀ N (toC6Prm P) true y =
      U02C5.remPot f (toC5Prm P) N y.D + U02C6.scanPot f D₀ N y := by
  unfold U02C6.pot U02C5.remPot U02C6.remRoot U02C6.remMass U02C5.groverPot U02C5.classElems
  dsimp only [toC6Prm, toC5Prm]
  simp only [↓reduceIte, Nat.cast_sum]
  have hroot : Real.sqrt (N : ℝ) * ∑ u ∈ classes y.D f, Real.sqrt ((cls y.D f u).card : ℝ) =
      ∑ u ∈ classes y.D f, Real.sqrt ((N : ℝ) * ((cls y.D f u).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
  rw [mul_assoc, hroot]

omit [DecidableEq α] [DecidableEq β] in
private theorem embed_readCost_costLE {γ : Type} (p : Prog (LQ α) (LR α) γ) :
    CostLE (readCost (α := α) (β := β)) (embed p : GProg α β γ) 0 := by
  induction p with
  | pure a => exact CostLE.pure a 0
  | query q k ih => exact CostLE.query (GQ.lvl q) _ 0 le_rfl fun r => ih r

omit [DecidableEq α] [DecidableEq β] in
private theorem searchP_readCost_costLE (D : Finset α) (s I : ℕ) :
    CostLE (readCost (α := α) (β := β)) (searchP D s I) 0 := by
  unfold searchP
  rw [show (0 : ℕ) = 0 + 0 by rfl]
  refine costLE_bind readCost (embed_readCost_costLE _) fun o => ?_
  cases o with
  | some X => exact CostLE.pure (some X) 0
  | none => exact CostLE.query (GQ.cert D s I) _ 0 le_rfl fun r => CostLE.pure r 0

private theorem findLoop_readCost_costLE (f : α → β) (N i r I : ℕ) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ), y.D.card ≤ N →
      CostLE (readCost (α := α) (β := β)) (findLoop f N i r I fuel y s) N := by
  intro fuel
  induction fuel with
  | zero =>
    intro y s _
    exact CostLE.pure y N
  | succ fuel ih =>
    intro y s hDN
    have hmain : CostLE (readCost (α := α) (β := β)) (findLoop f N i r I (fuel + 1) y s) (0 + N) := by
      rw [findLoop]
      refine costLE_bind readCost (searchP_readCost_costLE y.D s I) fun o => ?_
      cases o with
      | none => exact CostLE.pure { y with fin := true } N
      | some X =>
        refine CostLE.query (GQ.grover y.D (X.image f)) _ N (Nat.zero_le N) fun T => ?_
        have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
          (Finset.card_le_card Finset.sdiff_subset).trans hDN
        simp only [readCost, Nat.sub_zero]
        split_ifs with hA hB
        · exact CostLE.query (GQ.read _) _ N hcard' fun _ => CostLE.pure _ _
        · refine CostLE.query (GQ.setup _ i) _ N (Nat.zero_le N) fun _ => ?_
          simpa [readCost] using ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hcard'
        · exact ih ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card) hcard'
    rwa [Nat.zero_add] at hmain

private theorem findLoop_cont_readCost_costLE (f : α → β) (N i r I fuel : ℕ)
    (y : St α β) (s : ℕ) (hDN : y.D.card ≤ N) (o : Option (Finset α)) :
    CostLE (readCost (α := α) (β := β))
      (match o with
       | none => Prog.pure { y with fin := true }
       | some X =>
         Prog.query (GQ.grover y.D (X.image f)) fun T =>
           if 2 * (y.D \ T.biUnion Prod.snd).card < N then
             scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
           else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
             Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
               findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
           else findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))
      N := by
  cases o with
  | none => exact CostLE.pure _ N
  | some X =>
    refine CostLE.query (GQ.grover y.D (X.image f)) _ N (Nat.zero_le N) fun T => ?_
    have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
      (Finset.card_le_card Finset.sdiff_subset).trans hDN
    simp only [readCost, Nat.sub_zero]
    split_ifs with hA hB
    · exact CostLE.query (GQ.read _) _ N hcard' fun _ => CostLE.pure _ _
    · refine CostLE.query (GQ.setup _ i) _ N (Nat.zero_le N) fun _ => ?_
      simpa [readCost] using
        findLoop_readCost_costLE f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hcard'
    · exact findLoop_readCost_costLE f N i r I fuel
        ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card) hcard'

private theorem findLoop_grover_cont_readCost_costLE (f : α → β) (N i r I fuel : ℕ)
    (y : St α β) (s : ℕ) (X : Finset α) (hDN : y.D.card ≤ N) (T : Finset (β × Finset α)) :
    CostLE (readCost (α := α) (β := β))
      (if 2 * (y.D \ T.biUnion Prod.snd).card < N then
         scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
       else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
         Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
           findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
       else findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card))
      N := by
  have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N :=
    (Finset.card_le_card Finset.sdiff_subset).trans hDN
  split_ifs with hA hB
  · exact CostLE.query (GQ.read _) _ N hcard' fun _ => CostLE.pure _ _
  · refine CostLE.query (GQ.setup _ i) _ N (Nat.zero_le N) fun _ => ?_
    simpa [readCost] using
      findLoop_readCost_costLE f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hcard'
  · exact findLoop_readCost_costLE f N i r I fuel
      ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card) hcard'

omit [DecidableEq α] [DecidableEq β] in
private theorem scanPot_le_N (f : α → β) (D₀ : Finset α) (N : ℕ) (z : St α β) :
    ENNReal.ofReal (U02C6.scanPot f D₀ N z) ≤ (N : ℝ≥0∞) := by
  unfold U02C6.scanPot
  split_ifs
  · rw [ENNReal.ofReal_natCast]
  · simp

private theorem lt_four_Kc_of_drop {f : α → β} {D₀ : Finset α} {N : ℕ} {y' : St α β}
    (hNeq : D₀.card = N) (hsub : y'.D ⊆ D₀) (hdom : U02C5.DomClean f D₀ y')
    (hA : 2 * y'.D.card < N) : N < 4 * Kc f D₀ := by
  have hrem_card : (D₀ \ y'.D).card = N - y'.D.card := by
    rw [Finset.card_sdiff_of_subset hsub, hNeq]
  have hrem_sub : D₀ \ y'.D ⊆ (classes D₀ f).biUnion (cls D₀ f) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_biUnion.2 ⟨f x, hdom x hx.1 hx.2, mem_cls.2 ⟨hx.1, rfl⟩⟩
  have hrem_le : (D₀ \ y'.D).card ≤ 2 * Kc f D₀ :=
    (Finset.card_le_card hrem_sub).trans (Finset.card_biUnion_le.trans (classElems_le D₀ f))
  omega

/-- Telescoping bound for the classical domain-scan cost plus `U02C6.scanPot` across `findLoop`. -/
theorem findLoop_read_scanPot {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {rr : ℕ → ℕ} {mT mC N i r : ℕ} {δ : ℝ≥0∞}
    (hNeq : D₀.card = N)
    (hG : GroverSpec f aG δ)
    (hans : U02C5.GoodLoopAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ) :
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ),
      SatInv f D₀ y → y.fin = false → U02C5.DomClean f D₀ y →
      U02C5.expTotal (ansG f aL aG rr mT mC) readCost
        (fun z => ENNReal.ofReal (U02C6.scanPot f D₀ N z))
        (findLoop f N i r (Ist N r) fuel y s) ≤
      ENNReal.ofReal (U02C6.scanPot f D₀ N y) +
        (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) * ((2 * N : ℕ) : ℝ≥0∞) := by
  set ans := ansG f aL aG rr mT mC
  set I := Ist N r
  set φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (U02C6.scanPot f D₀ N z)
  set W : ℝ≥0∞ := ((2 * N : ℕ) : ℝ≥0∞)
  have hW_eq : (N : ℝ≥0∞) + (N : ℝ≥0∞) = W := by
    dsimp only [W]; push_cast; ring
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _ _
    rw [findLoop, U02C5.expTotal_pure]
    exact le_self_add
  | succ fuel ih =>
    intro y s hSat hnf hdom
    have hDN : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hSat.sub
    rw [findLoop]
    set k₁ : Option (Finset α) → GProg α β (St α β) := fun o =>
      match o with
      | none => Prog.pure { y with fin := true }
      | some X =>
        Prog.query (GQ.grover y.D (X.image f)) fun T =>
          if 2 * (y.D \ T.biUnion Prod.snd).card < N then
            scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
          else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
            Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
          else
            findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
    have hsp0 : expCost ans readCost (searchP y.D s I) = 0 :=
      le_antisymm (by simpa using expCost_le_of_costLE ans readCost (searchP_readCost_costLE y.D s I))
        zero_le
    have hbad_sp : (lawOut ans (searchP y.D s I)).toOuterMeasure {o | ¬ SearchPost f N y.D s I o} ≤
        ((1 + 2 * I : ℕ) : ℝ≥0∞) * δ :=
      U02C5.searchP_fail_le hans y.D s I
    have hk₁_W : ∀ o ∈ (lawOut ans (searchP y.D s I)).support,
        U02C5.expTotal ans readCost φ (k₁ o) ≤ W := by
      intro o _
      rw [← hW_eq]
      exact U02C5.expTotal_le_of_costLE ans readCost
        (findLoop_cont_readCost_costLE f N i r I fuel y s hDN o)
        (fun z _ => scanPot_le_N f D₀ N z)
    set b₁ : ℝ≥0∞ := φ y + (((fuel * (2 * I + 2) + 1 : ℕ) : ℝ≥0∞) * δ) * W
    have hk₁_G : ∀ o ∈ ({o | SearchPost f N y.D s I o} : Set (Option (Finset α))),
        U02C5.expTotal ans readCost φ (k₁ o) ≤ b₁ := by
      intro o ho
      cases o with
      | none =>
        dsimp only [k₁]
        rw [U02C5.expTotal_pure]
        have hzero : φ { y with fin := true } = 0 := by simp [φ, U02C6.scanPot]
        rw [hzero]
        exact zero_le
      | some X =>
        have hX : Sound f y.D s X := ho.1 X rfl
        set y' := stepState f y X with hy'
        have hSat' : SatInv f D₀ y' := stepState_inv hSat hX
        have hdom' : U02C5.DomClean f D₀ y' := U02C5.domClean_step hSat hdom hX
        have hφ_eq : φ y' = φ y := by
          simp [φ, U02C6.scanPot, hnf, hy', stepState]
        set U := X.image f
        set k₂ : Finset (β × Finset α) → GProg α β (St α β) := fun T =>
          if 2 * (y.D \ T.biUnion Prod.snd).card < N then
            scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
          else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
            Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
              findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
          else
            findLoop f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
        set b₂ : ℝ≥0∞ := φ y + (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W
        have hk₂_W : ∀ T ∈ (ans (GQ.grover y.D U)).support,
            U02C5.expTotal ans readCost φ (k₂ T) ≤ W := by
          intro T _
          rw [← hW_eq]
          exact U02C5.expTotal_le_of_costLE ans readCost
            (findLoop_grover_cont_readCost_costLE f N i r I fuel y s X hDN T)
            (fun z _ => scanPot_le_N f D₀ N z)
        have hk₂_G : ∀ T ∈ ({T | T = groverAns y.D f U} : Set (Finset (β × Finset α))),
            U02C5.expTotal ans readCost φ (k₂ T) ≤ b₂ := by
          intro T hT
          have hTeq : T = groverAns y.D f U := hT
          subst hTeq
          dsimp only [k₂]
          by_cases hA : 2 * (y.D \ (groverAns y.D f U).biUnion Prod.snd).card < N
          · simp only [hA, ↓reduceIte]
            change U02C5.expTotal ans readCost φ (scanP y') ≤ b₂
            rw [scanP, expTotal_query_pure ans readCost φ (GQ.read y'.D) _ (table y'.D f) rfl]
            rw [U02C5.expTotal_pure]
            have hzero : φ ⟨∅, y'.out ∪ table y'.D f, true⟩ = 0 := by simp [φ, U02C6.scanPot]
            rw [hzero, add_zero]
            have hlt4K : N < 4 * Kc f D₀ :=
              lt_four_Kc_of_drop hNeq hSat'.sub hdom' (by simpa [hy', stepState] using hA)
            have hφy : φ y = (N : ℝ≥0∞) := by
              simp [φ, U02C6.scanPot, hnf, hlt4K]
            have hy'N : y'.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hSat'.sub
            refine le_trans ?_ le_self_add
            rw [hφy]
            change (y'.D.card : ℝ≥0∞) ≤ (N : ℝ≥0∞)
            exact_mod_cast hy'N
          · simp only [hA, ↓reduceIte]
            by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
            · simp only [hB, ↓reduceIte]
              change U02C5.expTotal ans readCost φ
                (Prog.query (GQ.setup y'.D i) fun _ => findLoop f N i r I fuel y' r) ≤ b₂
              rw [expTotal_query_pure ans readCost φ (GQ.setup y'.D i) _ () rfl]
              simp only [readCost, Nat.cast_zero, zero_add]
              have hih : U02C5.expTotal ans readCost φ (findLoop f N i r I fuel y' r) ≤
                  φ y' + (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W :=
                ih y' r hSat' rfl hdom'
              rwa [hφ_eq] at hih
            · simp only [hB, ↓reduceIte]
              change U02C5.expTotal ans readCost φ (findLoop f N i r I fuel y' (s - X.card)) ≤ b₂
              have hih : U02C5.expTotal ans readCost φ (findLoop f N i r I fuel y' (s - X.card)) ≤
                  φ y' + (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * W :=
                ih y' (s - X.card) hSat' rfl hdom'
              rwa [hφ_eq] at hih
        have hq := U02C5.expTotal_query_split ans readCost φ (GQ.grover y.D U) k₂
          {T | T = groverAns y.D f U} b₂ W hk₂_G hk₂_W
        have hgr_bad : (ans (GQ.grover y.D U)).toOuterMeasure {T | T = groverAns y.D f U}ᶜ ≤ δ :=
          hG y.D U
        refine hq.trans ?_
        simp only [readCost, Nat.cast_zero, zero_add]
        calc b₂ + (ans (GQ.grover y.D U)).toOuterMeasure {T | T = groverAns y.D f U}ᶜ * W
            ≤ b₂ + δ * W := add_le_add le_rfl (mul_le_mul' hgr_bad le_rfl)
          _ = b₁ := by
              dsimp only [b₂, b₁]
              rw [add_assoc]
              congr 1
              push_cast
              ring
    have hsplit := U02C5.expTotal_bind_split ans readCost φ (searchP y.D s I) k₁
      {o | SearchPost f N y.D s I o} b₁ W hk₁_G hk₁_W
    refine hsplit.trans ?_
    rw [hsp0, zero_add]
    calc b₁ + (lawOut ans (searchP y.D s I)).toOuterMeasure {o | SearchPost f N y.D s I o}ᶜ * W
        ≤ b₁ + (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W :=
          add_le_add le_rfl (mul_le_mul' hbad_sp le_rfl)
      _ = φ y + (((fuel + 1) * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ * W := by
          dsimp only [b₁]
          rw [add_assoc]
          congr 1
          have hnat : (fuel * (2 * I + 2) + 1) + (1 + 2 * I) = (fuel + 1) * (2 * I + 2) := by ring
          rw [← add_mul, ← add_mul, ← Nat.cast_add, hnat]

/-- Uniform bad-branch multiplier for both `U02C6.I_Finds` and `U02C6.I_FindsP`, depending only
on `(P, mC, N)` and independent of the stage index `i` and state `y`. -/
def glueWF (P : Prm) (mC N : ℕ) : ℕ :=
  2 * N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 2) *
    (2 * N * stepWorst P N mC + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N)

private theorem two_pow_le_N_of_cube_lt_sq {i N : ℕ} (hN : 1 ≤ N) (hlt : (2 ^ i) ^ 3 < N ^ 2) :
    2 ^ i ≤ N := by
  have h23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have hlt3 : (2 ^ i) ^ 3 < N ^ 3 := lt_of_lt_of_le hlt h23
  by_contra hgt
  push Not at hgt
  have := Nat.pow_le_pow_left hgt.le 3
  omega

private theorem ist_le_clog_bound (N r : ℕ) :
    Ist N r ≤ Nat.clog 2 (16 * N + 1) + 1 := by
  unfold Ist
  have h1 : 16 * N / r + 1 ≤ 16 * N + 1 := by
    have := Nat.div_le_self (16 * N) r; omega
  have := Nat.clog_mono_right 2 h1
  omega

private theorem stepMaxGen_false_le_stepWorst (P : Prm) (mC N r : ℕ) (hrN : r ≤ N) :
    U02C5.stepMaxGen (toC5Prm P) mC N r r (Ist N r) false ≤ stepWorst P N mC := by
  unfold U02C5.stepMaxGen U02C5.searchMax U02C5.groverMax stepWorst
  dsimp only [toC5Prm]
  have h1 : (mC + 4) * (P.κ * 2 ^ Ist N r * (Nat.sqrt r + 1)) ≤
      (4 + mC) * P.κ * (64 * N + 4) * (N + 1) := by
    have hpow : 2 ^ Ist N r ≤ 64 * N + 4 := U02C6.pow_Ist_le
    have hsq : Nat.sqrt r + 1 ≤ N + 1 := Nat.add_le_add_right ((Nat.sqrt_le_self r).trans hrN) 1
    calc (mC + 4) * (P.κ * 2 ^ Ist N r * (Nat.sqrt r + 1))
        = (4 + mC) * P.κ * 2 ^ Ist N r * (Nat.sqrt r + 1) := by ring
      _ ≤ (4 + mC) * P.κ * (64 * N + 4) * (N + 1) := by gcongr
  have h2 : P.B * (N * N + Nat.sqrt N + 1) ≤ P.B * (N * N + N + 1) := by
    have hsqN : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    gcongr
  have h3 : max (if false = true then N else 0) (P.C₁ * r) ≤ (P.C₁ + 1) * N := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_max]
    calc P.C₁ * r ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
      _ ≤ (P.C₁ + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ P.C₁)
  exact add_le_add (add_le_add h1 h2) h3

private theorem remPot_le_nat (f : α → β) (P : Prm) (N : ℕ) (D : Finset α) (hDN : D.card ≤ N) :
    U02C5.remPot f (toC5Prm P) N D ≤ ((3 * P.B * (N * N) + 2 * P.C₁ * N : ℕ) : ℝ) := by
  unfold U02C5.remPot U02C5.groverPot U02C5.classElems
  dsimp only [toC5Prm]
  have hcl_card : (classes D f).card ≤ N := by
    have hsub : classes D f ⊆ D.image f := fun u hu => by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) (mem_classes_iff.1 hu).2)
      exact Finset.mem_image.2 ⟨x, (mem_cls.1 hx).1, (mem_cls.1 hx).2⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hDN
  have hgp : ∑ u ∈ classes D f, Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ)) ≤ ((N * N : ℕ) : ℝ) := by
    calc ∑ u ∈ classes D f, Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ))
        ≤ ∑ _u ∈ classes D f, (N : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hc : (cls D f u).card ≤ N :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans hDN
          have hcr : ((cls D f u).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
          calc Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ))
              ≤ Real.sqrt ((N : ℝ) * (N : ℝ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg N))
            _ = (N : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg N)
      _ = ((classes D f).card : ℝ) * (N : ℝ) := by simp
      _ ≤ (N : ℝ) * (N : ℝ) := by gcongr
      _ = ((N * N : ℕ) : ℝ) := by push_cast; rfl
  have hce : (∑ u ∈ classes D f, (cls D f u).card) ≤ N := by
    have hdisj : ((classes D f).biUnion (cls D f)).card = ∑ u ∈ classes D f, (cls D f u).card := by
      refine Finset.card_biUnion fun u _ v _ huv => ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact huv ((mem_cls.1 hxu).2.symm.trans (mem_cls.1 hxv).2)
    rw [← hdisj]
    have hsub : (classes D f).biUnion (cls D f) ⊆ D := by
      intro x hx
      obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.1 hx
      exact (mem_cls.1 hx').1
    exact (Finset.card_le_card hsub).trans hDN
  have hce' : ((∑ u ∈ classes D f, (cls D f u).card : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hce
  push_cast at hce' ⊢
  have h1 : 3 * (P.B : ℝ) * (∑ u ∈ classes D f, Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ))) ≤
      3 * (P.B : ℝ) * ((N : ℝ) * (N : ℝ)) := by
    have hgp' : ∑ u ∈ classes D f, Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ)) ≤ (N : ℝ) * (N : ℝ) := by
      simpa [Nat.cast_mul] using hgp
    exact mul_le_mul_of_nonneg_left hgp' (by positivity)
  have h2 : 2 * (P.C₁ : ℝ) * (∑ u ∈ classes D f, ((cls D f u).card : ℝ)) ≤ 2 * (P.C₁ : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hce' (by positivity)
  exact add_le_add h1 h2

/-- Derives `U02C6.I_Finds` from `I_Level`, `GroverSpec`, and the test/certification bounds by
combining `U02C5.findLoop_expTotal` (with `scanOn := false`, `lam := 1`) and
`findLoop_read_scanPot`. -/
theorem i_finds_C6_of_level {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    (P : Prm) (mT mC : ℕ) {δ : ℝ≥0∞}
    (hN : 12 ≤ D₀.card)
    (hL : I_Level f aL) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ) :
    U02C6.I_Finds f D₀ aL aG (toC6Prm P) mT mC δ
      (U02C5.walkConst (toC5Prm P) mC) (glueWF P mC D₀.card) := by
  set N := D₀.card
  set ans := ansG f aL aG (rN N) mT mC
  set P5 := toC5Prm P
  set P6 := toC6Prm P
  have hans : GoodAnswers ans (goodG f N (rN N)) δ :=
    goodAnswers_ansG (N := N) (rr := rN N) (mT := mT) (mC := mC) hL.2 hL.1 hG hT hC
  have hloopAns : U02C5.GoodLoopAnswers ans (goodG f N (rN N)) δ :=
    U02C5.goodLoopAnswers_of_goodAnswers hans
  have hSearch : U02C5.I_Search f aL aG P5 (rN N) mT mC N :=
    i_search_C5_of_level P (rN N) mT mC N hL
  have hBBHT5 : U02C5.H_BBHT f aG P5 mT mC (rN N) δ :=
    ⟨hG, fun D U => le_rfl⟩
  intro i y hlt hctx hlinv hrem
  set r := rN N i
  set I := Ist N r
  set fuel := 2 * 2 ^ i
  set p := findLoop f N i r I fuel y r
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hctx.hN hlt'
  have hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2 := by
    intro D hD hDb s' hs'2 hs'r
    have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast hctx.hN
    have hbig' : (N : ℝ) / 2 ≤ D.card := by
      have : (N : ℝ) ≤ 2 * D.card := by exact_mod_cast hDb
      linarith
    have hDstN : (y.D.card : ℝ) ≤ N := by
      have : y.D.card ≤ N := Finset.card_le_card hctx.hDst
      exact_mod_cast this
    have h2r : 2 * r ≤ y.D.card := by have := hctx.hDstN; have := hctx.hr4; omega
    have hs'D : s' ≤ D.card := by have := hctx.hr4; omega
    have hb := search_marked_bound (D := D) (D₀ := y.D) (f := f) (N := (N : ℝ)) (r := r)
      (s := s') hN12 hbig' hDstN hD h2r hs'2 hs'r hs'D hctx.hna hctx.hmark
    linarith
  have hsplit_lhs :
      expCost ans (U02C6.gcost f P6 mT mC (rN N)) p +
        ∑' z, lawOut ans p z * ENNReal.ofReal (U02C6.pot f D₀ N P6 true z) =
      U02C5.expTotal ans (U02C5.gcostGen f P5 mT mC (rN N) false)
          (fun z => ENNReal.ofReal (U02C5.remPot f P5 N z.D)) p +
      U02C5.expTotal ans readCost
          (fun z => ENNReal.ofReal (U02C6.scanPot f D₀ N z)) p := by
    unfold U02C5.expTotal
    rw [gcost_eq_gen_false_add_read, expCost_add_cost]
    have htsum : ∑' z, lawOut ans p z * ENNReal.ofReal (U02C6.pot f D₀ N P6 true z) =
        (∑' z, lawOut ans p z * ENNReal.ofReal (U02C5.remPot f P5 N z.D)) +
        (∑' z, lawOut ans p z * ENNReal.ofReal (U02C6.scanPot f D₀ N z)) := by
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun z => ?_
      rw [← mul_add, ← ENNReal.ofReal_add (U02C5.remPot_nonneg f P5 N z.D)
        (U02C6.scanPot_nonneg f D₀ N z), pot_eq_remPot_add_scanPot]
    rw [htsum]
    ring
  rw [hsplit_lhs]
  have h1 := U02C5.findLoop_expTotal false 1 zero_le_one le_rfl (by omega : 4 ≤ N) rfl
    hctx.hr2 hctx.hr4 rfl hrg hSearch hBBHT5 hloopAns fuel y r hlinv.sat hlinv.big
    (fun h => by cases h) hctx.hr2 le_rfl (by omega) hmark
  simp only [one_mul, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.sub_self, Nat.cast_zero,
    mul_zero] at h1
  have hdom : U02C5.DomClean f D₀ y := hrem hlinv.nf
  have h2 := findLoop_read_scanPot (i := i) (r := r) rfl hG hloopAns fuel y r hlinv.sat hlinv.nf hdom
  have hwc0 : 0 ≤ U02C5.walkConst P5 mC := by unfold U02C5.walkConst; positivity
  have hrpos : (0 : ℝ) < r := by have := hctx.hr2; exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hwb_le : U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) ≤
      U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel :=
    mul_le_mul_of_nonneg_left
      (U02C5.walkBudget_mono (Nat.cast_nonneg N) hrgpos (Nat.min_le_left _ _)) hwc0
  have hDN : y.D.card ≤ N := Finset.card_le_card hlinv.sat.sub
  have hfuel_le : fuel ≤ 2 * N :=
    Nat.mul_le_mul_left 2 (two_pow_le_N_of_cube_lt_sq (by omega) hlt)
  have hI_le : I ≤ Nat.clog 2 (16 * N + 1) + 1 := ist_le_clog_bound N r
  have hrN : r ≤ N := by have := hctx.hr4; omega
  have hstep_le : U02C5.stepMaxGen P5 mC N r r I false ≤ stepWorst P N mC :=
    stepMaxGen_false_le_stepWorst P mC N r hrN
  have hrem_le : ENNReal.ofReal (U02C5.remPot f P5 N y.D) ≤
      ((3 * P.B * (N * N) + 2 * P.C₁ * N : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (remPot_le_nat f P N y.D hDN)
  have hbad_le :
      (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) *
          (((fuel * U02C5.stepMaxGen P5 mC N r r I false : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (U02C5.remPot f P5 N y.D)) +
        (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * ((2 * N : ℕ) : ℝ≥0∞) ≤
      ((glueWF P mC N : ℕ) : ℝ≥0∞) * δ := by
    rw [← mul_add]
    have hcoeff : fuel * (2 * I + 2) ≤ 2 * N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 2) :=
      Nat.mul_le_mul hfuel_le (by omega)
    have hinner :
        (((fuel * U02C5.stepMaxGen P5 mC N r r I false : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (U02C5.remPot f P5 N y.D)) + ((2 * N : ℕ) : ℝ≥0∞) ≤
        ((2 * N * stepWorst P N mC + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N : ℕ) : ℝ≥0∞) := by
      have hfs : fuel * U02C5.stepMaxGen P5 mC N r r I false ≤ 2 * N * stepWorst P N mC :=
        Nat.mul_le_mul hfuel_le hstep_le
      calc (((fuel * U02C5.stepMaxGen P5 mC N r r I false : ℕ) : ℝ≥0∞) +
              ENNReal.ofReal (U02C5.remPot f P5 N y.D)) + ((2 * N : ℕ) : ℝ≥0∞)
          ≤ (((2 * N * stepWorst P N mC : ℕ) : ℝ≥0∞) +
              ((3 * P.B * (N * N) + 2 * P.C₁ * N : ℕ) : ℝ≥0∞)) + ((2 * N : ℕ) : ℝ≥0∞) :=
            add_le_add (add_le_add (Nat.cast_le.2 hfs) hrem_le) le_rfl
        _ = _ := by push_cast; rfl
    calc (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * _
        ≤ (((2 * N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 2) : ℕ) : ℝ≥0∞) * δ) *
            ((2 * N * stepWorst P N mC + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N : ℕ) : ℝ≥0∞) :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 hcoeff) le_rfl) hinner
      _ = ((glueWF P mC N : ℕ) : ℝ≥0∞) * δ := by
          unfold glueWF
          push_cast
          ring
  have hmain_le :
      ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) +
          U02C5.remPot f P5 N y.D) +
        ENNReal.ofReal (U02C6.scanPot f D₀ N y) ≤
      ENNReal.ofReal (U02C6.pot f D₀ N P6 true y) +
        ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel) := by
    have hwb0 : 0 ≤ U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) :=
      mul_nonneg hwc0 (U02C5.walkBudget_nonneg (Nat.cast_nonneg N) hrgpos _)
    have hwb0' : 0 ≤ U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel :=
      mul_nonneg hwc0 (U02C5.walkBudget_nonneg (Nat.cast_nonneg N) hrgpos _)
    rw [← ENNReal.ofReal_add (add_nonneg hwb0 (U02C5.remPot_nonneg f P5 N y.D))
      (U02C6.scanPot_nonneg f D₀ N y)]
    rw [← ENNReal.ofReal_add (U02C6.pot_nonneg f D₀ N P6 true y) hwb0']
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [P5, P6]
    rw [pot_eq_remPot_add_scanPot]
    linarith
  calc U02C5.expTotal ans (U02C5.gcostGen f P5 mT mC (rN N) false)
          (fun z => ENNReal.ofReal (U02C5.remPot f P5 N z.D)) p +
        U02C5.expTotal ans readCost (fun z => ENNReal.ofReal (U02C6.scanPot f D₀ N z)) p
      ≤ (ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) +
            U02C5.remPot f P5 N y.D) +
          (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) *
            (((fuel * U02C5.stepMaxGen P5 mC N r r I false : ℕ) : ℝ≥0∞) +
              ENNReal.ofReal (U02C5.remPot f P5 N y.D))) +
        (ENNReal.ofReal (U02C6.scanPot f D₀ N y) +
          (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * ((2 * N : ℕ) : ℝ≥0∞)) :=
        add_le_add h1 h2
    _ = (ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) +
            U02C5.remPot f P5 N y.D) + ENNReal.ofReal (U02C6.scanPot f D₀ N y)) +
        ((((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) *
            (((fuel * U02C5.stepMaxGen P5 mC N r r I false : ℕ) : ℝ≥0∞) +
              ENNReal.ofReal (U02C5.remPot f P5 N y.D)) +
          (((fuel * (2 * I + 2) : ℕ) : ℝ≥0∞) * δ) * ((2 * N : ℕ) : ℝ≥0∞)) := by ring
    _ ≤ (ENNReal.ofReal (U02C6.pot f D₀ N P6 true y) +
          ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel)) +
        ((glueWF P mC N : ℕ) : ℝ≥0∞) * δ :=
        add_le_add hmain_le hbad_le

omit [DecidableEq α] in
private theorem pot_false_eq (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (y : St α β) :
    U02C6.pot f D₀ N (toC6Prm P) false y =
      2 * (P.C₁ : ℝ) * (U02C5.classElems y.D f : ℝ) + U02C6.scanPot f D₀ N y := by
  unfold U02C6.pot U02C6.remMass U02C5.classElems
  dsimp only [toC6Prm]
  simp [Nat.cast_sum]

private theorem pot_false_le_nat (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm)
    (y : St α β) (hDN : y.D.card ≤ N) :
    ENNReal.ofReal (U02C6.pot f D₀ N (toC6Prm P) false y) ≤
      ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞) := by
  rw [pot_false_eq]
  have hce : U02C5.classElems y.D f ≤ N := by
    unfold U02C5.classElems
    have hdisj : ((classes y.D f).biUnion (cls y.D f)).card = ∑ u ∈ classes y.D f, (cls y.D f u).card := by
      refine Finset.card_biUnion fun u _ v _ huv => ?_
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact huv ((mem_cls.1 hxu).2.symm.trans (mem_cls.1 hxv).2)
    rw [← hdisj]
    have hsub : (classes y.D f).biUnion (cls y.D f) ⊆ y.D := by
      intro x hx
      obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.1 hx
      exact (mem_cls.1 hx').1
    exact (Finset.card_le_card hsub).trans hDN
  have h1 : 2 * (P.C₁ : ℝ) * (U02C5.classElems y.D f : ℝ) ≤ 2 * (P.C₁ : ℝ) * (N : ℝ) := by
    have : (U02C5.classElems y.D f : ℝ) ≤ (N : ℝ) := by exact_mod_cast hce
    nlinarith [Nat.cast_nonneg (α := ℝ) P.C₁]
  have h2 : U02C6.scanPot f D₀ N y ≤ (N : ℝ) := by
    unfold U02C6.scanPot
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg N
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith

/-- Telescoping expected cost plus `pot ... false` bound for `U02C6.findLoopP` under `AllTwo`. -/
theorem findLoopP_expTotal {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {mT mC N i : ℕ} {δ : ℝ≥0∞}
    (hN : 12 ≤ N) (hNeq : D₀.card = N)
    (hlt : (2 ^ i) ^ 3 < N ^ 2)
    (h2 : U02C6.AllTwo f D₀)
    (hSearch : U02C5.I_Search f aL aG (toC5Prm P) (rN N) mT mC N)
    (hans : U02C5.GoodLoopAnswers (ansG f aL aG (rN N) mT mC) (goodG f N (rN N)) δ) :
    let r := rN N i
    let I := Ist N r
    ∀ (fuel : ℕ) (y : St α β) (s : ℕ),
      SatInv f D₀ y → N ≤ 2 * y.D.card → y.fin = false → U02C5.DomClean f D₀ y →
      2 ≤ s → s ≤ r → r ≤ 2 * s →
      (∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2) →
      U02C5.expTotal (ansG f aL aG (rN N) mT mC) (U02C6.gcost f (toC6Prm P) mT mC (rN N))
        (fun z => ENNReal.ofReal (U02C6.pot f D₀ N (toC6Prm P) false z))
        (U02C6.findLoopP f N i r I fuel y s) ≤
      ENNReal.ofReal (
        U02C5.walkConst (toC5Prm P) mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) +
        2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
        U02C6.pot f D₀ N (toC6Prm P) false y) +
      (((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) *
        (((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) + ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞)) := by
  dsimp only
  set r := rN N i
  set I := Ist N r
  set P5 := toC5Prm P
  set P6 := toC6Prm P
  set ans := ansG f aL aG (rN N) mT mC
  set cost := U02C6.gcost f P6 mT mC (rN N)
  set φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (U02C6.pot f D₀ N P6 false z)
  have ⟨hr2, hr4⟩ : 2 ≤ r ∧ 4 * r ≤ N := U02C6.rN_bounds_nat hN hlt
  have hrN : r ≤ N := by omega
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hN hlt'
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hwc0 : 0 ≤ U02C5.walkConst P5 mC := by unfold U02C5.walkConst; positivity
  have hcost_eq : cost = U02C5.gcost f P5 mT mC (rN N) := by
    dsimp only [cost, P5, P6]
    rw [← gcost_eq_C6, gcost_eq_C5]
  intro fuel
  induction fuel with
  | zero =>
    intro y s _ _ _ _ _ _ _ _
    rw [U02C6.findLoopP, U02C5.expTotal_pure]
    have hwb0 := U02C5.walkBudget_nonneg hN0 hrgpos (min 0 (classes y.D f).card)
    refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
    have h1 : 0 ≤ U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min 0 (classes y.D f).card) :=
      mul_nonneg hwc0 hwb0
    have h2 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
    linarith
  | succ fuel ih =>
    intro y s hSat hbig hnf hdom hs2 hsr hrs hmark
    have hDN : y.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hSat.sub
    set W_tot : ℝ≥0∞ := (((fuel + 1) * stepWorst P N mC : ℕ) : ℝ≥0∞) + ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞)
    rw [U02C6.findLoopP]
    set k₁ : Option (Finset α) → GProg α β (St α β) := fun o =>
      match o with
      | none => Prog.pure { y with fin := true }
      | some X =>
        (Prog.pure (U02C6.extractedTable f X) : GProg α β _).bind fun T =>
          if 2 * (y.D \ T.biUnion Prod.snd).card < N then
            scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
          else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
            Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
              U02C6.findLoopP f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
          else
            U02C6.findLoopP f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)
    have hk₁_W : ∀ o ∈ (lawOut ans (searchP y.D s I)).support,
        U02C5.expTotal ans cost φ (k₁ o) ≤ W_tot := by
      intro o _
      unfold U02C5.expTotal
      have hcost_k : expCost ans cost (k₁ o) ≤ (((fuel + 1) * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
        cases o with
        | none => simp [k₁, expCost_pure]
        | some X =>
          dsimp only [k₁]
          simp only [Prog.bind]
          set T := U02C6.extractedTable f X
          have hsub' : y.D \ T.biUnion Prod.snd ⊆ D₀ := Finset.sdiff_subset.trans hSat.sub
          have hcard' : (y.D \ T.biUnion Prod.snd).card ≤ N := by
            rw [← hNeq]; exact Finset.card_le_card hsub'
          split_ifs with hA hB
          · dsimp only [ans, cost]
            rw [U02C6.expCost_scanP]
            have hle1 : (y.D \ T.biUnion Prod.snd).card ≤ (fuel + 1) * stepWorst P N mC := by
              have hsw : N ≤ stepWorst P N mC := by
                unfold stepWorst
                exact (Nat.le_mul_of_pos_left N (Nat.succ_pos P.C₁)).trans (Nat.le_add_left _ _)
              calc (y.D \ T.biUnion Prod.snd).card ≤ N := hcard'
                _ ≤ stepWorst P N mC := hsw
                _ ≤ (fuel + 1) * stepWorst P N mC := Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
            exact Nat.cast_le.2 hle1
          · dsimp only [ans, cost]
            rw [U02C6.expCost_query_setup]
            have hrec := U02C6.findLoopP_expCost_worst (f := f) (P := P6) (mT := mT) (mC := mC)
              (aL := aL) (aG := aG) (i := i) (r := r) hNeq hrN hrN fuel
              ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r hsub' hrN
            have hset : P.C₁ * r ≤ stepWorst P N mC := by
              unfold stepWorst
              calc P.C₁ * r ≤ P.C₁ * N := Nat.mul_le_mul_left P.C₁ hrN
                _ ≤ (P.C₁ + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ P.C₁)
                _ ≤ _ := Nat.le_add_left _ _
            calc ((P6.C₁ * rN N i : ℕ) : ℝ≥0∞) +
                  expCost (ansG f aL aG (rN N) mT mC) (U02C6.gcost f P6 mT mC (rN N))
                    (U02C6.findLoopP f N i r I fuel _ r)
                ≤ ((stepWorst P N mC : ℕ) : ℝ≥0∞) + ((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) :=
                  add_le_add (Nat.cast_le.2 hset) hrec
              _ = (((fuel + 1) * stepWorst P N mC : ℕ) : ℝ≥0∞) := by
                  rw [← Nat.cast_add]
                  exact congrArg (Nat.cast : ℕ → ℝ≥0∞) (by ring)
          · have hrec := U02C6.findLoopP_expCost_worst (f := f) (P := P6) (mT := mT) (mC := mC)
              (aL := aL) (aG := aG) (i := i) (r := r) hNeq hrN hrN fuel
              ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card) hsub' (by omega)
            refine hrec.trans ?_
            exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_succ fuel))
      have hpot_k : ∑' z, lawOut ans (k₁ o) z * φ z ≤ ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞) := by
        calc ∑' z, lawOut ans (k₁ o) z * φ z
            ≤ ∑' z, lawOut ans (k₁ o) z * ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞) := by
              refine ENNReal.tsum_le_tsum fun z => ?_
              by_cases hz : z ∈ (lawOut ans (k₁ o)).support
              · have hzD : z.D ⊆ D₀ := by
                  cases o with
                  | none =>
                    simp only [k₁, lawOut_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
                    rw [hz]; exact hSat.sub
                  | some X =>
                    dsimp only [k₁] at hz
                    simp only [Prog.bind] at hz
                    set T := U02C6.extractedTable f X
                    have hsub' : y.D \ T.biUnion Prod.snd ⊆ D₀ := Finset.sdiff_subset.trans hSat.sub
                    split_ifs at hz with hA hB
                    · simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure,
                        Set.mem_singleton_iff] at hz
                      obtain ⟨_, -, rfl⟩ := hz
                      exact Finset.empty_subset _
                    · simp only [lawOut, PMF.mem_support_bind_iff] at hz
                      obtain ⟨_, -, hz⟩ := hz
                      exact (U02C6.findLoopP_support_sub ans f N i r I fuel _ r z hz).trans hsub'
                    · exact (U02C6.findLoopP_support_sub ans f N i r I fuel _ (s - X.card) z hz).trans hsub'
                have hzN : z.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hzD
                exact mul_le_mul' le_rfl (pot_false_le_nat f D₀ N P z hzN)
              · have h0 : lawOut ans (k₁ o) z = 0 := by simpa [PMF.mem_support_iff] using hz
                simp [h0]
          _ = ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact add_le_add hcost_k hpot_k
    have hbad_sp : (lawOut ans (searchP y.D s I)).toOuterMeasure {o | ¬ SearchPost f N y.D s I o} ≤
        ((1 + 2 * I : ℕ) : ℝ≥0∞) * δ :=
      U02C5.searchP_fail_le hans y.D s I
    by_cases hL0 : (classes y.D f).card = 0
    · have hmin0 : min (fuel + 1) (classes y.D f).card = 0 := by rw [hL0]; simp
      have hsplit := U02C5.expTotal_bind_split ans cost φ (searchP y.D s I) k₁
        {o | SearchPost f N y.D s I o} 0 W_tot (fun o ho => by
          cases o with
          | none =>
            dsimp only [k₁]
            rw [U02C5.expTotal_pure]
            have hce0 : U02C5.classElems y.D f = 0 := by
              unfold U02C5.classElems; rw [Finset.card_eq_zero.1 hL0]; simp
            have hzero : φ { y with fin := true } = 0 := by
              simp [φ, P6, pot_false_eq, hce0, U02C6.scanPot]
            simp [hzero]
          | some X =>
            exfalso
            have hX : Sound f y.D s X := ho.1 X rfl
            have hne : (X.image f).Nonempty := hX.2.1.1.image f
            have hcard : 0 < (classes y.D f).card := Finset.card_pos.2 (hne.mono (X_classes hX))
            omega) hk₁_W
      have hsp_le : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) 0) := by
        rw [hcost_eq]
        have hcle := expCost_le_of_costLE ans (U02C5.gcost f P5 mT mC (rN N))
          (U02C5.searchP_costLE f P5 mT mC r (rN N) true y.D s I hsr)
        refine hcle.trans ?_
        rw [← ENNReal.ofReal_natCast, U02C5.walkBudget_zero, ← hrg]
        exact ENNReal.ofReal_le_ofReal (U02C5.empty_search_cost_le P5 mC N r hr2 hrN)
      have hsp_le' : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i)
            (min (fuel + 1) (classes y.D f).card) +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y) := by
        rw [hmin0]
        refine hsp_le.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
        have h2 := U02C6.pot_nonneg f D₀ N P6 false y
        linarith
      have hbad_le : (lawOut ans (searchP y.D s I)).toOuterMeasure {o | SearchPost f N y.D s I o}ᶜ ≤
          (((fuel + 1) * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ := by
        refine hbad_sp.trans ?_
        have hnat : 1 + 2 * I ≤ (fuel + 1) * (1 + 2 * I) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
        exact mul_le_mul' (Nat.cast_le.2 hnat) le_rfl
      refine hsplit.trans ?_
      rw [zero_add]
      exact add_le_add hsp_le' (mul_le_mul' hbad_le le_rfl)
    · have hL : 1 ≤ (classes y.D f).card := by omega
      set k := min (fuel + 1) (classes y.D f).card with hkdef
      have hk1 : 1 ≤ k := by omega
      have hkL : k ≤ (classes y.D f).card := Nat.min_le_right _ _
      have hk_eq : k = (k - 1) + 1 := by omega
      have hcert : CertApp f N y.D s I := by
        refine ⟨hs2, by omega, hDN, ?_, hmark y.D (fun _ h => h) hbig s hs2 hsr⟩
        have h1 : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hrs
        have h2' : (0 : ℝ) < (2 : ℝ) ^ I := by positivity
        have hI := Ist_spec (N := N) (by omega : 0 < r)
        nlinarith
      have hsp_cost : expCost ans cost (searchP y.D s I) ≤
          ENNReal.ofReal (U02C5.walkConst P5 mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) := by
        rw [hcost_eq]
        exact U02C5.searchP_findRate_le (scanOn := true) hSearch hcert hL hr2 hsr hrs hk1 hkL
      set b₁ : ℝ≥0∞ :=
        ENNReal.ofReal (
          U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
          2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y) +
        (((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) * W_tot
      have hk₁_G : ∀ o ∈ ({o | SearchPost f N y.D s I o} : Set (Option (Finset α))),
          U02C5.expTotal ans cost φ (k₁ o) ≤ b₁ := by
        intro o ho
        cases o with
        | none =>
          exfalso
          rcases ho.2 rfl with h0 | hnc
          · exact hL0 h0
          · exact hnc hcert
        | some X =>
          have hX : Sound f y.D s X := ho.1 X rfl
          have hTeq : U02C6.extractedTable f X = groverAns y.D f (X.image f) :=
            U02C6.extractedTable_eq_groverAns h2 hSat hX
          set y' := stepState f y X with hy'
          have hSat' : SatInv f D₀ y' := stepState_inv hSat hX
          have hsub' : y'.D ⊆ y.D := fun x hx => (mem_stepD.1 hx).1
          have hdom' : U02C5.DomClean f D₀ y' := U02C5.domClean_step hSat hdom hX
          have hL' : min fuel (classes y'.D f).card ≤ k - 1 := by
            have hltc : (classes y'.D f).card + 1 ≤ (classes y.D f).card := by
              rw [hy']; exact U02C5.stepState_classes_card_lt hX
            have h1 : min fuel (classes y'.D f).card ≤ fuel := Nat.min_le_left _ _
            have h2' : min fuel (classes y'.D f).card ≤ (classes y'.D f).card := Nat.min_le_right _ _
            by_cases hle : fuel + 1 ≤ (classes y.D f).card
            · rw [hkdef, min_eq_left hle]; omega
            · rw [hkdef, min_eq_right (by omega)]; omega
          have hwb_le : walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y'.D f).card) ≤
              walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) :=
            U02C5.walkBudget_mono hN0 hrgpos hL'
          have hW_le : (((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) + ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞)) ≤
              W_tot :=
            add_le_add (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_succ fuel))) le_rfl
          have hmark' : ∀ D ⊆ y'.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2 :=
            fun D hD hDb s' hs'2 hs'r => hmark D (hD.trans hsub') hDb s' hs'2 hs'r
          have hscan_eq : U02C6.scanPot f D₀ N y' = U02C6.scanPot f D₀ N y := by
            simp [U02C6.scanPot, hnf, hy', stepState]
          have hce_step : (X.card : ℝ) + (U02C5.classElems y'.D f : ℝ) ≤ (U02C5.classElems y.D f : ℝ) := by
            exact_mod_cast U02C5.classElems_step hX
          dsimp only [k₁]
          simp only [Prog.bind, hTeq]
          by_cases hA : 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card < N
          · simp only [hA, ↓reduceIte]
            change U02C5.expTotal ans cost φ (scanP y') ≤ b₁
            rw [scanP, expTotal_query_pure ans cost φ (GQ.read y'.D) _ (table y'.D f) rfl,
              U02C5.expTotal_pure]
            have hzero : φ ⟨∅, y'.out ∪ table y'.D f, true⟩ = 0 := by
              simp [φ, U02C6.pot, U02C6.remMass, U02C6.scanPot, classes]
            rw [hzero, add_zero]
            have hlt4K : N < 4 * Kc f D₀ :=
              lt_four_Kc_of_drop hNeq hSat'.sub hdom' (by simpa [hy', stepState] using hA)
            have hy'N : (y'.D.card : ℝ) ≤ (N : ℝ) := by
              have : y'.D.card ≤ N := by rw [← hNeq]; exact Finset.card_le_card hSat'.sub
              exact_mod_cast this
            have hscan_y : U02C6.scanPot f D₀ N y = (N : ℝ) := by
              simp [U02C6.scanPot, hnf, hlt4K]
            change ((y'.D.card : ℕ) : ℝ≥0∞) ≤ b₁
            rw [← ENNReal.ofReal_natCast]
            refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
            dsimp only [P6]
            rw [pot_false_eq, hscan_y]
            have h1 := mul_nonneg hwc0 (U02C5.walkBudget_nonneg hN0 hrgpos (k - 1))
            have h2' : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
            have h3 : 0 ≤ 2 * (P.C₁ : ℝ) * (U02C5.classElems y.D f : ℝ) := by positivity
            linarith
          · simp only [hA, ↓reduceIte]
            have hbig' : N ≤ 2 * y'.D.card := by
              change N ≤ 2 * (y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd).card
              omega
            by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
            · simp only [hB, ↓reduceIte]
              change U02C5.expTotal ans cost φ
                (Prog.query (GQ.setup y'.D i) fun _ => U02C6.findLoopP f N i r I fuel y' r) ≤ b₁
              rw [expTotal_query_pure ans cost φ (GQ.setup y'.D i) _ () rfl]
              have hih := ih y' r hSat' hbig' rfl hdom' hr2 le_rfl (by omega) hmark'
              refine (add_le_add le_rfl hih).trans ?_
              rw [← add_assoc]
              refine add_le_add ?_ (mul_le_mul' le_rfl hW_le)
              change ((P.C₁ * r : ℕ) : ℝ≥0∞) + _ ≤ _
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _)]
              · refine ENNReal.ofReal_le_ofReal ?_
                have hshr := U02C5.setup_shrink_le hr2 hX hsr hB
                have hC1 : (0 : ℝ) ≤ P.C₁ := Nat.cast_nonneg _
                have hsub0 : ((r - r : ℕ) : ℝ) = 0 := by simp
                dsimp only [P6]
                rw [hsub0, mul_zero, add_zero, pot_false_eq, pot_false_eq, hscan_eq, Nat.cast_mul]
                have hwb_m := mul_le_mul_of_nonneg_left hwb_le hwc0
                have h1 : (P.C₁ : ℝ) * (r : ℝ) ≤
                    2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + 2 * (P.C₁ : ℝ) * (X.card : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hshr hC1
                  linarith
                have h2' : 2 * (P.C₁ : ℝ) * (X.card : ℝ) + 2 * (P.C₁ : ℝ) * (U02C5.classElems y'.D f : ℝ) ≤
                    2 * (P.C₁ : ℝ) * (U02C5.classElems y.D f : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hce_step (by linarith : (0 : ℝ) ≤ 2 * P.C₁)
                  linarith
                linarith
              · have h1 := mul_nonneg hwc0 (U02C5.walkBudget_nonneg hN0 hrgpos (min fuel (classes y'.D f).card))
                have h2' := U02C6.pot_nonneg f D₀ N P6 false y'
                have h3 : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - r : ℕ) : ℝ) := by positivity
                linarith
            · simp only [hB, ↓reduceIte]
              have hs2' : 2 ≤ s - X.card := by omega
              have hrs' : r ≤ 2 * (s - X.card) := by omega
              change U02C5.expTotal ans cost φ (U02C6.findLoopP f N i r I fuel y' (s - X.card)) ≤ b₁
              have hih := ih y' (s - X.card) hSat' hbig' rfl hdom' hs2' (by omega) hrs' hmark'
              refine hih.trans (add_le_add ?_ (mul_le_mul' le_rfl hW_le))
              refine ENNReal.ofReal_le_ofReal ?_
              have hXs : X.card ≤ s := hX.2.2
              have hsub_nat : r - (s - X.card) = (r - s) + X.card := by omega
              have hsub_r : ((r - (s - X.card) : ℕ) : ℝ) = ((r - s : ℕ) : ℝ) + (X.card : ℝ) := by
                rw [hsub_nat]; push_cast; rfl
              dsimp only [P6]
              rw [hsub_r, pot_false_eq, pot_false_eq, hscan_eq]
              have hC1 : (0 : ℝ) ≤ P.C₁ := Nat.cast_nonneg _
              have hwb_m := mul_le_mul_of_nonneg_left hwb_le hwc0
              have h2' : 2 * (P.C₁ : ℝ) * (X.card : ℝ) + 2 * (P.C₁ : ℝ) * (U02C5.classElems y'.D f : ℝ) ≤
                  2 * (P.C₁ : ℝ) * (U02C5.classElems y.D f : ℝ) := by
                have := mul_le_mul_of_nonneg_left hce_step (by linarith : (0 : ℝ) ≤ 2 * P.C₁)
                linarith
              linarith
      have hsplit := U02C5.expTotal_bind_split ans cost φ (searchP y.D s I) k₁
        {o | SearchPost f N y.D s I o} b₁ W_tot hk₁_G hk₁_W
      have hfr_nonneg : 0 ≤ U02C5.walkConst P5 mC * findRate (N : ℝ) (r : ℝ) (k : ℝ) := by
        have : 0 ≤ findRate (N : ℝ) (r : ℝ) (k : ℝ) := by
          unfold findRate
          exact add_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
              (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
        exact mul_nonneg hwc0 this
      have hb₁_nonneg : 0 ≤ U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
          2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y := by
        have h1 := mul_nonneg hwc0 (U02C5.walkBudget_nonneg hN0 hrgpos (k - 1))
        have h2' : 0 ≤ 2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) := by positivity
        have h3 := U02C6.pot_nonneg f D₀ N P6 false y
        linarith
      have hwalk_comb :
          U02C5.walkConst P5 mC * findRate (N : ℝ) (r : ℝ) (k : ℝ) +
          (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y) =
          U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) k +
            2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y := by
        have hsucc := U02C5.walkBudget_succ (N : ℝ) ((2 : ℝ) ^ i) (k - 1)
        have hk_real : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        rw [← hk_eq, hk_real, ← hrg] at hsucc
        rw [hsucc]
        ring
      have hbad_final :
          (((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) * W_tot +
          (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot =
          (((fuel + 1) * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ * W_tot := by
        have hnat : fuel * (1 + 2 * I) + (1 + 2 * I) = (fuel + 1) * (1 + 2 * I) := by ring
        rw [← add_mul, ← add_mul, ← Nat.cast_add, hnat]
      calc U02C5.expTotal ans cost φ ((searchP y.D s I).bind k₁)
          ≤ expCost ans cost (searchP y.D s I) +
              (b₁ + (lawOut ans (searchP y.D s I)).toOuterMeasure {o | SearchPost f N y.D s I o}ᶜ * W_tot) :=
            hsplit
        _ ≤ ENNReal.ofReal (U02C5.walkConst P5 mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) +
              (b₁ + (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot) :=
            add_le_add hsp_cost (add_le_add le_rfl (mul_le_mul' hbad_sp le_rfl))
        _ = (ENNReal.ofReal (U02C5.walkConst P5 mC * findRate (N : ℝ) (r : ℝ) (k : ℝ)) +
              ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (k - 1) +
                2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y)) +
            ((((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) * W_tot +
              (((1 + 2 * I : ℕ) : ℝ≥0∞) * δ) * W_tot) := by
            dsimp only [b₁]; ring
        _ = ENNReal.ofReal (
              U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) k +
              2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) + U02C6.pot f D₀ N P6 false y) +
            (((fuel + 1) * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ * W_tot := by
            rw [← ENNReal.ofReal_add hfr_nonneg hb₁_nonneg, hwalk_comb, hbad_final]

/-- Derives `U02C6.I_FindsP` under `AllTwo` from `I_Level`, `GroverSpec`, and `hT`, `hC`. -/
theorem i_findsP_C6_of_level {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    (P : Prm) (mT mC : ℕ) {δ : ℝ≥0∞}
    (hN : 12 ≤ D₀.card) (h2 : U02C6.AllTwo f D₀)
    (hL : I_Level f aL) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ) :
    U02C6.I_FindsP f D₀ aL aG (toC6Prm P) mT mC δ
      (U02C5.walkConst (toC5Prm P) mC) (glueWF P mC D₀.card) := by
  set N := D₀.card
  set ans := ansG f aL aG (rN N) mT mC
  set P5 := toC5Prm P
  have hans : GoodAnswers ans (goodG f N (rN N)) δ :=
    goodAnswers_ansG (N := N) (rr := rN N) (mT := mT) (mC := mC) hL.2 hL.1 hG hT hC
  have hloopAns : U02C5.GoodLoopAnswers ans (goodG f N (rN N)) δ :=
    U02C5.goodLoopAnswers_of_goodAnswers hans
  have hSearch : U02C5.I_Search f aL aG P5 (rN N) mT mC N :=
    i_search_C5_of_level P (rN N) mT mC N hL
  intro i y hlt hctx hlinv hrem
  set r := rN N i
  set I := Ist N r
  set fuel := 2 * 2 ^ i
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrg : (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hctx.hN hlt'
  have hmark : ∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2 := by
    intro D hD hDb s' hs'2 hs'r
    have hN12 : (12 : ℝ) ≤ N := by exact_mod_cast hctx.hN
    have hbig' : (N : ℝ) / 2 ≤ D.card := by
      have : (N : ℝ) ≤ 2 * D.card := by exact_mod_cast hDb
      linarith
    have hDstN : (y.D.card : ℝ) ≤ N := by
      have : y.D.card ≤ N := Finset.card_le_card hctx.hDst
      exact_mod_cast this
    have h2r : 2 * r ≤ y.D.card := by have := hctx.hDstN; have := hctx.hr4; omega
    have hs'D : s' ≤ D.card := by have := hctx.hr4; omega
    have hb := search_marked_bound (D := D) (D₀ := y.D) (f := f) (N := (N : ℝ)) (r := r)
      (s := s') hN12 hbig' hDstN hD h2r hs'2 hs'r hs'D hctx.hna hctx.hmark
    linarith
  have hmain := findLoopP_expTotal (N := N) hN rfl hlt h2 hSearch hloopAns fuel y (rN N i)
    hlinv.sat hlinv.big hlinv.nf (hrem hlinv.nf) hctx.hr2 le_rfl (by omega) hmark
  have hsub0 : ((rN N i - rN N i : ℕ) : ℝ) = 0 := by simp
  rw [hsub0, mul_zero, add_zero] at hmain
  have hwc0 : 0 ≤ U02C5.walkConst P5 mC := by unfold U02C5.walkConst; positivity
  have hrpos : (0 : ℝ) < r := by have := hctx.hr2; exact_mod_cast (by omega : 0 < r)
  have hrgpos : 0 < rg (N : ℝ) ((2 : ℝ) ^ i) := by rw [← hrg]; exact hrpos
  have hwb_le : U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (classes y.D f).card) ≤
      U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel :=
    mul_le_mul_of_nonneg_left
      (U02C5.walkBudget_mono (Nat.cast_nonneg N) hrgpos (Nat.min_le_left _ _)) hwc0
  have hwb0' : 0 ≤ U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel :=
    mul_nonneg hwc0 (U02C5.walkBudget_nonneg (Nat.cast_nonneg N) hrgpos _)
  have hpart1 :
      ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i)
          (min fuel (classes y.D f).card) + U02C6.pot f D₀ N (toC6Prm P) false y) ≤
      ENNReal.ofReal (U02C6.pot f D₀ N (toC6Prm P) false y) +
        ENNReal.ofReal (U02C5.walkConst P5 mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) fuel) := by
    rw [← ENNReal.ofReal_add (U02C6.pot_nonneg f D₀ N (toC6Prm P) false y) hwb0']
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfuel_le : fuel ≤ 2 * N :=
    Nat.mul_le_mul_left 2 (two_pow_le_N_of_cube_lt_sq (by omega) hlt)
  have hI_le : I ≤ Nat.clog 2 (16 * N + 1) + 1 := ist_le_clog_bound N r
  have hpart2 :
      (((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) *
          (((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) + ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞)) ≤
      ((glueWF P mC N : ℕ) : ℝ≥0∞) * δ := by
    have hcoeff : fuel * (1 + 2 * I) ≤ 2 * N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 2) :=
      Nat.mul_le_mul hfuel_le (by omega)
    have hinner : fuel * stepWorst P N mC + (2 * P.C₁ * N + N) ≤
        2 * N * stepWorst P N mC + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N := by
      have h1 : fuel * stepWorst P N mC ≤ 2 * N * stepWorst P N mC :=
        Nat.mul_le_mul_right _ hfuel_le
      omega
    calc (((fuel * (1 + 2 * I) : ℕ) : ℝ≥0∞) * δ) *
            (((fuel * stepWorst P N mC : ℕ) : ℝ≥0∞) + ((2 * P.C₁ * N + N : ℕ) : ℝ≥0∞))
        = (((fuel * (1 + 2 * I) * (fuel * stepWorst P N mC + (2 * P.C₁ * N + N)) : ℕ) : ℝ≥0∞)) * δ := by
          push_cast; ring
      _ ≤ ((glueWF P mC N : ℕ) : ℝ≥0∞) * δ := by
          refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
          unfold glueWF
          exact Nat.mul_le_mul hcoeff hinner
  exact hmain.trans (add_le_add hpart1 hpart2)

end FindsBridge

/-! ### 5. Fully assembled main theorem, Corollary 2 upper bound, and alternation -/

section GlueMain

/-- **Fully assembled main theorem for quantum collision listing.**
Plugs `U02C8L.level_of_pub_exact`, `U02C4`, `U02C5`, `U02C6.listProg_expCost`,
`U02C6.listProgP_expCost_general`, `U02C6.listProgP_correct`, and `U02C9.i_lower_prog` into
`U02C10.listing_main`. All intermediate interfaces (`I_Fejer20`, `I_Level`, `I_Search`,
`I_Finds`, `I_FindsP`, `I_Run`, `I_RunP`, `I_Lower`) are discharged, leaving only the named
published-result hypotheses (`H_Level` with `τ ≤ 1 / 20`, `NegAssocSample`, `H_Radix`, `H_BBHT`,
`H_LZ`) and the tail-probability side conditions (`hT`, `hC`, `hδ`).

Satisfiability of the named hypotheses is established componentwise (`U02C8L`, `U02C9`, `U02C3`,
`U02C6`, `U02C4`); a single joint instance satisfying all named hypotheses simultaneously is not
constructed. -/
theorem listing_main_glue {N M : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv}
    (hN : 12 ≤ N)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hLZ : H_LZ (ProgAdm E)) :
    (lawOut (ansG f aL aG (rN N) mT mC) (listProg f (Finset.univ : Finset (Fin N)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
      ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC
      ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) ∧
    (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) → U02C2.Promised K f →
      Targets.AllPairs f ∧
      U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
      (lawOut (ansG f aL aG (rN N) mT mC) (listProgP f (Finset.univ : Finset (Fin N)))).toOuterMeasure
          {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
        ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ∧
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (listProgP f (Finset.univ : Finset (Fin N))) ≤
        ENNReal.ofReal
          (4 * runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) * U02CM.scale N K)) ∧
    U02C2.Cor2Lower (ProgAdm E) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  set C_F : ℝ := (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)
  have hCF_eq : C_F = U02C5.walkConst (toC5Prm P) mC := rfl
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hL : I_Level f aL := i_level_of_exact hH hτ
  have hF : U02C6.I_Finds f (Finset.univ : Finset (Fin N)) aL aG (toC6Prm P) mT mC δ C_F
      (glueWF P mC N) := by
    have := i_finds_C6_of_level (D₀ := (Finset.univ : Finset (Fin N))) P mT mC
      (by rw [hcard]; exact hN) hL hG.1 hT hC
    simpa [hcard, hCF_eq] using this
  have hRun6 : U02C6.I_Run f (Finset.univ : Finset (Fin N)) aL aG (toC6Prm P) R B₀ mT mC C_F :=
    U02C6.listProg_expCost (by rw [hcard]; exact hN) hCF hna
      ((I_Level_iff_C6 f aL).1 hL) ((H_Radix_iff_C6 P R).1 hRad)
      ((H_BBHT_iff_C6 f aG P B₀ δ).1 hG) hT hC hF (by rw [hcard, ← badCoeff_eq_C6]; exact hδ)
  have hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F :=
    (I_Run_iff_C6 f Finset.univ aL aG P R B₀ mT mC C_F).2 hRun6
  have hRunP : ∀ K : ℕ, U02C2.Promised K f →
      I_RunP f (Finset.univ : Finset (Fin N)) aL aG P R mT mC C_F := by
    intro K hp
    have h2 : U02C6.AllTwo f (Finset.univ : Finset (Fin N)) := by
      intro u hu
      have hall := U02CM.all_pairs_of_promised hp u
      have hge : 2 ≤ (cls Finset.univ f u).card := (mem_classes_iff.1 hu).2
      have hle : (cls Finset.univ f u).card ≤ 2 := by simpa [cls] using hall
      omega
    have hFP : U02C6.I_FindsP f (Finset.univ : Finset (Fin N)) aL aG (toC6Prm P) mT mC δ C_F
        (glueWF P mC N) := by
      have := i_findsP_C6_of_level (D₀ := (Finset.univ : Finset (Fin N))) P mT mC
        (by rw [hcard]; exact hN) h2 hL hG.1 hT hC
      simpa [hcard, hCF_eq] using this
    have hgen := U02C6.listProgP_expCost_general (D₀ := (Finset.univ : Finset (Fin N)))
      (by rw [hcard]; exact hN) hCF h2 hna ((I_Level_iff_C6 f aL).1 hL)
      ((H_Radix_iff_C6 P R).1 hRad) hG.1 hT hC hFP (by rw [hcard, ← badCoeff_eq_C6]; exact hδ)
    unfold I_RunP
    rw [gcost_eq_C6, listProgP_eq_C6]
    exact hgen
  have hLow : I_Lower E :=
    (I_Lower_iff_C9 E).2 (U02C9.i_lower_prog (toC9Env E) ((H_LZ_iff_C9 (ProgAdm E)).1 hLZ))
  have hmain := listing_main f hN hCF hH hτ i_fejer20_exact hna hRad hG hT hC hRun hRunP hLow
  refine ⟨hmain.1, hmain.2.1, ?_, hmain.2.2.2⟩
  intro K hK1 hKN hp
  obtain ⟨hall, hps, hcostP⟩ := hmain.2.2.1 K hK1 hKN hp
  have h2 : U02C6.AllTwo f (Finset.univ : Finset (Fin N)) := by
    intro u hu
    have hge : 2 ≤ (cls Finset.univ f u).card := (mem_classes_iff.1 hu).2
    have hle : (cls Finset.univ f u).card ≤ 2 := by simpa [cls] using hall u
    omega
  have hcorrP := U02C6.listProgP_correct f (Finset.univ : Finset (Fin N)) h2 hna
    ((I_Level_iff_C6 f aL).1 hL) hG.1 hT hC
  rw [hcard, ← listProgP_eq_C6] at hcorrP
  exact ⟨hall, hps, hcorrP, hcostP⟩

/-- Fully assembled non-free upper bound of Corollary 2, extracted directly from part (iii) of
`listing_main_glue` for the explicit program `listProgP f Finset.univ`. -/
theorem cor2_upper_nonfree_glue {N M K : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv}
    (hN : 12 ≤ N)
    (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hp : U02C2.Promised K f)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hLZ : H_LZ (ProgAdm E)) :
    Targets.AllPairs f ∧
    U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
    (lawOut (ansG f aL aG (rN N) mT mC) (listProgP f (Finset.univ : Finset (Fin N)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
      ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ∧
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProgP f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal
        (4 * runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) * U02CM.scale N K) :=
  (listing_main_glue f hN hH hτ hna hRad hG hT hC hδ hLZ).2.2.1 K hK1 hKN hp

/-- Fully assembled alternation bound combining `CollListG.listProg` (discharged via
`U02C8L`, `U02C4`, `U02C5`, `U02C6`) with the stage-counter run time `H_AlgB` of algorithm B.
Algorithm B is formalized at the stage-counter trace level (`U02CM.Path f true`) and is not
constructed as an explicit `GProg` program. -/
theorem alternate_min_glue {N M C d : ℕ} [NeZero M] (f : Fin N → Fin M) {a : U02CM.Prices}
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ] [Finite Ω] [Finite Ξ]
    (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞}
    (A : Ω → ℝ) (Y : Ξ → U02CM.Path f true) (p : Bool)
    (hN : 12 ≤ N)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hA1 : ∀ ω, 1 ≤ A ω)
    (hA_cost : ENNReal.ofReal (∫ ω, A ω ∂μ) ≤
      expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProg f (Finset.univ : Finset (Fin N))))
    (hB : H_AlgB (C := C) (d := d) (a := a) ν Y p) :
    U02CM.alternate μ ν A (fun ξ => U02CM.time a p (Y ξ)) ≤
      48 * min
        (runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ))
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  set C_F : ℝ := (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)
  have hCF_eq : C_F = U02C5.walkConst (toC5Prm P) mC := rfl
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hL : I_Level f aL := i_level_of_exact hH hτ
  have hF : U02C6.I_Finds f (Finset.univ : Finset (Fin N)) aL aG (toC6Prm P) mT mC δ C_F
      (glueWF P mC N) := by
    have := i_finds_C6_of_level (D₀ := (Finset.univ : Finset (Fin N))) P mT mC
      (by rw [hcard]; exact hN) hL hG.1 hT hC
    simpa [hcard, hCF_eq] using this
  have hRun6 : U02C6.I_Run f (Finset.univ : Finset (Fin N)) aL aG (toC6Prm P) R B₀ mT mC C_F :=
    U02C6.listProg_expCost (by rw [hcard]; exact hN) hCF hna
      ((I_Level_iff_C6 f aL).1 hL) ((H_Radix_iff_C6 P R).1 hRad)
      ((H_BBHT_iff_C6 f aG P B₀ δ).1 hG) hT hC hF (by rw [hcard, ← badCoeff_eq_C6]; exact hδ)
  have hRun : I_Run f (Finset.univ : Finset (Fin N)) aL aG P R B₀ mT mC C_F :=
    (I_Run_iff_C6 f Finset.univ aL aG P R B₀ mT mC C_F).2 hRun6
  exact alternate_min μ ν A Y p hCF hA1 hA_cost hRun hB

end GlueMain

/-! ### 6. Componentwise non-vacuity and failing-case links -/

section ComponentWitnesses

/-- Componentwise non-vacuity summary: the named hypotheses of `listing_main_glue` are satisfied
separately across `U02C8L` (`H_Level`), `U02C9` (`H_LZ` and `ProgAdm`), `U02C3` (colliding
stage-counter traces `Path`), `U02C6` (whole-run expected cost), and `U02C4` (single-search
expected cost). No single joint instance satisfying all named hypotheses simultaneously is
claimed. -/
theorem component_nonvac :
    H_Level U02C8.halfNat (U02C8L.exactAns U02C8.halfNat) (1 / 20) levelNone ∧
    H_LZ (U02C9.ProgAdm U02C9.revealEnv) ∧
    U02C2.Cor2Lower (U02C9.ProgAdm U02C9.revealEnv) ∧
    U02CM.Chernoff (MeasureTheory.Measure.dirac ()) 512 (U02CM.fault (U02C3.run1 true)) ∧
    expCost (ansG U02C6.fOne (U02C6.aL_det U02C6.fOne) (U02C6.aG_exact U02C6.fOne) (rN 512)
          2400000 300)
        (U02C6.gcost U02C6.fOne ⟨1, 1, 1, 1⟩ 2400000 300 (rN 512))
        (listProg U02C6.fOne U02C6.D512) ≤
      ENNReal.ofReal
        (U02C6.runConst 1 2400000 (136 * ((4 + 300 : ℕ) : ℝ) * 1) *
            ((512 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) +
              Real.sqrt 512 * (2 : ℝ) ^ ((3 : ℝ) / 4)) +
          3 * Real.sqrt 512 * Real.sqrt 2) ∧
    U02C4.I_Level (fun x : ℕ => x / 2) (U02C4.probLaw (fun x : ℕ => x / 2)) :=
  ⟨U02C8L.exact_nondegenerate.1,
    U02C9.revealEnv_nonvac.2.1,
    U02C9.revealEnv_nonvac.2.2.2.1,
    U02C3.no_fault_run1 true,
    U02C6.listProg_expCost_nonvac_concrete,
    U02C4.searchP_expCost_prob_instance.1⟩

/-- Failing case for `ZeroQuery` over the adaptive reveal environment (`U02C9.noZeroAdm`):
`H_LZ` holds while `ZeroQuery` and `Cor2Lower` both fail. -/
theorem glue_failing_zeroQuery :
    H_LZ U02C9.noZeroAdm ∧
    U02C2.LiuZhandry U02C9.noZeroAdm (1 / 12) ∧
    ¬ U02C2.ZeroQuery U02C9.noZeroAdm ∧
    ¬ U02C2.Cor2Lower U02C9.noZeroAdm :=
  U02C9.noZeroAdm_fails_zero_and_cor2

end ComponentWitnesses

end U02C10
