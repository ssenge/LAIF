import U02C6_Aux

/-!
# Expected cost of the explicit collision listing run

This module proves:
1. Per-stage expected cost bounds (`stage_expCost_pot`, `stage_expCost`) for `CollListG.stage`,
   including adaptive stopping (`y.fin = true`) and the full-scan branch (`cost ≤ |D| ≤ N`).
2. Whole-run expected cost (`listProg_expCost`, discharging `I_Run`) for `CollListG.listProg`
   via `chain_pot_expCost`, `CollListMain.listing_sum_scaled`, `Targets.scan_threshold`,
   `Targets.scan_domain`, and `CollListG.stage_safe`.
3. Promise form (`listProgP_expCost`, `listProgP_expCost_promised`, `listProgP_correct`) for
   `listProgP`, where `GQ.grover` queries are replaced by `Prog.pure (extractedTable f X)` and
   the class-size square-root sum is absent.
4. Non-vacuity on `N = 512` with one collision class of size `2`, and failing cases for `H_Radix`,
   `N < 12`, and dropping the Grover class-size sum for a class of size `2^10`.
-/

namespace U02C6

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

private theorem tsum_bool (g : Bool → ℝ≥0∞) : ∑' b : Bool, g b = g false + g true := by
  rw [tsum_fintype, Fintype.univ_bool, Finset.sum_pair (by decide : (true : Bool) ≠ false),
    add_comm]

section StageCost

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem stage_expCost_fin (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC N i : ℕ) {y : St α β} (hfin : y.fin = true) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N)) (stage f N i y) = 0 := by
  rw [stage, if_pos hfin, expCost_pure]

theorem stage_expCost_scan (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC N i : ℕ) {y : St α β}
    (hfin : y.fin = false) (hscan : N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2))
    (hNeq : D₀.card = N) (hyD : y.D ⊆ D₀) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N)) (stage f N i y) = (y.D.card : ℝ≥0∞) ∧
      (y.D.card : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
  constructor
  · rw [stage, if_neg (by simp [hfin]), if_pos hscan, expCost_scanP]
  · exact_mod_cast (by rw [← hNeq]; exact Finset.card_le_card hyD : y.D.card ≤ N)

theorem stageExpr_nonneg {N g : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2 : ℝ) / 3)) :
    0 ≤ stageExpr N g := by
  have hr := (rg_bounds hN hg hgN).1
  unfold stageExpr
  positivity

theorem rg_le_stageExpr {N g : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2 : ℝ) / 3)) :
    rg N g ≤ stageExpr N g := by
  have hr := (rg_bounds hN hg hgN).1
  unfold stageExpr
  have h1 : 0 ≤ g * Real.sqrt (rg N g) := by positivity
  have h2 : 0 ≤ N * Real.sqrt (g / rg N g) := by positivity
  linarith

/-- Per-stage expected cost plus potential drop for a regular stage (`(2 ^ i) ^ 3 < N ^ 2`). -/
theorem stage_expCost_pot {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hlev : LevelSound f aL) (hRad : H_Radix P R)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hF : I_Finds f D₀ aL aG P mT mC δ C_F W_F)
    {i : ℕ} (hi : i ≤ Nat.clog 2 D₀.card) (hlt : (2 ^ i) ^ 3 < D₀.card ^ 2)
    {y : St α β} (hy : StageInv f D₀ D₀.card i y) (hrem : RemInv f D₀ y) :
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stage f D₀.card i y) +
      ∑' z, lawOut (ansG f aL aG (rN D₀.card) mT mC) (stage f D₀.card i y) z *
        ENNReal.ofReal (pot f D₀ D₀.card P true z) ≤
      ENNReal.ofReal (pot f D₀ D₀.card P true y) +
        ENNReal.ofReal (stageConst R mT C_F * stageExpr (D₀.card : ℝ) ((2 : ℝ) ^ i)) +
        ((W_F + stageWorst P D₀.card mT mC : ℕ) : ℝ≥0∞) * δ := by
  set N := D₀.card with hNdef
  set ans := ansG f aL aG (rN N) mT mC
  set cost := gcost f P mT mC (rN N)
  set Φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (pot f D₀ N P true z)
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hg1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrN : ((rN N i : ℕ) : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hN hlt'
  have hse0 : 0 ≤ stageExpr (N : ℝ) ((2 : ℝ) ^ i) := stageExpr_nonneg hN' hg1 hlt'
  have hrg_se : rg (N : ℝ) ((2 : ℝ) ^ i) ≤ stageExpr (N : ℝ) ((2 : ℝ) ^ i) :=
    rg_le_stageExpr hN' hg1 hlt'
  have hsc0 : 0 ≤ stageConst R mT C_F := by unfold stageConst; positivity
  by_cases hfin : y.fin = true
  · rw [stage, if_pos hfin, expCost_pure, zero_add]
    have hpure : ∑' z, lawOut ans (Prog.pure y) z * Φ z = Φ y := by
      simp only [lawOut, PMF.pure_apply]
      rw [tsum_eq_single y]
      · simp
      · intro z hz; simp [hz]
    rw [hpure]
    exact le_self_add.trans le_self_add
  · have hfin' : y.fin = false := by simpa using hfin
    have hnotscan : ¬ (N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2)) := by omega
    set pT : PMF Bool := testLaw (markedFrac f y.D (rN N i)) mT
    set cont : Bool → GProg α β (St α β) := fun ok =>
      if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
        findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
      else Prog.pure y
    rw [stage, if_neg hfin, if_neg hnotscan]
    rw [show expCost ans cost (Prog.query (GQ.test y.D i) cont) +
          ∑' z, lawOut ans (Prog.query (GQ.test y.D i) cont) z * Φ z =
        ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) +
          ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z)
      from expCost_query_test_pot f aL aG P mT mC (rN N) Φ y.D i cont]
    have htest_cost : ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [hrN]
      have hT1 : (P.T₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad.2
      have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by
        linarith [(rg_bounds hN' hg1 hlt').1]
      calc (mT : ℝ) * ((P.T₁ : ℝ) * rg (N : ℝ) ((2 : ℝ) ^ i))
          ≤ (mT : ℝ) * ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by gcongr
        _ = (mT : ℝ) * (R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) := by ring
    have hbool : ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z) =
        pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) := by
      rw [tsum_bool]
      congr 1
      have hf : expCost ans cost (cont false) + ∑' z, lawOut ans (cont false) z * Φ z = Φ y := by
        simp only [cont, Bool.false_eq_true, ite_false, expCost_pure, zero_add, lawOut, PMF.pure_apply]
        rw [tsum_eq_single y]
        · simp
        · intro z hz; simp [hz]
      rw [hf]
    rw [hbool]
    have hsum1 : pT false + pT true = 1 := by
      have := PMF.tsum_coe pT
      rwa [tsum_bool] at this
    have hbranch :
        pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) ≤
          Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
      by_cases hmark : markedFrac f y.D (rN N i) ≤ 2 * (1 / 1500)
      · have ⟨hr2, hr4⟩ := rN_bounds_nat hN hlt
        obtain ⟨hbig, -⟩ := hy.2.1 hfin'
        have hctx : Ctx f D₀ N (rN N i) (Ist N (rN N i)) y.D :=
          ⟨hN, rfl, hr2, hr4, Ist_spec (by omega), hy.1.sub, hbig, hmark, hna y.D hy.1.sub _⟩
        have hlinv : LoopInv f D₀ N (rN N i) (Ist N (rN N i)) y.D y (rN N i) :=
          ⟨hy.1, subset_rfl, hbig, hfin', hr2, le_rfl, by omega⟩
        have hfl := hF i y hlt hctx hlinv hrem
        have hwalk : walkBudget (N : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i) ≤
            5 * stageExpr (N : ℝ) ((2 : ℝ) ^ i) := by
          have hw := walk_stage_cost (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (k := 2 * 2 ^ i)
            hN' hg1 hlt' (by push_cast; linarith)
          have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by linarith [(rg_bounds hN' hg1 hlt').1]
          unfold walkBudget
          linarith
        have hsetup_cost : ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          rw [hrN]
          have hC1 : (P.C₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad.1
          have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by linarith [(rg_bounds hN' hg1 hlt').1]
          gcongr
        have hct : expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z ≤
            Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
              ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
          simp only [cont, ↓reduceIte]
          rw [show expCost ans cost (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) +
                ∑' z, lawOut ans (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z =
              ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) +
                (expCost ans cost (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) +
                  ∑' z, lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z)
            from expCost_query_setup_pot f aL aG P mT mC (rN N) Φ y.D i _]
          have hCF_w : ENNReal.ofReal (C_F * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) ≤
              ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hwalk hCF
            linarith
          have hWle : (W_F : ℝ≥0∞) * δ ≤ ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
            refine mul_le_mul' ?_ le_rfl
            exact_mod_cast Nat.le_add_right W_F (stageWorst P N mT mC)
          calc ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) + _
              ≤ ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  (Φ y + ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                    ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ) :=
                add_le_add hsetup_cost (hfl.trans (add_le_add (add_le_add le_rfl hCF_w) hWle))
            _ = Φ y + (ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i))) +
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by ring
            _ = Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  show (R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) +
                      (5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) =
                    ((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) by ring]
        set A := ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ
        calc pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z)
            ≤ pT false * (Φ y + A) + pT true * (Φ y + A) := by
              refine add_le_add (mul_le_mul' le_rfl le_self_add) (mul_le_mul' le_rfl ?_)
              simpa [A, add_assoc] using hct
          _ = (pT false + pT true) * (Φ y + A) := by ring
          _ = Φ y + A := by rw [hsum1, one_mul]
          _ = _ := by simp [A, add_assoc]
      · have hgt : 1 / 750 < markedFrac f y.D (rN N i) := by linarith
        have hpT : pT true ≤ δ := by
          have h1 : (testLaw (markedFrac f y.D (rN N i)) mT).toOuterMeasure {true} ≤ δ :=
            (test_pass_prob hgt mT).trans hT
          simpa [pT, PMF.toOuterMeasure_apply_singleton] using h1
        have hw : expCost ans cost (cont true) ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
          simpa only [cont, ↓reduceIte] using
            setup_findLoop_expCost_worst (aG := aG) (P := P) (mT := mT) (mC := mC) rfl hN hi hlt hlev hy.1.sub
        have hlo : lawOut ans (cont true) =
            lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) := by
          simpa only [cont, ↓reduceIte] using lawOut_query_setup f aL aG mT mC (rN N) y.D i _
        have hΦ : ∑' z, lawOut ans (cont true) z * Φ z ≤ Φ y := by
          rw [hlo]
          calc ∑' z, lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z
              ≤ ∑' z, lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ y := by
                refine ENNReal.tsum_le_tsum fun z => ?_
                by_cases hz : z ∈ (lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i))).support
                · have hsub := findLoop_support_sub ans f N i _ _ _ y _ z hz
                  exact mul_le_mul' le_rfl
                    (ENNReal.ofReal_le_ofReal (pot_mono hsub (fun h => absurd h hfin)))
                · have h0 : lawOut ans (findLoop f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z = 0 := by
                    simpa [PMF.mem_support_iff] using hz
                  simp [h0]
            _ = Φ y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        calc pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z)
            ≤ pT false * Φ y + pT true * ((stageWorst P N mT mC : ℝ≥0∞) + Φ y) :=
              add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hw hΦ))
          _ = (pT false + pT true) * Φ y + pT true * (stageWorst P N mT mC : ℝ≥0∞) := by ring
          _ = Φ y + pT true * (stageWorst P N mT mC : ℝ≥0∞) := by rw [hsum1, one_mul]
          _ ≤ Φ y + δ * (stageWorst P N mT mC : ℝ≥0∞) :=
              add_le_add le_rfl (mul_le_mul' hpT le_rfl)
          _ ≤ Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
              rw [mul_comm δ]
              have hWle : (stageWorst P N mT mC : ℝ≥0∞) * δ ≤
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
                refine mul_le_mul' ?_ le_rfl
                exact_mod_cast Nat.le_add_left (stageWorst P N mT mC) W_F
              exact add_le_add le_self_add hWle
    calc ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) + _
        ≤ ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            (Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
              ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ) :=
          add_le_add htest_cost hbranch
      _ = Φ y + (ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i))) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by ring
      _ = Φ y + ENNReal.ofReal (stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show ((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) +
                ((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) =
              stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i) by
                unfold stageConst; ring]

/-- Standalone per-stage expected cost bound for `CollListG.stage`: zero when finished (adaptive
stop), at most `|y.D| ≤ N` on the scan branch, and bounded by `stageConst * stageExpr` plus
potential and bad-event terms when `(2 ^ i) ^ 3 < N ^ 2`. -/
theorem stage_expCost {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hlev : LevelSound f aL) (hRad : H_Radix P R)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hF : I_Finds f D₀ aL aG P mT mC δ C_F W_F)
    {i : ℕ} (hi : i ≤ Nat.clog 2 D₀.card)
    {y : St α β} (hy : StageInv f D₀ D₀.card i y) (hrem : RemInv f D₀ y) :
    (y.fin = true →
      expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stage f D₀.card i y) = 0) ∧
    (y.fin = false → ¬ ((2 ^ i) ^ 3 < D₀.card ^ 2) →
      expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stage f D₀.card i y) ≤ (D₀.card : ℝ≥0∞)) ∧
    ((2 ^ i) ^ 3 < D₀.card ^ 2 →
      expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stage f D₀.card i y) ≤
      ENNReal.ofReal (pot f D₀ D₀.card P true y +
        stageConst R mT C_F * stageExpr (D₀.card : ℝ) ((2 : ℝ) ^ i)) +
      ((W_F + stageWorst P D₀.card mT mC : ℕ) : ℝ≥0∞) * δ) := by
  refine ⟨fun hfin => stage_expCost_fin f aL aG P mT mC D₀.card i hfin, ?_, ?_⟩
  · intro hfin hnot
    have h := stage_expCost_scan f D₀ aL aG P mT mC D₀.card i hfin (Or.inr hnot) rfl hy.1.sub
    rw [h.1]; exact h.2
  · intro hlt
    have hpot := stage_expCost_pot hN hCF hna hlev hRad hT hF hi hlt hy hrem
    have hle : expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stage f D₀.card i y) ≤ _ := le_trans le_self_add hpot
    refine hle.trans (le_of_eq ?_)
    have hN' : (12 : ℝ) ≤ (D₀.card : ℝ) := by exact_mod_cast hN
    have hse0 := stageExpr_nonneg hN' (one_le_pow₀ (by norm_num)) (pow_lt_rpow hlt)
    have hsc0 : 0 ≤ stageConst R mT C_F := by unfold stageConst; positivity
    rw [ENNReal.ofReal_add (pot_nonneg _ _ _ _ _ _) (mul_nonneg hsc0 hse0)]

end StageCost

section WholeRun

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Active stage indices: below the scan threshold and within the `StageInv` bound `96000 K`. -/
def activeStages (N K : ℕ) : Finset ℕ :=
  (Finset.range (numStages N)).filter fun i => (2 ^ i) ^ 3 < N ^ 2 ∧ (i = 0 ∨ 2 ^ i ≤ 96000 * K)

theorem zero_mem_activeStages {N K : ℕ} (hN : 12 ≤ N) : 0 ∈ activeStages N K := by
  unfold activeStages numStages
  simp only [Finset.mem_filter, Finset.mem_range, pow_zero, one_pow, true_or, and_true]
  refine ⟨by omega, ?_⟩
  nlinarith

theorem threshold_scan_6000 {N K : ℕ} {i : ℕ} (hN : 12 ≤ N)
    (hge : ¬ ((2 ^ i) ^ 3 < N ^ 2)) (hK : 2 ^ i ≤ 96000 * K) :
    (N : ℝ) ≤ 6000 * Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  have hN' : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hK' : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hN2 : (N : ℝ) ^ 2 ≤ ((2 ^ i : ℕ) : ℝ) ^ 3 := by
    have : N ^ 2 ≤ (2 ^ i) ^ 3 := by omega
    exact_mod_cast this
  have h2K : ((2 ^ i : ℕ) : ℝ) ≤ 96000 * (K : ℝ) := by exact_mod_cast hK
  have hkey : (N : ℝ) ^ 2 ≤ 6000 ^ 4 * (K : ℝ) ^ 3 := by
    calc (N : ℝ) ^ 2 ≤ ((2 ^ i : ℕ) : ℝ) ^ 3 := hN2
      _ ≤ (96000 * (K : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2K 3
      _ = 96000 ^ 3 * (K : ℝ) ^ 3 := by ring
      _ ≤ 6000 ^ 4 * (K : ℝ) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
  have hscan := Targets.scan_key hN' hK' (by norm_num) hkey
  have hrp : (K : ℝ) ^ ((3 : ℝ) / 4) ≤ ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hK' (by linarith) (by norm_num)
  exact hscan.trans (mul_le_mul_of_nonneg_left hrp (by positivity))

private theorem combine_run_bound {R mT : ℕ} {C_F X Y S : ℝ}
    (h1 : 1 ≤ X) (hY : 0 ≤ Y) :
    ((4 * (R : ℝ) + 2) * Y + S) +
      ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y) + 1) ≤
      runConst R mT C_F * (X + Y) + S := by
  have hRX : 0 ≤ (R : ℝ) * X := mul_nonneg (Nat.cast_nonneg R) (by linarith)
  have hdiff : (runConst R mT C_F * (X + Y) + S) -
      (((4 * (R : ℝ) + 2) * Y + S) +
        ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y) + 1)) =
      4 * ((R : ℝ) * X) + 2 * X + (X - 1) + Y := by
    unfold runConst; ring
  linarith

private theorem combine_run_bound_promise {R mT : ℕ} {C_F X Y : ℝ}
    (h1 : 1 ≤ X) (hY : 0 ≤ Y) :
    (4 * (R : ℝ) + 2) * Y +
      ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y) + 1) ≤
      runConst R mT C_F * (X + Y) := by
  have h := combine_run_bound (R := R) (mT := mT) (C_F := C_F) (S := 0) h1 hY
  simpa using h

private theorem pure_stage_pot_le
    (ans : (q : GQ α β) → PMF (GR α β q)) (cost : GQ α β → ℕ)
    (Φ : St α β → ℝ≥0∞) (y : St α β) (b e : ℝ≥0∞) :
    expCost ans cost (Prog.pure y) + ∑' z, lawOut ans (Prog.pure y) z * Φ z ≤ Φ y + b + e := by
  rw [expCost_pure, zero_add]
  have hpure : ∑' z, lawOut ans (Prog.pure y) z * Φ z = Φ y := by
    simp only [lawOut, PMF.pure_apply]
    rw [tsum_eq_single y]
    · simp
    · intro z hz; simp [hz]
  rw [hpure]
  exact le_self_add.trans le_self_add

private noncomputable def stageB (N K Imax R mT : ℕ) (C_F : ℝ) (i : ℕ) : ℝ :=
  if i ≤ Imax then stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)
  else if i = Imax + 1 then 6000 * Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4)
  else 0

private theorem stageB_nonneg {N K Imax R mT : ℕ} {C_F : ℝ}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F) (hImax_pow : (2 ^ Imax) ^ 3 < N ^ 2) (i : ℕ) :
    0 ≤ stageB N K Imax R mT C_F i := by
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsc0 : 0 ≤ stageConst R mT C_F := by unfold stageConst; positivity
  unfold stageB
  split_ifs with h1 h2
  · have hlt_i : (2 ^ i) ^ 3 < N ^ 2 := by
      have hp : 2 ^ i ≤ 2 ^ Imax := Nat.pow_le_pow_right (by norm_num) h1
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hp 3) hImax_pow
    exact mul_nonneg hsc0 (stageExpr_nonneg hN' (one_le_pow₀ (by norm_num)) (pow_lt_rpow hlt_i))
  · positivity
  · exact le_rfl

private theorem stageB_sum_le {N K Imax R mT : ℕ} {C_F : ℝ}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F)
    (hImax_lt : Imax < numStages N)
    (hImax_pow : (2 ^ Imax) ^ 3 < N ^ 2)
    (hImax_K : Imax = 0 ∨ 2 ^ Imax ≤ 96000 * K) :
    ∑ i ∈ Finset.range (numStages N), ENNReal.ofReal (stageB N K Imax R mT C_F i) ≤
      ENNReal.ofReal ((56 * 96000 * stageConst R mT C_F + 6000) *
        ((N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
          Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4))) := by
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hsc0 : 0 ≤ stageConst R mT C_F := by unfold stageConst; positivity
  have hImax_rpow : (2 : ℝ) ^ Imax < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hImax_pow
  have hImax_scaled : (2 : ℝ) ^ Imax ≤ 96000 * ((K : ℝ) + 1) := by
    rcases hImax_K with h0 | hk
    · rw [h0, pow_zero]; linarith
    · have : ((2 ^ Imax : ℕ) : ℝ) ≤ ((96000 * K : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at this; linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => stageB_nonneg hN hCF hImax_pow i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit : ∑ i ∈ Finset.range (numStages N), stageB N K Imax R mT C_F i ≤
      (∑ i ∈ Finset.range (Imax + 1), stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
        6000 * Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    have hpoint : ∀ i ∈ Finset.range (numStages N),
        stageB N K Imax R mT C_F i ≤
          (if i ≤ Imax then stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i) else 0) +
          (if i = Imax + 1 then 6000 * Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) else 0) := by
      intro i _; unfold stageB; split_ifs <;> first | omega | linarith
    refine (Finset.sum_le_sum hpoint).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have hfilt : (Finset.range (numStages N)).filter (fun i => i ≤ Imax) = Finset.range (Imax + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt]
    · by_cases hmem : Imax + 1 ∈ Finset.range (numStages N)
      · rw [Finset.sum_ite_eq' _ (Imax + 1), ite_eq_left hmem]
      · rw [Finset.sum_ite_eq' _ (Imax + 1), ite_eq_right hmem]; positivity
  have hreg_sum := listing_sum_scaled (N : ℝ) (K : ℝ) (stageConst R mT C_F) 96000
    hN' hK' hsc0 (by norm_num) Imax hImax_rpow hImax_scaled
    (fun i => stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) (fun _ _ => le_rfl)
  have hnn1 : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by positivity
  calc ∑ i ∈ Finset.range (numStages N), stageB N K Imax R mT C_F i
      ≤ (∑ i ∈ Finset.range (Imax + 1), stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
          6000 * Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) := hsplit
    _ ≤ 56 * 96000 * stageConst R mT C_F *
          ((N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          6000 * ((N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4)) := by
        refine add_le_add hreg_sum ?_
        linarith
    _ = _ := by ring

private theorem stage_err_sum_le {P : Prm} {N mT mC W_F : ℕ} {δ : ℝ≥0∞}
    (hδ : ((badCoeff P N mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    ∑ i ∈ Finset.range (numStages N),
      (((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ +
        ((i * stageBound N : ℕ) : ℝ≥0∞) * δ * (stageWorst P N mT mC : ℝ≥0∞)) ≤
      ENNReal.ofReal 1 := by
  have hterm : ∀ i ∈ Finset.range (numStages N),
      ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ +
        ((i * stageBound N : ℕ) : ℝ≥0∞) * δ * (stageWorst P N mT mC : ℝ≥0∞) ≤
        ((W_F + (1 + numStages N * stageBound N) * stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
    intro i hi
    have hilt : i ≤ numStages N := le_of_lt (Finset.mem_range.1 hi)
    have hfail_le : ((i * stageBound N : ℕ) : ℝ≥0∞) * δ * (stageWorst P N mT mC : ℝ≥0∞) ≤
        ((numStages N * stageBound N * stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
      rw [mul_right_comm]
      refine mul_le_mul' ?_ le_rfl
      have : i * stageBound N * stageWorst P N mT mC ≤
          numStages N * stageBound N * stageWorst P N mT mC :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hilt)
      exact_mod_cast this
    calc ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ +
            ((i * stageBound N : ℕ) : ℝ≥0∞) * δ * (stageWorst P N mT mC : ℝ≥0∞)
        ≤ ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ +
            ((numStages N * stageBound N * stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ :=
          add_le_add le_rfl hfail_le
      _ = ((W_F + stageWorst P N mT mC + numStages N * stageBound N * stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
          rw [← add_mul]; push_cast; rfl
      _ = _ := by
          congr 1; exact_mod_cast (by ring : W_F + stageWorst P N mT mC +
            numStages N * stageBound N * stageWorst P N mT mC =
            W_F + (1 + numStages N * stageBound N) * stageWorst P N mT mC)
  calc ∑ i ∈ Finset.range (numStages N),
          (((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ +
            ((i * stageBound N : ℕ) : ℝ≥0∞) * δ * (stageWorst P N mT mC : ℝ≥0∞))
      ≤ ∑ _i ∈ Finset.range (numStages N),
          ((W_F + (1 + numStages N * stageBound N) * stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ :=
        Finset.sum_le_sum hterm
    _ = ((badCoeff P N mT mC W_F : ℕ) : ℝ≥0∞) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        unfold badCoeff; push_cast; rfl
    _ ≤ 1 := hδ
    _ = ENNReal.ofReal 1 := by simp

private theorem finish_run_bound {R mT : ℕ} {C_F X Y S : ℝ} {lhs Φ₀ sb se : ℝ≥0∞}
    (hCF : 0 ≤ C_F) (h1 : 1 ≤ X) (hY : 0 ≤ Y) (hS : 0 ≤ S)
    (hmain : lhs ≤ Φ₀ + (sb + se))
    (hΦ : Φ₀ ≤ ENNReal.ofReal ((4 * (R : ℝ) + 2) * Y + S))
    (hsb : sb ≤ ENNReal.ofReal ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y)))
    (hse : se ≤ ENNReal.ofReal 1) :
    lhs ≤ ENNReal.ofReal (runConst R mT C_F * (X + Y) + S) := by
  have hsc0 : 0 ≤ stageConst R mT C_F := by unfold stageConst; positivity
  have hA : 0 ≤ (4 * (R : ℝ) + 2) * Y + S := by positivity
  have hB : 0 ≤ (56 * 96000 * stageConst R mT C_F + 6000) * (X + Y) :=
    mul_nonneg (by linarith) (by linarith)
  calc lhs
      ≤ ENNReal.ofReal ((4 * (R : ℝ) + 2) * Y + S) +
          (ENNReal.ofReal ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y)) +
            ENNReal.ofReal 1) :=
        hmain.trans (add_le_add hΦ (add_le_add hsb hse))
    _ = ENNReal.ofReal (((4 * (R : ℝ) + 2) * Y + S) +
          ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y) + 1)) := by
        rw [← ENNReal.ofReal_add hB zero_le_one,
          ← ENNReal.ofReal_add hA (add_nonneg hB zero_le_one)]
    _ ≤ ENNReal.ofReal (runConst R mT C_F * (X + Y) + S) :=
        ENNReal.ofReal_le_ofReal (combine_run_bound h1 hY)

private theorem finish_run_bound_promise {R mT : ℕ} {C_F X Y : ℝ} {lhs Φ₀ sb se : ℝ≥0∞}
    (hCF : 0 ≤ C_F) (h1 : 1 ≤ X) (hY : 0 ≤ Y)
    (hmain : lhs ≤ Φ₀ + (sb + se))
    (hΦ : Φ₀ ≤ ENNReal.ofReal ((4 * (R : ℝ) + 2) * Y))
    (hsb : sb ≤ ENNReal.ofReal ((56 * 96000 * stageConst R mT C_F + 6000) * (X + Y)))
    (hse : se ≤ ENNReal.ofReal 1) :
    lhs ≤ ENNReal.ofReal (runConst R mT C_F * (X + Y)) := by
  have h := finish_run_bound (S := 0) hCF h1 hY le_rfl hmain (by simpa using hΦ) hsb hse
  simpa using h

/-- Core whole-run accounting lemma parameterized by stage safety and regular-stage potential
bounds, shared by `listProg_expCost` and the unconditional concrete non-vacuity proof. -/
theorem listProg_expCost_core {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (hL : I_Level f aL) (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P D₀.card mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hsafe : ∀ i < numStages D₀.card, ∀ y,
      StageInv f D₀ D₀.card i y ∧ RemInv f D₀ y →
      SafeWithin (goodG f D₀.card (rN D₀.card))
        (fun z => StageInv f D₀ D₀.card (i + 1) z ∧ RemInv f D₀ z)
        (stage f D₀.card i y) (stageBound D₀.card))
    (hreg : ∀ i < numStages D₀.card, (2 ^ i) ^ 3 < D₀.card ^ 2 →
      ∀ y, StageInv f D₀ D₀.card i y → RemInv f D₀ y →
        expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
            (stage f D₀.card i y) +
          ∑' z, lawOut (ansG f aL aG (rN D₀.card) mT mC) (stage f D₀.card i y) z *
            ENNReal.ofReal (pot f D₀ D₀.card P true z) ≤
          ENNReal.ofReal (pot f D₀ D₀.card P true y) +
            ENNReal.ofReal (stageConst R mT C_F * stageExpr (D₀.card : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P D₀.card mT mC : ℕ) : ℝ≥0∞) * δ) :
    I_Run f D₀ aL aG P R B₀ mT mC C_F := by
  unfold I_Run
  set N := D₀.card with hNdef
  set K := Kc f D₀ with hKdef
  set ans := ansG f aL aG (rN N) mT mC
  set cost := gcost f P mT mC (rN N)
  set Φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (pot f D₀ N P true z)
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hne : (activeStages N K).Nonempty := ⟨0, zero_mem_activeStages hN⟩
  set Imax := (activeStages N K).max' hne with hImax_def
  have hImax_mem : Imax ∈ activeStages N K := Finset.max'_mem _ hne
  have hImax_lt : Imax < numStages N := (Finset.mem_filter.1 hImax_mem).1 |> Finset.mem_range.1
  have hImax_pow : (2 ^ Imax) ^ 3 < N ^ 2 := (Finset.mem_filter.1 hImax_mem).2.1
  have hImax_K : Imax = 0 ∨ 2 ^ Imax ≤ 96000 * K := (Finset.mem_filter.1 hImax_mem).2.2
  have hnot_succ : Imax + 1 < numStages N →
      ¬ ((2 ^ (Imax + 1)) ^ 3 < N ^ 2) ∨ ¬ (2 ^ (Imax + 1) ≤ 96000 * K) := by
    intro hlt
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    have hmem : Imax + 1 ∈ activeStages N K :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, not_not.1 h1, Or.inr (not_not.1 h2)⟩
    have hle := Finset.le_max' (activeStages N K) (Imax + 1) hmem
    omega
  set e : ℕ → ℝ≥0∞ := fun _ => ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ
  set fail : ℕ → ℝ≥0∞ := fun i => ((i * stageBound N : ℕ) : ℝ≥0∞) * δ
  have hans := goodAnswers_ansG (N := N) (rr := rN N) (mT := mT) (mC := mC)
    hL.2 hL.1 hG.1 hT hC
  have hchain := chain_pot_expCost ans cost (fun i y => stage f N i y) Φ
    (fun y => y.D ⊆ D₀) (fun i y => StageInv f D₀ N i y ∧ RemInv f D₀ y)
    (St.init D₀) (numStages N) (fun i => ENNReal.ofReal (stageB N K Imax R mT C_F i)) e fail
    (stageWorst P N mT mC : ℝ≥0∞)
    subset_rfl
    (fun i _ y hy z hz => (stage_support_mono ans f N i y z hz).1.trans hy)
    (fun i _ y _ z hz => ENNReal.ofReal_le_ofReal
      (pot_mono (stage_support_mono ans f N i y z hz).1 (stage_support_mono ans f N i y z hz).2))
    (by
      intro i hi y hy
      by_cases hle : i ≤ Imax
      · have hlt_i : (2 ^ i) ^ 3 < N ^ 2 := by
          have hp : 2 ^ i ≤ 2 ^ Imax := Nat.pow_le_pow_right (by norm_num) hle
          exact lt_of_le_of_lt (Nat.pow_le_pow_left hp 3) hImax_pow
        have hr := hreg i hi hlt_i y hy.1 hy.2
        simpa [stageB, hle, e, Φ, ans, cost] using hr
      · by_cases heq : i = Imax + 1
        · subst heq
          rcases hnot_succ hi with hscan | hbigK
          · by_cases hfin : y.fin = true
            · rw [stage, ite_eq_left hfin]
              exact pure_stage_pot_le ans cost Φ y _ _
            · have hfin' : y.fin = false := by simpa using hfin
              have h2K : 2 ^ (Imax + 1) ≤ 96000 * K := by
                rcases (hy.1.2.1 hfin').2 with h0 | hk
                · omega
                · exact hk
              have hsc := stage_expCost_scan f D₀ aL aG P mT mC N (Imax + 1) hfin' (Or.inr hscan) rfl hy.1.1.sub
              have hN_le : (y.D.card : ℝ≥0∞) ≤ ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) := by
                refine hsc.2.trans ?_
                rw [← ENNReal.ofReal_natCast]
                refine ENNReal.ofReal_le_ofReal ?_
                have hgt : ¬ (Imax + 1 ≤ Imax) := by omega
                simp [stageB, hgt]
                exact threshold_scan_6000 hN hscan h2K
              have hΦle : ∑' z, lawOut ans (stage f N (Imax + 1) y) z * Φ z ≤ Φ y := by
                calc _ ≤ ∑' z, lawOut ans (stage f N (Imax + 1) y) z * Φ y := by
                      refine ENNReal.tsum_le_tsum fun z => ?_
                      by_cases hz : z ∈ (lawOut ans (stage f N (Imax + 1) y)).support
                      · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
                          (pot_mono (stage_support_mono ans f N (Imax + 1) y z hz).1
                            (stage_support_mono ans f N (Imax + 1) y z hz).2))
                      · have h0 : lawOut ans (stage f N (Imax + 1) y) z = 0 := by
                          simpa [PMF.mem_support_iff] using hz
                        simp [h0]
                  _ = Φ y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              rw [hsc.1]
              calc (y.D.card : ℝ≥0∞) + ∑' z, lawOut ans (stage f N (Imax + 1) y) z * Φ z
                  ≤ ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) + Φ y := add_le_add hN_le hΦle
                _ = Φ y + ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) := add_comm _ _
                _ ≤ _ := le_self_add
          · have hfin : y.fin = true := by
              by_contra hnf
              have hnf' : y.fin = false := by simpa using hnf
              rcases (hy.1.2.1 hnf').2 with h0 | hk
              · omega
              · exact hbigK hk
            rw [stage, ite_eq_left hfin]
            exact pure_stage_pot_le ans cost Φ y _ _
        · have hge2 : Imax + 2 ≤ i := by omega
          have hfin : y.fin = true := by
            rcases hnot_succ (by omega) with hscan | hbigK
            · refine hy.1.2.2 (by omega) (Or.inr ?_)
              have hp : 2 ^ (Imax + 1) ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              have hp3 : (2 ^ (Imax + 1)) ^ 3 ≤ (2 ^ (i - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
              omega
            · by_contra hnf
              have hnf' : y.fin = false := by simpa using hnf
              rcases (hy.1.2.1 hnf').2 with h0 | hk
              · omega
              · have hp : 2 ^ (Imax + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
          rw [stage, ite_eq_left hfin]
          exact pure_stage_pot_le ans cost Φ y _ _)
    (fun i hi y hy => stage_expCost_worst hNdef.symm hN (by unfold numStages at hi; omega) hL.2 hy)
    (fun i hi => lawOut_chain_fail ans hans (fun j y => stage f N j y)
      (fun j y => StageInv f D₀ N j y ∧ RemInv f D₀ y) (St.init D₀)
      ⟨stageInv_init f D₀, remInv_init f D₀⟩ (stageBound N) i
      (fun j hj y hy => hsafe j (lt_trans hj hi) y hy))
  have hmain : expCost ans cost (listProg f D₀) ≤
      Φ (St.init D₀) + (∑ i ∈ Finset.range (numStages N), ENNReal.ofReal (stageB N K Imax R mT C_F i) +
        ∑ i ∈ Finset.range (numStages N), (e i + fail i * (stageWorst P N mT mC : ℝ≥0∞))) := by
    rw [← Finset.sum_add_distrib]
    have h0 := le_trans le_self_add hchain
    refine h0.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpot0 : Φ (St.init D₀) ≤ ENNReal.ofReal
      ((4 * (R : ℝ) + 2) * (Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
        3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
          ∑ u ∈ classes D₀ f, Real.sqrt ((cls D₀ f u).card : ℝ)) := by
    rw [← mul_assoc (4 * (R : ℝ) + 2)]
    exact ENNReal.ofReal_le_ofReal (pot_init_bound hN hRad.1 hG.2)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hY0 : 0 ≤ Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
  have hS0 : 0 ≤ 3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
      ∑ u ∈ classes D₀ f, Real.sqrt ((cls D₀ f u).card : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  exact finish_run_bound hCF h1le hY0 hS0 hmain hpot0
    (stageB_sum_le hN hCF hImax_lt hImax_pow hImax_K) (stage_err_sum_le hδ)

/-- **Expected cost of the whole explicit run `CollListG.listProg` (`I_Run`).**
Assuming negative association [5, Theorem 2.11], radix tree pricing [1, Section 5], Grover
recovery [6, Theorem 3], the level and find-loop interfaces (`I_Level`, `I_Finds`), and
the tail-probability side condition `badCoeff * δ ≤ 1`, the expected cost is at most
`runConst * (N^{2/3} (K+1)^{1/3} + √N (K+1)^{3/4}) + 3 B₀ √N ∑_{u ∈ classes} √c_u`. -/
theorem listProg_expCost {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hL : I_Level f aL) (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hF : I_Finds f D₀ aL aG P mT mC δ C_F W_F)
    (hδ : ((badCoeff P D₀.card mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    I_Run f D₀ aL aG P R B₀ mT mC C_F :=
  listProg_expCost_core hN hCF hL hRad hG hT hC hδ
    (fun i hi y hy => SafeWithin.mono' (stage_safe_full rfl hna i y hy)
      (stageCount_le (by unfold numStages at hi; omega)))
    (fun i hi hlt y hy hrem =>
      stage_expCost_pot hN hCF hna hL.2 hRad hT hF (by unfold numStages at hi; omega) hlt hy hrem)

end WholeRun

section PromiseForm

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem stageP_expCost_pot {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hFP : I_FindsP f D₀ aL aG P mT mC δ C_F W_F)
    {i : ℕ} (hi : i ≤ Nat.clog 2 D₀.card) (hlt : (2 ^ i) ^ 3 < D₀.card ^ 2)
    {y : St α β} (hy : StageInv f D₀ D₀.card i y) (hrem : RemInv f D₀ y) :
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (stageP f D₀.card i y) +
      ∑' z, lawOut (ansG f aL aG (rN D₀.card) mT mC) (stageP f D₀.card i y) z *
        ENNReal.ofReal (pot f D₀ D₀.card P false z) ≤
      ENNReal.ofReal (pot f D₀ D₀.card P false y) +
        ENNReal.ofReal (stageConst R mT C_F * stageExpr (D₀.card : ℝ) ((2 : ℝ) ^ i)) +
        ((W_F + stageWorst P D₀.card mT mC : ℕ) : ℝ≥0∞) * δ := by
  set N := D₀.card with hNdef
  set ans := ansG f aL aG (rN N) mT mC
  set cost := gcost f P mT mC (rN N)
  set Φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (pot f D₀ N P false z)
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hg1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hlt' : (2 : ℝ) ^ i < (N : ℝ) ^ ((2 : ℝ) / 3) := pow_lt_rpow hlt
  have hrN : ((rN N i : ℕ) : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) := rN_cast hN hlt'
  have hse0 : 0 ≤ stageExpr (N : ℝ) ((2 : ℝ) ^ i) := stageExpr_nonneg hN' hg1 hlt'
  have hrg_se : rg (N : ℝ) ((2 : ℝ) ^ i) ≤ stageExpr (N : ℝ) ((2 : ℝ) ^ i) :=
    rg_le_stageExpr hN' hg1 hlt'
  by_cases hfin : y.fin = true
  · rw [stageP, if_pos hfin, expCost_pure, zero_add]
    have hpure : ∑' z, lawOut ans (Prog.pure y) z * Φ z = Φ y := by
      simp only [lawOut, PMF.pure_apply]
      rw [tsum_eq_single y]; · simp
      · intro z hz; simp [hz]
    rw [hpure]
    exact le_self_add.trans le_self_add
  · have hfin' : y.fin = false := by simpa using hfin
    have hnotscan : ¬ (N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2)) := by omega
    set pT : PMF Bool := testLaw (markedFrac f y.D (rN N i)) mT
    set cont : Bool → GProg α β (St α β) := fun ok =>
      if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
        findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
      else Prog.pure y
    rw [stageP, if_neg hfin, if_neg hnotscan]
    rw [show expCost ans cost (Prog.query (GQ.test y.D i) cont) +
          ∑' z, lawOut ans (Prog.query (GQ.test y.D i) cont) z * Φ z =
        ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) +
          ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z)
      from expCost_query_test_pot f aL aG P mT mC (rN N) Φ y.D i cont]
    have htest_cost : ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [hrN]
      have hT1 : (P.T₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad.2
      have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by linarith [(rg_bounds hN' hg1 hlt').1]
      calc (mT : ℝ) * ((P.T₁ : ℝ) * rg (N : ℝ) ((2 : ℝ) ^ i))
          ≤ (mT : ℝ) * ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by gcongr
        _ = (mT : ℝ) * (R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) := by ring
    have hbool : ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z) =
        pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) := by
      rw [tsum_bool]
      congr 1
      have hf : expCost ans cost (cont false) + ∑' z, lawOut ans (cont false) z * Φ z = Φ y := by
        simp only [cont, Bool.false_eq_true, ite_false, expCost_pure, zero_add, lawOut, PMF.pure_apply]
        rw [tsum_eq_single y]; · simp
        · intro z hz; simp [hz]
      rw [hf]
    rw [hbool]
    have hsum1 : pT false + pT true = 1 := by
      have := PMF.tsum_coe pT
      rwa [tsum_bool] at this
    have hbranch :
        pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) ≤
          Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
      by_cases hmark : markedFrac f y.D (rN N i) ≤ 2 * (1 / 1500)
      · have ⟨hr2, hr4⟩ := rN_bounds_nat hN hlt
        obtain ⟨hbig, -⟩ := hy.2.1 hfin'
        have hctx : Ctx f D₀ N (rN N i) (Ist N (rN N i)) y.D :=
          ⟨hN, rfl, hr2, hr4, Ist_spec (by omega), hy.1.sub, hbig, hmark, hna y.D hy.1.sub _⟩
        have hlinv : LoopInv f D₀ N (rN N i) (Ist N (rN N i)) y.D y (rN N i) :=
          ⟨hy.1, subset_rfl, hbig, hfin', hr2, le_rfl, by omega⟩
        have hfl := hFP i y hlt hctx hlinv hrem
        have hwalk : walkBudget (N : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i) ≤
            5 * stageExpr (N : ℝ) ((2 : ℝ) ^ i) := by
          have hw := walk_stage_cost (N := (N : ℝ)) (g := (2 : ℝ) ^ i) (k := 2 * 2 ^ i)
            hN' hg1 hlt' (by push_cast; linarith)
          have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by linarith [(rg_bounds hN' hg1 hlt').1]
          unfold walkBudget; linarith
        have hsetup_cost : ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast; rw [hrN]
          have hC1 : (P.C₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRad.1
          have hrg0 : 0 ≤ rg (N : ℝ) ((2 : ℝ) ^ i) := by linarith [(rg_bounds hN' hg1 hlt').1]
          gcongr
        have hct : expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z ≤
            Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
              ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
          simp only [cont, ↓reduceIte]
          rw [show expCost ans cost (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) +
                ∑' z, lawOut ans (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z =
              ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) +
                (expCost ans cost (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) +
                  ∑' z, lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z)
            from expCost_query_setup_pot f aL aG P mT mC (rN N) Φ y.D i _]
          have hCF_w : ENNReal.ofReal (C_F * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) ≤
              ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hwalk hCF
            linarith
          have hWle : (W_F : ℝ≥0∞) * δ ≤ ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
            refine mul_le_mul' ?_ le_rfl
            exact_mod_cast Nat.le_add_right W_F (stageWorst P N mT mC)
          calc ((P.C₁ * rN N i : ℕ) : ℝ≥0∞) + _
              ≤ ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  (Φ y + ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                    ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ) :=
                add_le_add hsetup_cost (hfl.trans (add_le_add (add_le_add le_rfl hCF_w) hWle))
            _ = Φ y + (ENNReal.ofReal ((R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  ENNReal.ofReal ((5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i))) +
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by ring
            _ = Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  show (R : ℝ) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) +
                      (5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) =
                    ((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) by ring]
        set A := ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ
        calc pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z)
            ≤ pT false * (Φ y + A) + pT true * (Φ y + A) := by
              refine add_le_add (mul_le_mul' le_rfl le_self_add) (mul_le_mul' le_rfl ?_)
              simpa [A, add_assoc] using hct
          _ = (pT false + pT true) * (Φ y + A) := by ring
          _ = Φ y + A := by rw [hsum1, one_mul]
          _ = _ := by simp [A, add_assoc]
      · have hgt : 1 / 750 < markedFrac f y.D (rN N i) := by linarith
        have hpT : pT true ≤ δ := by
          have h1 : (testLaw (markedFrac f y.D (rN N i)) mT).toOuterMeasure {true} ≤ δ :=
            (test_pass_prob hgt mT).trans hT
          simpa [pT, PMF.toOuterMeasure_apply_singleton] using h1
        have hw : expCost ans cost (cont true) ≤ (stageWorst P N mT mC : ℝ≥0∞) := by
          simpa only [cont, ↓reduceIte] using
            setup_findLoopP_expCost_worst (f := f) (aL := aL) (aG := aG) (P := P) (mT := mT) (mC := mC)
              rfl hN hi hlt hy.1.sub
        have hlo : lawOut ans (cont true) =
            lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) := by
          simpa only [cont, ↓reduceIte] using lawOut_query_setup f aL aG mT mC (rN N) y.D i _
        have hΦ : ∑' z, lawOut ans (cont true) z * Φ z ≤ Φ y := by
          rw [hlo]
          calc ∑' z, lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ z
              ≤ ∑' z, lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z * Φ y := by
                refine ENNReal.tsum_le_tsum fun z => ?_
                by_cases hz : z ∈ (lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i))).support
                · have hsub := findLoopP_support_sub ans f N i _ _ _ y _ z hz
                  exact mul_le_mul' le_rfl
                    (ENNReal.ofReal_le_ofReal (pot_mono hsub (fun h => absurd h hfin)))
                · have h0 : lawOut ans (findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)) z = 0 := by
                    simpa [PMF.mem_support_iff] using hz
                  simp [h0]
            _ = Φ y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        calc pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z)
            ≤ pT false * Φ y + pT true * ((stageWorst P N mT mC : ℝ≥0∞) + Φ y) :=
              add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hw hΦ))
          _ = (pT false + pT true) * Φ y + pT true * (stageWorst P N mT mC : ℝ≥0∞) := by ring
          _ = Φ y + pT true * (stageWorst P N mT mC : ℝ≥0∞) := by rw [hsum1, one_mul]
          _ ≤ Φ y + δ * (stageWorst P N mT mC : ℝ≥0∞) :=
              add_le_add le_rfl (mul_le_mul' hpT le_rfl)
          _ ≤ Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
                ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
              rw [mul_comm δ]
              have hWle : (stageWorst P N mT mC : ℝ≥0∞) * δ ≤
                  ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
                refine mul_le_mul' ?_ le_rfl
                exact_mod_cast Nat.le_add_left (stageWorst P N mT mC) W_F
              exact add_le_add le_self_add hWle
    calc ((mT * (P.T₁ * rN N i) : ℕ) : ℝ≥0∞) + _
        ≤ ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            (Φ y + ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
              ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ) :=
          add_le_add htest_cost hbranch
      _ = Φ y + (ENNReal.ofReal (((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ENNReal.ofReal (((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i))) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by ring
      _ = Φ y + ENNReal.ofReal (stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i)) +
            ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show ((mT : ℝ) * (R : ℝ)) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) +
                ((R : ℝ) + 5 * C_F) * stageExpr (N : ℝ) ((2 : ℝ) ^ i) =
              stageConst R mT C_F * stageExpr (N : ℝ) ((2 : ℝ) ^ i) by
                unfold stageConst; ring]

/-- Expected cost of `listProgP` under the two-element class promise: the Grover class-size sum
is completely absent. -/
theorem listProgP_expCost_general {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (h2 : AllTwo f D₀) (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hL : I_Level f aL) (hRad : H_Radix P R) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hFP : I_FindsP f D₀ aL aG P mT mC δ C_F W_F)
    (hδ : ((badCoeff P D₀.card mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card)) (listProgP f D₀) ≤
      ENNReal.ofReal
        (runConst R mT C_F *
          ((D₀.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f D₀ : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4))) := by
  set N := D₀.card with hNdef
  set K := Kc f D₀ with hKdef
  set ans := ansG f aL aG (rN N) mT mC
  set cost := gcost f P mT mC (rN N)
  set Φ : St α β → ℝ≥0∞ := fun z => ENNReal.ofReal (pot f D₀ N P false z)
  have hN' : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hne : (activeStages N K).Nonempty := ⟨0, zero_mem_activeStages hN⟩
  set Imax := (activeStages N K).max' hne with hImax_def
  have hImax_mem : Imax ∈ activeStages N K := Finset.max'_mem _ hne
  have hImax_lt : Imax < numStages N := (Finset.mem_filter.1 hImax_mem).1 |> Finset.mem_range.1
  have hImax_pow : (2 ^ Imax) ^ 3 < N ^ 2 := (Finset.mem_filter.1 hImax_mem).2.1
  have hImax_K : Imax = 0 ∨ 2 ^ Imax ≤ 96000 * K := (Finset.mem_filter.1 hImax_mem).2.2
  have hnot_succ : Imax + 1 < numStages N →
      ¬ ((2 ^ (Imax + 1)) ^ 3 < N ^ 2) ∨ ¬ (2 ^ (Imax + 1) ≤ 96000 * K) := by
    intro hlt
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    have hmem : Imax + 1 ∈ activeStages N K :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, not_not.1 h1, Or.inr (not_not.1 h2)⟩
    have hle := Finset.le_max' (activeStages N K) (Imax + 1) hmem
    omega
  set e : ℕ → ℝ≥0∞ := fun _ => ((W_F + stageWorst P N mT mC : ℕ) : ℝ≥0∞) * δ
  set fail : ℕ → ℝ≥0∞ := fun i => ((i * stageBound N : ℕ) : ℝ≥0∞) * δ
  have hans := goodAnswers_ansG (N := N) (rr := rN N) (mT := mT) (mC := mC) hL.2 hL.1 hG hT hC
  have hchain := chain_pot_expCost ans cost (fun i y => stageP f N i y) Φ
    (fun y => y.D ⊆ D₀) (fun i y => StageInv f D₀ N i y ∧ RemInv f D₀ y)
    (St.init D₀) (numStages N) (fun i => ENNReal.ofReal (stageB N K Imax R mT C_F i)) e fail
    (stageWorst P N mT mC : ℝ≥0∞)
    subset_rfl
    (fun i _ y hy z hz => (stageP_support_mono ans f N i y z hz).1.trans hy)
    (fun i _ y _ z hz => ENNReal.ofReal_le_ofReal
      (pot_mono (stageP_support_mono ans f N i y z hz).1 (stageP_support_mono ans f N i y z hz).2))
    (by
      intro i hi y hy
      by_cases hle : i ≤ Imax
      · have hlt_i : (2 ^ i) ^ 3 < N ^ 2 := by
          have hp : 2 ^ i ≤ 2 ^ Imax := Nat.pow_le_pow_right (by norm_num) hle
          exact lt_of_le_of_lt (Nat.pow_le_pow_left hp 3) hImax_pow
        have hr := stageP_expCost_pot hN hCF hna hRad hT hFP
          (by rw [← hNdef]; unfold numStages at hi; omega) hlt_i hy.1 hy.2
        simpa [stageB, hle, e, Φ, ans, cost] using hr
      · by_cases heq : i = Imax + 1
        · subst heq
          rcases hnot_succ hi with hscan | hbigK
          · by_cases hfin : y.fin = true
            · rw [stageP, ite_eq_left hfin]
              exact pure_stage_pot_le ans cost Φ y _ _
            · have hfin' : y.fin = false := by simpa using hfin
              have h2K : 2 ^ (Imax + 1) ≤ 96000 * K := by
                rcases (hy.1.2.1 hfin').2 with h0 | hk
                · omega
                · exact hk
              have hsc : expCost ans cost (stageP f N (Imax + 1) y) = (y.D.card : ℝ≥0∞) := by
                rw [stageP, ite_eq_right hfin, ite_eq_left (Or.inr hscan)]
                exact expCost_scanP f aL aG P mT mC (rN N) y
              have hcard_le : (y.D.card : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
                exact_mod_cast Finset.card_le_card hy.1.1.sub
              have hN_le : (y.D.card : ℝ≥0∞) ≤ ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) := by
                refine hcard_le.trans ?_
                rw [← ENNReal.ofReal_natCast]
                refine ENNReal.ofReal_le_ofReal ?_
                have hgt : ¬ (Imax + 1 ≤ Imax) := by omega
                simp [stageB, hgt]
                exact threshold_scan_6000 hN hscan h2K
              have hΦle : ∑' z, lawOut ans (stageP f N (Imax + 1) y) z * Φ z ≤ Φ y := by
                calc _ ≤ ∑' z, lawOut ans (stageP f N (Imax + 1) y) z * Φ y := by
                      refine ENNReal.tsum_le_tsum fun z => ?_
                      by_cases hz : z ∈ (lawOut ans (stageP f N (Imax + 1) y)).support
                      · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
                          (pot_mono (stageP_support_mono ans f N (Imax + 1) y z hz).1
                            (stageP_support_mono ans f N (Imax + 1) y z hz).2))
                      · have h0 : lawOut ans (stageP f N (Imax + 1) y) z = 0 := by
                          simpa [PMF.mem_support_iff] using hz
                        simp [h0]
                  _ = Φ y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
              rw [hsc]
              calc (y.D.card : ℝ≥0∞) + ∑' z, lawOut ans (stageP f N (Imax + 1) y) z * Φ z
                  ≤ ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) + Φ y := add_le_add hN_le hΦle
                _ = Φ y + ENNReal.ofReal (stageB N K Imax R mT C_F (Imax + 1)) := add_comm _ _
                _ ≤ _ := le_self_add
          · have hfin : y.fin = true := by
              by_contra hnf
              have hnf' : y.fin = false := by simpa using hnf
              rcases (hy.1.2.1 hnf').2 with h0 | hk
              · omega
              · exact hbigK hk
            rw [stageP, ite_eq_left hfin]
            exact pure_stage_pot_le ans cost Φ y _ _
        · have hge2 : Imax + 2 ≤ i := by omega
          have hfin : y.fin = true := by
            rcases hnot_succ (by omega) with hscan | hbigK
            · refine hy.1.2.2 (by omega) (Or.inr ?_)
              have hp : 2 ^ (Imax + 1) ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              have hp3 : (2 ^ (Imax + 1)) ^ 3 ≤ (2 ^ (i - 1)) ^ 3 := Nat.pow_le_pow_left hp 3
              omega
            · by_contra hnf
              have hnf' : y.fin = false := by simpa using hnf
              rcases (hy.1.2.1 hnf').2 with h0 | hk
              · omega
              · have hp : 2 ^ (Imax + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
          rw [stageP, ite_eq_left hfin]
          exact pure_stage_pot_le ans cost Φ y _ _)
    (fun i hi y hy => stageP_expCost_worst hNdef.symm hN (by unfold numStages at hi; omega) hy)
    (fun i hi => lawOut_chain_fail ans hans (fun j y => stageP f N j y)
      (fun j y => StageInv f D₀ N j y ∧ RemInv f D₀ y) (St.init D₀)
      ⟨stageInv_init f D₀, remInv_init f D₀⟩ (stageBound N) i
      (fun j hj y hy => SafeWithin.mono' (stageP_safe_full hNdef.symm h2 hna j y hy)
        (stageCount_le (by have := lt_trans hj hi; unfold numStages at this; omega))))
  have hmain : expCost ans cost (listProgP f D₀) ≤
      Φ (St.init D₀) + (∑ i ∈ Finset.range (numStages N), ENNReal.ofReal (stageB N K Imax R mT C_F i) +
        ∑ i ∈ Finset.range (numStages N), (e i + fail i * (stageWorst P N mT mC : ℝ≥0∞))) := by
    rw [← Finset.sum_add_distrib]
    have h0 := le_trans le_self_add hchain
    refine h0.trans (le_of_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  have hpot0 : Φ (St.init D₀) ≤ ENNReal.ofReal
      ((4 * (R : ℝ) + 2) * (Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4))) := by
    rw [← mul_assoc (4 * (R : ℝ) + 2)]
    exact ENNReal.ofReal_le_ofReal (pot_init_bound_promise hN hRad.1)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hY0 : 0 ≤ Real.sqrt (N : ℝ) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
  exact finish_run_bound_promise hCF h1le hY0 hmain hpot0
    (stageB_sum_le hN hCF hImax_lt hImax_pow hImax_K) (stage_err_sum_le hδ)

/-- **Promise form of the expected cost (`listProgP`).** When every class has size `2` and
`1 ≤ K ≤ N^{2/5}` (with `K = Kc f D₀`), the Grover term vanishes and the expected cost of
`listProgP f D₀` is at most `4 * runConst * N^{2/3} K^{1/3}`. -/
theorem listProgP_expCost {f : α → β} {D₀ : Finset α}
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ D₀.card) (hCF : 0 ≤ C_F)
    (h2 : AllTwo f D₀) (hK1 : 1 ≤ Kc f D₀)
    (hKN : (Kc f D₀ : ℝ) ≤ (D₀.card : ℝ) ^ ((2 : ℝ) / 5))
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hL : I_Level f aL) (hRad : H_Radix P R) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hFP : I_FindsP f D₀ aL aG P mT mC δ C_F W_F)
    (hδ : ((badCoeff P D₀.card mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card)) (listProgP f D₀) ≤
      ENNReal.ofReal
        (4 * runConst R mT C_F *
          ((D₀.card : ℝ) ^ ((2 : ℝ) / 3) * (Kc f D₀ : ℝ) ^ ((1 : ℝ) / 3))) := by
  have hgen := listProgP_expCost_general hN hCF h2 hna hL hRad hG hT hC hFP hδ
  refine hgen.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrc : 0 ≤ runConst R mT C_F := by unfold runConst stageConst; positivity
  have hcor := cor2_stage_sum (N := (D₀.card : ℝ)) (K := (Kc f D₀ : ℝ))
    (by exact_mod_cast (by omega : 1 ≤ D₀.card)) (by exact_mod_cast hK1) hKN
  calc runConst R mT C_F * _ ≤ runConst R mT C_F * (4 * ((D₀.card : ℝ) ^ ((2 : ℝ) / 3) * (Kc f D₀ : ℝ) ^ ((1 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left hcor hrc
    _ = _ := by ring

/-- **Promise form via `U02CM.promise_scale`** for `f : Fin N → Fin M` satisfying
`U02C2.Promised K f` with `1 ≤ K ≤ N^{2/5}`. -/
theorem listProgP_expCost_promised {N M K : ℕ} [NeZero M] {f : Fin N → Fin M}
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R mT mC W_F : ℕ} {δ : ℝ≥0∞} {C_F : ℝ}
    (hN : 12 ≤ N) (hCF : 0 ≤ C_F) (hK1 : 1 ≤ K)
    (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5))
    (hp : U02C2.Promised K f)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
    (hL : I_Level f aL) (hRad : H_Radix P R) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hFP : I_FindsP f (Finset.univ : Finset (Fin N)) aL aG P mT mC δ C_F W_F)
    (hδ : ((badCoeff P N mT mC W_F : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProgP f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal (12 * runConst R mT C_F * U02CM.scale N K) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have h2 : AllTwo f (Finset.univ : Finset (Fin N)) := by
    intro u hu
    have hall := U02CM.all_pairs_of_promised hp u
    have hge : 2 ≤ (cls Finset.univ f u).card := (mem_classes_iff.1 hu).2
    have hle : (cls Finset.univ f u).card ≤ 2 := by simpa [cls] using hall
    omega
  have hgen := listProgP_expCost_general (D₀ := (Finset.univ : Finset (Fin N)))
    (by rw [hcard]; exact hN) hCF h2 hna hL hRad hG hT hC hFP (by rw [hcard]; exact hδ)
  rw [hcard] at hgen
  refine hgen.trans (ENNReal.ofReal_le_ofReal ?_)
  have hrc : 0 ≤ runConst R mT C_F := by unfold runConst stageConst; positivity
  have hpair : (Kc f (Finset.univ : Finset (Fin N)) : ℝ) = U02CM.pairs f := by
    unfold Kc U02CM.pairs
    exact (pairCount_eq_card Finset.univ f).symm
  rw [hpair]
  have hsoft := U02CM.soften (n := (N : ℝ)) (k := U02CM.pairs f)
    (by exact_mod_cast (by omega : 1 ≤ N)) (pairCount_nonneg _ _)
  have hps := U02CM.promise_scale (by omega : 1 ≤ N) hK1 hKN hp
  have htarget : U02CM.target f false true = U02T1.BA N (U02CM.pairs f) 0 := by
    simp [U02CM.target, U02CM.roots]
  rw [htarget] at hps
  have hcomb : (N : ℝ) ^ ((2 : ℝ) / 3) * (U02CM.pairs f + 1) ^ ((1 : ℝ) / 3) +
      Real.sqrt (N : ℝ) * (U02CM.pairs f + 1) ^ ((3 : ℝ) / 4) ≤ 12 * U02CM.scale N K := by
    linarith
  calc runConst R mT C_F * _ ≤ runConst R mT C_F * (12 * U02CM.scale N K) :=
        mul_le_mul_of_nonneg_left hcomb hrc
    _ = _ := by ring

/-- Correctness with high probability of the promise-version run `listProgP`. -/
theorem listProgP_correct (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))} {mT mC : ℕ} {δ : ℝ≥0∞}
    (h2 : AllTwo f D₀) (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hL : I_Level f aL) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProgP f D₀)).toOuterMeasure
      {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ := by
  have hans := goodAnswers_ansG (N := D₀.card) (rr := rN D₀.card) (mT := mT) (mC := mC)
    hL.2 hL.1 hG hT hC
  have hch := lawOut_chain_fail (ansG f aL aG (rN D₀.card) mT mC) hans
    (fun i y => stageP f D₀.card i y) (fun i y => StageInv f D₀ D₀.card i y ∧ RemInv f D₀ y)
    (St.init D₀) ⟨stageInv_init f D₀, remInv_init f D₀⟩ (stageBound D₀.card) (numStages D₀.card)
    (fun i hi y hy => SafeWithin.mono' (stageP_safe_full rfl h2 hna i y hy)
      (stageCount_le (by unfold numStages at hi; omega)))
  refine le_trans (PMF.toOuterMeasure_mono _
    (t := {z | ¬ (StageInv f D₀ D₀.card (numStages D₀.card) z ∧ RemInv f D₀ z)}) ?_) hch
  intro z hz hz'
  exact hz.1 (final_of_stageInv hz'.1)

end PromiseForm

section NonVacuity

/-- Concrete domain of size `512`. -/
def D512 : Finset ℕ := Finset.range 512

/-- Concrete function with one collision class `{0, 1}` of value `0` and all other values
injective. -/
def fOne (x : ℕ) : ℕ := if x = 1 then 0 else x

/-- Deterministic level answer law returning the exact extraction of a marked subset when one
exists and `none` otherwise. -/
noncomputable def aL_det (f : ℕ → ℕ) (q : LQ ℕ) : PMF (Option (Finset ℕ)) :=
  open Classical in
  if h : ∃ S ∈ q.D.powersetCard q.s, Marked f S then
    PMF.pure (some (xset f h.choose))
  else PMF.pure none

/-- Exact Grover answer law. -/
noncomputable def aG_exact (f : ℕ → ℕ) (D : Finset ℕ) (U : Finset ℕ) :
    PMF (Finset (ℕ × Finset ℕ)) :=
  PMF.pure (groverAns D f U)

theorem I_Level_aL_det (f : ℕ → ℕ) : I_Level f (aL_det f) := by
  constructor
  · intro D s i hε0 _ _
    have hpos : 0 < markedCount D f s := by
      unfold markedFrac at hε0
      by_contra h0
      have h0' : markedCount D f s = 0 := by omega
      rw [h0'] at hε0
      simp at hε0
    unfold markedCount at hpos
    obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
    have hSm := (@Finset.mem_filter _ (Marked f) (fun _ => Classical.propDecidable _) _ _).1 hS
    have hex : ∃ S ∈ D.powersetCard s, Marked f S := ⟨S, hSm.1, hSm.2⟩
    unfold aL_det
    rw [dite_eq_left hex]
    simp
  · intro q X hX
    unfold aL_det at hX
    by_cases hex : ∃ S ∈ q.D.powersetCard q.s, Marked f S
    · rw [dite_eq_left hex] at hX
      have hXeq : X = xset f hex.choose := by
        by_contra hne
        exact hX (PMF.pure_apply_of_ne _ _ (fun h => hne (Option.some.inj h)))
      subst hXeq
      obtain ⟨hmem, hM⟩ := hex.choose_spec
      obtain ⟨hSD, hSc⟩ := Finset.mem_powersetCard.1 hmem
      refine ⟨(Finset.filter_subset _ _).trans hSD, xset_admissible hM, ?_⟩
      exact (Finset.card_filter_le _ _).trans hSc.le
    · rw [dite_eq_right hex] at hX
      simp at hX

theorem H_BBHT_aG_exact (f : ℕ → ℕ) (P : Prm) {B₀ : ℕ} (hB : P.B ≤ B₀) (δ : ℝ≥0∞) :
    H_BBHT f (aG_exact f) P B₀ δ := by
  refine ⟨fun D U => ?_, hB⟩
  unfold aG_exact
  rw [PMF.toOuterMeasure_pure_apply]
  simp

theorem cls_fOne_zero : cls D512 fOne 0 = {0, 1} := by
  ext x
  rw [mem_cls]
  simp only [D512, fOne, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

theorem cls_fOne_ne_zero {u : ℕ} (hu : u ≠ 0) : (cls D512 fOne u).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  rw [mem_cls] at hx hy
  simp only [D512, fOne, Finset.mem_range] at hx hy
  split_ifs at hx with hx1
  · exact absurd hx.2.symm hu
  · split_ifs at hy with hy1
    · exact absurd hy.2.symm hu
    · omega

theorem classes_fOne : classes D512 fOne = {0} := by
  ext u
  rw [mem_classes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h2⟩
    by_contra hu
    have := cls_fOne_ne_zero hu
    omega
  · rintro rfl
    refine ⟨⟨0, by simp [D512], by simp [fOne]⟩, ?_⟩
    rw [cls_fOne_zero]
    decide

theorem Kc_fOne : Kc fOne D512 = 1 := by
  unfold Kc
  rw [collPairs_card_classes, classes_fOne, Finset.sum_singleton, cls_fOne_zero]
  decide

theorem sigma_fOne :
    ∑ u ∈ classes D512 fOne, Real.sqrt ((cls D512 fOne u).card : ℝ) = Real.sqrt 2 := by
  rw [classes_fOne, Finset.sum_singleton, cls_fOne_zero]
  have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hcard]
  norm_num

theorem rN_512_ge_4 {i : ℕ} (hlt : (2 ^ i) ^ 3 < 512 ^ 2) : 4 ≤ rN 512 i := by
  have h2lt : 2 ^ i < 64 := by
    by_contra hc
    have hge : 64 ≤ 2 ^ i := by omega
    have := Nat.pow_le_pow_left hge 3
    omega
  have hlt' := pow_lt_rpow hlt
  have hrN := rN_cast (N := 512) (i := i) (by norm_num) hlt'
  have h64 : (64 : ℝ) = (512 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hcube : ((512 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (64 : ℝ) ^ 3 := by
      rw [Targets.rpow_two_thirds_cube (by norm_num)]; norm_num
    exact (pow_left_inj₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0)).1 hcube.symm
  have h1 : (4 : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) := by
    have hp : (1 : ℝ) ≤ ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
    rw [← h64]; linarith
  have h2 : (4 : ℝ) ≤ (512 : ℝ) / Real.sqrt ((2 : ℝ) ^ i) := by
    have hsq : Real.sqrt ((2 : ℝ) ^ i) ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : ((2 ^ i : ℕ) : ℝ) < 64 := by exact_mod_cast h2lt
      push_cast at this; linarith
    have hpos : 0 < Real.sqrt ((2 : ℝ) ^ i) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hpos]; linarith
  have hrg4 : (4 : ℝ) ≤ rg 512 ((2 : ℝ) ^ i) := by
    unfold rg
    refine le_min (le_min ?_ ?_) ?_
    · exact h1.trans (Int.le_ceil _)
    · exact h2.trans (Int.le_ceil _)
    · have h128 : (512 : ℝ) / 4 = ((128 : ℤ) : ℝ) := by norm_num
      rw [h128, Int.floor_intCast]; norm_num
  simp only [Nat.cast_ofNat] at hrN
  rw [← hrN] at hrg4
  exact_mod_cast hrg4

theorem no_marked_of_classes_empty {f : ℕ → ℕ} {D : Finset ℕ} {s : ℕ}
    (hc : classes D f = ∅) : ¬ ∃ S ∈ D.powersetCard s, Marked f S := by
  rintro ⟨S, hS, x, hxS, y, hyS, hxy, hf⟩
  have hSD : S ⊆ D := (Finset.mem_powersetCard.1 hS).1
  have hu : f x ∈ classes D f := by
    rw [mem_classes_iff]
    refine ⟨⟨x, hSD hxS, rfl⟩, ?_⟩
    have hpair : ({x, y} : Finset ℕ) ⊆ cls D f (f x) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_cls.2 ⟨hSD hxS, rfl⟩
      · exact mem_cls.2 ⟨hSD hyS, hf.symm⟩
    have := Finset.card_le_card hpair
    rwa [Finset.card_pair hxy] at this
  rw [hc] at hu
  simp at hu

theorem searchP_aL_det_empty {f : ℕ → ℕ} {mT mC : ℕ} {rr : ℕ → ℕ}
    {D : Finset ℕ} {s I : ℕ} (hc : classes D f = ∅) :
    lawOut (ansG f (aL_det f) (aG_exact f) rr mT mC) (searchP D s I) = PMF.pure none := by
  have hnone : ∀ j, aL_det f ⟨D, s, j⟩ = PMF.pure none := by
    intro j; unfold aL_det; rw [dif_neg (no_marked_of_classes_empty hc)]
  have hloop : ∀ fuel j, lawOut (aL_det f) (searchLoop D s j fuel) = PMF.pure none := by
    intro fuel
    induction fuel with
    | zero => intro j; rfl
    | succ fuel ih =>
      intro j
      simp only [searchLoop, lawOut, hnone j, PMF.pure_bind]
      exact ih (j + 1)
  have hcert : ∀ n, certLaw (PMF.pure (none : Option (Finset ℕ))) n = PMF.pure none := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [certLaw, ih]
  rw [searchP, lawOut_bind, lawOut_embed, hloop I 1, PMF.pure_bind, lawOut_query_cert]
  simp only [hnone I, hcert mC, PMF.pure_bind, lawOut_pure]

theorem findLoop_fOne_empty {P : Prm} {mT mC i r fuel s : ℕ} {y : St ℕ ℕ}
    (hc : classes y.D fOne = ∅) (hr1 : 1 ≤ r) (hr512 : r ≤ 512) (hsr : s ≤ r) (hfuel : 1 ≤ fuel) :
    expCost (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC)
        (gcost fOne P mT mC (rN 512))
        (findLoop fOne 512 i r (Ist 512 r) fuel y s) +
      ∑' z, lawOut (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC)
          (findLoop fOne 512 i r (Ist 512 r) fuel y s) z *
          ENNReal.ofReal (pot fOne D512 512 P true z) ≤
      ENNReal.ofReal (pot fOne D512 512 P true y) +
        ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * (512 / Real.sqrt (r : ℝ))) := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  set ans := ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC
  set cost := gcost fOne P mT mC (rN 512)
  set Φ : St ℕ ℕ → ℝ≥0∞ := fun z => ENNReal.ofReal (pot fOne D512 512 P true z)
  have hlaw : lawOut ans (searchP y.D s (Ist 512 r)) = PMF.pure none :=
    searchP_aL_det_empty (mT := mT) (mC := mC) hc
  rw [findLoop, expCost_bind, tsum_lawOut_bind, hlaw, tsum_pure_mul, tsum_pure_mul]
  simp only [expCost_pure, add_zero, lawOut, tsum_pure_mul]
  have hΦ : Φ { y with fin := true } ≤ Φ y :=
    ENNReal.ofReal_le_ofReal (pot_mono subset_rfl (fun _ => rfl))
  have hsp : expCost ans cost (searchP y.D s (Ist 512 r)) ≤
      ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * (512 / Real.sqrt (r : ℝ))) := by
    refine (searchP_expCost_le fOne (aL_det fOne) (aG_exact fOne) P mT mC (rN 512) y.D s (Ist 512 r)).trans ?_
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hsq0 : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr0
    have hIst : ((2 ^ Ist 512 r : ℕ) : ℝ) ≤ 68 * (512 / (r : ℝ)) := by
      have h1' : 2 ^ Ist 512 r ≤ 4 * (16 * 512 / r + 1) := by
        unfold Ist
        rw [pow_succ]
        have := pow_clog_le_two_mul (m := 16 * 512 / r + 1) (Nat.succ_pos _)
        omega
      have h2' : ((16 * 512 / r : ℕ) : ℝ) ≤ 16 * (512 / (r : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hr0]
        exact_mod_cast Nat.div_mul_le_self (16 * 512) r
      have h3' : (1 : ℝ) ≤ 512 / (r : ℝ) := by
        rw [le_div_iff₀ hr0, one_mul]
        exact_mod_cast hr512
      have h1r : ((2 ^ Ist 512 r : ℕ) : ℝ) ≤ 4 * (((16 * 512 / r : ℕ) : ℝ) + 1) := by
        exact_mod_cast h1'
      linarith
    have hsqrt : ((Nat.sqrt s + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
      have hs1 : (Nat.sqrt s : ℝ) ≤ Real.sqrt (r : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        have h1' : (Nat.sqrt s : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast Nat.sqrt_le' s
        have h2' : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
        linarith
      have h1r : (1 : ℝ) ≤ Real.sqrt (r : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast hr1)
      push_cast; linarith
    have heq : (68 * (512 / (r : ℝ))) * (2 * Real.sqrt (r : ℝ)) = 136 * (512 / Real.sqrt (r : ℝ)) := by
      field_simp
      nlinarith [Real.sq_sqrt hr0.le, Real.mul_self_sqrt hr0.le]
    push_cast
    calc ((4 : ℝ) + mC) * P.κ * (2 ^ Ist 512 r : ℝ) * ((Nat.sqrt s : ℝ) + 1)
        ≤ ((4 : ℝ) + mC) * P.κ * (68 * (512 / (r : ℝ))) * (2 * Real.sqrt (r : ℝ)) := by
          have hIst' : ((2 : ℝ) ^ Ist 512 r) ≤ 68 * (512 / (r : ℝ)) := by simpa using hIst
          have hsq' : (Nat.sqrt s : ℝ) + 1 ≤ 2 * Real.sqrt (r : ℝ) := by simpa using hsqrt
          gcongr
      _ = (136 * ((4 : ℝ) + mC) * P.κ) * (512 / Real.sqrt (r : ℝ)) := by
          have : ((4 : ℝ) + mC) * P.κ * (68 * (512 / (r : ℝ))) * (2 * Real.sqrt (r : ℝ)) =
              ((4 : ℝ) + mC) * P.κ * ((68 * (512 / (r : ℝ))) * (2 * Real.sqrt (r : ℝ))) := by ring
          rw [this, heq]; ring
  rw [add_comm (Φ y)]
  exact add_le_add hsp hΦ

theorem findLoop_fOne_pot {P : Prm} {mT mC i : ℕ} {y : St ℕ ℕ}
    (hlt : (2 ^ i) ^ 3 < 512 ^ 2)
    (hsat : SatInv fOne D512 y) (hrem : RemInv fOne D512 y) (hfin : y.fin = false) :
    expCost (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC)
        (gcost fOne P mT mC (rN 512))
        (findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) +
      ∑' z, lawOut (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC)
          (findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) z *
          ENNReal.ofReal (pot fOne D512 512 P true z) ≤
      ENNReal.ofReal (pot fOne D512 512 P true y) +
        ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) *
          walkBudget (512 : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) := by
  set r := rN 512 i
  set ans := ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) mT mC
  set cost := gcost fOne P mT mC (rN 512)
  set Φ : St ℕ ℕ → ℝ≥0∞ := fun z => ENNReal.ofReal (pot fOne D512 512 P true z)
  have hlt' := pow_lt_rpow hlt
  have hrN : ((r : ℕ) : ℝ) = rg 512 ((2 : ℝ) ^ i) := rN_cast (by norm_num) hlt'
  have hr4_ge : 4 ≤ r := rN_512_ge_4 hlt
  have hr_le : 4 * r ≤ 512 := (rN_bounds_nat (by norm_num) hlt).2
  have hfuel2 : 2 ≤ 2 * 2 ^ i := by
    have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    omega
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hwb_base : (512 : ℝ) / Real.sqrt (r : ℝ) ≤ walkBudget (512 : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i) := by
    unfold walkBudget
    rw [← hrN]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
    unfold findRate; positivity
  by_cases hc : classes y.D fOne = ∅
  · refine (findLoop_fOne_empty hc (by omega) (by omega) le_rfl (by omega)).trans ?_
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · have hsub_cls : classes y.D fOne ⊆ {0} := by
      rw [← classes_fOne]
      exact classes_subset_of_subset hsat.sub fOne
    have h0_mem : 0 ∈ classes y.D fOne := by
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hc
      have hu0 : u = 0 := Finset.mem_singleton.1 (hsub_cls hu)
      rwa [← hu0]
    have hcls_eq : cls y.D fOne 0 = {0, 1} := by
      rw [(classes_sub hsat h0_mem).2, cls_fOne_zero]
    have h01_sub : ({0, 1} : Finset ℕ) ⊆ y.D := by
      rw [← hcls_eq]; exact Finset.filter_subset _ _
    have hyD_eq : y.D = D512 := by
      apply Finset.Subset.antisymm hsat.sub
      intro x hx
      by_contra hnx
      have hfx : fOne x ∈ classes D512 fOne := hrem hfin x hx hnx
      rw [classes_fOne, Finset.mem_singleton] at hfx
      have hx01 : x ∈ ({0, 1} : Finset ℕ) := by
        rw [← cls_fOne_zero]; exact mem_cls.2 ⟨hx, hfx⟩
      exact hnx (h01_sub hx01)
    have hmarked : ∃ S ∈ y.D.powersetCard r, Marked fOne S := by
      refine ⟨Finset.range r, Finset.mem_powersetCard.2 ⟨?_, Finset.card_range r⟩,
        0, Finset.mem_range.2 (by omega), 1, Finset.mem_range.2 (by omega), by omega, by simp [fOne]⟩
      rw [hyD_eq]
      intro x hx
      simp only [D512, Finset.mem_range] at hx ⊢
      omega
    have haL1 : aL_det fOne ⟨y.D, r, 1⟩ = PMF.pure (some (xset fOne hmarked.choose)) := by
      unfold aL_det; rw [dif_pos hmarked]
    set X := xset fOne hmarked.choose
    have hsound : Sound fOne y.D r X := by
      exact (I_Level_aL_det fOne).2 ⟨y.D, r, 1⟩ X (by rw [haL1]; simp)
    have hXimg : X.image fOne = {0} := by
      apply Finset.Subset.antisymm ((X_classes hsound).trans hsub_cls)
      obtain ⟨x, hx⟩ := hsound.2.1.1
      have hfx : fOne x ∈ ({0} : Finset ℕ) := hsub_cls (X_classes hsound (Finset.mem_image_of_mem _ hx))
      rw [Finset.mem_singleton] at hfx
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_image.2 ⟨x, hx, hfx⟩
    have hXeq : X = {0, 1} := by
      have hsub01 : X ⊆ ({0, 1} : Finset ℕ) := by
        rw [← hcls_eq]
        intro x hx
        have hfx : fOne x = 0 := Finset.mem_singleton.1 (hXimg ▸ Finset.mem_image_of_mem _ hx)
        exact mem_cls.2 ⟨hsound.1 hx, hfx⟩
      have hge2 : 2 ≤ X.card := by
        obtain ⟨x, hx⟩ := hsound.2.1.1
        obtain ⟨x', hx', hne, _⟩ := hsound.2.1.2 x hx
        have hp : ({x, x'} : Finset ℕ) ⊆ X := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hp
        rwa [Finset.card_pair hne.symm] at this
      have h01c : ({0, 1} : Finset ℕ).card = 2 := by decide
      exact Finset.eq_of_subset_of_card_le hsub01 (by omega)
    have hIst1 : 1 ≤ Ist 512 r := by unfold Ist; omega
    obtain ⟨I', hI'⟩ : ∃ I', Ist 512 r = I' + 1 := ⟨Ist 512 r - 1, by omega⟩
    have hsp_law : lawOut ans (searchP y.D r (Ist 512 r)) = PMF.pure (some X) := by
      rw [searchP, hI', lawOut_bind, lawOut_embed]
      simp only [searchLoop, lawOut, haL1, PMF.pure_bind]
    have hsp_cost : expCost ans cost (searchP y.D r (Ist 512 r)) =
        ((levelCost P.κ ⟨y.D, r, 1⟩ : ℕ) : ℝ≥0∞) := by
      rw [searchP, hI', expCost_bind, expCost_embed, lawOut_embed]
      have hloop_law : lawOut (aL_det fOne) (searchLoop y.D r 1 (I' + 1)) = PMF.pure (some X) := by
        simp only [searchLoop, lawOut, haL1, PMF.pure_bind]
      have hloop_cost : expCost (aL_det fOne) (levelCost P.κ) (searchLoop y.D r 1 (I' + 1)) =
          ((levelCost P.κ ⟨y.D, r, 1⟩ : ℕ) : ℝ≥0∞) := by
        rw [searchLoop_step, haL1]
        simp
      rw [hloop_law, hloop_cost, tsum_eq_single (some X)]
      · simp [expCost_pure]
      · intro o ho; simp [PMF.pure_apply, ho]
    obtain ⟨fuel', hfuel'⟩ : ∃ fuel', 2 * 2 ^ i = fuel' + 1 := ⟨2 * 2 ^ i - 1, by omega⟩
    conv_lhs => rw [hfuel']
    rw [findLoop, expCost_bind, tsum_lawOut_bind, hsp_law, hsp_cost,
      tsum_pure_mul, tsum_pure_mul, add_assoc]
    set kgr : GR ℕ ℕ (GQ.grover y.D (X.image fOne)) → GProg ℕ ℕ (St ℕ ℕ) := fun T =>
      if 2 * (y.D \ T.biUnion Prod.snd).card < 512 then
        scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
      else if r - X.card < 2 ∨ 2 * (r - X.card) < r then
        Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
          findLoop fOne 512 i r (Ist 512 r) fuel' ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
      else findLoop fOne 512 i r (Ist 512 r) fuel' ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (r - X.card)
    rw [show expCost ans cost (Prog.query (GQ.grover y.D (X.image fOne)) kgr) +
          ∑' z, lawOut ans (Prog.query (GQ.grover y.D (X.image fOne)) kgr) z * Φ z =
        (cost (GQ.grover y.D (X.image fOne)) : ℝ≥0∞) +
          ∑' T : Finset (ℕ × Finset ℕ), aG_exact fOne y.D (X.image fOne) T *
            (expCost ans cost (kgr T) + ∑' z, lawOut ans (kgr T) z * Φ z)
      from expCost_query_grover_pot fOne (aL_det fOne) (aG_exact fOne) P mT mC (rN 512) Φ
        y.D (X.image fOne) kgr]
    set T0 := groverAns y.D fOne (X.image fOne)
    have hT0_bi : T0.biUnion Prod.snd = {0, 1} := by
      simp [T0, groverAns, hXimg, hcls_eq]
    have hD'_card : (y.D \ T0.biUnion Prod.snd).card = 510 := by
      rw [hT0_bi, Finset.card_sdiff_of_subset h01_sub, hyD_eq]
      have h512 : D512.card = 512 := Finset.card_range 512
      have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
      omega
    have hXcard : X.card = 2 := by rw [hXeq]; decide
    have hnotA : ¬ (2 * (y.D \ T0.biUnion Prod.snd).card < 512) := by omega
    have hnotB : ¬ (r - X.card < 2 ∨ 2 * (r - X.card) < r) := by omega
    set y' : St ℕ ℕ := ⟨y.D \ T0.biUnion Prod.snd, y.out ∪ T0, false⟩
    have hT0_eval :
        ∑' T : Finset (ℕ × Finset ℕ), aG_exact fOne y.D (X.image fOne) T *
            (expCost ans cost (kgr T) + ∑' z, lawOut ans (kgr T) z * Φ z) =
          expCost ans cost (findLoop fOne 512 i r (Ist 512 r) fuel' y' (r - X.card)) +
            ∑' z, lawOut ans (findLoop fOne 512 i r (Ist 512 r) fuel' y' (r - X.card)) z * Φ z := by
      unfold aG_exact
      change ∑' T : Finset (ℕ × Finset ℕ), (PMF.pure T0) T *
          (expCost ans cost (kgr T) + ∑' z, lawOut ans (kgr T) z * Φ z) = _
      rw [tsum_eq_single T0]
      · simp only [PMF.pure_apply_self, one_mul, kgr, hnotA, hnotB, ↓reduceIte, y']
      · intro T hT; simp [PMF.pure_apply, hT]
    rw [hT0_eval]
    have hy'_empty : classes y'.D fOne = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      have hu0 : u = 0 := Finset.mem_singleton.1 (hsub_cls (classes_subset_of_subset Finset.sdiff_subset fOne hu))
      subst hu0
      have h2 := (mem_classes_iff.1 hu).2
      have hdisj : cls y'.D fOne 0 = ∅ := by
        ext x
        simp only [cls, y', hT0_bi, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hxD, hnx01⟩, hfx⟩
        apply hnx01
        rw [← hcls_eq]
        exact mem_cls.2 ⟨hxD, hfx⟩
      rw [hdisj] at h2; simp at h2
    have hrec := findLoop_fOne_empty (P := P) (mT := mT) (mC := mC) (i := i)
      hy'_empty (by omega) (by omega) (Nat.sub_le r X.card) (by omega : 1 ≤ fuel')
    have hpot_y' : pot fOne D512 512 P true y' = 0 := by
      unfold pot remRoot remMass scanPot
      rw [hy'_empty]
      simp [Kc_fOne]
    have hΦy' : ENNReal.ofReal (pot fOne D512 512 P true y') = 0 := by rw [hpot_y']; simp
    rw [hΦy', zero_add] at hrec
    have hgr_cost : (cost (GQ.grover y.D (X.image fOne)) : ℝ≥0∞) ≤ Φ y := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [cost]
      unfold gcost pot remRoot
      rw [hyD_eq, hXimg, classes_fOne]
      simp only [↓reduceIte, Finset.sum_singleton, cls_fOne_zero]
      have hD512c : D512.card = 512 := Finset.card_range 512
      have h2c : ({0, 1} : Finset ℕ).card = 2 := by decide
      rw [hD512c, h2c]
      have hsq1 : Nat.sqrt (512 * 2) = 32 := by
        rw [show 512 * 2 = 32 * 32 by norm_num, Nat.sqrt_eq]
      have hsq2 : Nat.sqrt 512 ≤ 23 := by
        calc Nat.sqrt 512 ≤ Nat.sqrt (23 * 23) := Nat.sqrt_le_sqrt (by norm_num)
          _ = 23 := Nat.sqrt_eq 23
      rw [hsq1]
      have h32 : Real.sqrt 512 * Real.sqrt 2 = 32 := by
        rw [← Real.sqrt_mul (by norm_num), show (512 : ℝ) * 2 = 32 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hm0 := remMass_nonneg fOne y
      have hs0 := scanPot_nonneg fOne D512 512 y
      have hC0 : (0 : ℝ) ≤ (P.C₁ : ℝ) := Nat.cast_nonneg _
      have hB0 : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
      have hcm : 0 ≤ 2 * (P.C₁ : ℝ) * remMass fOne y := by positivity
      have hsq2R : (Nat.sqrt 512 : ℝ) ≤ 23 := by exact_mod_cast hsq2
      have hBsq : (P.B : ℝ) * (32 + (Nat.sqrt 512 : ℝ) + 1) ≤ (P.B : ℝ) * 56 :=
        mul_le_mul_of_nonneg_left (by linarith) hB0
      push_cast
      have h3 : 3 * (P.B : ℝ) * Real.sqrt 512 * Real.sqrt 2 = 96 * (P.B : ℝ) := by
        calc 3 * (P.B : ℝ) * Real.sqrt 512 * Real.sqrt 2
            = 3 * (P.B : ℝ) * (Real.sqrt 512 * Real.sqrt 2) := by ring
          _ = 3 * (P.B : ℝ) * 32 := by rw [h32]
          _ = 96 * (P.B : ℝ) := by ring
      rw [h3]
      linarith
    have hsp1_le : ((levelCost P.κ ⟨y.D, r, 1⟩ : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * Real.sqrt (r : ℝ)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold levelCost
      have hsq : (Nat.sqrt r : ℝ) + 1 ≤ 2 * Real.sqrt (r : ℝ) := by
        have h1 : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' r)
        have h2 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ r))
        linarith
      push_cast
      have hκ0 : (0 : ℝ) ≤ (P.κ : ℝ) := Nat.cast_nonneg _
      have hmC0 : (0 : ℝ) ≤ (mC : ℝ) := Nat.cast_nonneg _
      have hr_sq0 : (0 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
      calc (P.κ : ℝ) * 2 * ((Nat.sqrt r : ℝ) + 1)
          ≤ (P.κ : ℝ) * 2 * (2 * Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (P.κ : ℝ) * Real.sqrt (r : ℝ) := by ring
        _ ≤ (136 * ((4 : ℝ) + (mC : ℝ)) * (P.κ : ℝ)) * Real.sqrt (r : ℝ) := by
            have h4 : (4 : ℝ) ≤ 136 * ((4 : ℝ) + (mC : ℝ)) := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hκ0) hr_sq0
    have hwb_full : Real.sqrt (r : ℝ) + (512 : ℝ) / Real.sqrt (r : ℝ) ≤
        walkBudget (512 : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i) := by
      unfold walkBudget
      rw [← hrN]
      have hsum1 : findRate (512 : ℝ) (r : ℝ) 1 ≤
          ∑ j ∈ Finset.range (2 * 2 ^ i), findRate (512 : ℝ) (r : ℝ) ((j : ℝ) + 1) := by
        have h0mem : 0 ∈ Finset.range (2 * 2 ^ i) := Finset.mem_range.2 (by omega)
        have hle := Finset.single_le_sum (f := fun j : ℕ => findRate (512 : ℝ) (r : ℝ) ((j : ℝ) + 1))
          (fun j _ => by unfold findRate; positivity) h0mem
        simpa using hle
      have hfr : Real.sqrt (r : ℝ) ≤ findRate (512 : ℝ) (r : ℝ) 1 := by
        unfold findRate; linarith [show (0 : ℝ) ≤ 512 / Real.sqrt (r : ℝ) * (1 / Real.sqrt 1) by positivity]
      linarith
    calc ((levelCost P.κ ⟨y.D, r, 1⟩ : ℕ) : ℝ≥0∞) + ((cost (GQ.grover y.D (X.image fOne)) : ℝ≥0∞) + _)
        ≤ ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * Real.sqrt (r : ℝ)) +
            (Φ y + ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * (512 / Real.sqrt (r : ℝ)))) :=
          add_le_add hsp1_le (add_le_add hgr_cost hrec)
      _ = Φ y + (ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * Real.sqrt (r : ℝ)) +
            ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * (512 / Real.sqrt (r : ℝ)))) := by ring
      _ = Φ y + ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) *
            (Real.sqrt (r : ℝ) + 512 / Real.sqrt (r : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            show (136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * Real.sqrt (r : ℝ) +
                (136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) * (512 / Real.sqrt (r : ℝ)) =
              (136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) *
                (Real.sqrt (r : ℝ) + 512 / Real.sqrt (r : ℝ)) by ring]
      _ ≤ Φ y + ENNReal.ofReal ((136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) *
            walkBudget (512 : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          gcongr

theorem I_Finds_fOne (P : Prm) (mT mC : ℕ) (δ : ℝ≥0∞) :
    I_Finds fOne D512 (aL_det fOne) (aG_exact fOne) P mT mC δ
      (136 * ((4 + mC : ℕ) : ℝ) * (P.κ : ℝ)) 0 := by
  intro i y hlt _ hlinv hrem
  have h512 : D512.card = 512 := Finset.card_range 512
  rw [h512] at hlt ⊢
  simpa using findLoop_fOne_pot (P := P) (mT := mT) (mC := mC) hlt hlinv.sat hrem hlinv.nf

theorem exp_neg100_le :
    ENNReal.ofReal (Real.exp (-(2400000 : ℝ) / 24000)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (-(2400000 : ℝ) / 24000) = -((100 : ℕ) : ℝ) := by norm_num
  rw [h1, Real.exp_neg, show Real.exp ((100 : ℕ) : ℝ) = Real.exp 1 ^ 100 by
    rw [← Real.exp_nat_mul]; simp, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 100
  rw [one_div]
  exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le

theorem two_thirds_300_le :
    ENNReal.ofReal ((2 / 3 : ℝ) ^ 300) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (300 : ℕ) = 3 * 100 by norm_num, pow_mul]
  refine pow_le_pow_left₀ (by positivity) (by norm_num) 100

theorem badCoeff_512_le :
    ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 0 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) ≤ 1 := by
  have hclog1 : Nat.clog 2 512 ≤ 9 := Nat.clog_le_of_le_pow (by norm_num)
  have hclog2 : Nat.clog 2 (16 * 512 + 1) ≤ 14 := Nat.clog_le_of_le_pow (by norm_num)
  have hns : numStages 512 ≤ 10 := by unfold numStages; omega
  have hsb : stageBound 512 ≤ 2 + 2 * 2 ^ 9 * (2 * (14 + 1) + 4) := by
    unfold stageBound
    have hpow : 2 ^ Nat.clog 2 512 ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hclog1
    gcongr
  have hbc : badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 0 ≤ 2 ^ 100 := by
    unfold badCoeff stageWorst stepWorst
    have h1 : numStages 512 * (0 + (1 + numStages 512 * stageBound 512) *
        (2400000 * 1 * 512 + 1 * 512 +
          4 * 512 * ((4 + 300) * 1 * (64 * 512 + 4) * (512 + 1) + 1 * (512 * 512 + 512 + 1) + (1 + 1) * 512) +
          512)) ≤
        10 * (0 + (1 + 10 * (2 + 2 * 2 ^ 9 * (2 * (14 + 1) + 4))) *
        (2400000 * 1 * 512 + 1 * 512 +
          4 * 512 * ((4 + 300) * 1 * (64 * 512 + 4) * (512 + 1) + 1 * (512 * 512 + 512 + 1) + (1 + 1) * 512) +
          512)) := by gcongr
    refine h1.trans ?_
    norm_num
  have hle : ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 0 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 100) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbc)
  calc ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ 100) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) :=
        mul_le_mul' hle le_rfl
    _ = ENNReal.ofReal (((2 : ℝ) ^ 100) * ((1 / 2 : ℝ) ^ 100)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = 1 := by rw [← mul_pow]; norm_num

/-- **Non-vacuity (direct instantiation of `listProg_expCost`).** For `N = 512` and `fOne` (one
class of size `2`), every non-classic hypothesis of `listProg_expCost` holds simultaneously, and
assuming `NegAssocSample`, the concrete real inequality with `K = 1` and class-size sum `√2` holds. -/
theorem listProg_expCost_nonvac_hyp
    (hna : ∀ D ⊆ D512, ∀ r, NegAssocSample D r) :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let δ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
    let C_F : ℝ := 136 * ((4 + 300 : ℕ) : ℝ) * 1
    I_Level fOne (aL_det fOne) ∧ H_Radix P 1 ∧ H_BBHT fOne (aG_exact fOne) P 1 δ ∧
      I_Finds fOne D512 (aL_det fOne) (aG_exact fOne) P 2400000 300 δ C_F 0 ∧
      expCost (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) 2400000 300)
          (gcost fOne P 2400000 300 (rN 512)) (listProg fOne D512) ≤
        ENNReal.ofReal
          (runConst 1 2400000 C_F *
              ((512 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) +
                Real.sqrt 512 * (2 : ℝ) ^ ((3 : ℝ) / 4)) +
            3 * Real.sqrt 512 * Real.sqrt 2) := by
  intro P δ C_F
  have hCF0 : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have h512 : D512.card = 512 := Finset.card_range 512
  have hL := I_Level_aL_det fOne
  have hRad : H_Radix P 1 := ⟨le_rfl, le_rfl⟩
  have hG := H_BBHT_aG_exact fOne P le_rfl δ
  have hF : I_Finds fOne D512 (aL_det fOne) (aG_exact fOne) P 2400000 300 δ C_F 0 := by
    simpa [P, C_F] using I_Finds_fOne P 2400000 300 δ
  have hrun := listProg_expCost (D₀ := D512) (R := 1) (B₀ := 1) (mT := 2400000) (mC := 300)
    (W_F := 0) (δ := δ) (C_F := C_F) (by rw [h512]; norm_num) hCF0
    hna hL hRad hG exp_neg100_le two_thirds_300_le hF (by rw [h512]; exact badCoeff_512_le)
  unfold I_Run at hrun
  rw [h512, Kc_fOne, sigma_fOne] at hrun
  refine ⟨hL, hRad, hG, hF, ?_⟩
  simpa [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] using hrun

/-- Safety of `stage` on `fOne` without `NegAssocSample`, using `pairCount ≤ 1`. -/
theorem stage_safe_fOne (i : ℕ) (y : St ℕ ℕ)
    (hy : StageInv fOne D512 512 i y ∧ RemInv fOne D512 y) :
    SafeWithin (goodG fOne 512 (rN 512))
      (fun z => StageInv fOne D512 512 (i + 1) z ∧ RemInv fOne D512 z)
      (stage fOne 512 i y) (stageCount 512 i) := by
  have h512 : D512.card = 512 := Finset.card_range 512
  have hcert_fOne : ∀ {D : Finset ℕ} {r s I : ℕ},
      D ⊆ D512 → 512 ≤ 2 * D.card → 2 ≤ s → s ≤ r → 4 * r ≤ 512 →
      (16 * (512 : ℝ)) < r * 2 ^ I → r ≤ 2 * s → CertApp fOne 512 D s I := by
    intro D r s I hD hbig hs2 hsr hr4 hI hrs
    have hsD : s ≤ D.card := by omega
    have hDN : D.card ≤ 512 := by rw [← h512]; exact Finset.card_le_card hD
    refine ⟨hs2, hsD, hDN, ?_, ?_⟩
    · have h1 : (r : ℝ) ≤ 2 * s := by exact_mod_cast hrs
      have h2 : (0 : ℝ) < 2 ^ I := by positivity
      have hmul : (r : ℝ) * 2 ^ I ≤ (2 * (s : ℝ)) * 2 ^ I :=
        mul_le_mul_of_nonneg_right h1 h2.le
      push_cast
      linarith
    · have hm := marked_le_pairs (D := D) fOne hs2 hsD
      have hp : pairCount D fOne ≤ 1 := by
        have h1 := pairCount_mono hD fOne
        rw [pairCount_eq_card D512 fOne] at h1
        have hkc : (collPairs D512 fOne).card = 1 := Kc_fOne
        rw [hkc] at h1
        simpa using h1
      have hbigR : (512 : ℝ) ≤ 2 * (D.card : ℝ) := by exact_mod_cast hbig
      have hq : pairProb D.card s ≤ 6 * (s : ℝ) ^ 2 / (512 : ℝ) ^ 2 :=
        pairProb_upper (by norm_num) (by linarith)
      have hq0 : 0 ≤ pairProb D.card s := le_trans (by positivity) (pairProb_ge hs2 hsD)
      have hs128 : (s : ℝ) ≤ 128 := by exact_mod_cast (by omega : s ≤ 128)
      have hq38 : pairProb D.card s ≤ 3 / 8 := by
        calc pairProb D.card s ≤ 6 * (s : ℝ) ^ 2 / 512 ^ 2 := hq
          _ ≤ 6 * 128 ^ 2 / 512 ^ 2 := by gcongr
          _ = 3 / 8 := by norm_num
      have hmul : pairCount D fOne * pairProb D.card s ≤ 1 * pairProb D.card s :=
        mul_le_mul_of_nonneg_right hp hq0
      linarith
  have hloop_fOne : ∀ {r I : ℕ}, 2 ≤ r → 4 * r ≤ 512 → (16 * (512 : ℝ)) < r * 2 ^ I →
      ∀ (fuel : ℕ) (y : St ℕ ℕ) (s : ℕ),
        SatInv fOne D512 y → 512 ≤ 2 * y.D.card → y.fin = false →
        2 ≤ s → s ≤ r → r ≤ 2 * s →
        SafeWithin (goodG fOne 512 (rN 512)) (LoopPost fOne D512 512 y fuel)
          (findLoop fOne 512 i r I fuel y s) (fuel * (2 * I + 4)) := by
    intro r I hr2 hr4 hI fuel
    induction fuel with
    | zero =>
      intro y s hsat hbig _ _ _ _
      exact SafeWithin.pure y ⟨hsat, fun _ => ⟨hbig, le_rfl⟩⟩ _
    | succ fuel ih =>
      intro y s hsat hbig hnf hs2 hsr hrs
      have hcert := hcert_fOne hsat.sub hbig hs2 hsr hr4 hI hrs
      refine SafeWithin.mono' (m := (2 + fuel * (2 * I + 4)) + (1 + 2 * I)) ?_ (by ring_nf; omega)
      rw [findLoop]
      refine bind_safe (searchP_safe y.D s I) fun o ho => ?_
      cases o with
      | none =>
        have hc0 : (classes y.D fOne).card = 0 := (ho.2 rfl).resolve_right (not_not.2 hcert)
        exact SafeWithin.pure _ ⟨⟨hsat.sub, hsat.sat, hsat.outT, hsat.comp, hsat.disj,
          fun _ => Finset.card_eq_zero.1 hc0⟩, fun h' => by simp at h'⟩ _
      | some X =>
        have hX : Sound fOne y.D s X := ho.1 X rfl
        dsimp only
        rw [show 2 + fuel * (2 * I + 4) = (1 + fuel * (2 * I + 4)) + 1 by ring]
        refine SafeWithin.query (GQ.grover y.D (X.image fOne)) _ (1 + fuel * (2 * I + 4)) fun T hT => ?_
        have hT' : T = groverAns y.D fOne (X.image fOne) := hT
        subst hT'
        have hinv := stepState_inv hsat hX
        have hcard := stepState_out_card hsat hX
        have hpost : ∀ z, LoopPost fOne D512 512 (stepState fOne y X) fuel z →
            LoopPost fOne D512 512 y (fuel + 1) z := by
          intro z hz; refine ⟨hz.1, fun hf => ?_⟩
          obtain ⟨h1, h2⟩ := hz.2 hf; exact ⟨h1, by omega⟩
        by_cases hA : 2 * (y.D \ (groverAns y.D fOne (X.image fOne)).biUnion Prod.snd).card < 512
        · rw [if_pos hA]
          refine SafeWithin.mono' (m := 0 + 1) ?_ (by omega)
          refine SafeWithin.query (GQ.read _) _ 0 fun T' hT' => ?_
          have hT'' : T' = table (y.D \ (groverAns y.D fOne (X.image fOne)).biUnion Prod.snd) fOne := hT'
          subst hT''
          exact SafeWithin.pure _ ⟨satInv_scan hinv, fun h' => by simp at h'⟩ _
        · rw [if_neg hA]
          have hbig' : 512 ≤ 2 * (stepState fOne y X).D.card := by simp only [stepState]; omega
          by_cases hB : s - X.card < 2 ∨ 2 * (s - X.card) < r
          · rw [if_pos hB]
            refine SafeWithin.mono' (m := fuel * (2 * I + 4) + 1) ?_ (by omega)
            refine SafeWithin.query (GQ.setup _ i) _ (fuel * (2 * I + 4)) fun _ _ => ?_
            exact SafeWithin.imp' (ih (stepState fOne y X) r hinv hbig' rfl hr2 le_rfl (by omega)) hpost
          · rw [if_neg hB]
            obtain ⟨hB1, hB2⟩ := not_or.1 hB
            rw [not_lt] at hB1 hB2
            exact SafeWithin.mono' (SafeWithin.imp'
              (ih (stepState fOne y X) (s - X.card) hinv hbig' rfl hB1 (by omega) hB2) hpost) (by omega)
  refine SafeWithin.and ?_ (stage_safe_rem i y hy.1.1 hy.2)
  by_cases hfin : y.fin = true
  · rw [stage, if_pos hfin]
    exact SafeWithin.pure y ⟨hy.1.1, fun h => by simp [hfin] at h, fun _ _ => hfin⟩ _
  · have hfin' : y.fin = false := by simpa using hfin
    rw [stage, if_neg hfin]
    by_cases hscan : 512 < 12 ∨ ¬ ((2 ^ i) ^ 3 < 512 ^ 2)
    · rw [if_pos hscan]
      refine SafeWithin.mono' (m := 0 + 1) ?_ (by unfold stageCount; omega)
      refine SafeWithin.query (GQ.read y.D) _ 0 fun T hT => ?_
      have hT' : T = table y.D fOne := hT
      subst hT'
      exact SafeWithin.pure _ ⟨satInv_scan hy.1.1, fun h => by simp at h, fun _ _ => rfl⟩ _
    · rw [if_neg hscan]
      have hlt : (2 ^ i) ^ 3 < 512 ^ 2 := by omega
      have hlt' := pow_lt_rpow hlt
      have hrN := rN_cast (N := 512) (i := i) (by norm_num) hlt'
      obtain ⟨hbig, -⟩ := hy.1.2.1 hfin'
      have ⟨hr2, hr4⟩ := rN_bounds_nat (N := 512) (by norm_num) hlt
      set F := (2 * 2 ^ i) * (2 * Ist 512 (rN 512 i) + 4)
      have hcount : stageCount 512 i = (1 + F) + 1 := by unfold stageCount; omega
      rw [hcount]
      refine SafeWithin.query (GQ.test y.D i) _ (1 + F) fun ok hok => ?_
      cases ok with
      | false =>
        have hfail : 1 / 1500 < markedFrac fOne y.D (rN 512 i) := hok.2 rfl
        have hK : pairCount y.D fOne ≤ (Kc fOne D512 : ℝ) := by
          have h1 := pairCount_mono hy.1.1.sub fOne
          rw [pairCount_eq_card D512 fOne] at h1
          exact h1
        have hbigR : (512 : ℝ) ≤ 2 * (y.D.card : ℝ) := by exact_mod_cast hbig
        have hbig' : (512 : ℝ) / 2 ≤ y.D.card := by linarith
        have hg := failed_test_bound (D := y.D) (f := fOne) (N := (512 : ℝ)) (g := (2 : ℝ) ^ i)
          (K := (Kc fOne D512 : ℝ)) (η := 1 / 1500) (r := rN 512 i) (by norm_num)
          (one_le_pow₀ (by norm_num)) hlt' hbig' hrN hK (by norm_num) hfail
        have hnext := next_guess_bound (K := (Kc fOne D512 : ℝ)) (g := (2 : ℝ) ^ i)
          (Nat.cast_nonneg _) (Or.inl hg)
        have h2i : 2 ^ (i + 1) ≤ 96000 * Kc fOne D512 := by
          have h' : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ ((96000 * Kc fOne D512 : ℕ) : ℝ) := by
            push_cast; rw [pow_succ]; linarith
          exact_mod_cast h'
        rw [if_neg (by simp)]
        exact SafeWithin.pure y ⟨hy.1.1, fun _ => ⟨hbig, Or.inr h2i⟩, fun _ h => absurd h hscan⟩ _
      | true =>
        rw [if_pos rfl, show 1 + F = F + 1 by ring]
        refine SafeWithin.query (GQ.setup y.D i) _ F fun _ _ => ?_
        have hloop := hloop_fOne hr2 hr4 (Ist_spec (by omega)) (2 * 2 ^ i) y (rN 512 i)
          hy.1.1 hbig hfin' hr2 le_rfl (by omega)
        refine SafeWithin.imp' hloop fun z hz => ?_
        refine ⟨hz.1, fun hzf => ?_, fun _ h => absurd h hscan⟩
        obtain ⟨h1, h2⟩ := hz.2 hzf
        have h3 := out_card_le hz.1
        refine ⟨h1, Or.inr ?_⟩
        rw [pow_succ]; omega

/-- **Unconditional concrete non-vacuity.** For `N = 512` and `fOne` (one class `{0, 1}` of size
`2`), with concrete parameters and deterministic answer laws, the whole-run expected cost
inequality holds with zero unproved hypotheses. -/
theorem listProg_expCost_nonvac_concrete :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let C_F : ℝ := 136 * ((4 + 300 : ℕ) : ℝ) * 1
    expCost (ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) 2400000 300)
        (gcost fOne P 2400000 300 (rN 512)) (listProg fOne D512) ≤
      ENNReal.ofReal
        (runConst 1 2400000 C_F *
            ((512 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) +
              Real.sqrt 512 * (2 : ℝ) ^ ((3 : ℝ) / 4)) +
          3 * Real.sqrt 512 * Real.sqrt 2) := by
  intro P C_F
  have hCF0 : 0 ≤ C_F := by dsimp only [C_F]; positivity
  set δ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
  have h512 : D512.card = 512 := Finset.card_range 512
  have hrun := listProg_expCost_core (f := fOne) (D₀ := D512) (aL := aL_det fOne)
    (aG := aG_exact fOne) (P := P) (R := 1) (B₀ := 1) (mT := 2400000) (mC := 300)
    (W_F := 0) (δ := δ) (C_F := C_F)
    (by rw [h512]; norm_num) hCF0
    (I_Level_aL_det fOne) ⟨le_rfl, le_rfl⟩ (H_BBHT_aG_exact fOne P le_rfl δ)
    exp_neg100_le two_thirds_300_le (by rw [h512]; exact badCoeff_512_le)
    (fun i hi y hy => by
      rw [h512] at hi hy ⊢
      exact SafeWithin.mono' (stage_safe_fOne i y hy)
        (stageCount_le (by unfold numStages at hi; omega)))
    (fun i hi hlt y hy hrem => by
      rw [h512] at hi hlt hy ⊢
      simp only [Nat.cast_ofNat]
      set ans := ansG fOne (aL_det fOne) (aG_exact fOne) (rN 512) 2400000 300
      set cost := gcost fOne P 2400000 300 (rN 512)
      set Φ : St ℕ ℕ → ℝ≥0∞ := fun z => ENNReal.ofReal (pot fOne D512 512 P true z)
      have hlt' := pow_lt_rpow hlt
      have hrN : ((rN 512 i : ℕ) : ℝ) = rg 512 ((2 : ℝ) ^ i) := rN_cast (by norm_num) hlt'
      have hse0 := stageExpr_nonneg (N := 512) (g := (2 : ℝ) ^ i) (by norm_num) (one_le_pow₀ (by norm_num)) hlt'
      have hrg_se := rg_le_stageExpr (N := 512) (g := (2 : ℝ) ^ i) (by norm_num) (one_le_pow₀ (by norm_num)) hlt'
      by_cases hfin : y.fin = true
      · rw [stage, if_pos hfin, expCost_pure, zero_add]
        have hpure : ∑' z, lawOut ans (Prog.pure y) z * Φ z = Φ y := by
          simp only [lawOut, PMF.pure_apply]
          rw [tsum_eq_single y]; · simp
          · intro z hz; simp [hz]
        rw [hpure]; exact le_self_add.trans le_self_add
      · have hfin' : y.fin = false := by simpa using hfin
        have hnotscan : ¬ (512 < 12 ∨ ¬ ((2 ^ i) ^ 3 < 512 ^ 2)) := by omega
        set pT : PMF Bool := testLaw (markedFrac fOne y.D (rN 512 i)) 2400000
        set cont : Bool → GProg ℕ ℕ (St ℕ ℕ) := fun ok =>
          if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
            findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)
          else Prog.pure y
        rw [stage, if_neg hfin, if_neg hnotscan]
        rw [show expCost ans cost (Prog.query (GQ.test y.D i) cont) +
              ∑' z, lawOut ans (Prog.query (GQ.test y.D i) cont) z * Φ z =
            ((2400000 * (P.T₁ * rN 512 i) : ℕ) : ℝ≥0∞) +
              ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z)
          from expCost_query_test_pot fOne (aL_det fOne) (aG_exact fOne) P 2400000 300 (rN 512) Φ
            y.D i cont]
        have htest_cost : ((2400000 * (P.T₁ * rN 512 i) : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal (((2400000 : ℝ) * 1) * stageExpr 512 ((2 : ℝ) ^ i)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [P]; push_cast; rw [hrN]; linarith
        have hbool : ∑' ok : Bool, pT ok * (expCost ans cost (cont ok) + ∑' z, lawOut ans (cont ok) z * Φ z) =
            pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) := by
          have hf : expCost ans cost (cont false) + ∑' z, lawOut ans (cont false) z * Φ z = Φ y := by
            simp only [cont, Bool.false_eq_true, ite_false, expCost_pure, zero_add, lawOut, PMF.pure_apply]
            rw [tsum_eq_single y]; · simp
            · intro z hz; simp [hz]
          rw [tsum_bool, hf]
        rw [hbool]
        have hsum1 : pT false + pT true = 1 := by
          have := PMF.tsum_coe pT
          rwa [tsum_bool] at this
        have hfl := findLoop_fOne_pot (P := P) (mT := 2400000) (mC := 300) hlt hy.1 hrem hfin'
        have hκ1 : (P.κ : ℝ) = 1 := by simp [P]
        rw [hκ1] at hfl
        have hwalk : walkBudget 512 ((2 : ℝ) ^ i) (2 * 2 ^ i) ≤ 5 * stageExpr 512 ((2 : ℝ) ^ i) := by
          have hw := walk_stage_cost (N := 512) (g := (2 : ℝ) ^ i) (k := 2 * 2 ^ i)
            (by norm_num) (one_le_pow₀ (by norm_num)) hlt' (by push_cast; linarith)
          have hrg0 : 0 ≤ rg 512 ((2 : ℝ) ^ i) := by
            linarith [(rg_bounds (N := 512) (g := (2 : ℝ) ^ i) (by norm_num) (one_le_pow₀ (by norm_num)) hlt').1]
          unfold walkBudget; linarith
        have hsetup_cost : ((P.C₁ * rN 512 i : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal ((1 : ℝ) * stageExpr 512 ((2 : ℝ) ^ i)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [P]; push_cast; rw [hrN]; linarith
        have hct : expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z ≤
            Φ y + ENNReal.ofReal (((1 : ℝ) + 5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i)) := by
          simp only [cont, ↓reduceIte]
          rw [show expCost ans cost (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) +
                ∑' z, lawOut ans (Prog.query (GQ.setup y.D i) fun _ =>
                  findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) z * Φ z =
              ((P.C₁ * rN 512 i : ℕ) : ℝ≥0∞) +
                (expCost ans cost (findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) +
                  ∑' z, lawOut ans (findLoop fOne 512 i (rN 512 i) (Ist 512 (rN 512 i)) (2 * 2 ^ i) y (rN 512 i)) z * Φ z)
            from expCost_query_setup_pot fOne (aL_det fOne) (aG_exact fOne) P 2400000 300 (rN 512) Φ y.D i _]
          have hCF_w : ENNReal.ofReal (C_F * walkBudget 512 ((2 : ℝ) ^ i) (2 * 2 ^ i)) ≤
              ENNReal.ofReal ((5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hwalk hCF0; linarith
          calc ((P.C₁ * rN 512 i : ℕ) : ℝ≥0∞) + _
              ≤ ENNReal.ofReal ((1 : ℝ) * stageExpr 512 ((2 : ℝ) ^ i)) +
                  (Φ y + ENNReal.ofReal ((5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i))) :=
                add_le_add hsetup_cost (hfl.trans (add_le_add le_rfl hCF_w))
            _ = Φ y + (ENNReal.ofReal ((1 : ℝ) * stageExpr 512 ((2 : ℝ) ^ i)) +
                  ENNReal.ofReal ((5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i))) := by ring
            _ = Φ y + ENNReal.ofReal (((1 : ℝ) + 5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  show (1 : ℝ) * stageExpr 512 ((2 : ℝ) ^ i) + (5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i) =
                    ((1 : ℝ) + 5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i) by ring]
        set A := ENNReal.ofReal (((1 : ℝ) + 5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i))
        have hbr : pT false * Φ y + pT true * (expCost ans cost (cont true) + ∑' z, lawOut ans (cont true) z * Φ z) ≤
            Φ y + A := by
          calc _ ≤ pT false * (Φ y + A) + pT true * (Φ y + A) :=
                add_le_add (mul_le_mul' le_rfl le_self_add) (mul_le_mul' le_rfl hct)
            _ = (pT false + pT true) * (Φ y + A) := by ring
            _ = Φ y + A := by rw [hsum1, one_mul]
        calc ((2400000 * (P.T₁ * rN 512 i) : ℕ) : ℝ≥0∞) + _
            ≤ ENNReal.ofReal (((2400000 : ℝ) * 1) * stageExpr 512 ((2 : ℝ) ^ i)) + (Φ y + A) :=
              add_le_add htest_cost hbr
          _ = Φ y + (ENNReal.ofReal (((2400000 : ℝ) * 1) * stageExpr 512 ((2 : ℝ) ^ i)) + A) := by ring
          _ = Φ y + ENNReal.ofReal (stageConst 1 2400000 C_F * stageExpr 512 ((2 : ℝ) ^ i)) := by
              dsimp only [A]
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                show ((2400000 : ℝ) * 1) * stageExpr 512 ((2 : ℝ) ^ i) +
                    ((1 : ℝ) + 5 * C_F) * stageExpr 512 ((2 : ℝ) ^ i) =
                  stageConst 1 2400000 C_F * stageExpr 512 ((2 : ℝ) ^ i) by
                    unfold stageConst; push_cast; ring]
          _ ≤ _ := le_self_add)
  unfold I_Run at hrun
  rw [h512, Kc_fOne, sigma_fOne] at hrun
  simpa [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] using hrun

end NonVacuity

section FailingCases

theorem chain_expCost_ge_first {Q : Type} {R : Q → Type} {σ : Type}
    (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (step : ℕ → σ → Prog Q R σ) (x : σ) :
    ∀ n : ℕ, 1 ≤ n → expCost ans cost (step 0 x) ≤ expCost ans cost (chain step x n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp [chain, Prog.bind]
    · rw [chain, expCost_bind]
      exact (ih hpos).trans le_self_add

theorem testLaw_zero_true (m : ℕ) : testLaw 0 m true = 1 := by
  have h1 : (testLaw 0 m).toOuterMeasure {true} = 1 := by
    rw [testLaw_outer]
    have hclamp : min (1 : ℝ) (max 0 0) = 0 := by norm_num
    rw [hclamp]
    have hsum : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => decide (1000 * k ≤ m) = true),
        binomW m k 0 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [binomW]
      · intro k _ hk0
        unfold binomW
        rw [zero_pow hk0]
        ring
      · intro h0
        exfalso
        apply h0
        simp
    rw [hsum]; simp
  simpa [PMF.toOuterMeasure_apply_singleton] using h1

/-- **Failing case (i): `H_Radix` cannot be dropped.** Inflating the setup price `P.C₁` above
the radix bound `R = 1` causes the whole-run expected cost of `listProg id D512` to exceed
the `I_Run` bound for `R = 1`. -/
theorem listProg_needs_radix :
    ∃ P : Prm, ¬ H_Radix P 1 ∧
      ¬ I_Run (id : ℕ → ℕ) D512 (fun _ => PMF.pure none)
          (fun D U => PMF.pure (groverAns D id U)) P 1 1 1 1 1 := by
  set Bnd : ℝ := runConst 1 1 1 *
      ((D512.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc (id : ℕ → ℕ) D512 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        Real.sqrt (D512.card : ℝ) * ((Kc (id : ℕ → ℕ) D512 : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
    3 * ((1 : ℕ) : ℝ) * Real.sqrt (D512.card : ℝ) *
      ∑ u ∈ classes D512 (id : ℕ → ℕ), Real.sqrt ((cls D512 (id : ℕ → ℕ) u).card : ℝ)
  have hBnd0 : 0 ≤ Bnd := by
    have h1 : 0 ≤ runConst 1 1 1 := by unfold runConst stageConst; positivity
    have h2 : 0 ≤ ∑ u ∈ classes D512 (id : ℕ → ℕ), Real.sqrt ((cls D512 (id : ℕ → ℕ) u).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    dsimp only [Bnd]; positivity
  obtain ⟨C₁, hC₁⟩ := exists_nat_gt (max Bnd 1)
  have hC1_Bnd : Bnd < (C₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hC₁
  have hC1_1 : (1 : ℝ) < (C₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC₁
  refine ⟨⟨1, 1, C₁, 1⟩, ?_, ?_⟩
  · intro hRad
    have : (C₁ : ℝ) ≤ 1 := by exact_mod_cast hRad.1
    linarith
  · intro hRun
    unfold I_Run listProg at hRun
    have h512 : D512.card = 512 := Finset.card_range 512
    have hge1 : 1 ≤ Nat.clog 2 D512.card + 1 := by omega
    have hstep := chain_expCost_ge_first
      (ansG (id : ℕ → ℕ) (fun _ => PMF.pure none) (fun D U => PMF.pure (groverAns D id U)) (rN D512.card) 1 1)
      (gcost (id : ℕ → ℕ) ⟨1, 1, C₁, 1⟩ 1 1 (rN D512.card))
      (fun i y => stage (id : ℕ → ℕ) D512.card i y) (St.init D512) (Nat.clog 2 D512.card + 1) hge1
    have hstage0 : ((C₁ : ℕ) : ℝ≥0∞) ≤
        expCost (ansG (id : ℕ → ℕ) (fun _ => PMF.pure none) (fun D U => PMF.pure (groverAns D id U))
            (rN D512.card) 1 1)
          (gcost (id : ℕ → ℕ) ⟨1, 1, C₁, 1⟩ 1 1 (rN D512.card))
          (stage (id : ℕ → ℕ) D512.card 0 (St.init D512)) := by
      have hnotscan : ¬ (D512.card < 12 ∨ ¬ ((2 ^ 0) ^ 3 < D512.card ^ 2)) := by rw [h512]; omega
      rw [stage, if_neg (by simp [St.init]), if_neg hnotscan, expCost_query_test]
      dsimp only [St.init]
      rw [markedFrac_id]
      refine le_trans ?_ (ENNReal.le_tsum true)
      rw [testLaw_zero_true 1, one_mul, if_pos rfl, expCost_query_setup]
      have hr2 : 2 ≤ rN D512.card 0 := by
        rw [h512]; exact (rN_bounds_nat (by norm_num) (by norm_num)).1
      have hC1_le : C₁ ≤ C₁ * rN D512.card 0 := Nat.le_mul_of_pos_right C₁ (by omega)
      exact ((by exact_mod_cast hC1_le : ((C₁ : ℕ) : ℝ≥0∞) ≤ ((C₁ * rN D512.card 0 : ℕ) : ℝ≥0∞)).trans
        le_self_add).trans le_add_self
    have hcontra : ENNReal.ofReal (C₁ : ℝ) ≤ ENNReal.ofReal Bnd := by
      rw [ENNReal.ofReal_natCast]
      exact (hstage0.trans hstep).trans hRun
    rw [ENNReal.ofReal_le_ofReal_iff hBnd0] at hcontra
    linarith

/-- **Failing case (ii), part 1: behavior for `N < 12`.** Whenever `|D₀| < 12`, `listProg` reads
the entire function once in stage `0` and stops, so its exact expected cost is `|D₀|`. -/
theorem listProg_small_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α) (hsmall : D₀.card < 12)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) :
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card)) (listProg f D₀) =
      (D₀.card : ℝ≥0∞) := by
  set ans := ansG f aL aG (rN D₀.card) mT mC
  set cost := gcost f P mT mC (rN D₀.card)
  have hinv : ∀ n : ℕ, 1 ≤ n →
      expCost ans cost (chain (fun i y => stage f D₀.card i y) (St.init D₀) n) = (D₀.card : ℝ≥0∞) ∧
      ∀ z ∈ (lawOut ans (chain (fun i y => stage f D₀.card i y) (St.init D₀) n)).support, z.fin = true := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
      · simp only [chain, Prog.bind]
        rw [stage, if_neg (by simp [St.init]), if_pos (Or.inl hsmall)]
        constructor
        · exact expCost_scanP f aL aG P mT mC (rN D₀.card) (St.init D₀)
        · intro z hz
          simp only [scanP, lawOut, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz
          rfl
      · obtain ⟨hcost, hfin⟩ := ih hpos
        rw [chain]
        constructor
        · rw [expCost_bind, hcost]
          have hzero : ∑' y, lawOut ans (chain (fun i y => stage f D₀.card i y) (St.init D₀) n) y *
              expCost ans cost (stage f D₀.card n y) = 0 := by
            refine ENNReal.tsum_eq_zero.2 fun y => ?_
            by_cases hy : y ∈ (lawOut ans (chain (fun i y => stage f D₀.card i y) (St.init D₀) n)).support
            · rw [stage, if_pos (hfin y hy), expCost_pure, mul_zero]
            · have h0 : lawOut ans (chain (fun i y => stage f D₀.card i y) (St.init D₀) n) y = 0 := by
                simpa [PMF.mem_support_iff] using hy
              simp [h0]
          rw [hzero, add_zero]
        · intro z hz
          rw [lawOut_bind, PMF.mem_support_bind_iff] at hz
          obtain ⟨y, hy, hz⟩ := hz
          rw [stage, if_pos (hfin y hy), lawOut, PMF.support_pure, Set.mem_singleton_iff] at hz
          rw [hz]
          exact hfin y hy
  exact (hinv (Nat.clog 2 D₀.card + 1) (by omega)).1

/-- **Failing case (ii), part 2:** for `N = 11 < 12` and `f = id` (`K = 0`), the exact scan cost
`11` exceeds the unscaled main term `11^{2/3} + √11`. -/
theorem listProg_small_exceeds_scale
    (aL : LQ ℕ → PMF (Option (Finset ℕ)))
    (aG : Finset ℕ → Finset ℕ → PMF (Finset (ℕ × Finset ℕ)))
    (P : Prm) (mT mC : ℕ) :
    ¬ (expCost (ansG (id : ℕ → ℕ) aL aG (rN (Finset.range 11).card) mT mC)
          (gcost (id : ℕ → ℕ) P mT mC (rN (Finset.range 11).card))
          (listProg (id : ℕ → ℕ) (Finset.range 11)) ≤
        ENNReal.ofReal
          (((Finset.range 11).card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc (id : ℕ → ℕ) (Finset.range 11) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt ((Finset.range 11).card : ℝ) * ((Kc (id : ℕ → ℕ) (Finset.range 11) : ℝ) + 1) ^ ((3 : ℝ) / 4))) := by
  rw [listProg_small_eq (id : ℕ → ℕ) (Finset.range 11) (by simp) aL aG P mT mC]
  have h11 : (Finset.range 11).card = 11 := Finset.card_range 11
  have hK0 : Kc (id : ℕ → ℕ) (Finset.range 11) = 0 := by
    unfold Kc collPairs
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨x, _, y, _, hxy, h⟩
    exact hxy h
  rw [h11, hK0]
  intro hle
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hle
  have h1 : (11 : ℝ) ^ ((2 : ℝ) / 3) < 5 := by
    by_contra hc
    rw [not_lt] at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    rw [Targets.rpow_two_thirds_cube (by norm_num)] at this
    norm_num at this
  have h2 : Real.sqrt (11 : ℝ) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast at hle
  linarith

/-- Concrete domain of size `4096 = 2^12`. -/
def D4096 : Finset ℕ := Finset.range 4096

/-- Function with a single collision class of size `2^10 = 1024`. -/
def fBig (x : ℕ) : ℕ := if x < 1024 then 0 else x

theorem cls_fBig_zero : cls D4096 fBig 0 = Finset.range 1024 := by
  ext x
  rw [mem_cls]
  simp only [D4096, fBig, Finset.mem_range]
  split_ifs <;> omega

theorem cls_fBig_zero_card : (cls D4096 fBig 0).card = 2 ^ 10 := by
  rw [cls_fBig_zero, Finset.card_range]
  norm_num

/-- **Failing case (iii): dropping the Grover class-size sum fails for a class of size `2^10`.**
For any fixed radix bound `R`, sample counts `mT`, `mC`, and walk constant `C_F ≥ 0`, there is a
price vector `P` satisfying `H_Radix P R` such that `listProg fBig D4096` exceeds the dropped-sum
bound because of the Grover query on the class of size `2^10`. -/
theorem listProg_needs_sigma_term (R mT mC : ℕ) (C_F : ℝ) (hCF : 0 ≤ C_F) :
    ∃ P : Prm, H_Radix P R ∧
      ¬ (expCost (ansG fBig (aL_det fBig) (aG_exact fBig) (rN D4096.card) mT mC)
            (gcost fBig P mT mC (rN D4096.card)) (listProg fBig D4096) ≤
          ENNReal.ofReal
            (runConst R mT C_F *
              ((D4096.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc fBig D4096 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
                Real.sqrt (D4096.card : ℝ) * ((Kc fBig D4096 : ℝ) + 1) ^ ((3 : ℝ) / 4)))) := by
  have h4096 : D4096.card = 4096 := Finset.card_range 4096
  set r := rN 4096 0
  have ⟨hr2, hr4⟩ := rN_bounds_nat (N := 4096) (i := 0) (by norm_num) (by norm_num)
  have hmf_lt1 : markedFrac fBig D4096 r < 1 := by
    set S0 : Finset ℕ := (Finset.range r).image (· + 1024)
    have hS0_mem : S0 ∈ D4096.powersetCard r := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_range] at hk
        simp only [D4096, Finset.mem_range]
        omega
      · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hS0_unmarked : ¬ Marked fBig S0 := by
      rintro ⟨x, hx, y, hy, hxy, hfeq⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      simp only [fBig, show ¬ (a + 1024 < 1024) by omega, show ¬ (b + 1024 < 1024) by omega,
        ↓reduceIte] at hfeq
      exact hxy hfeq
    have hlt_card : markedCount D4096 fBig r < (D4096.powersetCard r).card := by
      unfold markedCount
      exact Finset.card_lt_card
        ((@Finset.filter_ssubset _ (Marked fBig) (fun _ => Classical.propDecidable _)
          (D4096.powersetCard r)).2 ⟨S0, hS0_mem, hS0_unmarked⟩)
    rw [Finset.card_powersetCard] at hlt_card
    have hch_pos : (0 : ℝ) < (D4096.card.choose r : ℝ) := by
      have : 0 < D4096.card.choose r := Nat.choose_pos (by omega)
      exact_mod_cast this
    unfold markedFrac
    rw [div_lt_one hch_pos]
    exact_mod_cast hlt_card
  set p := min 1 (max 0 (markedFrac fBig D4096 r))
  have hp_lt1 : p < 1 := by
    have h0 : max 0 (markedFrac fBig D4096 r) < 1 := max_lt (by norm_num) hmf_lt1
    exact lt_of_le_of_lt (min_le_right _ _) h0
  set pPass : ℝ := (1 - p) ^ mT
  have hpPass_pos : 0 < pPass := pow_pos (by linarith) mT
  have htest_ge : ENNReal.ofReal pPass ≤ testLaw (markedFrac fBig D4096 r) mT true := by
    have h1 : ENNReal.ofReal pPass ≤ (testLaw (markedFrac fBig D4096 r) mT).toOuterMeasure {true} := by
      rw [testLaw_outer]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0mem : 0 ∈ (Finset.range (mT + 1)).filter (fun k => decide (1000 * k ≤ mT) = true) := by
        simp
      have hle := Finset.single_le_sum (f := fun k => binomW mT k p)
        (fun k _ => binomW_nonneg (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _) mT k) h0mem
      simpa [binomW, pPass] using hle
    simpa [PMF.toOuterMeasure_apply_singleton] using h1
  set Dropped : ℝ := runConst R mT C_F *
      ((D4096.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc fBig D4096 : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        Real.sqrt (D4096.card : ℝ) * ((Kc fBig D4096 : ℝ) + 1) ^ ((3 : ℝ) / 4))
  have hDrop0 : 0 ≤ Dropped := by
    have hrc : 0 ≤ runConst R mT C_F := by unfold runConst stageConst; positivity
    dsimp only [Dropped]; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (Dropped / pPass)
  have hBp : Dropped < pPass * (B : ℝ) := by
    rw [div_lt_iff₀ hpPass_pos] at hB
    linarith
  refine ⟨⟨1, B, R, R⟩, ⟨le_rfl, le_rfl⟩, ?_⟩
  intro hle
  set P : Prm := ⟨1, B, R, R⟩
  have hge1 : 1 ≤ Nat.clog 2 D4096.card + 1 := by omega
  have hstep := chain_expCost_ge_first
    (ansG fBig (aL_det fBig) (aG_exact fBig) (rN D4096.card) mT mC)
    (gcost fBig P mT mC (rN D4096.card))
    (fun i y => stage fBig D4096.card i y) (St.init D4096) (Nat.clog 2 D4096.card + 1) hge1
  have hmarked : ∃ S ∈ D4096.powersetCard r, Marked fBig S := by
    refine ⟨Finset.range r, Finset.mem_powersetCard.2 ⟨?_, Finset.card_range r⟩,
      0, Finset.mem_range.2 (by omega), 1, Finset.mem_range.2 (by omega), by omega, by simp [fBig]⟩
    intro x hx
    simp only [D4096, Finset.mem_range] at hx ⊢
    omega
  set X := xset fBig hmarked.choose
  have haL1 : aL_det fBig ⟨D4096, r, 1⟩ = PMF.pure (some X) := by
    unfold aL_det; rw [dif_pos hmarked]
  have hsound : Sound fBig D4096 r X := (I_Level_aL_det fBig).2 ⟨D4096, r, 1⟩ X (by rw [haL1]; simp)
  have h0_mem : 0 ∈ X.image fBig := by
    obtain ⟨x, hx⟩ := hsound.2.1.1
    obtain ⟨y, hy, hne, hf⟩ := hsound.2.1.2 x hx
    have hxlt : x < 1024 := by
      by_contra hge
      have hylt : y < 1024 := by
        by_contra hyge
        simp only [fBig, hge, hyge, ↓reduceIte] at hf
        exact hne hf
      simp only [fBig, hge, hylt, ↓reduceIte] at hf
      omega
    exact Finset.mem_image.2 ⟨x, hx, by simp [fBig, hxlt]⟩
  have hgrover_ge : B ≤ gcost fBig P mT mC (rN 4096) (GQ.grover D4096 (X.image fBig)) := by
    dsimp only [P]
    unfold gcost
    have hsum : 1 ≤ ∑ u ∈ X.image fBig, Nat.sqrt (D4096.card * (cls D4096 fBig u).card) := by
      have h1 := Finset.single_le_sum (f := fun u => Nat.sqrt (D4096.card * (cls D4096 fBig u).card))
        (fun _ _ => Nat.zero_le _) h0_mem
      have hsq : 1 ≤ Nat.sqrt (D4096.card * (cls D4096 fBig 0).card) := by
        rw [h4096, cls_fBig_zero_card]
        calc 1 = Nat.sqrt (1 * 1) := (Nat.sqrt_eq 1).symm
          _ ≤ Nat.sqrt (4096 * 2 ^ 10) := Nat.sqrt_le_sqrt (by norm_num)
      exact hsq.trans h1
    exact Nat.le_mul_of_pos_right B (by omega)
  have hIst1 : 1 ≤ Ist 4096 r := by unfold Ist; omega
  obtain ⟨I', hI'⟩ : ∃ I', Ist 4096 r = I' + 1 := ⟨Ist 4096 r - 1, by omega⟩
  have hsp_law : lawOut (ansG fBig (aL_det fBig) (aG_exact fBig) (rN 4096) mT mC)
      (searchP D4096 r (Ist 4096 r)) = PMF.pure (some X) := by
    rw [searchP, hI', lawOut_bind, lawOut_embed]
    simp only [searchLoop, lawOut, haL1, PMF.pure_bind]
  have hstage0 : ENNReal.ofReal pPass * (B : ℝ≥0∞) ≤
      expCost (ansG fBig (aL_det fBig) (aG_exact fBig) (rN D4096.card) mT mC)
        (gcost fBig P mT mC (rN D4096.card))
        (stage fBig D4096.card 0 (St.init D4096)) := by
    rw [h4096]
    have hnotscan : ¬ (4096 < 12 ∨ ¬ ((2 ^ 0) ^ 3 < 4096 ^ 2)) := by omega
    rw [stage, if_neg (by simp [St.init]), if_neg hnotscan, expCost_query_test]
    dsimp only [St.init]
    refine le_trans ?_ (ENNReal.le_tsum true)
    refine mul_le_mul' htest_ge ?_
    refine le_trans ?_ le_add_self
    rw [if_pos rfl, expCost_query_setup]
    refine le_trans ?_ le_add_self
    have h20 : 2 * 2 ^ 0 = 1 + 1 := by norm_num
    rw [h20, findLoop, expCost_bind]
    refine le_trans ?_ le_add_self
    dsimp only [St.init]
    rw [hsp_law, tsum_eq_single (some X)]
    · simp only [PMF.pure_apply_self, one_mul]
      rw [expCost_query_grover]
      refine le_trans ?_ (ENNReal.le_tsum (groverAns D4096 fBig (X.image fBig)))
      have haG1 : aG_exact fBig D4096 (X.image fBig) (groverAns D4096 fBig (X.image fBig)) = 1 := by
        simp [aG_exact]
      rw [haG1, one_mul]
      exact (by exact_mod_cast hgrover_ge : (B : ℝ≥0∞) ≤
        (gcost fBig P mT mC (rN 4096) (GQ.grover D4096 (X.image fBig)) : ℝ≥0∞)).trans
        le_self_add
    · intro o ho; simp [PMF.pure_apply, ho]
  have hcontra : ENNReal.ofReal (pPass * (B : ℝ)) ≤ ENNReal.ofReal Dropped := by
    rw [ENNReal.ofReal_mul hpPass_pos.le, ENNReal.ofReal_natCast]
    exact (hstage0.trans hstep).trans hle
  rw [ENNReal.ofReal_le_ofReal_iff hDrop0] at hcontra
  linarith

end FailingCases

end U02C6
