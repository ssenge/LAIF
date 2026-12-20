import Mathlib
import U11N38_Inst

/-!
# Explicit constant `C = max (2 C1) Ce` in Theorem 5(a) at `c = 32`

The constant of `MlweC.Thm5aStmt` is existential. Its proof (`MlweC.thm5a_of_core`) takes
`C = max (2 C1) Ce`, which is `2` for `C1 = Ce = 1`. `ThmAt C Red` is the statement of
`MlweC.Thm5aStmt` for a fixed `C`, and the chain of reductions `RedRW`, `RedClosed`,
`RedConcrete'`, `RedConcrete''`, `RedFinal` is carried through with `C = max (2 C1) Ce` fixed.

* `regime_par16`: `2 √n κ(2) ≤ α q` for `par16` (`n = 16`, `q = 257`, `α = 1/2`);
* `thm5a_c32_explicit`: an instance of `U11N38` with `ε1 = 1/2`, success probability at least
  `1/2`, and output factor at most `2 n κ(2) / α`.
-/

noncomputable section

open MeasureTheory Real

namespace U11N39

/-- Theorem 5(a) for the fixed constant `C`. -/
def ThmAt (C : ℝ) (Red : ℕ → MlweC.Par → ℝ → Prop) : Prop :=
  ∀ c P, MlweC.Cond c P → C * Real.sqrt P.n * MlweC.kappa C P ≤ P.α * P.q →
    Red c P (C * P.n * MlweC.kappa C P / P.α)

/-- The constant of the proof of `MlweC.thm5a_of_core`. -/
def C0 (C1 Ce : ℝ) : ℝ := max (2 * C1) Ce

open MlweC in
theorem thmAt_RW {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ThmAt (C0 C1 Ce) (U11N9.RedRW C1 Ce) := by
  have hm := U11N9.monoRed_RW C1 Ce
  have H := U11N9.iterCore_RW hC1 hCe
  unfold ThmAt C0
  intro c P hc hhyp
  obtain ⟨hc3, hN, hb⟩ := hc
  set C := max (2 * C1) Ce with hCdef
  have hCe' : Ce ≤ C := le_max_right _ _
  have hC1' : 2 * C1 ≤ C := le_max_left _ _
  have hκ : kappa Ce P ≤ kappa C P := kappa_mono hb hCe.le hCe'
  have hκ0 := kappa_nonneg Ce P
  have hsn : 0 ≤ sqrt (P.n : ℝ) := Real.sqrt_nonneg _
  have hcond : 2 * C1 * sqrt P.n * kappa Ce P ≤ P.α * P.q := by
    calc 2 * C1 * sqrt P.n * kappa Ce P ≤ C * sqrt P.n * kappa C P := by
          gcongr
      _ ≤ _ := hhyp
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq : 2 ≤ P.q := hb.2.2.2.1
  have hR := roundOK_of_cond hα hq hC1.le hκ0 hcond
  have h := H c P ⟨hc3, hN, hb⟩ hR
  refine hm c P _ _ ?_ h
  rw [final_norm hα 1]
  have hn0 : (0:ℝ) ≤ P.n := by positivity
  rw [div_le_div_iff_of_pos_right hα]
  calc 2 * C1 * P.n * kappa Ce P * 1 ≤ C * P.n * kappa C P := by
        have : 2 * C1 * kappa Ce P ≤ C * kappa C P := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this hn0]

theorem thmAt_closed (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ThmAt (C0 C1 Ce) (U11N13.RedClosed C1 Ce) := by
  have hRed := thmAt_RW hC1 hCe
  intro c P hc hbound i
  let := i.hN
  let := i.hS_cnt
  have hq : 0 < P.q := by have := hc.2.2.2.2.2.1; omega
  have hf1 : i.D.f0 ≤ 1 / 4 := by linarith [i.hf0_003]
  have hεlt : i.D.ε0 < 1 := by linarith [i.hε1_bd]
  have halg := U11N13.prop22_alg_closed i.D i.NM i.HSmooth hq i.hR i.hθ0 i.hd0 i.hB
    i.hf0 hf1 i.hε0 i.hε1_bd i.hIB i.hN1 i.hq0 i.hdim i.hf0N
    i.hspos i.hlo i.hDiscr_step i.hDiscr_sqrt2 i.hF23b i.hBab i.hMoM i.hL213e
    i.hRoundLink i.hnearP i.hn_slot i.hN_slot i.h2N_slot
    i.hϖ i.hm' i.hε'0 i.hC_near i.hε' i.hmatch i.hσ0 i.hσ i.hgap i.hb i.ha i.hc i.hbG i.hmom
  have hR1 : U11N9.I_R1 (U11N12.decoderRoundSys i.D)
      (fun u => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ)))
      (P.q : ℝ) i.D.hi i.D.N
      (i.ε1 / (4 * (U11N9.roundCount
        (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) i.r0 : ℝ))) := by
    have := halg.1
    rwa [i.hstep_eq, i.hrMin_eq, i.hε0_def] at this
  have hR2 : U11N9.I_R2 (U11N12.decoderRoundSys i.D)
      (i.ε1 / (4 * (U11N9.roundCount
        (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) i.r0 : ℝ))) := by
    have := halg.2.1
    rwa [i.hε0_def] at this
  have hC197 : U11N9.I_C197 (U11N12.decoderRoundSys i.D)
      (i.ε1 / (4 * (U11N9.roundCount
        (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) i.r0 : ℝ))) := by
    have := U11N12.adapt_C197_decoderRoundSys h53 hBtail i.D i.hR i.hdim.1 i.hf0_003 i.hε0 hεlt
    rwa [i.hε0_def] at this
  let j : U11N9.RWInst C1 Ce c P :=
    { hN := i.hN
      X := i.X
      sys := U11N12.decoderRoundSys i.D
      S0 := i.S0
      r0 := i.r0
      hi := i.D.hi
      N := i.D.N
      ε1 := i.ε1
      hr0 := i.hr0
      hε1 := i.hε1
      hS0 := i.hS0
      hR1 := hR1
      hR2 := hR2
      hC197 := hC197 }
  exact hRed c P hc hbound j

theorem thmAt_concrete' (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    (hF23c : U11N16.Fact23cDGauss) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ThmAt (C0 C1 Ce) (U11N16.RedConcrete' C1 Ce) := fun c P hc hbound i =>
  thmAt_closed h53 hBtail hC1 hCe c P hc hbound (i.toClosedInst hF23c)

theorem thmAt_concrete'' (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    (hF23c : U11N16.Fact23cDGauss) (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll)
    (hL : U11N18.Lemma205All) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ThmAt (C0 C1 Ce) (U11N18.RedConcrete'' C1 Ce) := fun c P hc hbound i =>
  thmAt_concrete' h53 hBtail hF23c hC1 hCe c P hc hbound (i.toConcreteClosedInst' hLI hC hL)

/-- Theorem 5(a) of `U11N25` with the explicit constant `max (2 C1) Ce`. -/
theorem thmAt_final
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ThmAt (C0 C1 Ce) (U11N25.RedFinal C1 Ce) := fun c P hc hbound _ i =>
  thmAt_concrete'' h53 hBtail hF23c hLI hC hL hC1 hCe c P hc hbound
    (i.toConcreteClosedInst'' h32c hFa hLI3)

/-- The regime condition of Theorem 5(a) at `par16` with `C = 2`. -/
theorem regime_par16 :
    (2 : ℝ) * Real.sqrt (U11NV.par16.n : ℝ) * MlweC.kappa 2 U11NV.par16 ≤
      U11NV.par16.α * U11NV.par16.q := by
  have hB := U11NV.par16_cond.2.2
  have hn : (U11NV.par16.n : ℝ) = 16 := by
    simp [MlweC.Par.n, U11NV.par16]
  have hX : MlweC.X U11NV.par16 = 32 * Real.log 4 := by
    rw [MlweC.X, hn]
    show (16 : ℝ) * ((1 : ℕ) : ℝ) * Real.log (2 / (1 / 2)) / (1 / 2) = 32 * Real.log 4
    norm_num
    ring
  have hl4 : Real.log 4 ≤ 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have hl4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogX : Real.log (MlweC.X U11NV.par16) ≤ 44 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < MlweC.X U11NV.par16 by rw [hX]; positivity)
    linarith
  have hk2 : MlweC.kappaSq 2 U11NV.par16 ≤ 100 := by
    rw [MlweC.kappaSq_eq hB]
    simp only [U11NV.par16, Nat.cast_one, Real.log_one, add_zero]
    simp only [U11NV.par16] at hlogX
    linarith
  have hk : MlweC.kappa 2 U11NV.par16 ≤ 10 := by
    unfold MlweC.kappa
    calc Real.sqrt _ ≤ Real.sqrt 100 := Real.sqrt_le_sqrt hk2
      _ = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs : Real.sqrt (U11NV.par16.n : ℝ) = 4 := by
    rw [hn, show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs]
  have : (U11NV.par16.α * U11NV.par16.q : ℝ) = 257 / 2 := by
    simp only [U11NV.par16]; norm_num
  rw [this]
  have := MlweC.kappa_nonneg 2 U11NV.par16
  nlinarith

/-- **Theorem 5(a) at `c = 32` with the explicit constant `C = 2`.** The regime condition holds
unconditionally at `par16`, and there is an instance with `ε1 = 1/2` whose recursion succeeds with
probability at least `1/2`, with output factor at most `2 n κ(2) / α`. -/
theorem thm5a_c32_explicit {Q : U11M7.QInterface U11NV.lat16 U11NV.R_val}
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    (hAll : U11N29.Lemma194All Q) :
    ∃ i : U11N25.ClosedSolverInst2 1 1 32 U11NV.par16, i.ε1 = 1 / 2 ∧
      1 / 2 ≤ U11N26.succProb i ∧
      Real.sqrt (2 * (U11NV.par16.n : ℝ)) *
          (1 / MlweC.sw 1 (MlweC.kappa 1 U11NV.par16) U11NV.par16 1) ≤
        2 * U11NV.par16.n * MlweC.kappa 2 U11NV.par16 / U11NV.par16.α := by
  have hC0 : C0 1 1 = 2 := by unfold C0; norm_num
  have hF := thmAt_final h53 hBtail hF23c hLI hC hL h32c hFa hLI3 one_pos one_pos
  rw [hC0] at hF
  have h := hF 32 U11NV.par16 U11NV.par16_cond regime_par16 ⟨5, le_rfl, by norm_num⟩
    (U11N38.inst hBtail hAll)
  exact ⟨U11N38.inst hBtail hAll, rfl, by
    have h1 : 1 - (U11N38.inst hBtail hAll).ε1 ≤ U11N26.succProb (U11N38.inst hBtail hAll) := h.1
    have : (U11N38.inst hBtail hAll).ε1 = 1 / 2 := rfl
    linarith, h.2⟩

end U11N39

end
