import U02C11_Main
import U02NV_NegAssoc

/-!
# Collision-listing final theorems without the negative-association hypothesis

Uniform `r`-subset sampling is negatively associated for every finite set and every `r`
(`U02NV.negAssocSample_all`). Hence the hypothesis `∀ D ⊆ D₀, ∀ r, NegAssocSample D r` of the
final collision-listing theorems of `U02C11` holds automatically. This module restates those
theorems without it, together with a non-vacuity instance at `N = 512` and the failing case of
dropping the simulation hypothesis `U02C9Q.QSim`.
-/

namespace U02M1

open QueryModel QueryModel.Prog CollList CollListMain CollListG U02C10 U02C11
open scoped ENNReal

section FinalMain

/-- Final collision-listing theorem with the negative-association hypothesis removed: the uniform `r`-subset sampler is negatively associated for every finite set and every `r`. -/
theorem listing_main_final' {N M : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hN : 12 ≤ N)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hQ : U02C9Q.H_LZ_Q QAdm) (hS : U02C9Q.QSim QAdm (toC9Env E)) :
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
    U02C2.Cor2Lower (ProgAdm E) :=
  U02C11.listing_main_final f hN hH hτ (fun D _ r => U02NV.negAssocSample_all D r) hRad hG hT hC hδ hQ hS

/-- General-domain final collision-listing theorem with the negative-association hypothesis removed. -/
theorem listing_main_general_final' {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hN : 12 ≤ D₀.card)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P D₀.card mT mC (glueWF P mC D₀.card) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hQ : U02C9Q.H_LZ_Q QAdm) (hS : U02C9Q.QSim QAdm (toC9Env E)) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProg f D₀)).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f D₀ aL aG P R B₀ mT mC ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) ∧
    U02C2.Cor2Lower (ProgAdm E) :=
  U02C11.listing_main_general_final f D₀ hN hH hτ (fun D _ r => U02NV.negAssocSample_all D r) hRad hG hT hC hδ hQ hS

/-- Interface-level general-domain variant with an arbitrary run bound and the negative-association hypothesis removed. -/
theorem listing_main_general_discharged' {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ C_F : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hRun : I_Run f D₀ aL aG P R B₀ mT mC C_F)
    (hQ : U02C9Q.H_LZ_Q QAdm) (hS : U02C9Q.QSim QAdm (toC9Env E)) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProg f D₀)).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f D₀ aL aG P R B₀ mT mC C_F ∧
    U02C2.Cor2Lower (ProgAdm E) :=
  U02C11.listing_main_general_discharged f D₀ hH hτ (fun D _ r => U02NV.negAssocSample_all D r) hRad hG hT hC hRun hQ hS

/-- Non-free upper bound for the promise-version program with the negative-association hypothesis removed. -/
theorem cor2_upper_nonfree_final' {N M K : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞}
    (hN : 12 ≤ N)
    (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hp : U02C2.Promised K f)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P N mT mC (glueWF P mC N) : ℕ) : ℝ≥0∞) * δ ≤ 1) :
    Targets.AllPairs f ∧
    U02CM.target f false true ≤ 4 * U02CM.scale N K ∧
    (lawOut (ansG f aL aG (rN N) mT mC) (listProgP f (Finset.univ : Finset (Fin N)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin N)) f)} ≤
      ((numStages N * stageBound N : ℕ) : ℝ≥0∞) * δ ∧
    expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
        (listProgP f (Finset.univ : Finset (Fin N))) ≤
      ENNReal.ofReal
        (4 * runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) * U02CM.scale N K) :=
  U02C11.cor2_upper_nonfree_final f hN hK1 hKN hp hH hτ (fun D _ r => U02NV.negAssocSample_all D r) hRad hG hT hC hδ

/-- Alternation bound for the listing program and a stage-counter trace, with the negative-association hypothesis removed. -/
theorem alternate_min_final' {N M C d : ℕ} [NeZero M] (f : Fin N → Fin M) {a : U02CM.Prices}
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
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) :=
  U02C11.alternate_min_final f μ ν A Y p hN hH hτ (fun D _ r => U02NV.negAssocSample_all D r) hRad hG hT hC hδ hA1 hA_cost hB

end FinalMain

section NonVacuity

/-- Non-vacuity instance of `listing_main_final'` at `N = 512`, `P = ⟨1, 1, 1, 1⟩`, `mT = 2400000`, `mC = 300`, `τ = 1 / 20`, `δ = ENNReal.ofReal ((1 / 2) ^ 100)`: all remaining hypotheses hold, so the conclusions hold unconditionally. -/
theorem listing_main_final'_nonvac :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let δ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
    let C_F : ℝ := (1088 + 136 * (300 : ℝ)) * (1 : ℝ)
    (lawOut (ansG fOne512 aL_fOne512 aG_fOne512 (rN 512) 2400000 300)
        (listProg fOne512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) fOne512)} ≤
      ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ ∧
    I_Run fOne512 (Finset.univ : Finset (Fin 512)) aL_fOne512 aG_fOne512 P 1 1 2400000 300 C_F ∧
    Targets.AllPairs fOne512 ∧
    U02CM.target fOne512 false true ≤ 4 * U02CM.scale 512 1 ∧
    (lawOut (ansG fOne512 aL_fOne512 aG_fOne512 (rN 512) 2400000 300)
        (listProgP fOne512 (Finset.univ : Finset (Fin 512)))).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table (Finset.univ : Finset (Fin 512)) fOne512)} ≤
      ((numStages 512 * stageBound 512 : ℕ) : ℝ≥0∞) * δ ∧
    expCost (ansG fOne512 aL_fOne512 aG_fOne512 (rN 512) 2400000 300)
        (gcost fOne512 P 2400000 300 (rN 512))
        (listProgP fOne512 (Finset.univ : Finset (Fin 512))) ≤
      ENNReal.ofReal (4 * runConst 1 2400000 C_F * U02CM.scale 512 1) ∧
    U02C2.Cor2Lower (ProgAdm revealEnv10) := by
  intro P δ C_F
  have hmain := listing_main_final' (E := revealEnv10) (QAdm := U02C9Q.QAdm_reveal)
    fOne512 (P := P) (R := 1) (B₀ := 1) (mT := 2400000) (mC := 300) (τ := 1 / 20) (δ := δ)
    (by norm_num) (hLevel_aL_fOne512 (by norm_num)) le_rfl ⟨le_rfl, le_rfl⟩
    ⟨groverSpec_aG_fOne512 δ, le_rfl⟩ U02C6.exp_neg100_le U02C6.two_thirds_300_le
    badCoeff_512_glueWF_le U02C9Q.H_LZ_Q_revealEnv U02C9Q.QSim_revealEnv
  have hK1 : ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) :=
    listing_main_arith_nonvac.2.2.2.2.2.2.2.1
  obtain ⟨hall, hps, hcorrP, hcostP⟩ := hmain.2.2.1 1 le_rfl hK1 promised_one_fOne512
  refine ⟨hmain.1, ?_, hall, hps, hcorrP, ?_, hmain.2.2.2⟩
  · simpa [P, C_F] using hmain.2.1
  · simpa [P, C_F] using hcostP

end NonVacuity

section FailingCase

/-- Failing case for the restated statement: a cost-1 collision-list environment violates the simulation hypothesis and the lower bound, although every other hypothesis holds. -/
theorem listing_main_final'_needs_QSim :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let δ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
    12 ≤ (512 : ℕ) ∧
    H_Level fOne512 aL_fOne512 (1 / 20) levelNone ∧
    (1 / 20 : ℝ) ≤ 1 / 20 ∧
    H_Radix P 1 ∧
    H_BBHT fOne512 aG_fOne512 P 1 δ ∧
    ENNReal.ofReal (Real.exp (-(2400000 : ℝ) / 24000)) ≤ δ ∧
    ENNReal.ofReal ((2 / 3 : ℝ) ^ 300) ≤ δ ∧
    ((badCoeff P 512 2400000 300 (glueWF P 300 512) : ℕ) : ℝ≥0∞) * δ ≤ 1 ∧
    U02C9Q.H_LZ_Q U02C9Q.QAdm_reveal ∧
    U02C2.ZeroQuery (ProgAdm cheatEnv10) ∧
    (∀ N M : ℕ, ProgAdm cheatEnv10 N M 1 (fun f => PMF.pure (U02C2.classes f))) ∧
    (∀ QAdm : U02C2.AlgModel, U02C9Q.H_LZ_Q QAdm →
      ¬ U02C9Q.QSim QAdm (toC9Env cheatEnv10)) ∧
    ¬ U02C2.Cor2Lower (ProgAdm cheatEnv10)  :=
  U02C11.listing_main_final_needs_QSim

end FailingCase

end U02M1
