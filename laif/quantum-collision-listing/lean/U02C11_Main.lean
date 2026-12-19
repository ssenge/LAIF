import U02C10_Glue
import U02C9Q_Main

/-!
# Final collision-listing theorem with discharged analytic and lower-bound interfaces

This module removes the remaining unproved interface hypotheses (`I_Fejer20` and `I_Lower`) from
the main collision-listing theorems of `U02C10`:
1. Discharges `U02C10.I_Fejer20 U02C10.levelNone` directly via `U02C7.fejer_ok` and
   `U02C8L.levelNone_eq` (margin `1 / 20`, additive tolerance `τ ≤ 1 / 20`).
2. Replaces `U02C10.I_Lower E` (and the monolithic `U02C10.H_LZ (ProgAdm E)`) by the two named
   hypotheses `U02C9Q.H_LZ_Q QAdm` ([4, Theorem 12] on an abstract quantum query model `QAdm`) and
   `U02C9Q.QSim QAdm (U02C10.toC9Env E)` (simulation of `E` in `QAdm`), using
   `U02C9Q.lower_prog_of_Q` and `U02C9.zeroQuery_progAdm`.
3. Exports `listing_main_final`, `listing_main_general_final`, `listing_main_general_discharged`,
   `cor2_upper_nonfree_final`, and `alternate_min_final`.
4. Provides corollary non-vacuity instances at `N = 512` with `E = revealEnv10` and
   `QAdm = U02C9Q.QAdm_reveal`, and the failing case `listing_main_final_needs_QSim` showing that
   dropping `U02C9Q.QSim` permits a cost-1 collision-list environment violating `U02C2.Cor2Lower`.
-/

namespace U02C11

open QueryModel QueryModel.Prog CollList CollListMain CollListG U02C10
open scoped ENNReal

/-! ### 1. Environment conversion and discharge of `I_Fejer20` and `I_Lower` -/

section Discharge

/-- Convert a `U02C9.ProgEnv` to a `U02C10.ProgEnv`. -/
def ofC9Env (E : U02C9.ProgEnv) : ProgEnv := ⟨E.ans, E.cost, E.zero_indep⟩

/-- Round-trip identity `toC9Env (ofC9Env E) = E`. -/
theorem toC9Env_ofC9Env (E : U02C9.ProgEnv) : toC9Env (ofC9Env E) = E := rfl

/-- Discharge of `I_Fejer20 levelNone` (margin `1 / 20`) from `U02C7.fejer_ok` through
`U02C8L.levelNone_eq`. -/
theorem fejer20_discharged : I_Fejer20 levelNone := by
  intro ε i hε0 hε1 hi
  rw [levelNone_eq_C8, U02C8L.levelNone_eq]
  exact U02C7.fejer_ok ε i hε0 hε1 hi

/-- Discharge of `I_Level f aL` from `H_Level f aL τ levelNone` with `τ ≤ 1 / 20`, using
`U02C7.fejer_ok` through `U02C8L.levelNone_eq` and `U02C8L.level_of_pub_exact`. -/
theorem i_level_discharged {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {aL : LQ α → PMF (Option (Finset α))} {τ : ℝ}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20) :
    I_Level f aL :=
  (I_Level_iff_C8 f aL).2 (U02C8L.level_of_pub_exact ((H_Level_iff_C8 f aL τ levelNone).1 hH) hτ)

/-- Discharge of `I_Lower E` from the quantum query lower bound `U02C9Q.H_LZ_Q QAdm` and the
simulation hypothesis `U02C9Q.QSim QAdm (toC9Env E)`, via `U02C9.zeroQuery_progAdm` and
`U02C9Q.lower_prog_of_Q`. -/
theorem i_lower_of_Q {QAdm : U02C2.AlgModel} {E : ProgEnv}
    (hQ : U02C9Q.H_LZ_Q QAdm) (hS : U02C9Q.QSim QAdm (toC9Env E)) :
    I_Lower E :=
  (I_Lower_iff_C9 E).2
    ⟨U02C9.zeroQuery_progAdm (toC9Env E),
     U02C9Q.lower_prog_of_Q hQ hS (U02C9.zeroQuery_progAdm (toC9Env E))⟩

end Discharge

/-! ### 2. Main collision-listing theorem and variants -/

section FinalMain

/-- **Final main theorem for quantum collision listing.**
Establishes the full four-part conclusion of `U02C10.listing_main_glue` with `I_Fejer20 levelNone`
discharged by `U02C7.fejer_ok` through `U02C8L.levelNone_eq` (margin `1 / 20`, `τ ≤ 1 / 20`) and
`I_Lower E` discharged by `U02C9Q.H_LZ_Q QAdm` ([4, Theorem 12]) and
`U02C9Q.QSim QAdm (toC9Env E)` via `U02C9Q.lower_prog_of_Q`. The remaining named hypotheses are
`H_Level` ([3], [8]), `NegAssocSample` ([5, Theorem 2.11]), `H_Radix` ([1, Section 5]),
`H_BBHT` ([6, Theorem 3]), `U02C9Q.H_LZ_Q` ([4, Theorem 12]), and `U02C9Q.QSim`, together with the
tail-probability conditions `hT`, `hC`, and `hδ`. -/
theorem listing_main_final {N M : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hN : 12 ≤ N)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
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
    U02C2.Cor2Lower (ProgAdm E) := by
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  set C_F : ℝ := (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)
  have hCF_eq : C_F = U02C5.walkConst (toC5Prm P) mC := rfl
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hL : I_Level f aL := i_level_discharged hH hτ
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
  have hLow : I_Lower E := i_lower_of_Q hQ hS
  have hmain := listing_main f hN hCF hH hτ fejer20_discharged hna hRad hG hT hC hRun hRunP hLow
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

/-- General-domain version of `listing_main_final` for any finite domain `D₀` with `12 ≤ D₀.card`
and function `f : α → β`, discharging `I_Fejer20`, `I_Run`, and `I_Lower E`. -/
theorem listing_main_general_final {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hN : 12 ≤ D₀.card)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
    (hRad : H_Radix P R) (hG : H_BBHT f aG P B₀ δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ)
    (hδ : ((badCoeff P D₀.card mT mC (glueWF P mC D₀.card) : ℕ) : ℝ≥0∞) * δ ≤ 1)
    (hQ : U02C9Q.H_LZ_Q QAdm) (hS : U02C9Q.QSim QAdm (toC9Env E)) :
    (lawOut (ansG f aL aG (rN D₀.card) mT mC) (listProg f D₀)).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table D₀ f)} ≤
      ((numStages D₀.card * stageBound D₀.card : ℕ) : ℝ≥0∞) * δ ∧
    I_Run f D₀ aL aG P R B₀ mT mC ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) ∧
    U02C2.Cor2Lower (ProgAdm E) := by
  set C_F : ℝ := (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)
  have hCF_eq : C_F = U02C5.walkConst (toC5Prm P) mC := rfl
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hL : I_Level f aL := i_level_discharged hH hτ
  have hF : U02C6.I_Finds f D₀ aL aG (toC6Prm P) mT mC δ C_F (glueWF P mC D₀.card) := by
    simpa [hCF_eq] using i_finds_C6_of_level (D₀ := D₀) P mT mC hN hL hG.1 hT hC
  have hRun6 : U02C6.I_Run f D₀ aL aG (toC6Prm P) R B₀ mT mC C_F :=
    U02C6.listProg_expCost hN hCF hna ((I_Level_iff_C6 f aL).1 hL)
      ((H_Radix_iff_C6 P R).1 hRad) ((H_BBHT_iff_C6 f aG P B₀ δ).1 hG)
      hT hC hF (by rw [← badCoeff_eq_C6]; exact hδ)
  have hRun : I_Run f D₀ aL aG P R B₀ mT mC C_F :=
    (I_Run_iff_C6 f D₀ aL aG P R B₀ mT mC C_F).2 hRun6
  exact listing_main_general f D₀ hH hτ fejer20_discharged hna hRad hG hT hC hRun
    (i_lower_of_Q hQ hS)

/-- Interface-level general-domain variant of `U02C10.listing_main_general` with `I_Fejer20`
discharged by `fejer20_discharged` and `I_Lower E` replaced by `U02C9Q.H_LZ_Q QAdm` and
`U02C9Q.QSim QAdm (toC9Env E)`, retaining an arbitrary `I_Run` bound for any finite domain `D₀`. -/
theorem listing_main_general_discharged {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (D₀ : Finset α)
    {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ C_F : ℝ} {δ : ℝ≥0∞} {E : ProgEnv} {QAdm : U02C2.AlgModel}
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ D₀, ∀ r, NegAssocSample D r)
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
  listing_main_general f D₀ hH hτ fejer20_discharged hna hRad hG hT hC hRun (i_lower_of_Q hQ hS)

/-- Non-free upper bound of Corollary 2 for the explicit promise-version program
`listProgP f Finset.univ`, with both `I_Fejer20` and the extraneous lower-bound hypothesis
eliminated. -/
theorem cor2_upper_nonfree_final {N M K : ℕ} [NeZero M] (f : Fin N → Fin M)
    {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
    {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
    {P : Prm} {R B₀ mT mC : ℕ} {τ : ℝ} {δ : ℝ≥0∞}
    (hN : 12 ≤ N)
    (hK1 : 1 ≤ K) (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hp : U02C2.Promised K f)
    (hH : H_Level f aL τ levelNone) (hτ : τ ≤ 1 / 20)
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r)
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
  (listing_main_final (E := ofC9Env U02C9.revealEnv) (QAdm := U02C9Q.QAdm_reveal)
    f hN hH hτ hna hRad hG hT hC hδ
    U02C9Q.H_LZ_Q_revealEnv U02C9Q.QSim_revealEnv).2.2.1 K hK1 hKN hp

/-- Alternation bound combining `CollListG.listProg` (with `I_Fejer20` discharged via
`U02C7.fejer_ok` and `U02C8L.levelNone_eq`, and requiring no lower-bound hypothesis) with a
stage-counter trace satisfying `H_AlgB`. -/
theorem alternate_min_final {N M C d : ℕ} [NeZero M] (f : Fin N → Fin M) {a : U02CM.Prices}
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
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) :=
  alternate_min_glue f μ ν A Y p hN hH hτ hna hRad hG hT hC hδ hA1 hA_cost hB

end FinalMain

/-! ### 3. Non-vacuity at `N = 512` with `E = revealEnv10` -/

section NonVacuity

/-- Adaptive reveal environment from `U02C9`, lifted to `U02C10.ProgEnv`. -/
noncomputable def revealEnv10 : ProgEnv := ofC9Env U02C9.revealEnv

/-- Exact level hypothesis `H_Level` for `U02C10.fOne512` and `U02C10.aL_fOne512` at any `τ ≥ 0`. -/
theorem hLevel_aL_fOne512 {τ : ℝ} (hτ0 : 0 ≤ τ) :
    H_Level fOne512 aL_fOne512 τ levelNone := by
  classical
  refine ⟨levelSound_aL_fOne512, fun D s i => ?_⟩
  unfold aL_fOne512
  split_ifs with h
  · simp [PMF.pure_apply]
  · have hcnt : markedCount D fOne512 s = 0 := by
      by_contra hne
      have hpos : 0 < markedCount D fOne512 s := Nat.pos_of_ne_zero hne
      unfold markedCount at hpos
      obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
      have hSmem := (Finset.mem_filter.1 hS).1
      have hSmark : Marked fOne512 S := (Finset.mem_filter.1 hS).2
      obtain ⟨hSD, hScard⟩ := Finset.mem_powersetCard.1 hSmem
      obtain ⟨x, hxS, y, hyS, hxy, hfeq⟩ := hSmark
      have hcases : (x = ⟨0, by decide⟩ ∧ y = ⟨1, by decide⟩) ∨
          (x = ⟨1, by decide⟩ ∧ y = ⟨0, by decide⟩) := by
        unfold fOne512 at hfeq
        by_cases hx1 : x.val = 1 <;> by_cases hy1 : y.val = 1
        · exact absurd (Fin.ext (hx1.trans hy1.symm)) hxy
        · simp only [hx1, hy1, ↓reduceIte] at hfeq
          exact Or.inr ⟨Fin.ext hx1, hfeq.symm⟩
        · simp only [hx1, hy1, ↓reduceIte] at hfeq
          exact Or.inl ⟨hfeq, Fin.ext hy1⟩
        · simp only [hx1, hy1, ↓reduceIte] at hfeq
          exact absurd hfeq hxy
      have h01 : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> assumption
      have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 512)) ⊆ D := h01.trans hSD
      have hs2 : 2 ≤ s := by
        have := Finset.card_le_card h01
        rw [Finset.card_pair (by decide), hScard] at this
        exact this
      exact h ⟨hsub, hs2⟩
    have hmf : markedFrac fOne512 D s = 0 := by
      unfold markedFrac
      rw [hcnt, Nat.cast_zero, zero_div]
    rw [hmf, levelNone_eq_C8, U02C8L.levelNone_zero, PMF.pure_apply_self, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Exact level hypothesis `H_Level` for `U02C6.fOne` and `U02C6.aL_det U02C6.fOne` at any `τ ≥ 0`. -/
theorem hLevel_aL_det_fOne {τ : ℝ} (hτ0 : 0 ≤ τ) :
    H_Level U02C6.fOne (U02C6.aL_det U02C6.fOne) τ levelNone := by
  classical
  refine ⟨(U02C6.I_Level_aL_det U02C6.fOne).2, fun D s i => ?_⟩
  unfold U02C6.aL_det
  split_ifs with hex
  · simp [PMF.pure_apply]
  · have hcnt : markedCount D U02C6.fOne s = 0 := by
      by_contra hne
      have hpos : 0 < markedCount D U02C6.fOne s := Nat.pos_of_ne_zero hne
      unfold markedCount at hpos
      obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
      have hSm := (@Finset.mem_filter _ (Marked U02C6.fOne)
        (fun _ => Classical.propDecidable _) _ _).1 hS
      exact hex ⟨S, hSm.1, hSm.2⟩
    have hmf : markedFrac U02C6.fOne D s = 0 := by
      unfold markedFrac
      rw [hcnt, Nat.cast_zero, zero_div]
    rw [hmf, levelNone_eq_C8, U02C8L.levelNone_zero, PMF.pure_apply_self, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Numerical tail bound `badCoeff * (1 / 2)^100 ≤ 1` at `N = 512`, `P = ⟨1, 1, 1, 1⟩`,
`mT = 2400000`, `mC = 300`, and `W_F = glueWF P 300 512`. -/
theorem badCoeff_512_glueWF_le :
    ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 (glueWF ⟨1, 1, 1, 1⟩ 300 512) : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) ≤ 1 := by
  have hclog1 : Nat.clog 2 512 ≤ 9 := Nat.clog_le_of_le_pow (by norm_num)
  have hclog2 : Nat.clog 2 (16 * 512 + 1) ≤ 14 := Nat.clog_le_of_le_pow (by norm_num)
  have hns : numStages 512 ≤ 10 := by unfold numStages; omega
  have hsb : stageBound 512 ≤ 2 + 2 * 2 ^ 9 * (2 * (14 + 1) + 4) := by
    unfold stageBound
    have hpow : 2 ^ Nat.clog 2 512 ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hclog1
    gcongr
  have hsw : stepWorst ⟨1, 1, 1, 1⟩ 512 300 =
      (4 + 300) * 1 * (64 * 512 + 4) * (512 + 1) + 1 * (512 * 512 + 512 + 1) + (1 + 1) * 512 := rfl
  have hstag : stageWorst ⟨1, 1, 1, 1⟩ 512 2400000 300 =
      2400000 * 1 * 512 + 1 * 512 + 4 * 512 * stepWorst ⟨1, 1, 1, 1⟩ 512 300 + 512 := rfl
  have hgwf : glueWF ⟨1, 1, 1, 1⟩ 300 512 ≤
      2 * 512 * (2 * (14 + 1) + 2) *
        (2 * 512 * stepWorst ⟨1, 1, 1, 1⟩ 512 300 +
          (3 * 1 * (512 * 512) + 2 * 1 * 512) + 2 * 512) := by
    unfold glueWF
    dsimp only
    gcongr
  have hbc : badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 (glueWF ⟨1, 1, 1, 1⟩ 300 512) ≤ 2 ^ 100 := by
    unfold badCoeff
    have h1 : numStages 512 * (glueWF ⟨1, 1, 1, 1⟩ 300 512 +
          (1 + numStages 512 * stageBound 512) * stageWorst ⟨1, 1, 1, 1⟩ 512 2400000 300) ≤
        10 * (2 * 512 * (2 * (14 + 1) + 2) *
            (2 * 512 * stepWorst ⟨1, 1, 1, 1⟩ 512 300 +
              (3 * 1 * (512 * 512) + 2 * 1 * 512) + 2 * 512) +
          (1 + 10 * (2 + 2 * 2 ^ 9 * (2 * (14 + 1) + 4))) *
            stageWorst ⟨1, 1, 1, 1⟩ 512 2400000 300) := by
      gcongr
    refine h1.trans ?_
    rw [hstag, hsw]
    norm_num
  have hle : ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 (glueWF ⟨1, 1, 1, 1⟩ 300 512) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 100) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbc)
  calc ((badCoeff ⟨1, 1, 1, 1⟩ 512 2400000 300 (glueWF ⟨1, 1, 1, 1⟩ 300 512) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ 100) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 100) :=
        mul_le_mul' hle le_rfl
    _ = ENNReal.ofReal (((2 : ℝ) ^ 100) * ((1 / 2 : ℝ) ^ 100)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The single collision class of `fOne512` at value `0` is `{0, 1}`. -/
theorem cls_fOne512_zero :
    cls (Finset.univ : Finset (Fin 512)) fOne512 ⟨0, by decide⟩ =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  ext x
  rw [mem_cls]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, fOne512]
  constructor
  · intro h
    by_cases hx1 : x.val = 1
    · exact Or.inr (Fin.ext hx1)
    · simp only [hx1, ↓reduceIte] at h
      exact Or.inl h
  · rintro (rfl | rfl) <;> simp

/-- Every nonzero value of `fOne512` has preimage of cardinality at most `1`. -/
theorem cls_fOne512_ne_zero {u : Fin 512} (hu : u ≠ ⟨0, by decide⟩) :
    (cls (Finset.univ : Finset (Fin 512)) fOne512 u).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  rw [mem_cls] at hx hy
  have hfx := hx.2
  have hfy := hy.2
  unfold fOne512 at hfx hfy
  by_cases hx1 : x.val = 1
  · simp only [hx1, ↓reduceIte] at hfx
    exact absurd hfx.symm hu
  · by_cases hy1 : y.val = 1
    · simp only [hy1, ↓reduceIte] at hfy
      exact absurd hfy.symm hu
    · simp only [hx1, ↓reduceIte] at hfx
      simp only [hy1, ↓reduceIte] at hfy
      exact hfx.trans hfy.symm

/-- The set of collision classes of `fOne512` on `Fin 512` is `{0}`. -/
theorem classes_fOne512 :
    classes (Finset.univ : Finset (Fin 512)) fOne512 = {⟨0, by decide⟩} := by
  ext u
  rw [mem_classes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h2⟩
    by_contra hu
    have := cls_fOne512_ne_zero hu
    omega
  · rintro rfl
    refine ⟨⟨⟨0, by decide⟩, Finset.mem_univ _, by simp [fOne512]⟩, ?_⟩
    rw [cls_fOne512_zero, Finset.card_pair (by decide)]

/-- The number of colliding pairs of `fOne512` on `Fin 512` is `1`. -/
theorem kc_fOne512 : Kc fOne512 (Finset.univ : Finset (Fin 512)) = 1 := by
  unfold Kc
  rw [collPairs_card_classes, classes_fOne512, Finset.sum_singleton, cls_fOne512_zero,
    Finset.card_pair (by decide)]
  decide

/-- `fOne512` satisfies the promise `U02C2.Promised 1 fOne512`. -/
theorem promised_one_fOne512 : U02C2.Promised 1 fOne512 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [U02C2.classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hc
    obtain ⟨⟨v, _, hcv⟩, h2⟩ := hc
    have heq : c = cls (Finset.univ : Finset (Fin 512)) fOne512 v := by
      rw [← hcv]
      ext x
      simp [cls]
    rw [heq] at h2 ⊢
    by_cases hv : v = ⟨0, by decide⟩
    · subst hv
      rw [cls_fOne512_zero, Finset.card_pair (by decide)]
    · have hle := cls_fOne512_ne_zero hv
      omega
  · have hZ : (U02C2.Z fOne512 : ℝ) = (1 : ℝ) := by
      rw [← kc_eq_Z fOne512, kc_fOne512, Nat.cast_one]
    have hZn : U02C2.Z fOne512 = 1 := by exact_mod_cast hZ
    omega

/-- **Corollary non-vacuity instance of `listing_main_final` at `N = 512` with `E = revealEnv10`
and `QAdm = U02C9Q.QAdm_reveal`.**
Every hypothesis of `listing_main_final` except `NegAssocSample` ([5, Theorem 2.11]) is discharged
unconditionally at `N = 512`, `K = 1`, `P = ⟨1, 1, 1, 1⟩`, `mT = 2400000`, `mC = 300`,
`τ = 1 / 20`, `δ = ENNReal.ofReal ((1 / 2) ^ 100)`, yielding all four parts of the main theorem
including the `K = 1` promise specialization and `U02C2.Cor2Lower (ProgAdm revealEnv10)`. -/
theorem listing_main_final_nonvac
    (hna : ∀ D ⊆ (Finset.univ : Finset (Fin 512)), ∀ r, NegAssocSample D r) :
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
  have hmain := listing_main_final (E := revealEnv10) (QAdm := U02C9Q.QAdm_reveal)
    fOne512 (P := P) (R := 1) (B₀ := 1) (mT := 2400000) (mC := 300) (τ := 1 / 20) (δ := δ)
    (by norm_num) (hLevel_aL_fOne512 (by norm_num)) le_rfl hna ⟨le_rfl, le_rfl⟩
    ⟨groverSpec_aG_fOne512 δ, le_rfl⟩ U02C6.exp_neg100_le U02C6.two_thirds_300_le
    badCoeff_512_glueWF_le U02C9Q.H_LZ_Q_revealEnv U02C9Q.QSim_revealEnv
  have hK1 : ((1 : ℕ) : ℝ) ≤ (512 : ℝ) ^ ((2 : ℝ) / 5) :=
    listing_main_arith_nonvac.2.2.2.2.2.2.2.1
  obtain ⟨hall, hps, hcorrP, hcostP⟩ := hmain.2.2.1 1 le_rfl hK1 promised_one_fOne512
  refine ⟨hmain.1, ?_, hall, hps, hcorrP, ?_, hmain.2.2.2⟩
  · simpa [P, C_F] using hmain.2.1
  · simpa [P, C_F] using hcostP

/-- Corollary non-vacuity instance of `listing_main_general_final` at the `U02C6` point
`U02C6.fOne`, `U02C6.D512` with `E = revealEnv10` and `QAdm = U02C9Q.QAdm_reveal`. -/
theorem listing_main_general_final_nonvac_C6
    (hna : ∀ D ⊆ U02C6.D512, ∀ r, NegAssocSample D r) :
    let P : Prm := ⟨1, 1, 1, 1⟩
    let δ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ 100)
    let C_F : ℝ := (1088 + 136 * (300 : ℝ)) * (1 : ℝ)
    (lawOut (ansG U02C6.fOne (U02C6.aL_det U02C6.fOne) (U02C6.aG_exact U02C6.fOne)
          (rN U02C6.D512.card) 2400000 300)
        (listProg U02C6.fOne U02C6.D512)).toOuterMeasure
        {z | ¬ (z.fin = true ∧ z.out = table U02C6.D512 U02C6.fOne)} ≤
      ((numStages U02C6.D512.card * stageBound U02C6.D512.card : ℕ) : ℝ≥0∞) * δ ∧
    I_Run U02C6.fOne U02C6.D512 (U02C6.aL_det U02C6.fOne) (U02C6.aG_exact U02C6.fOne)
      P 1 1 2400000 300 C_F ∧
    U02C2.Cor2Lower (ProgAdm revealEnv10) := by
  intro P δ C_F
  have h512 : U02C6.D512.card = 512 := Finset.card_range 512
  have hmain := listing_main_general_final (E := revealEnv10) (QAdm := U02C9Q.QAdm_reveal)
    U02C6.fOne U02C6.D512 (aL := U02C6.aL_det U02C6.fOne) (aG := U02C6.aG_exact U02C6.fOne)
    (P := P) (R := 1) (B₀ := 1) (mT := 2400000) (mC := 300) (τ := 1 / 20) (δ := δ)
    (by rw [h512]; norm_num) (hLevel_aL_det_fOne (by norm_num)) le_rfl hna
    ⟨le_rfl, le_rfl⟩ ((H_BBHT_iff_C6 U02C6.fOne (U02C6.aG_exact U02C6.fOne) P 1 δ).2
      (U02C6.H_BBHT_aG_exact U02C6.fOne (toC6Prm P) le_rfl δ))
    U02C6.exp_neg100_le U02C6.two_thirds_300_le
    (by rw [h512]; exact badCoeff_512_glueWF_le)
    U02C9Q.H_LZ_Q_revealEnv U02C9Q.QSim_revealEnv
  refine ⟨hmain.1, ?_, hmain.2.2⟩
  simpa [P, C_F] using hmain.2.1

/-- Unconditional joint witness at `N = 512` with `E = revealEnv10` and
`QAdm = U02C9Q.QAdm_reveal`: every hypothesis of `listing_main_final` other than `NegAssocSample`
holds simultaneously, together with `U02C2.Promised 1 fOne512`, `U02C2.Cor2Lower (ProgAdm revealEnv10)`,
and the unconditional expected-cost bound `U02C6.listProg_expCost_nonvac_concrete`. -/
theorem listing_main_final_nonvac_uncond :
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
    U02C9Q.QSim U02C9Q.QAdm_reveal (toC9Env revealEnv10) ∧
    U02C2.Promised 1 fOne512 ∧
    U02C2.Cor2Lower (ProgAdm revealEnv10) ∧
    expCost (ansG U02C6.fOne (U02C6.aL_det U02C6.fOne) (U02C6.aG_exact U02C6.fOne) (rN 512)
          2400000 300)
        (U02C6.gcost U02C6.fOne ⟨1, 1, 1, 1⟩ 2400000 300 (rN 512))
        (listProg U02C6.fOne U02C6.D512) ≤
      ENNReal.ofReal
        (U02C6.runConst 1 2400000 (136 * ((4 + 300 : ℕ) : ℝ) * 1) *
            ((512 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) +
              Real.sqrt 512 * (2 : ℝ) ^ ((3 : ℝ) / 4)) +
          3 * Real.sqrt 512 * Real.sqrt 2) :=
  ⟨by norm_num,
   hLevel_aL_fOne512 (by norm_num),
   le_rfl,
   ⟨le_rfl, le_rfl⟩,
   ⟨groverSpec_aG_fOne512 _, le_rfl⟩,
   U02C6.exp_neg100_le,
   U02C6.two_thirds_300_le,
   badCoeff_512_glueWF_le,
   U02C9Q.H_LZ_Q_revealEnv,
   U02C9Q.QSim_revealEnv,
   promised_one_fOne512,
   U02C9Q.cor2_lower_revealEnv_of_Q,
   U02C6.listProg_expCost_nonvac_concrete⟩

end NonVacuity

/-! ### 4. Failing case: dropping `U02C9Q.QSim` -/

section FailingCase

/-- Execution environment with a cost-1 collision-list query (`GQ.read`), lifted from
`U02C9Q.cheatEnv` to `U02C10.ProgEnv`. -/
noncomputable def cheatEnv10 : ProgEnv := ofC9Env U02C9Q.cheatEnv

/-- **Failing case for dropping `hS : U02C9Q.QSim QAdm (toC9Env E)`.**
At `N = 512` on `fOne512` with `QAdm = U02C9Q.QAdm_reveal` and `E' = cheatEnv10`, every hypothesis
of `listing_main_final` other than `NegAssocSample` and `U02C9Q.QSim` holds (including
`U02C9Q.H_LZ_Q QAdm` and `U02C2.ZeroQuery (ProgAdm cheatEnv10)`), yet `cheatEnv10` has a cost-1
exact collision-list query for all `N, M`, violates `U02C9Q.QSim QAdm (toC9Env cheatEnv10)` for
every `QAdm` satisfying `U02C9Q.H_LZ_Q QAdm`, and violates `U02C2.Cor2Lower (ProgAdm cheatEnv10)`. -/
theorem listing_main_final_needs_QSim :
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
    ¬ U02C2.Cor2Lower (ProgAdm cheatEnv10) :=
  ⟨by norm_num,
   hLevel_aL_fOne512 (by norm_num),
   le_rfl,
   ⟨le_rfl, le_rfl⟩,
   ⟨groverSpec_aG_fOne512 _, le_rfl⟩,
   U02C6.exp_neg100_le,
   U02C6.two_thirds_300_le,
   badCoeff_512_glueWF_le,
   U02C9Q.H_LZ_Q_revealEnv,
   U02C9Q.cheatEnv_fails_QSim_and_cor2.1,
   U02C9Q.cheatEnv_fails_QSim_and_cor2.2.1,
   fun _ hQ => U02C9Q.cheatEnv_not_QSim hQ,
   U02C9Q.cheatEnv_not_cor2⟩

end FailingCase

end U02C11
