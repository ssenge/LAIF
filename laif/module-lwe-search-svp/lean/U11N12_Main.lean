import Mathlib
import U11N12_NonVac

/-!
# Assembled one-round reduction theorem, iteration, and slot model

Assembles the one-round reduction theorem (`prop22_alg`), the project-shape one-round step
(`prop22Fl_RW`), the full multi-round iteration bound (`iterate_alg`), the reduction theorems
`RW.thm5a` and `RW.cor6`, and the slot model construction (`slotModel_of_exp`,
`slotModel_prop209b`).

## Assuming

Classical and source statements entering as explicit named hypotheses:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound);
* `Fact23e` (Fact 2.3(e) discrete Gaussian sampling above the orthogonalized basis threshold);
* `Lemma205` (Lemma 20.5 operator norm bound on the second-moment difference);
* `Cor54a` (Corollary 5.4(a) dual Gaussian mass bound on smooth lattices);
* `LinearImagesSub` and `LinearImagesBasis` (Lemma 3.2 smoothness under linear images);
* `Fact23a` (Fact 2.3(a) Poisson summation bound);
* `Fact23cFinite` and `Fact23cFourth` (Fact 2.3(c) exponential and fourth-moment bounds);
* `U11K.PinskerIneq`, `U11K.GaussianKLFormula`, and `MlweC.SphereRescale` for `RW.cor6`.

Undischarged interface arguments kept as explicit hypotheses:

* `I_FailLe`: upper bound `(Q.law (D.UOf r S a)).f (groupG X R) (D.sOf r) <= (D.M r S).fail d0 I a`
  linking the realized quantum decoder failure probability to the finite decoder model;
* `I_R2`: lower bound `1 - ε0 <= nearP g` on the near-orthogonal success probability for every
  non-decodable segment `g`.

Nearest-plane rounding (`I_NP`, `I_Babai`), statistical-distance toolkit (`I_sd_map`, `I_sd_pi`,
`I_sd_cond`, `I_sd_bind`), ball truncation (`I_Trunc`), slot concentration (`I_Fact23b`),
median-of-means stage bounds (`I_MoMFail`), smoothness decodability (`I_Lemma213e`), final-round
short vectors (`I_C197`), slot derivative (`I_DerivF`), scalar compression (`I_EGE`), and the
slot offset identity (`I_KG`) are all proved.

Non-vacuity is established at the component level (`prop22_components_nonvac`) and in the ideal
oracle world (`ideal_world_chain`); constructing a joint instance at real reduction parameters
requires a solver with advantage `delta >= exp(-n / (2 Ce))`, which is not constructed here.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N12

/-! ## (1) One-round theorem `prop22_alg` (R1, R2, R3) -/

/-- One-round reduction theorem (clauses R1, R2, R3) for the glued decoder-branch round system
`decoderRoundSys D`: combines `adapt_R1_of_test_decoder` (decoder branch and Theorem 19.6(b)),
the near-orthogonal segment hypothesis `I_R2`, and `adapt_R3_of_test_decoder_smooth` (smooth
case). -/
theorem prop22_alg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (HSmooth : ℝ → Prop)
    (hq : 0 < P.q)
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1 / 4) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Lemma213e D.θ0 (D.Θs r S) (D.As r S))
    (hFail : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_FailLe (D.M r S) (fun a => Q.law (D.UOf r S a)) (U11M7.groupG X R) (D.sOf r) D.d0 D.I)
    (hR2 : I_R2 (decoderRoundSys D) D.ε0) :
    I_R1 (decoderRoundSys D) D.step D.rMin D.hi D.N D.ε0 ∧
    I_R2 (decoderRoundSys D) D.ε0 ∧
    I_R3 (decoderRoundSys D) HSmooth D.rMin D.hi D.N D.ε0 := by
  refine ⟨adapt_R1_of_test_decoder D hq hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N
      hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hFail,
    hR2,
    adapt_R3_of_test_decoder_smooth D HSmooth hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0
      (fun r hr _ S hS => hF23b r hr S hS)
      (fun r hr _ S hS => hBab r hr S hS)
      (fun r hr _ S hS => hMoM r hr S hS)
      hL213e⟩

/-! ## (2) Project-shape one-round step `prop22Fl_RW` and full iteration `iterate_alg` -/

/-- Project-shape one-round step obtained by feeding `prop22_alg` and `adapt_C197_decoderRoundSys`
(Corollary 19.7 from `U11M7.cor197_chernoff`) into `U11N9.prop22Fl_RW`. -/
theorem prop22Fl_RW {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (HSmooth : ℝ → Prop)
    (h53 : Lemma53c) (hBtail : Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (hR : 0 < R)
    (hstep_eq : D.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
    (hrMin_eq : D.rMin = (P.q : ℝ))
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf0_003 : D.f0 ≤ 0.003) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Lemma213e D.θ0 (D.Θs r S) (D.As r S))
    (hFail : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_FailLe (D.M r S) (fun a => Q.law (D.UOf r S a)) (U11M7.groupG X R) (D.sOf r) D.d0 D.I)
    (hR2 : I_R2 (decoderRoundSys D) D.ε0)
    {r0 : ℝ} (S0 : U11M3.Sampler X) (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) D.hi D.N)
    {r e : ℝ} (hqr : (P.q : ℝ) ≤ r)
    (hcontr : 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)) ≤ r / Real.sqrt 2)
    (hGood : U11N9.GoodX (decoderRoundSys D)
      (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) r0 D.ε0 S0 r e) :
    U11N9.GoodX (decoderRoundSys D)
      (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) r0 D.ε0 S0
      (1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))) (e + D.ε0) := by
  have hq : 0 < P.q := by have := hc.2.2.2.2.2.1; omega
  have hf1 : D.f0 ≤ 1 / 4 := by linarith
  have hεlt : D.ε0 < 1 := by linarith
  have halg := prop22_alg D HSmooth hq hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e hFail hR2
  have hR1 : U11N9.I_R1 (decoderRoundSys D)
      (fun u => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ)))
      (P.q : ℝ) D.hi D.N D.ε0 := by
    have := halg.1
    rwa [hstep_eq, hrMin_eq] at this
  have hC197 : U11N9.I_C197 (decoderRoundSys D) D.ε0 :=
    adapt_C197_decoderRoundSys h53 hBtail D hR hdim.1 hf0_003 hε0 hεlt
  exact U11N9.prop22Fl_RW hC1 hCe hc (decoderRoundSys D) S0 hε0.le hS0 hR1 halg.2.1 hC197
    hqr hcontr hGood

/-- Full `l`-round iteration bound obtained by feeding `prop22_alg` and `adapt_C197_decoderRoundSys`
into `U11N9.iterate_budget_success`. -/
theorem iterate_alg {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : DecoderRoundData P X R Q S_cnt F)
    (HSmooth : ℝ → Prop)
    (h53 : Lemma53c) (hBtail : Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (hROK : MlweC.RoundOK C1 (MlweC.kappa Ce P) P)
    (hR : 0 < R)
    (hstep_eq : D.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
    (hrMin_eq : D.rMin = (P.q : ℝ))
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf0_003 : D.f0 ≤ 0.003) (hε0 : 0 < D.ε0) (hε1_bd : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_Lemma213e D.θ0 (D.Θs r S) (D.As r S))
    (hFail : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_FailLe (D.M r S) (fun a => Q.law (D.UOf r S a)) (U11M7.groupG X R) (D.sOf r) D.d0 D.I)
    (hR2 : I_R2 (decoderRoundSys D) D.ε0)
    {r0 ε1 : ℝ} (S0 : U11M3.Sampler X)
    (hr0 : 0 < r0) (hε1_nn : 0 ≤ ε1)
    (hε0_def : D.ε0 = ε1 / (4 * (U11N9.roundCount
      (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ)))
    (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) D.hi D.N) :
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    ∃ l : ℕ, 1 ≤ l ∧
      ct ^ (l - 1) * max r0 (P.q : ℝ) ≤ (P.q : ℝ) ∧
      (∀ j : ℕ, j < l - 1 → (P.q : ℝ) < ct ^ j * max r0 (P.q : ℝ)) ∧
      (U11N9.clampStep (P.q : ℝ) ct)^[l - 1] (max r0 (P.q : ℝ)) = (P.q : ℝ) ∧
      1 - ((l : ℝ) + 2) * D.ε0 ≤
        U11N9.Reach (decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 ∧
      1 - ε1 ≤
        U11N9.Reach (decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 := by
  have hq : 0 < P.q := by have := hc.2.2.2.2.2.1; omega
  have hf1 : D.f0 ≤ 1 / 4 := by linarith
  have hεlt : D.ε0 < 1 := by linarith
  have halg := prop22_alg D HSmooth hq hθ0 hd0 hB hf0 hf1 hε0 hε1_bd hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e hFail hR2
  have hR1 : U11N9.I_R1 (decoderRoundSys D)
      (fun u => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ)))
      (P.q : ℝ) D.hi D.N D.ε0 := by
    have := halg.1
    rwa [hstep_eq, hrMin_eq] at this
  have hC197 : U11N9.I_C197 (decoderRoundSys D) D.ε0 :=
    adapt_C197_decoderRoundSys h53 hBtail D hR hdim.1 hf0_003 hε0 hεlt
  exact U11N9.iterate_budget_success hC1 hCe hc hROK (decoderRoundSys D) S0 hr0 hε1_nn hε0_def
    hS0 hR1 halg.2.1 hC197

/-! ## (3) Reduction-world Theorem 5(a) and Corollary 6 (`RW.thm5a`, `RW.cor6`) -/

namespace RW

/-- Theorem 5(a) in the reduction world `U11N9.RedRW C1 Ce`. -/
theorem thm5a {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (U11N9.RedRW C1 Ce) :=
  U11N9.thm5a_RW hC1 hCe

/-- Corollary 6 in the reduction world, obtained from `RW.thm5a` and `MlweC.cor6_of_core` under
the spherical-to-box rescaling map `MlweC.SphereRescale (U11N9.RedRW C1 Ce) RedS`. -/
theorem cor6 {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    {RedS : ℕ → MlweC.Par → ℝ → Prop}
    (hS : MlweC.SphereRescale (U11N9.RedRW C1 Ce) RedS) :
    MlweC.Cor6Stmt RedS :=
  MlweC.cor6_of_core (U11N9.monoRed_RW C1 Ce) (thm5a hC1 hCe) hS

end RW

/-! ## (4) Slot model assembly (`slotModel_of_exp`, `slotModel_prop209b`) -/

/-- Slot model assembled from a slot experiment `E : U11M6.Exp n N`, discharging `I_DerivF`,
`I_EGE`, and `I_KG`. -/
def slotModel_of_exp {n N : ℕ} (E : U11M6.Exp n N)
    (hnoise : ∀ r : U11G.RN N,
      U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    (hip_e : ∀ w : U11G.VS n,
      inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0)) :
    U11G.SlotModel n N :=
  slotModel_of_experiment E hnoise hip_e

/-- `Prop209b` for the assembled slot model via `U11AD.prop209b_of_h2`. -/
theorem slotModel_prop209b {n N : ℕ}
    (hLI : LinearImagesSub (U11G.VS n) (U11G.ES n N))
    (hC : Cor54a (U11G.ES n N))
    (hL : Lemma205 (U11G.ES n N))
    (E : U11M6.Exp n N)
    (hnoise : ∀ r : U11G.RN N,
      U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e)))
    (hip_e : ∀ w : U11G.VS n,
      inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0))
    (seg : ℝ → U11H2.Triple (U11G.VS n) (U11G.ES n N))
    {ε σ₀ : ℝ} {m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : U11H2.epsP ε n ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ U11G.hh N → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ U11G.hh N → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ U11G.hh N → (seg μ).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ (U11G.VS n)) (hX'X : ∀ μ, 0 ≤ μ → μ ≤ U11G.hh N → X' ≤ (seg μ).X)
    (hrk : U11H2.rk X' ≤ n) (hsm : U11H2.SmoothAt ε (σ₀ / 2) X')
    (hM : U11AD.SegMatch (slotModel_of_exp E hnoise hip_e) seg X') :
    (slotModel_of_exp E hnoise hip_e).Prop209b (m' : ℝ) (U11H2.epsP ε n) :=
  prop209b_of_slotModel hLI hC hL E hnoise hip_e seg hε0 hε1 hε' hσ₀ hm hwidth hcbar
    X' hX'X hrk hsm hM

end U11N12

end
