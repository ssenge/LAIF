import Mathlib
import U11N13_Main
import U11N15_Concrete
import U11N15_NonVac

/-!
# Concrete closed one-round reduction, iteration, and Theorem 5(a)

Closes the remaining `hRoundLink` field of `U11N13.ClosedInst` by instantiating
`U11N12.DecoderRoundData` via `decoderRoundData_concrete` (`D.M = concreteM`,
`D.UOf = concreteUOf`) and `U11N13.withNearP`, discharging `U11N13.I_RoundDataLink` from
`hRoundLink_of_concrete` under the single classical realization hypothesis `Lemma194Alg`
([1, Lemma 19.4]):

* `prop22_alg_concrete`   one-round reduction theorem (clauses R1, R2, R3) without `hRoundLink`;
* `iterate_alg_concrete`  full `l`-round iteration bound without `hRoundLink`;
* `ConcreteClosedInst`    closed decoder-branch instance without `hRoundLink` or `hnearP`;
* `thm5a_concrete`        Theorem 5(a) for `ConcreteClosedInst`.

## Assuming

Classical and source statements entering as explicit named hypotheses:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `Lemma194Alg` ([1, Lemma 19.4], explicit classical coset-decoder circuits are algorithm output
  laws in `Q.IsAlg`);
* `U11N12.Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `U11N12.Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound).
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N15

/-! ## (1) Concrete one-round theorem `prop22_alg_concrete` -/

/-- Closed one-round reduction theorem (clauses R1, R2, R3) for the concrete decoder-round data
`U11N13.withNearP (decoderRoundData_concrete F) NM`, discharging `I_RoundDataLink` via
`hRoundLink_of_concrete_withNearP` under `F.hAlg` ([1, Lemma 19.4]). -/
theorem prop22_alg_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (HSmooth : ℝ → Prop)
    {m' ε' C_near ρ σmin : ℝ}
    (hq : 0 < P.q)
    (hθ0 : 0 < F.θ0) (hd0 : 0 < F.d0) (hB : 0 < F.B)
    (hf0 : 0 < F.f0) (hf1 : F.f0 ≤ 1 / 4) (hε0 : 0 < F.ε0) (hε1 : F.ε0 ≤ 1 / 4)
    (hIB : 2.1 * F.B * F.d0 ≤ 4 ^ F.I)
    (hN1 : 2 * Real.log (5 / F.ε0) / F.f0 ≤ (F.N1 : ℝ))
    (hq0 : F.q0 ≤ F.f0 / 2)
    (hdim : U11N12.H221 P.n F.N F.f0)
    (hf0N : 3 * F.f0 * Real.sqrt (F.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r)
    (hlo : ∀ r, F.rMin ≤ r → 1 / F.sOf r ≤ (P.q : ℝ) * (F.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, F.rMin ≤ r →
      ∀ σ, F.step r / (P.q : ℝ) ≤ σ → σ ≤ F.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, F.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / F.sOf r))
    (hF23b : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Fact23b (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.d0 F.q0)
    (hBab : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Babai (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.B)
    (hMoM : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_MoMFail (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I)
        F.θ0 F.d0 (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ)))
        (F.Θs r S) (F.As r S) F.I)
    (hL213e : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Lemma213e F.θ0 (F.Θs r S) (F.As r S))
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'0 : 0 ≤ ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (ha : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).Gm (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hc : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        m' ε' (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hbG : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm)
    (hmom : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good F.ε0) :
    let D := U11N13.withNearP (decoderRoundData_concrete F) NM
    U11N12.I_R1 (U11N12.decoderRoundSys D) F.step F.rMin F.hi F.N F.ε0 ∧
    U11N12.I_R2 (U11N12.decoderRoundSys D) F.ε0 ∧
    U11N12.I_R3 (U11N12.decoderRoundSys D) HSmooth F.rMin F.hi F.N F.ε0 :=
  U11N13.prop22_alg_closed (d_lat := d_lat)
    (U11N13.withNearP (decoderRoundData_concrete F) NM) NM HSmooth
    hq F.hR hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e
    (hRoundLink_of_concrete_withNearP F NM hspos)
    (U11N13.withNearP_eq (decoderRoundData_concrete F) NM)
    hn_slot hN_slot h2N_slot hϖ hm' hε'0 hC_near hε' hmatch
    hσ0 hσ hgap hb ha hc hbG hmom

/-! ## (2) Concrete multi-round iteration `iterate_alg_concrete` -/

/-- Closed `l`-round iteration bound for `U11N13.withNearP (decoderRoundData_concrete F) NM`,
with `hRoundLink` discharged by `hRoundLink_of_concrete_withNearP`. -/
theorem iterate_alg_concrete {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (HSmooth : ℝ → Prop)
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce m' ε' C_near ρ σmin : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (hROK : MlweC.RoundOK C1 (MlweC.kappa Ce P) P)
    (hstep_eq : F.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
    (hrMin_eq : F.rMin = (P.q : ℝ))
    (hθ0 : 0 < F.θ0) (hd0 : 0 < F.d0) (hB : 0 < F.B)
    (hf0 : 0 < F.f0) (hf0_003 : F.f0 ≤ 0.003) (hε0 : 0 < F.ε0) (hε1_bd : F.ε0 ≤ 1 / 4)
    (hIB : 2.1 * F.B * F.d0 ≤ 4 ^ F.I)
    (hN1 : 2 * Real.log (5 / F.ε0) / F.f0 ≤ (F.N1 : ℝ))
    (hq0 : F.q0 ≤ F.f0 / 2)
    (hdim : U11N12.H221 P.n F.N F.f0)
    (hf0N : 3 * F.f0 * Real.sqrt (F.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r)
    (hlo : ∀ r, F.rMin ≤ r → 1 / F.sOf r ≤ (P.q : ℝ) * (F.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, F.rMin ≤ r →
      ∀ σ, F.step r / (P.q : ℝ) ≤ σ → σ ≤ F.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, F.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / F.sOf r))
    (hF23b : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Fact23b (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.d0 F.q0)
    (hBab : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Babai (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.B)
    (hMoM : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_MoMFail (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I)
        F.θ0 F.d0 (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ)))
        (F.Θs r S) (F.As r S) F.I)
    (hL213e : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      U11N12.I_Lemma213e F.θ0 (F.Θs r S) (F.As r S))
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'0 : 0 ≤ ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (ha : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).Gm (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hc_near : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        m' ε' (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hbG : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm)
    (hmom : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good F.ε0)
    {r0 ε1 : ℝ} (S0 : U11M3.Sampler X)
    (hr0 : 0 < r0) (hε1_nn : 0 ≤ ε1)
    (hε0_def : F.ε0 = ε1 / (4 * (U11N9.roundCount
      (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ)))
    (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) F.hi F.N) :
    let D := U11N13.withNearP (decoderRoundData_concrete F) NM
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    ∃ l : ℕ, 1 ≤ l ∧
      ct ^ (l - 1) * max r0 (P.q : ℝ) ≤ (P.q : ℝ) ∧
      (∀ j : ℕ, j < l - 1 → (P.q : ℝ) < ct ^ j * max r0 (P.q : ℝ)) ∧
      (U11N9.clampStep (P.q : ℝ) ct)^[l - 1] (max r0 (P.q : ℝ)) = (P.q : ℝ) ∧
      1 - ((l : ℝ) + 2) * F.ε0 ≤
        U11N9.Reach (U11N12.decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 ∧
      1 - ε1 ≤
        U11N9.Reach (U11N12.decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 :=
  U11N13.iterate_alg_closed (d_lat := d_lat)
    (U11N13.withNearP (decoderRoundData_concrete F) NM) NM HSmooth
    h53 hBtail hC1 hCe hc hROK F.hR hstep_eq hrMin_eq
    hθ0 hd0 hB hf0 hf0_003 hε0 hε1_bd hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e
    (hRoundLink_of_concrete_withNearP F NM hspos)
    (U11N13.withNearP_eq (decoderRoundData_concrete F) NM)
    hn_slot hN_slot h2N_slot hϖ hm' hε'0 hC_near hε' hmatch
    hσ0 hσ hgap hb ha hc_near hbG hmom S0 hr0 hε1_nn hε0_def hS0

/-! ## (3) Concrete closed reduction-world Theorem 5(a) (`thm5a_concrete`) -/

/-- Closed decoder-branch reduction instance whose round decoder models and realized quantum
decoders are constructed concretely from `ConcreteRoundFamily` (`concreteM`, `concreteUOf`, and
`Lemma194Alg`) and whose `nearP` is equipped with `U11N13.withNearP`. Neither `hRoundLink` nor
`hnearP` appears as a hypothesis. -/
structure ConcreteClosedInst (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
  [hN : NeZero P.N]
  X : U11M3.ModLat P
  R : ℕ
  Q : U11M7.QInterface X R
  S_cnt : ℕ
  [hS_cnt : NeZero S_cnt]
  n_slot : ℕ
  N_slot : ℕ
  d_lat : ℕ
  F : ConcreteRoundFamily P X R Q S_cnt n_slot d_lat
  NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot
  HSmooth : ℝ → Prop
  S0 : U11M3.Sampler X
  r0 : ℝ
  ε1 : ℝ
  m' : ℝ
  ε' : ℝ
  C_near : ℝ
  ρ : ℝ
  σmin : ℝ
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hε0_def : F.ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ))
  hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) F.hi F.N
  hstep_eq : F.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))
  hrMin_eq : F.rMin = (P.q : ℝ)
  hθ0 : 0 < F.θ0
  hd0 : 0 < F.d0
  hB : 0 < F.B
  hf0 : 0 < F.f0
  hf0_003 : F.f0 ≤ 0.003
  hε0 : 0 < F.ε0
  hε1_bd : F.ε0 ≤ 1 / 4
  hIB : 2.1 * F.B * F.d0 ≤ 4 ^ F.I
  hN1 : 2 * Real.log (5 / F.ε0) / F.f0 ≤ (F.N1 : ℝ)
  hq0 : F.q0 ≤ F.f0 / 2
  hdim : U11N12.H221 P.n F.N F.f0
  hf0N : 3 * F.f0 * Real.sqrt (F.N : ℝ) ≤ 1 / 32
  hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r
  hlo : ∀ r, F.rMin ≤ r → 1 / F.sOf r ≤ (P.q : ℝ) * (F.step r / (P.q : ℝ))
  hDiscr_step : ∀ r, F.rMin ≤ r →
    ∀ σ, F.step r / (P.q : ℝ) ≤ σ → σ ≤ F.hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, F.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / F.sOf r)
  hF23b : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    U11N12.I_Fact23b (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.d0 F.q0
  hBab : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    U11N12.I_Babai (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I) F.B
  hMoM : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    U11N12.I_MoMFail (concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I)
      F.θ0 F.d0 (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ)))
      (F.Θs r S) (F.As r S) F.I
  hL213e : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    U11N12.I_Lemma213e F.θ0 (F.Θs r S) (F.As r S)
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hϖ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ
  hm' : 0 < m'
  hε'0 : 0 ≤ ε'
  hC_near : 100000 ≤ C_near
  hε' : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot)
  hmatch : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
    (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j
  hσ0 : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0
  hσ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus
  hgap : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    (NM r S i j u).ϖ ≤
      |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|
  hb : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε'
  ha : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      (NM r S i j u).Gm (NM r S i j u).lnFend
      (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b))
  hc : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      m' ε' (NM r S i j u).lnFend
      (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b))
  hbG : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm
  hmom : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good F.ε0

/-- The concrete `U11N12.DecoderRoundData` associated to a `ConcreteClosedInst`. -/
def ConcreteClosedInst.toDecoderRoundData {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ConcreteClosedInst C1 Ce c P) :
    letI := i.hN
    letI := i.hS_cnt
    U11N12.DecoderRoundData P i.X i.R i.Q i.S_cnt (U11G.VS i.n_slot) :=
  letI := i.hN
  letI := i.hS_cnt
  U11N13.withNearP (decoderRoundData_concrete i.F) i.NM

/-- Embedding of `ConcreteClosedInst` into `U11N13.ClosedInst`, discharging `hRoundLink` via
`hRoundLink_of_concrete_withNearP` and `hnearP` via `U11N13.withNearP_eq`. -/
def ConcreteClosedInst.toClosedInst {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ConcreteClosedInst C1 Ce c P) : U11N13.ClosedInst C1 Ce c P :=
  letI := i.hN
  letI := i.hS_cnt
  { hN := i.hN
    X := i.X
    R := i.R
    hR := i.F.hR
    Q := i.Q
    S_cnt := i.S_cnt
    hS_cnt := i.hS_cnt
    n_slot := i.n_slot
    N_slot := i.N_slot
    d_lat := i.d_lat
    D := i.toDecoderRoundData
    NM := i.NM
    HSmooth := i.HSmooth
    S0 := i.S0
    r0 := i.r0
    ε1 := i.ε1
    m' := i.m'
    ε' := i.ε'
    C_near := i.C_near
    ρ := i.ρ
    σmin := i.σmin
    hr0 := i.hr0
    hε1 := i.hε1
    hε0_def := i.hε0_def
    hS0 := i.hS0
    hstep_eq := i.hstep_eq
    hrMin_eq := i.hrMin_eq
    hθ0 := i.hθ0
    hd0 := i.hd0
    hB := i.hB
    hf0 := i.hf0
    hf0_003 := i.hf0_003
    hε0 := i.hε0
    hε1_bd := i.hε1_bd
    hIB := i.hIB
    hN1 := i.hN1
    hq0 := i.hq0
    hdim := i.hdim
    hf0N := i.hf0N
    hspos := i.hspos
    hlo := i.hlo
    hDiscr_step := i.hDiscr_step
    hDiscr_sqrt2 := i.hDiscr_sqrt2
    hF23b := i.hF23b
    hBab := i.hBab
    hMoM := i.hMoM
    hL213e := i.hL213e
    hRoundLink := hRoundLink_of_concrete_withNearP i.F i.NM i.hspos
    hnearP := U11N13.withNearP_eq (decoderRoundData_concrete i.F) i.NM
    hn_slot := i.hn_slot
    hN_slot := i.hN_slot
    h2N_slot := i.h2N_slot
    hϖ := i.hϖ
    hm' := i.hm'
    hε'0 := i.hε'0
    hC_near := i.hC_near
    hε' := i.hε'
    hmatch := i.hmatch
    hσ0 := i.hσ0
    hσ := i.hσ
    hgap := i.hgap
    hb := i.hb
    ha := i.ha
    hc := i.hc
    hbG := i.hbG
    hmom := i.hmom }

/-- Reduction predicate for concrete closed instances `ConcreteClosedInst C1 Ce`. -/
def RedConcrete (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F_out : ℝ) : Prop :=
  ∀ i : ConcreteClosedInst C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys i.toDecoderRoundData)
        (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F_out

/-- Theorem 5(a) for concrete closed instances `RedConcrete C1 Ce`, discharging `hRoundLink`
via `hRoundLink_of_concrete_withNearP` and invoking `U11N13.thm5a_closed`. -/
theorem thm5a_concrete (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedConcrete C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N13.thm5a_closed h53 hBtail hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound i => hRed c P hc hbound i.toClosedInst⟩

end U11N15

end
