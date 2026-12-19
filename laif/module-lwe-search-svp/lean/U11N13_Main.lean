import Mathlib
import U11N12_Main
import U11N13_FailLe
import U11N13_NearR2
import U11N13_NonVac

/-!
# Closed one-round reduction, iteration, and Theorem 5(a)

Replaces the two open interface arguments of `U11N12_Main` (`I_FailLe` and `I_R2`) by
`failLe_of_roundData` (from `U11N7.RoundData` and `U11N7.RoundData.fail_le`) and
`R2_of_nearProb` (from `U11N4.NearOrthModel.nearProb_ge` with `segNearP`):

* `prop22_alg_closed`   one-round reduction theorem (clauses R1, R2, R3);
* `iterate_alg_closed`  full `l`-round iteration bound via `U11N9.iterate_budget_success`;
* `thm5a_closed`        Theorem 5(a) for closed decoder-round instances `ClosedInst`.

## Assuming

Classical and source statements entering as explicit named hypotheses (as in `U11N12_Main`):

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `U11N12.Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `U11N12.Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound).

Model-linking hypotheses replacing `I_FailLe` and `I_R2`:

* `hR : 0 < R` and `I_RoundDataLink` linking each round's `(D.M r S, D.UOf r S)` to
  `U11N7.RoundData` on `G = R⁻¹ X*`;
* `D.nearP = segNearP D NM`, the slot-segment matching equations `hmatch`, and the hypotheses of
  `U11N4.NearOrthModel.nearProb_ge` for the Algorithm 21.11 family `NM`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N13

/-! ## (1) Closed one-round theorem `prop22_alg_closed` -/

/-- Closed one-round reduction theorem (clauses R1, R2, R3) for `U11N12.decoderRoundSys D`, with
`I_FailLe` proved via `failLe_of_roundData` (`U11N7.RoundData.fail_le`) and `I_R2` proved via
`R2_of_nearProb` (`U11N4.NearOrthModel.nearProb_ge`).

Additional hypotheses replacing `I_FailLe` and `I_R2`:
* `hR : 0 < R` and `hRoundLink` (`I_RoundDataLink` for each accurate round `(r, S)`);
* `hnearP : D.nearP = segNearP D NM`, `hmatch`, and the hypotheses of
  `U11N4.NearOrthModel.nearProb_ge` for the family `NM`. -/
theorem prop22_alg_closed {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (HSmooth : ℝ → Prop)
    {m' ε' C_near ρ σmin : ℝ}
    (hq : 0 < P.q) (hR : 0 < R)
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1 / 4) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : U11N12.H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Lemma213e D.θ0 (D.Θs r S) (D.As r S))
    (hRoundLink : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_RoundDataLink (d := d_lat) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I)
    (hnearP : D.nearP = segNearP D NM)
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'0 : 0 ≤ ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (ha : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).Gm (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hc : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        m' ε' (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hbG : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm)
    (hmom : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good D.ε0) :
    U11N12.I_R1 (U11N12.decoderRoundSys D) D.step D.rMin D.hi D.N D.ε0 ∧
    U11N12.I_R2 (U11N12.decoderRoundSys D) D.ε0 ∧
    U11N12.I_R3 (U11N12.decoderRoundSys D) HSmooth D.rMin D.hi D.N D.ε0 :=
  U11N12.prop22_alg D HSmooth hq hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e
    (fun r hr S hS => failLe_of_roundData (d := d_lat) D r S hR (hRoundLink r hr S hS))
    (R2_of_nearProb D NM hd0 hε0.le hnearP hn_slot hN_slot h2N_slot hϖ hm' hε'0 hC_near hε'
      hmatch hσ0 hσ hgap hb ha hc hbG hmom)

/-! ## (2) Closed multi-round iteration `iterate_alg_closed` -/

/-- Closed `l`-round iteration bound for `U11N12.decoderRoundSys D`, obtained from
`U11N12.iterate_alg` with `I_FailLe` proved via `failLe_of_roundData` and `I_R2` proved via
`R2_of_nearProb`.

Additional hypotheses replacing `I_FailLe` and `I_R2`:
* `hRoundLink` (`I_RoundDataLink` for each accurate round `(r, S)`);
* `hnearP : D.nearP = segNearP D NM`, `hmatch`, and the hypotheses of
  `U11N4.NearOrthModel.nearProb_ge` for the family `NM`. -/
theorem iterate_alg_closed {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (HSmooth : ℝ → Prop)
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce m' ε' C_near ρ σmin : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (hROK : MlweC.RoundOK C1 (MlweC.kappa Ce P) P)
    (hR : 0 < R)
    (hstep_eq : D.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
    (hrMin_eq : D.rMin = (P.q : ℝ))
    (hθ0 : 0 < D.θ0) (hd0 : 0 < D.d0) (hB : 0 < D.B)
    (hf0 : 0 < D.f0) (hf0_003 : D.f0 ≤ 0.003) (hε0 : 0 < D.ε0) (hε1_bd : D.ε0 ≤ 1 / 4)
    (hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hq0 : D.q0 ≤ D.f0 / 2)
    (hdim : U11N12.H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Fact23b (D.M r S) D.d0 D.q0)
    (hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Babai (D.M r S) D.B)
    (hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
        (D.Θs r S) (D.As r S) D.I)
    (hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      U11N12.I_Lemma213e D.θ0 (D.Θs r S) (D.As r S))
    (hRoundLink : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      I_RoundDataLink (d := d_lat) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I)
    (hnearP : D.nearP = segNearP D NM)
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'0 : 0 ≤ ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (ha : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).Gm (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hc_near : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        m' ε' (NM r S i j u).lnFend
        (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b)))
    (hbG : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
        (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm)
    (hmom : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good D.ε0)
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
        U11N9.Reach (U11N12.decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 ∧
      1 - ε1 ≤
        U11N9.Reach (U11N12.decoderRoundSys D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
          (max r0 (P.q : ℝ)) S0 :=
  U11N12.iterate_alg D HSmooth h53 hBtail hC1 hCe hc hROK hR hstep_eq hrMin_eq
    hθ0 hd0 hB hf0 hf0_003 hε0 hε1_bd hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hF23b hBab hMoM hL213e
    (fun r hr S hS => failLe_of_roundData (d := d_lat) D r S hR (hRoundLink r hr S hS))
    (R2_of_nearProb D NM hd0 hε0.le hnearP hn_slot hN_slot h2N_slot hϖ hm' hε'0 hC_near hε'
      hmatch hσ0 hσ hgap hb ha hc_near hbG hmom)
    S0 hr0 hε1_nn hε0_def hS0

/-! ## (3) Closed reduction-world Theorem 5(a) (`thm5a_closed`) -/

/-- Closed decoder-branch reduction instance at conductor `c`, parameters `P`, and constants
`C1, Ce`: fixes the round system to `U11N12.decoderRoundSys D`, replaces `I_FailLe` by
`I_RoundDataLink` (`U11N7.RoundData`), and replaces `I_R2` by `segNearP` and the hypotheses of
`U11N4.NearOrthModel.nearProb_ge`. -/
structure ClosedInst (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
  [hN : NeZero P.N]
  X : U11M3.ModLat P
  R : ℕ
  hR : 0 < R
  Q : U11M7.QInterface X R
  S_cnt : ℕ
  [hS_cnt : NeZero S_cnt]
  n_slot : ℕ
  N_slot : ℕ
  d_lat : ℕ
  D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot)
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
  hε0_def : D.ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ))
  hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) D.hi D.N
  hstep_eq : D.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))
  hrMin_eq : D.rMin = (P.q : ℝ)
  hθ0 : 0 < D.θ0
  hd0 : 0 < D.d0
  hB : 0 < D.B
  hf0 : 0 < D.f0
  hf0_003 : D.f0 ≤ 0.003
  hε0 : 0 < D.ε0
  hε1_bd : D.ε0 ≤ 1 / 4
  hIB : 2.1 * D.B * D.d0 ≤ 4 ^ D.I
  hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ)
  hq0 : D.q0 ≤ D.f0 / 2
  hdim : U11N12.H221 P.n D.N D.f0
  hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32
  hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r
  hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ))
  hDiscr_step : ∀ r, D.rMin ≤ r →
    ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r)
  hF23b : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    U11N12.I_Fact23b (D.M r S) D.d0 D.q0
  hBab : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    U11N12.I_Babai (D.M r S) D.B
  hMoM : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    U11N12.I_MoMFail (D.M r S) D.θ0 D.d0 (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ)))
      (D.Θs r S) (D.As r S) D.I
  hL213e : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    U11N12.I_Lemma213e D.θ0 (D.Θs r S) (D.As r S)
  hRoundLink : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    I_RoundDataLink (d := d_lat) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I
  hnearP : D.nearP = segNearP D NM
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hϖ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ
  hm' : 0 < m'
  hε'0 : 0 ≤ ε'
  hC_near : 100000 ≤ C_near
  hε' : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot)
  hmatch : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
    (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j
  hσ0 : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0
  hσ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus
  hgap : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    (NM r S i j u).ϖ ≤
      |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|
  hb : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε'
  ha : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209a (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      (NM r S i j u).Gm (NM r S i j u).lnFend
      (fun b => (NM r S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := N_slot) b))
  hc : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209c (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      m' ε' (NM r S i j u).lnFend
      (fun b => (NM r S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := N_slot) b))
  hbG : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    U11N4.I_Prop209b (U11N4.WidthOK ρ σmin (NM r S i j u).σ0 (NM r S i j u).σplus)
      (NM r S i j u).seg.spanX m' ε' (NM r S i j u).Gm
  hmom : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
    U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good D.ε0

/-- Reduction predicate for closed decoder-branch instances `ClosedInst C1 Ce`: for every
instance `i`, the `(l - 1)`-step recursion `Reach` on `U11N12.decoderRoundSys i.D` achieves
success probability at least `1 - i.ε1`, and the final output factor is at most `F`. -/
def RedClosed (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F : ℝ) : Prop :=
  ∀ i : ClosedInst C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys i.D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
        (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F

/-- Theorem 5(a) for closed decoder-branch instances `RedClosed C1 Ce`, proving `I_R1` and `I_R2`
via `prop22_alg_closed` (`failLe_of_roundData` and `R2_of_nearProb`), `I_C197` via
`U11N12.adapt_C197_decoderRoundSys`, and invoking `U11N12.RW.thm5a`.

Remaining classical hypotheses: `U11N12.Lemma53c` and `U11N12.Fact23bTail` (along with
`U11M7.QInterface` inside each `ClosedInst`). -/
theorem thm5a_closed (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedClosed C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N12.RW.thm5a hC1 hCe
  refine ⟨C, hCpos, fun c P hc hbound i => ?_⟩
  let := i.hN
  let := i.hS_cnt
  have hq : 0 < P.q := by have := hc.2.2.2.2.2.1; omega
  have hf1 : i.D.f0 ≤ 1 / 4 := by linarith [i.hf0_003]
  have hεlt : i.D.ε0 < 1 := by linarith [i.hε1_bd]
  have halg := prop22_alg_closed i.D i.NM i.HSmooth hq i.hR i.hθ0 i.hd0 i.hB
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

end U11N13

end
