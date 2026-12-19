import Mathlib
import U11N13_Main
import U11N14_Fields
import U11N14_NonVac

/-!
# Fully closed decoder-branch reduction and Theorem 5(a)

Replaces the four remaining decoder-model interface fields of `U11N13.ClosedInst` (`hF23b`,
`hBab`, `hMoM`, `hL213e`) by structural hypotheses discharged via `hF23b_of`, `hBab_of`,
`hMoM_of`, and `hL213e_of`:

* `ClosedInst'`         decoder-branch reduction instance with structural hypotheses in place of
                        `I_Fact23b`, `I_Babai`, `I_MoMFail`, and `I_Lemma213e`;
* `ClosedInst'.toClosedInst`  builds `U11N13.ClosedInst` from `ClosedInst'`;
* `prop22_alg_closed'`  one-round reduction theorem (clauses R1, R2, R3) from the structural
                        hypotheses;
* `thm5a_closed'`       Theorem 5(a) for `RedClosed' C1 Ce`, obtained from `U11N13.thm5a_closed`.

## Assuming

Classical and source statements entering as explicit named hypotheses:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `U11N12.Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `U11N12.Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound);
* `U11N12.Fact23cFinite` (Fact 2.3(c) discrete Gaussian exponential moment bound, inside
  `SlotConcLink`).
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N14

/-! ## (1) One-round theorem from structural hypotheses (`prop22_alg_closed'`) -/

/-- One-round reduction theorem (clauses R1, R2, R3) for `U11N12.decoderRoundSys D`, replacing the
four decoder-model fields `I_Fact23b`, `I_Babai`, `I_MoMFail`, `I_Lemma213e` of
`U11N13.prop22_alg_closed` by `hF23b_of`, `hBab_of`, `hMoM_of`, and `hL213e_of`. -/
theorem prop22_alg_closed' {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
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
    (hq0_ge : D.f0 / 10 ≤ D.q0)
    (hdim : U11N12.H221 P.n D.N D.f0)
    (hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r)
    (hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.rMin ≤ r →
      ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r))
    (hSlotConc : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      Nonempty (SlotConcLink (D.M r S) D.f0 D.d0))
    (hRoundLinkNP : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      ∃ L : RoundLinkNP (d := d_lat) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I,
        ∃ m0 : ℝ, 0 < m0 ∧
          (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ L.b j‖) ∧
          Real.sqrt (S_cnt : ℝ) / m0 ≤ D.B)
    (hMoMLink : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      Nonempty (MoMLink (D.M r S) D.θ0 D.d0
        (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ))) (D.Θs r S) (D.As r S) D.I))
    (hnearP : D.nearP = U11N13.segNearP D NM)
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'pos : 0 < ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, U11Q.tn u ≤ 1 →
      D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (hc_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε')
    (hsm_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth)
    (hspan_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤)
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
  U11N13.prop22_alg_closed D NM HSmooth hq hR hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2
    (fun r hr S hS => hF23b_of D r S hf0 (by linarith) hd0 hq0_ge (hSlotConc r hr S hS))
    (fun r hr S hS => by
      obtain ⟨L, m0, hm0, hgs, hB_gs⟩ := hRoundLinkNP r hr S hS
      exact hBab_of D r S hR L hm0 hgs hB_gs)
    (fun r hr S hS => hMoM_of D r S hf0 hf1 hε0 hε1 hN1 (hMoMLink r hr S hS))
    (fun r hr hsm S hS =>
      hL213e_of (C := C_near) (m' := m') (ε' := ε') D NM r S hn_slot h2N_slot hN_slot
        (by linarith) hm' hε'pos (hϖ r S) (hε' r S) (hmatch r S) (hb r S)
        (hc_seg r hr hsm S hS) (hsm_seg r hr hsm S hS) (hspan_seg r hr hsm S hS) (hgap r S))
    (fun r hr S hS => by
      obtain ⟨L, _⟩ := hRoundLinkNP r hr S hS
      exact ⟨L.toRoundLink⟩)
    hnearP hn_slot hN_slot h2N_slot
    (fun r S i j u _ hu => hϖ r S i j u hu)
    hm' hε'pos.le hC_near
    (fun r S i j u _ hu => hε' r S i j u hu)
    (fun r S i j u _ hu => hmatch r S i j u hu)
    hσ0 hσ
    (fun r S i j u _ hu => hgap r S i j u hu)
    (fun r S i j u _ hu => hb r S i j u hu)
    ha hc hbG hmom

/-! ## (2) Structurally closed reduction instance `ClosedInst'` and `thm5a_closed'` -/

/-- Decoder-branch reduction instance at conductor `c`, parameters `P`, and constants `C1, Ce`,
obtained from `U11N13.ClosedInst` by removing the four interface fields `hF23b`, `hBab`, `hMoM`,
and `hL213e` and replacing them with the structural witnesses `SlotConcLink`, `RoundLinkNP` with
orthogonalized basis lower bound, `MoMLink`, and smoothness on the slot models `NM`. -/
structure ClosedInst' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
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
  hq0_ge : D.f0 / 10 ≤ D.q0
  hdim : U11N12.H221 P.n D.N D.f0
  hf0N : 3 * D.f0 * Real.sqrt (D.N : ℝ) ≤ 1 / 32
  hspos : ∀ r, D.rMin ≤ r → 0 < D.sOf r
  hlo : ∀ r, D.rMin ≤ r → 1 / D.sOf r ≤ (P.q : ℝ) * (D.step r / (P.q : ℝ))
  hDiscr_step : ∀ r, D.rMin ≤ r →
    ∀ σ, D.step r / (P.q : ℝ) ≤ σ → σ ≤ D.hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, D.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.sOf r)
  hSlotConc : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    Nonempty (SlotConcLink (D.M r S) D.f0 D.d0)
  hRoundLinkNP : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    ∃ L : RoundLinkNP (d := d_lat) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I,
      ∃ m0 : ℝ, 0 < m0 ∧
        (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ L.b j‖) ∧
        Real.sqrt (S_cnt : ℝ) / m0 ≤ D.B
  hMoMLink : ∀ r, D.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    Nonempty (MoMLink (D.M r S) D.θ0 D.d0
      (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ))) (D.Θs r S) (D.As r S) D.I)
  hnearP : D.nearP = U11N13.segNearP D NM
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hϖ : ∀ r S i j u, U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ
  hm' : 0 < m'
  hε'pos : 0 < ε'
  hC_near : 100000 ≤ C_near
  hε' : ∀ r S i j u, U11Q.tn u ≤ 1 →
    ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot)
  hmatch : ∀ r S i j u, U11Q.tn u ≤ 1 →
    D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
    (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j
  hσ0 : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0
  hσ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus
  hgap : ∀ r S i j u, U11Q.tn u ≤ 1 →
    (NM r S i j u).ϖ ≤
      |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|
  hb : ∀ r S i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε'
  hc_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε'
  hsm_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth
  hspan_seg : ∀ r, D.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.hi D.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤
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

/-- Builds a `U11N13.ClosedInst` from a `ClosedInst'` by discharging `hF23b`, `hBab`, `hMoM`,
`hL213e`, and `hRoundLink` via `hF23b_of`, `hBab_of`, `hMoM_of`, `hL213e_of`, and
`RoundLinkNP.toRoundLink`. -/
def ClosedInst'.toClosedInst {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedInst' C1 Ce c P) : U11N13.ClosedInst C1 Ce c P :=
  letI := i.hN
  letI := i.hS_cnt
  { hN := i.hN
    X := i.X
    R := i.R
    hR := i.hR
    Q := i.Q
    S_cnt := i.S_cnt
    hS_cnt := i.hS_cnt
    n_slot := i.n_slot
    N_slot := i.N_slot
    d_lat := i.d_lat
    D := i.D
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
    hF23b := fun r hr S hS =>
      hF23b_of i.D r S i.hf0 (by linarith [i.hf0_003]) i.hd0 i.hq0_ge (i.hSlotConc r hr S hS)
    hBab := fun r hr S hS => by
      obtain ⟨L, m0, hm0, hgs, hB_gs⟩ := i.hRoundLinkNP r hr S hS
      exact hBab_of i.D r S i.hR L hm0 hgs hB_gs
    hMoM := fun r hr S hS =>
      hMoM_of i.D r S i.hf0 (by linarith [i.hf0_003]) i.hε0 i.hε1_bd i.hN1
        (i.hMoMLink r hr S hS)
    hL213e := fun r hr hsm S hS =>
      hL213e_of (C := i.C_near) (m' := i.m') (ε' := i.ε') i.D i.NM r S i.hn_slot i.h2N_slot
        i.hN_slot (by linarith [i.hC_near]) i.hm' i.hε'pos (i.hϖ r S) (i.hε' r S) (i.hmatch r S)
        (i.hb r S) (i.hc_seg r hr hsm S hS) (i.hsm_seg r hr hsm S hS) (i.hspan_seg r hr hsm S hS)
        (i.hgap r S)
    hRoundLink := fun r hr S hS => by
      obtain ⟨L, _⟩ := i.hRoundLinkNP r hr S hS
      exact ⟨L.toRoundLink⟩
    hnearP := i.hnearP
    hn_slot := i.hn_slot
    hN_slot := i.hN_slot
    h2N_slot := i.h2N_slot
    hϖ := fun r S i' j u _ hu => i.hϖ r S i' j u hu
    hm' := i.hm'
    hε'0 := i.hε'pos.le
    hC_near := i.hC_near
    hε' := fun r S i' j u _ hu => i.hε' r S i' j u hu
    hmatch := fun r S i' j u _ hu => i.hmatch r S i' j u hu
    hσ0 := i.hσ0
    hσ := i.hσ
    hgap := fun r S i' j u _ hu => i.hgap r S i' j u hu
    hb := fun r S i' j u _ hu => i.hb r S i' j u hu
    ha := i.ha
    hc := i.hc
    hbG := i.hbG
    hmom := i.hmom }

/-- Reduction predicate for structurally closed decoder-branch instances `ClosedInst' C1 Ce`:
for every instance `i`, the `(l - 1)`-step recursion `Reach` on `U11N12.decoderRoundSys i.D`
achieves success probability at least `1 - i.ε1`, and the final output factor is at most `F`. -/
def RedClosed' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F : ℝ) : Prop :=
  ∀ i : ClosedInst' C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys i.D) (U11N9.clampStep (P.q : ℝ) ct) (l - 1)
        (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F

/-- Theorem 5(a) for structurally closed decoder-branch instances `RedClosed' C1 Ce`, obtained
from `U11N13.thm5a_closed` via `ClosedInst'.toClosedInst`. -/
theorem thm5a_closed' (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedClosed' C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N13.thm5a_closed h53 hBtail hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound i => hRed c P hc hbound i.toClosedInst⟩

end U11N14

end
