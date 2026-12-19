import Mathlib
import U11N14_Main
import U11N15_Concrete
import U11N16_Slot
import U11N16_MoM
import U11N16_NonVac

/-!
# Concrete structurally closed decoder-branch reduction and Theorem 5(a)

Assembles the concrete round model `U11N15.decoderRoundData_concrete F` with the structural
witnesses of `U11N16_Slot` and `U11N16_MoM`:

* `prop22_alg_concrete'`: one-round reduction theorem (clauses R1, R2, R3) for
  `U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F)` with `I_Fact23b`, `I_Babai`,
  `I_MoMFail`, `I_Lemma213e`, and `I_RoundDataLink` discharged via `hF23b_concrete`,
  `hBab_concrete`, `hMoM_concrete`, `hL213e_concrete`, and `U11N15.hRoundLink_of_concrete`;
* `ConcreteClosedInst'`: concrete decoder-branch reduction instance built on
  `U11N15.ConcreteRoundFamily` without the four fields `hF23b`, `hBab`, `hMoM`, `hL213e`;
* `ConcreteClosedInst'.toClosedInst`: converts `ConcreteClosedInst'` to `U11N13.ClosedInst`
  using `Fact23cDGauss`;
* `RedConcrete'` and `thm5a_concrete'`: Theorem 5(a) for `ConcreteClosedInst'`, obtained from
  `U11N13.thm5a_closed`.

## Assuming

Classical and source statements entering as explicit named hypotheses:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `U11N15.Lemma194Alg` (Lemma 19.4 realization of `Dmodel`, inside `ConcreteRoundFamily`);
* `U11N12.Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `U11N12.Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound);
* `U11N16.Fact23cDGauss` (Fact 2.3(c) discrete Gaussian exponential moment bound on `D_{Lambda,s}`).
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace U11N16

/-! ## (1) Concrete one-round theorem (`prop22_alg_concrete'`) -/

/-- One-round reduction theorem (clauses R1, R2, R3) for
`U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F)`, discharging `I_Fact23b`,
`I_Babai`, `I_MoMFail`, `I_Lemma213e`, and `I_RoundDataLink` from `Fact23cDGauss`,
`SlotConcSpec` with tail-bucket mass bound, orthogonalized basis lower bound on
`(F.spec r S).b`, `MomSpec`, and smoothness of `NM`. -/
theorem prop22_alg_concrete' {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (hF23c : Fact23cDGauss)
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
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
    (hSlotSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∃ SS : SlotConcSpec F.hR (F.spec r S) (F.sOf r) F.f0 F.d0,
        F.f0 / 10 +
          U11N15.truncWeights (U11M7.groupG X R) (F.sOf r)
            (U11N15.keptBall X R F.hR (F.spec r S).ρ) none ≤ F.q0)
    (hgs_lb : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∃ m0 : ℝ, 0 < m0 ∧
        (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F.spec r S).b j‖) ∧
        Real.sqrt (S_cnt : ℝ) / m0 ≤ F.B)
    (hMomSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      Nonempty (MomSpec F.hR (F.spec r S) F.θ0 F.d0
        (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I))
    (hnearP : (U11N15.decoderRoundData_concrete F).nearP =
      U11N13.segNearP (U11N15.decoderRoundData_concrete F) NM)
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm' : 0 < m') (hε'pos : 0 < ε') (hC_near : 100000 ≤ C_near)
    (hε' : ∀ r S i j u, U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C_near * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ r S i j u, U11Q.tn u ≤ 1 →
      F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hσ0 : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0)
    (hσ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus)
    (hgap : ∀ r S i j u, U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|)
    (hb : ∀ r S i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (hc_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε')
    (hsm_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth)
    (hspan_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤)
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
    U11N12.I_R1 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F))
      F.step F.rMin F.hi F.N F.ε0 ∧
    U11N12.I_R2 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F)) F.ε0 ∧
    U11N12.I_R3 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F))
      HSmooth F.rMin F.hi F.N F.ε0 := by
  have hn1 : 1 ≤ P.n := by have := hdim.1; omega
  exact U11N13.prop22_alg_closed (U11N15.decoderRoundData_concrete F) NM HSmooth hq F.hR
    hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N hspos hlo hDiscr_step hDiscr_sqrt2
    (fun r hr S hS => by
      obtain ⟨SS, htail⟩ := hSlotSpec r hr S hS
      exact hF23b_concrete hF23c hn1 F.hR (F.spec r S) (hspos r hr) hf0 (by linarith) hd0 F.I SS
        htail)
    (fun r hr S hS => by
      obtain ⟨m0, hm0, hgs, hB_gs⟩ := hgs_lb r hr S hS
      exact hBab_concrete F r S (hspos r hr) hm0 hgs hB_gs)
    (fun r hr S hS => by
      obtain ⟨ms⟩ := hMomSpec r hr S hS
      exact hMoM_concrete F r S hf0 hf1 hε0 hε1 hN1 ms)
    (fun r hr hsm S hS =>
      hL213e_concrete (C := C_near) (m' := m') (ε' := ε') F NM r S hn_slot h2N_slot hN_slot
        (by linarith) hm' hε'pos (hϖ r S) (hε' r S) (hmatch r S) (hb r S)
        (hc_seg r hr hsm S hS) (hsm_seg r hr hsm S hS) (hspan_seg r hr hsm S hS) (hgap r S))
    (U11N15.hRoundLink_of_concrete F hspos)
    hnearP hn_slot hN_slot h2N_slot
    (fun r S i j u _ hu => hϖ r S i j u hu)
    hm' hε'pos.le hC_near
    (fun r S i j u _ hu => hε' r S i j u hu)
    (fun r S i j u _ hu => hmatch r S i j u hu)
    hσ0 hσ
    (fun r S i j u _ hu => hgap r S i j u hu)
    (fun r S i j u _ hu => hb r S i j u hu)
    ha hc hbG hmom

/-! ## (2) Concrete structurally closed reduction instance `ConcreteClosedInst'` and `thm5a_concrete'` -/

/-- Concrete decoder-branch reduction instance built on `U11N15.ConcreteRoundFamily`,
without the four decoder-model interface fields `hF23b`, `hBab`, `hMoM`, `hL213e` (and without
`hRoundLink`), replaced by the structural witnesses `SlotConcSpec` with tail-bucket mass bound,
orthogonalized basis lower bound on `(F.spec r S).b`, `MomSpec`, and smoothness of `NM`. -/
structure ConcreteClosedInst' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
  [hN : NeZero P.N]
  X : U11M3.ModLat P
  R : ℕ
  Q : U11M7.QInterface X R
  S_cnt : ℕ
  [hS_cnt : NeZero S_cnt]
  n_slot : ℕ
  N_slot : ℕ
  d_lat : ℕ
  F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat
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
  hSlotSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∃ SS : SlotConcSpec F.hR (F.spec r S) (F.sOf r) F.f0 F.d0,
      F.f0 / 10 +
        U11N15.truncWeights (U11M7.groupG X R) (F.sOf r)
          (U11N15.keptBall X R F.hR (F.spec r S).ρ) none ≤ F.q0
  hgs_lb : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∃ m0 : ℝ, 0 < m0 ∧
      (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F.spec r S).b j‖) ∧
      Real.sqrt (S_cnt : ℝ) / m0 ≤ F.B
  hMomSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    Nonempty (MomSpec F.hR (F.spec r S) F.θ0 F.d0
      (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I)
  hnearP : (U11N15.decoderRoundData_concrete F).nearP =
    U11N13.segNearP (U11N15.decoderRoundData_concrete F) NM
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
    F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
    (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
    U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j
  hσ0 : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → ρ ≤ (NM r S i j u).σ0
  hσ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 → σmin ≤ (NM r S i j u).σplus
  hgap : ∀ r S i j u, U11Q.tn u ≤ 1 →
    (NM r S i j u).ϖ ≤
      |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|
  hb : ∀ r S i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε'
  hc_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε'
  hsm_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth
  hspan_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤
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

/-- Builds a `U11N13.ClosedInst` from a `ConcreteClosedInst'` and `Fact23cDGauss` by discharging
`hF23b`, `hBab`, `hMoM`, `hL213e`, and `hRoundLink` via `hF23b_concrete`, `hBab_concrete`,
`hMoM_concrete`, `hL213e_concrete`, and `U11N15.hRoundLink_of_concrete`. -/
def ConcreteClosedInst'.toClosedInst {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (hF23c : Fact23cDGauss) (i : ConcreteClosedInst' C1 Ce c P) :
    U11N13.ClosedInst C1 Ce c P :=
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
    D := U11N15.decoderRoundData_concrete i.F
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
    hF23b := fun r hr S hS => by
      have hn1 : 1 ≤ P.n := by have := i.hdim.1; omega
      obtain ⟨SS, htail⟩ := i.hSlotSpec r hr S hS
      exact hF23b_concrete hF23c hn1 i.F.hR (i.F.spec r S) (i.hspos r hr) i.hf0
        (by linarith [i.hf0_003]) i.hd0 i.F.I SS htail
    hBab := fun r hr S hS => by
      obtain ⟨m0, hm0, hgs, hB_gs⟩ := i.hgs_lb r hr S hS
      exact hBab_concrete i.F r S (i.hspos r hr) hm0 hgs hB_gs
    hMoM := fun r hr S hS => by
      obtain ⟨ms⟩ := i.hMomSpec r hr S hS
      exact hMoM_concrete i.F r S i.hf0 (by linarith [i.hf0_003]) i.hε0 i.hε1_bd i.hN1 ms
    hL213e := fun r hr hsm S hS =>
      hL213e_concrete (C := i.C_near) (m' := i.m') (ε' := i.ε') i.F i.NM r S i.hn_slot
        i.h2N_slot i.hN_slot (by linarith [i.hC_near]) i.hm' i.hε'pos (i.hϖ r S) (i.hε' r S)
        (i.hmatch r S) (i.hb r S) (i.hc_seg r hr hsm S hS) (i.hsm_seg r hr hsm S hS)
        (i.hspan_seg r hr hsm S hS) (i.hgap r S)
    hRoundLink := U11N15.hRoundLink_of_concrete i.F i.hspos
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

/-- Reduction predicate for concrete structurally closed decoder-branch instances
`ConcreteClosedInst' C1 Ce`: for every instance `i`, the `(l - 1)`-step recursion `Reach` on
`U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F)` achieves success probability
at least `1 - i.ε1`, and the final output factor is at most `F_bd`. -/
def RedConcrete' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F_bd : ℝ) : Prop :=
  ∀ i : ConcreteClosedInst' C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F))
        (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F_bd

/-- Theorem 5(a) for concrete structurally closed decoder-branch instances `RedConcrete' C1 Ce`,
obtained from `U11N13.thm5a_closed` via `ConcreteClosedInst'.toClosedInst`. -/
theorem thm5a_concrete'
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : Fact23cDGauss)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedConcrete' C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N13.thm5a_closed h53 hBtail hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound i => hRed c P hc hbound (i.toClosedInst hF23c)⟩

/-- Non-vacuity instantiation of `thm5a_concrete'` at `C1 = 1, Ce = 1`. -/
theorem nonvac_thm5a_concrete'
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : Fact23cDGauss) :
    MlweC.Thm5aStmt (RedConcrete' 1 1) :=
  thm5a_concrete' h53 hBtail hF23c one_pos one_pos

end U11N16

end
