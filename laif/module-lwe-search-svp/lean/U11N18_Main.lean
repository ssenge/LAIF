import Mathlib
import U11N16_Main
import U11N18_NearModel

/-!
# Experiment-backed concrete reduction instance and Theorem 5(a)

Replaces the abstract Algorithm 21.11 family `NM` and the slot-model fields
`hϖ, hmatch, hσ0, hσ, hgap, hb, ha, hc, hbG, hmom` (together with `ρ, σmin, m', ε', C_near` and
`hm', hε'pos, hC_near, hε'`) of `U11N16.ConcreteClosedInst'` by a slot-experiment family
`EF r S i j u : U11M6.Exp n_slot N_slot`, the `U11N11` interfaces `I_DerivF`, `I_EGE`, `I_KG`,
and minimal structural hypotheses:

* `prop22_alg_concrete''`: one-round reduction theorem (clauses R1, R2, R3) assembling
  `NM` via `nearOrthModelOf` and discharging `hϖ`, `hσ0`, `hσ`, `ha` (`prop209a_of_exp`),
  `hb` (`prop209b_of_exp`), `hbG` (`prop209bG_of_exp`), `hmatch` (`hmatch_of_expLink`),
  `hc` (`prop209c_of_expProp209cEnd`), and `hmom` (`nearMoM_of_lemma215`);
* `ConcreteClosedInst''` and `ConcreteClosedInst''.toConcreteClosedInst'`: experiment-backed
  concrete reduction instance and its conversion to `U11N16.ConcreteClosedInst'`;
* `RedConcrete''`, `thm5a_concrete''`, and `nonvac_thm5a_concrete''`: Theorem 5(a) for
  `ConcreteClosedInst''`.

## Assuming

Classical and source statements entering as explicit named hypotheses:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `U11N15.Lemma194Alg` (Lemma 19.4 realization of `Dmodel`, inside `ConcreteRoundFamily`);
* `U11N12.Fact23bTail` (Fact 2.3(b) discrete Gaussian tail bound);
* `U11N12.Lemma53c` (Lemma 5.3(c) affine-subspace avoidance bound);
* `U11N16.Fact23cDGauss` (Fact 2.3(c) discrete Gaussian exponential moment bound);
* `LinearImagesAll` (Lemma 3.2 smoothness under linear images);
* `Cor54aAll` (Corollary 5.4(a) dual Gaussian mass bound on scaled smooth lattices);
* `Lemma205All` (Lemma 20.5 operator norm bound on the second-moment difference).
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace U11N18

/-- Segment comparison with pure-noise log-acceptance along `[0, hh N]`:
if `E.Smooth`, then `|E.lnF μ - E.lnF0 μ| ≤ 3 * m' * ε'` for all `μ ∈ [0, hh N]`. -/
def ExpProp209cSeg {n N : ℕ} (E : U11M6.Exp n N) (m' ε' : ℝ) : Prop :=
  E.Smooth → ∀ μ ∈ Icc 0 (U11G.hh N), |E.lnF μ - E.lnF0 μ| ≤ 3 * m' * ε'

/-! ## (1) Experiment-backed one-round theorem (`prop22_alg_concrete''`) -/

/-- One-round reduction theorem (clauses R1, R2, R3) for
`U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F)`, constructing the Algorithm 21.11
family `NM` from the slot experiments `EF`, the `U11N11` interfaces `hD, hEGE, hKG`, and
Algorithm 21.11 median-of-means batch data `NB`. -/
theorem prop22_alg_concrete'' {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11H2.LinearImages (U11G.VS n_slot) (U11G.ES n_slot N_slot))
    (hC : U11H2.Cor54a (U11G.ES n_slot N_slot))
    (hL : U11H2.Lemma205 (U11G.ES n_slot N_slot))
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (EF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11M6.Exp n_slot N_slot)
    (hD : ∀ r S i j u, U11N11.I_DerivF (EF r S i j u))
    (hEGE : ∀ r S i j u, U11N11.I_EGE (EF r S i j u))
    (hKG : ∀ r S i j u, U11N11.I_KG (EF r S i j u))
    (NB : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) →
      NearMoMBatches n_slot N_slot F.θ0 (varpiOf N_slot F.θ0) F.ε0)
    (HSmooth : ℝ → Prop)
    {σplus ε_smooth : ℝ} {m_exp : ℕ}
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
      ∃ SS : U11N16.SlotConcSpec F.hR (F.spec r S) (F.sOf r) F.f0 F.d0,
        F.f0 / 10 +
          U11N15.truncWeights (U11M7.groupG X R) (F.sOf r)
            (U11N15.keptBall X R F.hR (F.spec r S).ρ) none ≤ F.q0)
    (hgs_lb : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∃ m0 : ℝ, 0 < m0 ∧
        (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F.spec r S).b j‖) ∧
        Real.sqrt (S_cnt : ℝ) / m0 ≤ F.B)
    (hMomSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      Nonempty (U11N16.MomSpec F.hR (F.spec r S) F.θ0 F.d0
        (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I))
    (hnearP : (U11N15.decoderRoundData_concrete F).nearP =
      U11N13.segNearP (U11N15.decoderRoundData_concrete F)
        (fun r S i j u => nearOrthModelOf (EF r S i j u)
          (hD r S i j u) (hEGE r S i j u) (hKG r S i j u) F.θ0 σplus F.ε0 (NB r S i j u)))
    (hn_slot : 16 ≤ n_slot) (hN_slot : 2 ≤ N_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hm_exp : 1 ≤ m_exp)
    (hε_sm0 : 0 < ε_smooth) (hε_sm1 : ε_smooth < 1)
    (hε_sm_half : U11H2.epsP ε_smooth n_slot ≤ 1 / 2)
    (hε_small : U11H2.epsP ε_smooth n_slot ≤
      varpiOf N_slot F.θ0 / (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot))
    (hExpLink : ExpLink F EF hD hEGE hKG)
    (hSmoothSub : ∀ r S i j u, U11Q.tn u ≤ 1 → ExpSmoothSub (EF r S i j u) m_exp ε_smooth)
    (hExpGap : ∀ r S i j u, U11Q.tn u ≤ 1 → ExpGap (EF r S i j u) (varpiOf N_slot F.θ0))
    (hExpProp209cEnd : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      ExpProp209cEnd (EF r S i j u) σplus (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot))
    (hNearMoMValid : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
      NearMoMValid (NB r S i j u)
        (U11N11.slotModel_of_experiment (EF r S i j u)
          (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)).Θ
        (U11N11.slotModel_of_experiment (EF r S i j u)
          (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)).W
        (GmOfExp (EF r S i j u) σplus))
    (hc_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 →
        ExpProp209cSeg (EF r S i j u) (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot))
    (hsm_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (EF r S i j u).Smooth)
    (hspan_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (EF r S i j u).spanX = ⊤) :
    U11N12.I_R1 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F))
      F.step F.rMin F.hi F.N F.ε0 ∧
    U11N12.I_R2 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F)) F.ε0 ∧
    U11N12.I_R3 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete F))
      HSmooth F.rMin F.hi F.N F.ε0 := by
  let NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot :=
    fun r S i j u => nearOrthModelOf (EF r S i j u)
      (hD r S i j u) (hEGE r S i j u) (hKG r S i j u) F.θ0 σplus F.ε0 (NB r S i j u)
  exact U11N16.prop22_alg_concrete' hF23c F NM HSmooth
    (m' := (m_exp : ℝ)) (ε' := U11H2.epsP ε_smooth n_slot) (C_near := 100000)
    (ρ := 0) (σmin := σplus)
    hq hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq0 hdim hf0N hspos hlo hDiscr_step hDiscr_sqrt2
    hSlotSpec hgs_lb hMomSpec hnearP hn_slot hN_slot h2N_slot
    (fun _ _ _ _ _ _ => varpiOf_pos hN_slot hθ0)
    (by exact_mod_cast (show 0 < m_exp by omega))
    (epsP_pos hε_sm0 (by omega))
    le_rfl
    (fun _ _ _ _ _ _ => hε_small)
    (hmatch_of_expLink F EF hD hEGE hKG hN_slot hθ0 hExpLink)
    (fun r S i j u _ _ => (EF r S i j u).hσ0.le)
    (fun _ _ _ _ _ _ _ => le_rfl)
    (fun r S i j u hu => hExpGap r S i j u hu)
    (fun r S i j u hu => prop209b_of_exp hLI hC hL (EF r S i j u)
      (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)
      hε_sm0 hε_sm1 hε_sm_half (hSmoothSub r S i j u hu))
    (fun r hr hsm S hS i j u hu => hc_seg r hr hsm S hS i j u hu)
    (fun r hr hsm S hS i j u hu => hsm_seg r hr hsm S hS i j u hu)
    (fun r hr hsm S hS i j u hu => hspan_seg r hr hsm S hS i j u hu)
    (fun r S i j u _ _ => prop209a_of_exp (EF r S i j u) σplus _)
    (fun r S i j u hi hu =>
      prop209c_of_expProp209cEnd (EF r S i j u) σplus _ _ _ (hExpProp209cEnd r S i j u hi hu))
    (fun r S i j u _ hu => prop209bG_of_exp hN_slot hLI hC hL (EF r S i j u) σplus _
      hε_sm0 hε_sm1 hε_sm_half (hSmoothSub r S i j u hu))
    (fun r S i j u hi hu => nearMoM_of_lemma215 hN_slot (EF r S i j u)
      (hD r S i j u) (hEGE r S i j u) (hKG r S i j u) hθ0 hε0 hε1
      (NB r S i j u) (hNearMoMValid r S i j u hi hu))

/-! ## (2) Experiment-backed reduction instance `ConcreteClosedInst''` and `thm5a_concrete''` -/

/-- Experiment-backed concrete decoder-branch reduction instance, replacing `NM` and the
slot-model fields `hϖ, hmatch, hσ0, hσ, hgap, hb, ha, hc, hbG, hmom` (together with
`ρ, σmin, m', ε', C_near, hm', hε'pos, hC_near, hε'`) of `U11N16.ConcreteClosedInst'` by a
slot-experiment family `EF`, the `U11N11` interfaces `hD, hEGE, hKG`, Algorithm 21.11 batch data
`NB`, and the minimal structural hypotheses. -/
structure ConcreteClosedInst'' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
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
  EF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) → U11M6.Exp n_slot N_slot
  hD : ∀ r S i j u, U11N11.I_DerivF (EF r S i j u)
  hEGE : ∀ r S i j u, U11N11.I_EGE (EF r S i j u)
  hKG : ∀ r S i j u, U11N11.I_KG (EF r S i j u)
  NB : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) →
    NearMoMBatches n_slot N_slot F.θ0 (varpiOf N_slot F.θ0) F.ε0
  HSmooth : ℝ → Prop
  S0 : U11M3.Sampler X
  r0 : ℝ
  ε1 : ℝ
  σplus : ℝ
  m_exp : ℕ
  ε_smooth : ℝ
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
    ∃ SS : U11N16.SlotConcSpec F.hR (F.spec r S) (F.sOf r) F.f0 F.d0,
      F.f0 / 10 +
        U11N15.truncWeights (U11M7.groupG X R) (F.sOf r)
          (U11N15.keptBall X R F.hR (F.spec r S).ρ) none ≤ F.q0
  hgs_lb : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∃ m0 : ℝ, 0 < m0 ∧
      (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F.spec r S).b j‖) ∧
      Real.sqrt (S_cnt : ℝ) / m0 ≤ F.B
  hMomSpec : ∀ r, F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    Nonempty (U11N16.MomSpec F.hR (F.spec r S) F.θ0 F.d0
      (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I)
  hnearP : (U11N15.decoderRoundData_concrete F).nearP =
    U11N13.segNearP (U11N15.decoderRoundData_concrete F)
      (fun r S i j u => nearOrthModelOf (EF r S i j u)
        (hD r S i j u) (hEGE r S i j u) (hKG r S i j u) F.θ0 σplus F.ε0 (NB r S i j u))
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hm_exp : 1 ≤ m_exp
  hε_sm0 : 0 < ε_smooth
  hε_sm1 : ε_smooth < 1
  hε_sm_half : U11H2.epsP ε_smooth n_slot ≤ 1 / 2
  hε_small : U11H2.epsP ε_smooth n_slot ≤
    varpiOf N_slot F.θ0 / (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot)
  hExpLink : ExpLink F EF hD hEGE hKG
  hSmoothSub : ∀ r S i j u, U11Q.tn u ≤ 1 → ExpSmoothSub (EF r S i j u) m_exp ε_smooth
  hExpGap : ∀ r S i j u, U11Q.tn u ≤ 1 → ExpGap (EF r S i j u) (varpiOf N_slot F.θ0)
  hExpProp209cEnd : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    ExpProp209cEnd (EF r S i j u) σplus (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot)
  hNearMoMValid : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    NearMoMValid (NB r S i j u)
      (U11N11.slotModel_of_experiment (EF r S i j u)
        (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)).Θ
      (U11N11.slotModel_of_experiment (EF r S i j u)
        (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)).W
      (GmOfExp (EF r S i j u) σplus)
  hc_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 →
      ExpProp209cSeg (EF r S i j u) (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot)
  hsm_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (EF r S i j u).Smooth
  hspan_seg : ∀ r, F.rMin ≤ r → HSmooth r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F.hi F.N →
    ∀ i j u, U11Q.tn u ≤ 1 → (EF r S i j u).spanX = ⊤

/-- The Algorithm 21.11 family constructed from `i.EF` and `i.NB`. -/
def ConcreteClosedInst''.NM {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ConcreteClosedInst'' C1 Ce c P) :
    letI := i.hN
    (r : ℝ) → (S : U11M3.Sampler i.X) → ℕ → Fin i.S_cnt →
      (Fin i.S_cnt → U11G.VS i.n_slot) → U11N4.NearOrthModel i.n_slot i.N_slot :=
  letI := i.hN
  letI := i.hS_cnt
  fun r S i' j u => nearOrthModelOf (i.EF r S i' j u)
    (i.hD r S i' j u) (i.hEGE r S i' j u) (i.hKG r S i' j u)
    i.F.θ0 i.σplus i.F.ε0 (i.NB r S i' j u)

/-- Converts a `ConcreteClosedInst''` to a `U11N16.ConcreteClosedInst'` using the classical
hypotheses `LinearImagesAll`, `Cor54aAll`, and `Lemma205All`, discharging `NM`, `hϖ`, `hmatch`,
`hσ0`, `hσ`, `hgap`, `hb`, `ha`, `hc`, `hbG`, and `hmom`. -/
def ConcreteClosedInst''.toConcreteClosedInst' {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (hLI : LinearImagesAll) (hC : Cor54aAll) (hL : Lemma205All)
    (i : ConcreteClosedInst'' C1 Ce c P) :
    U11N16.ConcreteClosedInst' C1 Ce c P :=
  letI := i.hN
  letI := i.hS_cnt
  { hN := i.hN
    X := i.X
    R := i.R
    Q := i.Q
    S_cnt := i.S_cnt
    hS_cnt := i.hS_cnt
    n_slot := i.n_slot
    N_slot := i.N_slot
    d_lat := i.d_lat
    F := i.F
    NM := i.NM
    HSmooth := i.HSmooth
    S0 := i.S0
    r0 := i.r0
    ε1 := i.ε1
    m' := (i.m_exp : ℝ)
    ε' := U11H2.epsP i.ε_smooth i.n_slot
    C_near := 100000
    ρ := 0
    σmin := i.σplus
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
    hSlotSpec := i.hSlotSpec
    hgs_lb := i.hgs_lb
    hMomSpec := i.hMomSpec
    hnearP := i.hnearP
    hn_slot := i.hn_slot
    hN_slot := i.hN_slot
    h2N_slot := i.h2N_slot
    hϖ := fun _ _ _ _ _ _ => varpiOf_pos i.hN_slot i.hθ0
    hm' := by exact_mod_cast (show 0 < i.m_exp by have := i.hm_exp; omega)
    hε'pos := epsP_pos i.hε_sm0 (by have := i.hn_slot; omega)
    hC_near := le_rfl
    hε' := fun _ _ _ _ _ _ => i.hε_small
    hmatch := hmatch_of_expLink i.F i.EF i.hD i.hEGE i.hKG i.hN_slot i.hθ0 i.hExpLink
    hσ0 := fun r S i' j u _ _ => (i.EF r S i' j u).hσ0.le
    hσ := fun _ _ _ _ _ _ _ => le_rfl
    hgap := fun r S i' j u hu => i.hExpGap r S i' j u hu
    hb := fun r S i' j u hu =>
      prop209b_of_exp (hLI i.n_slot i.N_slot) (hC i.n_slot i.N_slot) (hL i.n_slot i.N_slot)
        (i.EF r S i' j u) (i.hD r S i' j u) (i.hEGE r S i' j u) (i.hKG r S i' j u)
        i.hε_sm0 i.hε_sm1 i.hε_sm_half (i.hSmoothSub r S i' j u hu)
    hc_seg := fun r hr hsm S hS i' j u hu => i.hc_seg r hr hsm S hS i' j u hu
    hsm_seg := fun r hr hsm S hS i' j u hu => i.hsm_seg r hr hsm S hS i' j u hu
    hspan_seg := fun r hr hsm S hS i' j u hu => i.hspan_seg r hr hsm S hS i' j u hu
    ha := fun r S i' j u _ _ => prop209a_of_exp (i.EF r S i' j u) i.σplus _
    hc := fun r S i' j u hi hu =>
      prop209c_of_expProp209cEnd (i.EF r S i' j u) i.σplus _ _ _ (i.hExpProp209cEnd r S i' j u hi hu)
    hbG := fun r S i' j u _ hu =>
      prop209bG_of_exp i.hN_slot (hLI i.n_slot i.N_slot) (hC i.n_slot i.N_slot)
        (hL i.n_slot i.N_slot) (i.EF r S i' j u) i.σplus _
        i.hε_sm0 i.hε_sm1 i.hε_sm_half (i.hSmoothSub r S i' j u hu)
    hmom := fun r S i' j u hi hu =>
      nearMoM_of_lemma215 i.hN_slot (i.EF r S i' j u)
        (i.hD r S i' j u) (i.hEGE r S i' j u) (i.hKG r S i' j u)
        i.hθ0 i.hε0 i.hε1_bd (i.NB r S i' j u) (i.hNearMoMValid r S i' j u hi hu) }

/-- Reduction predicate for experiment-backed concrete decoder-branch instances
`ConcreteClosedInst'' C1 Ce`: for every instance `i`, the `(l - 1)`-step recursion `Reach` on
`U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F)` achieves success probability
at least `1 - i.ε1`, and the final output factor is at most `F_bd`. -/
def RedConcrete'' (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F_bd : ℝ) : Prop :=
  ∀ i : ConcreteClosedInst'' C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F))
        (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F_bd

/-- Theorem 5(a) for experiment-backed concrete decoder-branch instances `RedConcrete'' C1 Ce`,
obtained from `U11N16.thm5a_concrete'` via `ConcreteClosedInst''.toConcreteClosedInst'`. -/
theorem thm5a_concrete''
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : LinearImagesAll) (hC : Cor54aAll) (hL : Lemma205All)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedConcrete'' C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N16.thm5a_concrete' h53 hBtail hF23c hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound i => hRed c P hc hbound (i.toConcreteClosedInst' hLI hC hL)⟩

/-- Non-vacuity instantiation of `thm5a_concrete''` at `C1 = 1, Ce = 1`. -/
theorem nonvac_thm5a_concrete''
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : LinearImagesAll) (hC : Cor54aAll) (hL : Lemma205All) :
    MlweC.Thm5aStmt (RedConcrete'' 1 1) :=
  thm5a_concrete'' h53 hBtail hF23c hLI hC hL one_pos one_pos

end U11N18

end
