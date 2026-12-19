import Mathlib
import U11N18_Main
import U11N23_Batch

/-!
# Algorithm 21.11 median-of-means validity for experiment families (`U11N23.Data`, `NearMoMStmt`)

Collects the family-level slot-experiment and sampler data in `U11N23.Data`, constructs the
Algorithm 21.11 median-of-means batch family `nearBatches D`, proves `NearMoMStmt D`
(`nearMoMStmt_of_data`) and `U11N4.I_NearMoM` (`nearMoM_of_data`), and discharges `NB` and
`hNearMoMValid` in `U11N18.prop22_alg_concrete''` (`prop22_alg_of_data`).

## Assuming

Classical and source statements entering as explicit named hypotheses in `prop22_alg_of_data`:

* `U11M7.QInterface` (Theorem 19.6(b) output distribution and Lemma 19.4 realization);
* `U11N15.Lemma194Alg` (Lemma 19.4 realization of `Dmodel`, inside `ConcreteRoundFamily`);
* `U11N16.Fact23cDGauss` (Fact 2.3(c) discrete Gaussian exponential moment bound);
* `U11H2.LinearImages` (Lemma 3.2 smoothness under linear images);
* `U11H2.Cor54a` (Corollary 5.4(a) dual Gaussian mass bound on scaled smooth lattices);
* `U11H2.Lemma205` (Lemma 20.5 operator norm bound on the second-moment difference).
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal

namespace U11N23

/-- Family-level solver-experiment and Algorithm 21.11 sampling data over a concrete round family
`F`: asserts a slot-experiment family `EF`, the `U11N11` experiment interfaces `hD`, `hEGE`, `hKG`,
a step-2 width `σplus`, positivity and dimension bounds (`1 ≤ n_slot`, `2 ≤ N_slot`, `0 < F.θ0`,
`0 < F.ε0 ≤ 1 / 4`), the embedding operator norm bound `‖(EF r S i j u).Jμ μ‖ ≤ √2` along
`[0, hh N_slot]`, and per-slot Algorithm 21.11 experiment and sampler data `SlotData` for every
active `(r, S, i, j, u)` with `i < F.I` and `U11Q.tn u ≤ 1`. -/
structure Data (P : MlweC.Par) [NeZero P.N] (X : U11M3.ModLat P) (R : ℕ)
    (Q : U11M7.QInterface X R) (S_cnt n_slot N_slot d_lat : ℕ) [NeZero S_cnt] where
  F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat
  EF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) → U11M6.Exp n_slot N_slot
  hD : ∀ r S i j u, U11N11.I_DerivF (EF r S i j u)
  hEGE : ∀ r S i j u, U11N11.I_EGE (EF r S i j u)
  hKG : ∀ r S i j u, U11N11.I_KG (EF r S i j u)
  σplus : ℝ
  hn_slot : 1 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  hθ0 : 0 < F.θ0
  hε0 : 0 < F.ε0
  hε1 : F.ε0 ≤ 1 / 4
  hJ : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    ∀ μ ∈ Icc 0 (U11G.hh N_slot), ‖(EF r S i j u).Jμ μ‖ ≤ Real.sqrt 2
  slotData : ∀ r S i j u, i < F.I → U11Q.tn u ≤ 1 →
    SlotData (EF r S i j u) (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)
      F.θ0 σplus F.ε0

/-- Algorithm 21.11 median-of-means batch family constructed from `D : Data`: uses `slotBatches`
on the active domain `i < D.F.I ∧ U11Q.tn u ≤ 1` and `trivialNearBatches` outside it. -/
def nearBatches {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : Data P X R Q S_cnt n_slot N_slot d_lat)
    (r : ℝ) (S : U11M3.Sampler X) (i : ℕ) (j : Fin S_cnt)
    (u : Fin S_cnt → U11G.VS n_slot) :
    U11N18.NearMoMBatches n_slot N_slot D.F.θ0 (U11N18.varpiOf N_slot D.F.θ0) D.F.ε0 :=
  if h : i < D.F.I ∧ U11Q.tn u ≤ 1 then
    slotBatches D.hn_slot D.hN_slot D.hθ0 (D.slotData r S i j u h.1 h.2)
  else
    trivialNearBatches D.hn_slot D.hN_slot D.hθ0

/-- The median-of-means validity statement `NearMoMValid` for every active slot experiment
`(r, S, i, j, u)` (`i < D.F.I`, `U11Q.tn u ≤ 1`) of `D : Data`. -/
def NearMoMStmt {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : Data P X R Q S_cnt n_slot N_slot d_lat) : Prop :=
  ∀ r S i j u, i < D.F.I → U11Q.tn u ≤ 1 →
    U11N18.NearMoMValid (nearBatches D r S i j u)
      (U11N11.slotModel_of_experiment (D.EF r S i j u)
        (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)).Θ
      (U11N11.slotModel_of_experiment (D.EF r S i j u)
        (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)).W
      (U11N18.GmOfExp (D.EF r S i j u) D.σplus)

/-- Proves `NearMoMStmt D` for the Algorithm 21.11 batches `nearBatches D`. -/
theorem nearMoMStmt_of_data {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : Data P X R Q S_cnt n_slot N_slot d_lat) :
    NearMoMStmt D := by
  intro r S i j u hi hu
  dsimp only [nearBatches]
  rw [dif_pos ⟨hi, hu⟩]
  exact slotBatches_valid D.hn_slot D.hN_slot D.hθ0 (D.hJ r S i j u hi hu)
    (D.slotData r S i j u hi hu)

/-- Proves `U11N4.I_NearMoM` for every active slot experiment of `D : Data` via
`U11N18.nearMoM_of_lemma215`. -/
theorem nearMoM_of_data {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (D : Data P X R Q S_cnt n_slot N_slot d_lat) :
    ∀ r S i j u, i < D.F.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM
        (U11N18.nearOrthModelOf (D.EF r S i j u)
          (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)
          D.F.θ0 D.σplus D.F.ε0 (nearBatches D r S i j u)).wt
        (U11N18.nearOrthModelOf (D.EF r S i j u)
          (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)
          D.F.θ0 D.σplus D.F.ε0 (nearBatches D r S i j u)).Good
        D.F.ε0 := fun r S i j u hi hu =>
  U11N18.nearMoM_of_lemma215 D.hN_slot (D.EF r S i j u)
    (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)
    D.hθ0 D.hε0 D.hε1 (nearBatches D r S i j u) (nearMoMStmt_of_data D r S i j u hi hu)

/-- One-round reduction theorem (clauses R1, R2, R3) discharging `NB` and `hNearMoMValid` in
`U11N18.prop22_alg_concrete''` via `nearBatches D` and `nearMoMStmt_of_data D`. -/
theorem prop22_alg_of_data {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11H2.LinearImages (U11G.VS n_slot) (U11G.ES n_slot N_slot))
    (hC : U11H2.Cor54a (U11G.ES n_slot N_slot))
    (hL : U11H2.Lemma205 (U11G.ES n_slot N_slot))
    (D : Data P X R Q S_cnt n_slot N_slot d_lat)
    (HSmooth : ℝ → Prop)
    {ε_smooth : ℝ} {m_exp : ℕ}
    (hq : 0 < P.q)
    (hd0 : 0 < D.F.d0) (hB : 0 < D.F.B)
    (hf0 : 0 < D.F.f0) (hf1 : D.F.f0 ≤ 1 / 4)
    (hIB : 2.1 * D.F.B * D.F.d0 ≤ 4 ^ D.F.I)
    (hN1 : 2 * Real.log (5 / D.F.ε0) / D.F.f0 ≤ (D.F.N1 : ℝ))
    (hq0 : D.F.q0 ≤ D.F.f0 / 2)
    (hdim : U11N12.H221 P.n D.F.N D.F.f0)
    (hf0N : 3 * D.F.f0 * Real.sqrt (D.F.N : ℝ) ≤ 1 / 32)
    (hspos : ∀ r, D.F.rMin ≤ r → 0 < D.F.sOf r)
    (hlo : ∀ r, D.F.rMin ≤ r → 1 / D.F.sOf r ≤ (P.q : ℝ) * (D.F.step r / (P.q : ℝ)))
    (hDiscr_step : ∀ r, D.F.rMin ≤ r →
      ∀ σ, D.F.step r / (P.q : ℝ) ≤ σ → σ ≤ D.F.hi → U11M7.Discr X R ((P.q : ℝ) * σ))
    (hDiscr_sqrt2 : ∀ r, D.F.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / D.F.sOf r))
    (hSlotSpec : ∀ r, D.F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      ∃ SS : U11N16.SlotConcSpec D.F.hR (D.F.spec r S) (D.F.sOf r) D.F.f0 D.F.d0,
        D.F.f0 / 10 +
          U11N15.truncWeights (U11M7.groupG X R) (D.F.sOf r)
            (U11N15.keptBall X R D.F.hR (D.F.spec r S).ρ) none ≤ D.F.q0)
    (hgs_lb : ∀ r, D.F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      ∃ m0 : ℝ, 0 < m0 ∧
        (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (D.F.spec r S).b j‖) ∧
        Real.sqrt (S_cnt : ℝ) / m0 ≤ D.F.B)
    (hMomSpec : ∀ r, D.F.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      Nonempty (U11N16.MomSpec D.F.hR (D.F.spec r S) D.F.θ0 D.F.d0
        (D.F.ε0 / (5 * ((D.F.I : ℝ) + 1) * (D.F.N1 : ℝ))) (D.F.Θs r S) (D.F.As r S) D.F.I))
    (hnearP : (U11N15.decoderRoundData_concrete D.F).nearP =
      U11N13.segNearP (U11N15.decoderRoundData_concrete D.F)
        (fun r S i j u => U11N18.nearOrthModelOf (D.EF r S i j u)
          (D.hD r S i j u) (D.hEGE r S i j u) (D.hKG r S i j u)
          D.F.θ0 D.σplus D.F.ε0 (nearBatches D r S i j u)))
    (hn_slot16 : 16 ≤ n_slot) (h2N_slot : 2 * N_slot ≤ n_slot)
    (hm_exp : 1 ≤ m_exp)
    (hε_sm0 : 0 < ε_smooth) (hε_sm1 : ε_smooth < 1)
    (hε_sm_half : U11H2.epsP ε_smooth n_slot ≤ 1 / 2)
    (hε_small : U11H2.epsP ε_smooth n_slot ≤
      U11N18.varpiOf N_slot D.F.θ0 /
        (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot))
    (hExpLink : U11N18.ExpLink D.F D.EF D.hD D.hEGE D.hKG)
    (hSmoothSub : ∀ r S i j u, U11Q.tn u ≤ 1 →
      U11N18.ExpSmoothSub (D.EF r S i j u) m_exp ε_smooth)
    (hExpGap : ∀ r S i j u, U11Q.tn u ≤ 1 →
      U11N18.ExpGap (D.EF r S i j u) (U11N18.varpiOf N_slot D.F.θ0))
    (hExpProp209cEnd : ∀ r S i j u, i < D.F.I → U11Q.tn u ≤ 1 →
      U11N18.ExpProp209cEnd (D.EF r S i j u) D.σplus (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot))
    (hc_seg : ∀ r, D.F.rMin ≤ r → HSmooth r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      ∀ i j u, U11Q.tn u ≤ 1 →
        U11N18.ExpProp209cSeg (D.EF r S i j u) (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot))
    (hsm_seg : ∀ r, D.F.rMin ≤ r → HSmooth r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (D.EF r S i j u).Smooth)
    (hspan_seg : ∀ r, D.F.rMin ≤ r → HSmooth r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) D.F.hi D.F.N →
      ∀ i j u, U11Q.tn u ≤ 1 → (D.EF r S i j u).spanX = ⊤) :
    U11N12.I_R1 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete D.F))
      D.F.step D.F.rMin D.F.hi D.F.N D.F.ε0 ∧
    U11N12.I_R2 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete D.F)) D.F.ε0 ∧
    U11N12.I_R3 (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete D.F))
      HSmooth D.F.rMin D.F.hi D.F.N D.F.ε0 :=
  U11N18.prop22_alg_concrete'' hF23c hLI hC hL D.F D.EF D.hD D.hEGE D.hKG
    (nearBatches D) HSmooth hq D.hθ0 hd0 hB hf0 hf1 D.hε0 D.hε1 hIB hN1 hq0 hdim hf0N
    hspos hlo hDiscr_step hDiscr_sqrt2 hSlotSpec hgs_lb hMomSpec hnearP
    hn_slot16 D.hN_slot h2N_slot hm_exp hε_sm0 hε_sm1 hε_sm_half hε_small
    hExpLink hSmoothSub hExpGap hExpProp209cEnd (nearMoMStmt_of_data D)
    hc_seg hsm_seg hspan_seg

end U11N23

end
