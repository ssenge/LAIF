import Mathlib
import U11N14_Main
import U11N15_Concrete
import U11N16_Slot

/-!
# Median-of-means and nearest-plane witnesses for the concrete round model

Constructs:
* `CosetStageSplit` and `MomSpec`: minimal coset-level stage-batch structural fields on
  `U11N15.RoundSpec` (using `sp.μ`, `sp.lamC`, `sp.thC`, `sp.AC`, and `d0 < ||sp.b 0||` so the
  tail bucket lies outside the `d0` ball);
* `momLink_concrete`: builds `Nonempty (U11N14.MoMLink (U11N15.concreteM ...) ...)` from
  `MomSpec`;
* `roundLinkNP_concrete`: builds `U11N14.RoundLinkNP` directly for `U11N15.concreteM` and
  `U11N15.concreteUOf` with basis `sp.b`;
* `hBab_concrete`, `hMoM_concrete`, and `hL213e_concrete`: closing statements on
  `U11N15.decoderRoundData_concrete F` applying `U11N14.hBab_of`, `U11N14.hMoM_of`, and
  `U11N14.hL213e_of`.
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal

namespace U11N16

/-! ## Coset-level joint weight and reachability -/

section CosetProb

variable {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]

/-- Joint probability weight `sp.μ a * sp.lamC a c τ` on `sp.W × sp.T` for a coset `c`. -/
def cosetJointWeight (sp : U11N15.RoundSpec P X R S_cnt n d) (c : U11N15.Coset X)
    (y : sp.W × sp.T) : ℝ :=
  sp.μ y.1 * sp.lamC y.1 c y.2

/-- Event on `sp.W × sp.T` that stage `i` starts at state `x` for coset `c`. -/
def cosetAtState (sp : U11N15.RoundSpec P X R S_cnt n d) (d0 : ℝ) (c : U11N15.Coset X)
    (i : ℕ) (x : Fin S_cnt → U11N7.En n) (y : sp.W × sp.T) : Prop :=
  U11N15.xiC sp d0 i y.1 c y.2 = x

/-- State `x` is reachable with positive probability at stage `i` for coset `c`. -/
def cosetReachable (sp : U11N15.RoundSpec P X R S_cnt n d) (d0 : ℝ) (c : U11N15.Coset X)
    (i : ℕ) (x : Fin S_cnt → U11N7.En n) : Prop :=
  0 < U11Q.prob (cosetJointWeight sp c) (cosetAtState sp d0 c i x)

lemma concreteM_jointWeight_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (s d0 : ℝ) (I : ℕ) (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) (y : sp.W × sp.T) :
    U11N3.jointWeight (U11N15.concreteM hR sp s d0 I) (some v) y =
      cosetJointWeight sp (QuotientAddGroup.mk v.1) y :=
  congrArg₂ (· * ·) (concreteM_μ hR sp s d0 I y.1) (concreteM_lam_some hR sp s d0 I y.1 v y.2)

lemma concreteM_atState_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (s d0 : ℝ) (I : ℕ) (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ})
    (i : ℕ) (x : Fin S_cnt → U11N7.En n) (y : sp.W × sp.T) :
    U11N3.atState (U11N15.concreteM hR sp s d0 I) d0 (some v) i x y ↔
      cosetAtState sp d0 (QuotientAddGroup.mk v.1) i x y :=
  Iff.rfl

lemma concreteM_reachable_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (s d0 : ℝ) (I : ℕ) (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ})
    (i : ℕ) (x : Fin S_cnt → U11N7.En n) :
    U11N3.Reachable (U11N15.concreteM hR sp s d0 I) d0 (some v) i x ↔
      cosetReachable sp d0 (QuotientAddGroup.mk v.1) i x := by
  unfold U11N3.Reachable cosetReachable U11Q.prob
  have hsum :
      ∑ y : (U11N15.concreteM hR sp s d0 I).W × (U11N15.concreteM hR sp s d0 I).T,
        U11N3.jointWeight (U11N15.concreteM hR sp s d0 I) (some v) y *
          U11Q.ind (U11N3.atState (U11N15.concreteM hR sp s d0 I) d0 (some v) i x y) =
      ∑ y : sp.W × sp.T,
        cosetJointWeight sp (QuotientAddGroup.mk v.1) y *
          U11Q.ind (cosetAtState sp d0 (QuotientAddGroup.mk v.1) i x y) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun y =>
      congrArg₂ (· * ·) (concreteM_jointWeight_some hR sp s d0 I v y) rfl
  exact iff_of_eq (congrArg (0 < ·) hsum)

end CosetProb

/-! ## Coset-level median-of-means structural specification (`MomSpec`) -/

/-- Product stage decomposition of `(sp.W, sp.T, sp.μ, sp.lamC · c)` at coset `c` and stage `i`
into earlier-stage coordinates `(WBefore, TBefore)` determining `xiC sp d0 i` and
`momNumBatches (p / S_cnt)` independent batch coordinates `(WBatch, TBatch)`. -/
structure CosetStageSplit {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : U11N15.RoundSpec P X R S_cnt n d) (d0 v_mom ε_mom p : ℝ) (d_mom : ℕ)
    (c : U11N15.Coset X) (i : ℕ)
    (batchesC : (Fin S_cnt → U11N7.En n) → (sp.W × sp.T) →
      Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
      Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom)
    (batchLawC : (Fin S_cnt → U11N7.En n) →
      Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
      Measure (Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom)) where
  WBefore : Type
  WBatch : Type
  TBefore : Type
  TBatch : Type
  [fWB : Fintype WBefore]
  [fWBa : Fintype WBatch]
  [fTB : Fintype TBefore]
  [fTBa : Fintype TBatch]
  eW : sp.W ≃ WBefore × (Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) → WBatch)
  eT : sp.T ≃ TBefore × (Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) → TBatch)
  μBefore : WBefore → ℝ
  μBatch : Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) → WBatch → ℝ
  μBatch_nonneg : ∀ k w, 0 ≤ μBatch k w
  μBatch_sum : ∀ k, ∑ w, μBatch k w = 1
  μ_prod : ∀ a : sp.W, sp.μ a = μBefore (eW a).1 * ∏ k, μBatch k ((eW a).2 k)
  xiBefore : WBefore × TBefore → (Fin S_cnt → U11N7.En n)
  xi_eq : ∀ y : sp.W × sp.T,
    U11N15.xiC sp d0 i y.1 c y.2 = xiBefore ((eW y.1).1, (eT y.2).1)
  lamBefore : WBefore → TBefore → ℝ
  lamBatch : (Fin S_cnt → U11N7.En n) → Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
    WBatch → TBatch → ℝ
  lamBatch_nonneg : ∀ x k w τ, 0 ≤ lamBatch x k w τ
  lamBatch_sum : ∀ x k w, ∑ τ, lamBatch x k w τ = 1
  lam_prod : ∀ (a : sp.W) (τ : sp.T),
    sp.lamC a c τ =
      lamBefore (eW a).1 (eT τ).1 *
        ∏ k, lamBatch (xiBefore ((eW a).1, (eT τ).1)) k ((eW a).2 k) ((eT τ).2 k)
  batchFn : (Fin S_cnt → U11N7.En n) → Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
    WBatch × TBatch → Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom
  batches_eq : ∀ x (y : sp.W × sp.T), cosetAtState sp d0 c i x y →
    ∀ k, batchesC x y k = batchFn x k ((eW y.1).2 k, (eT y.2).2 k)
  batchLaw_eq : ∀ x k,
    batchLawC x k =
      U11N3.finLaw (fun u : WBatch × TBatch => μBatch k u.1 * lamBatch x k u.1 u.2) (batchFn x k)

attribute [instance] CosetStageSplit.fWB CosetStageSplit.fWBa CosetStageSplit.fTB
  CosetStageSplit.fTBa

/-- Minimal structural fields supplementing `U11N15.RoundSpec` to yield a `U11N14.MoMLink` for
`U11N15.concreteM`:
* `d_mom`, `v_mom`, `ε_mom`, `scale`: median-of-means ambient dimension, variance bound,
  accuracy parameter, and positive readout scale satisfying `3 * ε_mom <= scale * (θ0 / 400)`;
* `hbucket_big`: `d0 < ||sp.b 0||`, ensuring the tail bucket sentinel lies outside the `d0` ball;
* `toTh`, `toA`: `1`-Lipschitz readouts from `U11M8.Euc d_mom` to `ℝ` and `En n`;
* `refWC`, `ZC`, `batchesC`, `batchLawC`: per-coset reference single-copy law and batch
  extraction on `sp.W × sp.T`, with `thC_eq` and `AC_eq` expressing `sp.thC` and `sp.AC` as the
  median-of-means readouts on kept errors;
* `hsplit`, `hvar`, `hmean`, `hbatch`: per-coset stage-batch independence decomposition,
  second-moment bound `<= v_mom`, unbiased expectation matching `(Θs, As)`, and per-batch law
  closeness within `1 / 8` to the i.i.d. product of `finLaw refWC ZC`. -/
structure MomSpec {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (θ0 d0 p : ℝ)
    (Θs : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → ℝ)
    (As : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → U11N7.En n) (I : ℕ) where
  d_mom : ℕ
  v_mom : ℝ
  ε_mom : ℝ
  scale : ℝ
  hv : 0 < v_mom
  hε : 0 < ε_mom
  scale_pos : 0 < scale
  hε3 : 3 * ε_mom ≤ scale * (θ0 / 400)
  hbucket_big : d0 < ‖sp.b ⟨0, sp.hd⟩‖
  toTh : U11M8.Euc d_mom → ℝ
  toA : U11M8.Euc d_mom → U11N7.En n
  toTh_lip : ∀ y z : U11M8.Euc d_mom, |toTh y - toTh z| ≤ ‖y - z‖
  toA_lip : ∀ y z : U11M8.Euc d_mom, ‖toA y - toA z‖ ≤ ‖y - z‖
  refWC : U11N15.Coset X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → (sp.W × sp.T) → ℝ
  refWC_nonneg : ∀ c i j x y, 0 ≤ refWC c i j x y
  refWC_sum : ∀ c i j x, ∑ y, refWC c i j x y = 1
  ZC : U11N15.Coset X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) →
    (sp.W × sp.T) → U11M8.Euc d_mom
  batchesC : U11N15.Coset X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → (sp.W × sp.T) →
    Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
    Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom
  batchLawC : U11N15.Coset X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) →
    Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))) →
    Measure (Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom)
  batchLawC_prob : ∀ c i j x k, IsProbabilityMeasure (batchLawC c i j x k)
  thC_eq : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j x, U11Q.tn (sp.emb v - x) ≤ U11Q.dd d0 i →
    ∀ y : sp.W × sp.T, cosetAtState sp d0 (QuotientAddGroup.mk v) i x y →
      sp.thC i j y.1 (QuotientAddGroup.mk v) y.2 =
        scale⁻¹ * toTh (U11M8.medOfMeans ε_mom
          (fun k => U11M8.batchMean (batchesC (QuotientAddGroup.mk v) i j x y k)))
  AC_eq : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j x, U11Q.tn (sp.emb v - x) ≤ U11Q.dd d0 i →
    ∀ y : sp.W × sp.T, cosetAtState sp d0 (QuotientAddGroup.mk v) i x y →
      sp.AC i j y.1 (QuotientAddGroup.mk v) y.2 =
        scale⁻¹ • toA (U11M8.medOfMeans ε_mom
          (fun k => U11M8.batchMean (batchesC (QuotientAddGroup.mk v) i j x y k)))
  hsplit : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j,
      Nonempty (CosetStageSplit sp d0 v_mom ε_mom p d_mom (QuotientAddGroup.mk v) i
        (batchesC (QuotientAddGroup.mk v) i j) (batchLawC (QuotientAddGroup.mk v) i j))
  hvar : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j x, U11Q.tn (sp.emb v - x) ≤ U11Q.dd d0 i →
    cosetReachable sp d0 (QuotientAddGroup.mk v) i x →
      ∑ y : sp.W × sp.T,
        refWC (QuotientAddGroup.mk v) i j x y *
          ‖ZC (QuotientAddGroup.mk v) i j x y‖ ^ 2 ≤ v_mom
  hmean : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j x, U11Q.tn (sp.emb v - x) ≤ U11Q.dd d0 i →
    cosetReachable sp d0 (QuotientAddGroup.mk v) i x →
      toTh (∑ y : sp.W × sp.T,
          refWC (QuotientAddGroup.mk v) i j x y • ZC (QuotientAddGroup.mk v) i j x y) =
        scale * Θs i j (U11Q.ubar d0 (sp.emb v) x i) ∧
      toA (∑ y : sp.W × sp.T,
          refWC (QuotientAddGroup.mk v) i j x y • ZC (QuotientAddGroup.mk v) i j x y) =
        scale • As i j (U11Q.ubar d0 (sp.emb v) x i)
  hbatch : ∀ v ∈ U11N15.keptBall X R hR sp.ρ, U11Q.tn (sp.emb v) ≤ d0 →
    ∀ i < I, ∀ j x, U11Q.tn (sp.emb v - x) ≤ U11Q.dd d0 i →
    cosetReachable sp d0 (QuotientAddGroup.mk v) i x →
    ∀ k : Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))),
      ∀ A : Set (Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom), MeasurableSet A →
        |(batchLawC (QuotientAddGroup.mk v) i j x k).real A -
          (Measure.pi fun _ : Fin (U11M8.momBatchSize v_mom ε_mom) =>
            U11N3.finLaw (refWC (QuotientAddGroup.mk v) i j x)
              (ZC (QuotientAddGroup.mk v) i j x)).real A| ≤ 1 / 8

/-- Constructs `U11N3.StageBatches` for `U11N15.concreteM hR sp s d0 I` from `MomSpec`. -/
def concreteStageBatches {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (s θ0 d0 p : ℝ)
    {Θs : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → ℝ}
    {As : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → U11N7.En n} {I : ℕ}
    (ms : MomSpec hR sp θ0 d0 p Θs As I) :
    U11N3.StageBatches (d := ms.d_mom) (U11N15.concreteM hR sp s d0 I)
      d0 ms.v_mom ms.ε_mom p I where
  scale := ms.scale
  scale_pos := ms.scale_pos
  toTh := ms.toTh
  toA := ms.toA
  toTh_lip := ms.toTh_lip
  toA_lip := ms.toA_lip
  refW := fun e i j x y => match e with
    | some v => ms.refWC (QuotientAddGroup.mk v.1) i j x y
    | none => U11N3.jointWeight (U11N15.concreteM hR sp s d0 I) none y
  refW_nonneg := fun e i j x y => by
    cases e with
    | some v => exact ms.refWC_nonneg _ i j x y
    | none => exact U11N3.jointWeight_nonneg (U11N15.concreteM hR sp s d0 I) none y
  refW_sum := fun e i j x => by
    cases e with
    | some v =>
      exact (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl).trans (ms.refWC_sum _ i j x)
    | none => exact U11N3.jointWeight_sum (U11N15.concreteM hR sp s d0 I) none
  Z := fun e i j x y => match e with
    | some v => ms.ZC (QuotientAddGroup.mk v.1) i j x y
    | none => 0
  batches := fun e i j x y => match e with
    | some v => ms.batchesC (QuotientAddGroup.mk v.1) i j x y
    | none => fun _ _ => 0
  batchLaw := fun e i j x => match e with
    | some v => ms.batchLawC (QuotientAddGroup.mk v.1) i j x
    | none => fun _ => Measure.dirac (fun _ => 0)
  batchLaw_prob := fun e i j x k => by
    cases e with
    | some v => exact ms.batchLawC_prob _ i j x k
    | none => infer_instance
  th_eq := fun e he i hi j x hx y hy => by
    cases e with
    | none =>
      have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
        le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
      linarith [ms.hbucket_big]
    | some v =>
      exact ms.thC_eq v.1 v.2 he i hi j x hx y hy
  A_eq := fun e he i hi j x hx y hy => by
    cases e with
    | none =>
      have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
        le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
      linarith [ms.hbucket_big]
    | some v =>
      exact ms.AC_eq v.1 v.2 he i hi j x hx y hy

/-- Constructs a `U11N14.MoMLink` witness for `U11N15.concreteM hR sp s d0 I` from `MomSpec`. -/
theorem momLink_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    (s θ0 d0 p : ℝ)
    {Θs : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → ℝ}
    {As : ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → U11N7.En n} {I : ℕ}
    (ms : MomSpec hR sp θ0 d0 p Θs As I) :
    Nonempty (U11N14.MoMLink (U11N15.concreteM hR sp s d0 I) θ0 d0 p Θs As I) := by
  refine ⟨{
    d_mom := ms.d_mom
    v_mom := ms.v_mom
    ε_mom := ms.ε_mom
    B := concreteStageBatches hR sp s θ0 d0 p ms
    hv := ms.hv
    hε := ms.hε
    hε3 := ms.hε3
    hsplit := fun e he i hi j => by
      cases e with
      | none =>
        have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
          le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
        linarith [ms.hbucket_big]
      | some v =>
        obtain ⟨cs⟩ := ms.hsplit v.1 v.2 he i hi j
        exact ⟨{
          WBefore := cs.WBefore
          WBatch := cs.WBatch
          TBefore := cs.TBefore
          TBatch := cs.TBatch
          eW := cs.eW
          eT := cs.eT
          μBefore := cs.μBefore
          μBatch := cs.μBatch
          μBatch_nonneg := cs.μBatch_nonneg
          μBatch_sum := cs.μBatch_sum
          μ_prod := fun a => (concreteM_μ hR sp s d0 I a).trans (cs.μ_prod a)
          xiBefore := cs.xiBefore
          xi_eq := fun y => cs.xi_eq y
          lamBefore := cs.lamBefore
          lamBatch := cs.lamBatch
          lamBatch_nonneg := cs.lamBatch_nonneg
          lamBatch_sum := cs.lamBatch_sum
          lam_prod := fun a τ => (concreteM_lam_some hR sp s d0 I a v τ).trans (cs.lam_prod a τ)
          batchFn := cs.batchFn
          batches_eq := fun x y hy k => cs.batches_eq x y hy k
          batchLaw_eq := fun x k => cs.batchLaw_eq x k }⟩
    hvar := fun e he i hi j x hx hreach => by
      cases e with
      | none =>
        have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
          le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
        linarith [ms.hbucket_big]
      | some v =>
        exact ms.hvar v.1 v.2 he i hi j x hx
          ((concreteM_reachable_some hR sp s d0 I v i x).1 hreach)
    hmean := fun e he i hi j x hx hreach => by
      cases e with
      | none =>
        have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
          le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
        linarith [ms.hbucket_big]
      | some v =>
        exact ms.hmean v.1 v.2 he i hi j x hx
          ((concreteM_reachable_some hR sp s d0 I v i x).1 hreach)
    hbatch := fun e he i hi j x hx hreach k A hA => by
      cases e with
      | none =>
        have h1 : ‖sp.b ⟨0, sp.hd⟩‖ ≤ d0 :=
          le_trans (le_of_eq (concreteM_tn_none hR sp s d0 I).symm) he
        linarith [ms.hbucket_big]
      | some v =>
        exact ms.hbatch v.1 v.2 he i hi j x hx
          ((concreteM_reachable_some hR sp s d0 I v i x).1 hreach) k A hA }⟩

/-! ## Concrete `RoundLinkNP` witness (`roundLinkNP_concrete`) -/

/-- Builds a `U11N14.RoundLinkNP` witness for `U11N15.concreteM` and `U11N15.concreteUOf`
directly from `U11N15.concreteRoundData`, with rounding basis `b = sp.b`. -/
def roundLinkNP_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (hR : 0 < R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : U11N15.RoundSpec P X R S_cnt n d) {s : ℝ} (hs : 0 < s) (d0 : ℝ) (I : ℕ)
    (hAlg : U11N15.Lemma194Alg Q sp hR d0 I) :
    U11N14.RoundLinkNP (d := d) Q
      (U11N15.concreteM hR sp s d0 I) (U11N15.concreteUOf Q sp hR d0 I hAlg) s d0 I :=
  letI : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  let RD := U11N15.concreteRoundData hR sp (U11N15.sPos_pos s) d0 I
  { b := sp.b
    hb := sp.hb
    cos := RD.cos
    ev_cos := RD.ev_cos
    dec_def := RD.dec_def
    bucket := RD.bucket
    bucket_th := RD.bucket_th
    bucket_dec := RD.bucket_dec
    gv := RD.gv
    s_pos := hs
    gv_mem := RD.gv_mem
    gv_inj := RD.gv_inj
    nu_ge := fun e he =>
      le_trans
        (le_of_eq (congrArg (fun t => (U11M2.dGauss t (U11M7.groupG X R) (RD.gv e)).toReal)
          (U11N15.sPos_eq_of_pos hs).symm))
        (RD.nu_ge e he)
    bucket_mass := by
      convert
        (le_trans
          (le_of_eq (congrArg (fun x => (1 : ℝ) - x)
            (Finset.sum_congr rfl fun e _ =>
              congrArg (fun t => (U11M2.dGauss t (U11M7.groupG X R) (RD.gv e)).toReal)
                (U11N15.sPos_eq_of_pos hs).symm)))
          RD.bucket_mass)
      rfl
    dec_succ := fun a e he => by
      rw [U11N15.law_concreteUOf Q sp hR d0 I hAlg a]
      exact RD.dec_succ a e he }

/-! ## Closing statements for `U11N15.decoderRoundData_concrete` -/

/-- Derives `U11N12.I_Babai` on round `(r, S)` of `U11N15.decoderRoundData_concrete F` from
`U11N14.hBab_of` and `roundLinkNP_concrete`. -/
theorem hBab_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n d)
    (r : ℝ) (S : U11M3.Sampler X)
    (hs : 0 < F.sOf r)
    {m0 : ℝ} (hm0 : 0 < m0)
    (hmi : ∀ i : Fin d, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F.spec r S).b i‖)
    (hB : Real.sqrt (S_cnt : ℝ) / m0 ≤ F.B) :
    U11N12.I_Babai ((U11N15.decoderRoundData_concrete F).M r S)
      (U11N15.decoderRoundData_concrete F).B :=
  U11N14.hBab_of (U11N15.decoderRoundData_concrete F) r S F.hR
    (roundLinkNP_concrete Q F.hR (F.spec r S) hs F.d0 F.I (F.hAlg r S))
    hm0 hmi hB

/-- Derives `U11N12.I_MoMFail` on round `(r, S)` of `U11N15.decoderRoundData_concrete F` from
`U11N14.hMoM_of` and `momLink_concrete`. -/
theorem hMoM_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n d)
    (r : ℝ) (S : U11M3.Sampler X)
    (hf0 : 0 < F.f0) (hf1 : F.f0 ≤ 1 / 4) (hε0 : 0 < F.ε0) (hε1 : F.ε0 ≤ 1 / 4)
    (hN1 : 2 * Real.log (5 / F.ε0) / F.f0 ≤ (F.N1 : ℝ))
    (ms : MomSpec F.hR (F.spec r S) F.θ0 F.d0
      (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I) :
    U11N12.I_MoMFail ((U11N15.decoderRoundData_concrete F).M r S) F.θ0 F.d0
      (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) (F.Θs r S) (F.As r S) F.I :=
  U11N14.hMoM_of (U11N15.decoderRoundData_concrete F) r S hf0 hf1 hε0 hε1 hN1
    (momLink_concrete F.hR (F.spec r S) (F.sOf r) F.θ0 F.d0
      (F.ε0 / (5 * ((F.I : ℝ) + 1) * (F.N1 : ℝ))) ms)

/-- Derives `U11N12.I_Lemma213e` on round `(r, S)` of `U11N15.decoderRoundData_concrete F` from
`U11N14.hL213e_of`. -/
theorem hL213e_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d : ℕ} [NeZero S_cnt]
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d)
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (r : ℝ) (S : U11M3.Sampler X)
    {C m' ε' : ℝ}
    (hn : 16 ≤ n_slot) (h2N : 2 * N_slot ≤ n_slot) (hN : 2 ≤ N_slot)
    (hC : 12 ≤ C) (hm' : 0 < m') (hε'pos : 0 < ε')
    (hϖ : ∀ i j u, U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hε' : ∀ i j u, U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
    (hmatch : ∀ i j u, U11Q.tn u ≤ 1 →
      F.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = F.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = F.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hb : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (hc : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε')
    (hsm : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth)
    (hspan : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤)
    (hgap : ∀ i j u, U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|) :
    U11N12.I_Lemma213e (U11N15.decoderRoundData_concrete F).θ0
      ((U11N15.decoderRoundData_concrete F).Θs r S)
      ((U11N15.decoderRoundData_concrete F).As r S) :=
  U11N14.hL213e_of (U11N15.decoderRoundData_concrete F) NM r S
    hn h2N hN hC hm' hε'pos hϖ hε' hmatch hb hc hsm hspan hgap

end U11N16

end
