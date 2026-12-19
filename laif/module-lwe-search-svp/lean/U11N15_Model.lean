import Mathlib
import U11N1_Main
import U11N3_FinProb
import U11N7_Main
import U11N12_Adapters
import U11N13_FailLe
import U11N15_Trunc

/-!
# Concrete round decoder model, explicit coset decoder, and `RoundLink` construction

Given a concrete specification `RoundSpec` of one round (finite random-choice and run-outcome
spaces, a linearly independent lattice basis `b` for nearest-plane rounding, a truncation radius
`ρ` on `G = R⁻¹ X*`, an additive slot embedding sending `X*` into `MlweJ.lat b` and injective on
`G`, and coset-dependent run weights and stage estimates):

* `Dmodel` builds the explicit coset-invariant decoder `U11M2.Decoder (dualX X)` whose output on
  each coset `v + X*` is the finite discrete distribution `U11N3.finLaw` of the rounded run
  outputs;
* `Lemma194Alg` names the single classical realization hypothesis ([1, Lemma 19.4]) asserting
  `Q.IsAlg (Dmodel ... a)` for every choice `a`;
* `concreteUOf` realizes `Dmodel` through `Q.realize`;
* `concreteRoundData` and `concreteM` build the round's `U11N7.RoundData` and
  `U11Q.DecoderModel` via `U11N7.toDecoderModel`, nearest-plane rounding `U11N1.np`, and the
  truncated Gaussian + tail-bucket weights `truncWeights`;
* `roundLink_concrete` proves `U11N13.I_RoundDataLink` and `failLe_concrete` deduces
  `U11N12.I_FailLe`.
-/

noncomputable section

open MeasureTheory Real Finset Classical
open scoped ENNReal

namespace U11N15

/-- The quotient `ℝ^n / X*` of dual-space cosets modulo `dualX X`. -/
abbrev Coset {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) : Type :=
  U11M2.Eu P.n ⧸ U11M7.dualX X

/-- Concrete algorithmic specification of one round on module lattice `X`, discretization `R`,
`S_cnt` slots in `ℝ^n`, and rounding lattice rank `d`. All run probabilities and stage estimates
depend on the error only through its coset in `ℝ^n / X*`. -/
structure RoundSpec (P : MlweC.Par) [NeZero P.N] (X : U11M3.ModLat P)
    (R S_cnt n d : ℕ) [NeZero S_cnt] where
  /-- Finite space of random choices `ω`. -/
  W : Type
  /-- Finite space of run outcomes `τ`. -/
  T : Type
  [fW : Fintype W]
  [fT : Fintype T]
  /-- Probability weights on random choices. -/
  μ : W → ℝ
  μ_nonneg : ∀ a, 0 ≤ μ a
  μ_sum : ∑ a, μ a = 1
  /-- Lattice basis used by nearest-plane rounding. -/
  b : Fin d → U11N7.En n
  hb : LinearIndependent ℝ b
  hd : 1 ≤ d
  /-- Truncation radius for kept errors in `G = R⁻¹ X*`. -/
  ρ : ℝ
  /-- Additive embedding of dual-space errors into slot vectors. -/
  emb : U11M2.Eu P.n →+ (Fin S_cnt → U11N7.En n)
  /-- Every dual lattice vector embeds into `(MlweJ.lat b)^S_cnt`. -/
  emb_dual : ∀ w ∈ U11M7.dualX X, ∀ j, emb w j ∈ MlweJ.lat b
  /-- The slot embedding separates distinct points of `G = R⁻¹ X*`. -/
  emb_inj : ∀ v₁ ∈ U11M7.groupG X R, ∀ v₂ ∈ U11M7.groupG X R, emb v₁ = emb v₂ → v₁ = v₂
  /-- Run-outcome weights depending only on the choice and the error coset modulo `X*`. -/
  lamC : W → Coset X → T → ℝ
  lamC_nonneg : ∀ a c τ, 0 ≤ lamC a c τ
  lamC_sum : ∀ a c, ∑ τ, lamC a c τ = 1
  /-- Stage scalar estimates depending only on the choice, error coset, and run outcome. -/
  thC : ℕ → Fin S_cnt → W → Coset X → T → ℝ
  /-- Stage vector estimates depending only on the choice, error coset, and run outcome. -/
  AC : ℕ → Fin S_cnt → W → Coset X → T → U11N7.En n

attribute [instance] RoundSpec.fW RoundSpec.fT

/-- Nearest-plane rounding fixes the origin for every linearly independent basis. -/
lemma np_zero_of_linIndep {n d : ℕ} (b : Fin d → U11N7.En n) (hb : LinearIndependent ℝ b) :
    U11N1.np b 0 = 0 :=
  (U11N1.np_spec b hb).2.2 0 (Submodule.zero_mem _) 0 fun i => by
    rw [sub_zero, norm_zero]
    exact mul_pos (by norm_num) (U11N1.gramSchmidt_norm_pos b hb i)

/-- Chosen representative of a coset in `ℝ^n / X*`. -/
def cosRep {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (c : Coset X) : U11M2.Eu P.n :=
  Quotient.out c

/-- Every vector differs from its chosen coset representative by an element of `dualX X`. -/
lemma sub_cosRep_mem_dualX {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (v : U11M2.Eu P.n) :
    v - cosRep (QuotientAddGroup.mk v : Coset X) ∈ U11M7.dualX X := by
  have hq : (QuotientAddGroup.mk (cosRep (QuotientAddGroup.mk v : Coset X)) : Coset X) =
      QuotientAddGroup.mk v :=
    QuotientAddGroup.out_eq' (QuotientAddGroup.mk v : Coset X)
  have hmem : -(cosRep (QuotientAddGroup.mk v : Coset X)) + v ∈ U11M7.dualX X :=
    QuotientAddGroup.eq.1 hq
  simpa [sub_eq_add_neg, add_comm] using hmem

/-- Slot-space coset representative for a coset `c ∈ ℝ^n / X*`. -/
def cosC {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (c : Coset X) : Fin S_cnt → U11N7.En n :=
  sp.emb (cosRep c)

/-- Final stage state `ξ_I` of a coset run `(a, c, τ)`. -/
def xiC {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (d0 : ℝ) (I : ℕ) (a : sp.W) (c : Coset X) (τ : sp.T) :
    Fin S_cnt → U11N7.En n :=
  U11Q.xiSeq d0 (fun i j => sp.thC i j a c τ) (fun i j => sp.AC i j a c τ) I

/-- Nearest-plane rounded slot output of a coset run `(a, c, τ)`. -/
def decSlot {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (d0 : ℝ) (I : ℕ) (a : sp.W) (c : Coset X) (τ : sp.T) :
    Fin S_cnt → U11N7.En n :=
  fun j => cosC sp c j - U11N1.np sp.b (cosC sp c j - xiC sp d0 I a c τ j)

/-- Partial left inverse of `sp.emb` on `keptBall X R hR sp.ρ`, mapping a slot vector back to
the unique kept dual-group vector embedding to it (or `0` outside the kept image). -/
def outVec {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (y : Fin S_cnt → U11N7.En n) :
    U11M2.Eu P.n :=
  if h : ∃ v ∈ keptBall X R hR sp.ρ, sp.emb v = y then
    Classical.choose h
  else
    0

/-- `outVec` recovers every kept vector `v ∈ keptBall X R hR sp.ρ` from `sp.emb v`. -/
lemma outVec_emb {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ}
    [NeZero S_cnt] (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R)
    {v : U11M2.Eu P.n} (hv : v ∈ keptBall X R hR sp.ρ) :
    outVec sp hR (sp.emb v) = v := by
  have hex : ∃ v' ∈ keptBall X R hR sp.ρ, sp.emb v' = sp.emb v := ⟨v, hv, rfl⟩
  unfold outVec
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  exact sp.emb_inj _ (keptBall_subset_groupG X R hR sp.ρ hspec.1) _
    (keptBall_subset_groupG X R hR sp.ρ hv) hspec.2

/-- Explicit coset-invariant decoder `U11M2.Decoder (dualX X)` of the round model at choice `a`:
on input vector `v`, evaluates the coset `c = v + X*` and outputs the finite law `U11N3.finLaw`
of `outVec (decSlot a c τ)` under `sp.lamC a c`. -/
def Dmodel {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (d0 : ℝ) (I : ℕ) (a : sp.W) :
    U11M2.Decoder (U11M7.dualX X) where
  out v :=
    let c : Coset X := QuotientAddGroup.mk v
    U11N3.finLaw (sp.lamC a c) (fun τ => outVec sp hR (decSlot sp d0 I a c τ))
  prob v :=
    let c : Coset X := QuotientAddGroup.mk v
    U11N3.finLaw_isProbabilityMeasure (sp.lamC_nonneg a c) (sp.lamC_sum a c) _
  coset v w hw := by
    have hq : (QuotientAddGroup.mk (v + w) : Coset X) = QuotientAddGroup.mk v :=
      QuotientAddGroup.mk_add_of_mem v hw
    dsimp only
    rw [hq]

/-- Exact formula for the pointwise decoding probability of `Dmodel`. -/
lemma Dmodel_p {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (d0 : ℝ) (I : ℕ)
    (a : sp.W) (v : U11M2.Eu P.n) :
    (Dmodel sp hR d0 I a).p v =
      ∑ τ : sp.T, sp.lamC a (QuotientAddGroup.mk v) τ *
        U11Q.ind (outVec sp hR (decSlot sp d0 I a (QuotientAddGroup.mk v) τ) = v) := by
  unfold U11M2.Decoder.p Dmodel
  dsimp only
  rw [U11N3.finLaw_real_apply (sp.lamC_nonneg a _) _ (measurableSet_singleton v)]
  simp only [U11Q.prob, Set.mem_singleton_iff]

/-- Realization of explicit classical coset decoders ([1, Lemma 19.4]): for every random choice
`a`, the finite-run coset decoder `Dmodel sp hR d0 I a` is an algorithm output law recognized by
`Q.IsAlg`, so `Q.realize` produces a decoder realizing it. -/
def Lemma194Alg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (d0 : ℝ) (I : ℕ) : Prop :=
  ∀ a : sp.W, Q.IsAlg (Dmodel sp hR d0 I a)

/-- Realized quantum decoder family obtained by applying `Q.realize` to `Dmodel` under
`Lemma194Alg`. -/
def concreteUOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (d0 : ℝ) (I : ℕ)
    (hAlg : Lemma194Alg Q sp hR d0 I) (a : sp.W) : Q.UDec :=
  Classical.choose (Q.realize (Dmodel sp hR d0 I a) (hAlg a))

/-- The output law of `concreteUOf` agrees identically with `Dmodel`. -/
lemma law_concreteUOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (hR : 0 < R) (d0 : ℝ) (I : ℕ)
    (hAlg : Lemma194Alg Q sp hR d0 I) (a : sp.W) :
    Q.law (concreteUOf Q sp hR d0 I hAlg a) = Dmodel sp hR d0 I a :=
  Classical.choose_spec (Q.realize (Dmodel sp hR d0 I a) (hAlg a))

/-- Positive width guard: returns `s` when `0 < s`, and `1` otherwise. -/
def sPos (s : ℝ) : ℝ := if 0 < s then s else 1

lemma sPos_pos (s : ℝ) : 0 < sPos s := by
  unfold sPos
  split_ifs with h
  · exact h
  · exact one_pos

lemma sPos_eq_of_pos {s : ℝ} (hs : 0 < s) : sPos s = s := by
  simp [sPos, hs]

/-- Concrete `U11N7.RoundData` built from a `RoundSpec` at positive width `s`:
uses nearest-plane rounding `U11N1.np sp.b`, ball-truncated discrete Gaussian weights
`truncWeights` on `keptBall X R hR sp.ρ` with tail bucket `none`, and coset decoder `Dmodel`. -/
def concreteRoundData {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (hR : 0 < R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) {s : ℝ} (hs : 0 < s) (d0 : ℝ) (I : ℕ) :
    letI : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
    U11N7.RoundData S_cnt n d P.n (U11M7.dualX X) (U11M7.groupG X R) s d0 I :=
  letI : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  { Ω0 := sp.W
    Ωe := Option {v // v ∈ keptBall X R hR sp.ρ}
    Ωt := sp.T
    W := sp.W
    Err := Option {v // v ∈ keptBall X R hR sp.ρ}
    T := sp.T
    p0 := sp.μ
    pe := truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ)
    pt := fun a e τ => match e with
      | some v => sp.lamC a (QuotientAddGroup.mk v.1) τ
      | none => sp.lamC a 0 τ
    p0_nonneg := sp.μ_nonneg
    p0_sum := sp.μ_sum
    pe_nonneg := truncWeights_nonneg (U11M7.groupG X R) hs (keptBall X R hR sp.ρ)
      (fun _ hv => keptBall_subset_groupG X R hR sp.ρ hv)
    pe_sum := truncWeights_sum (U11M7.groupG X R) s (keptBall X R hR sp.ρ)
    pt_nonneg := fun a e τ => by
      cases e with
      | some v => exact sp.lamC_nonneg a (QuotientAddGroup.mk v.1) τ
      | none => exact sp.lamC_nonneg a 0 τ
    pt_sum := fun a e => by
      cases e with
      | some v => exact sp.lamC_sum a (QuotientAddGroup.mk v.1)
      | none => exact sp.lamC_sum a 0
    w := id
    er := id
    run := fun _ _ => id
    ev := fun e => match e with
      | some v => sp.emb v.1
      | none => fun _ => sp.b ⟨0, sp.hd⟩
    th := fun i j a e τ => match e with
      | some v => sp.thC i j a (QuotientAddGroup.mk v.1) τ
      | none => 0
    A := fun i j a e τ => match e with
      | some v => sp.AC i j a (QuotientAddGroup.mk v.1) τ
      | none => 0
    dec := fun e x j =>
      let c := match e with
        | some v => cosC sp (QuotientAddGroup.mk v.1)
        | none => 0
      c j - U11N1.np sp.b (c j - x j)
    b := sp.b
    np := U11N1.np sp.b
    hNP := U11N12.adapt_NP sp.b sp.hb
    cos := fun e => match e with
      | some v => cosC sp (QuotientAddGroup.mk v.1)
      | none => 0
    ev_cos := fun e j => by
      cases e with
      | some v =>
        change sp.emb v.1 j - sp.emb (cosRep (QuotientAddGroup.mk v.1 : Coset X)) j ∈
          MlweJ.lat sp.b
        have hsub : sp.emb v.1 j - sp.emb (cosRep (QuotientAddGroup.mk v.1 : Coset X)) j =
            sp.emb (v.1 - cosRep (QuotientAddGroup.mk v.1 : Coset X)) j := by
          rw [map_sub]
          rfl
        rw [hsub]
        exact sp.emb_dual _ (sub_cosRep_mem_dualX v.1) j
      | none =>
        change sp.b ⟨0, sp.hd⟩ - 0 ∈ MlweJ.lat sp.b
        rw [sub_zero]
        exact Submodule.subset_span ⟨⟨0, sp.hd⟩, rfl⟩
    dec_def := fun _ _ _ => rfl
    bucket := fun e => e = none
    bucket_th := fun e he _ _ _ _ => by
      subst he
      exact le_rfl
    bucket_dec := fun e he h => by
      subst he
      have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne S_cnt)⟩
      change (0 : U11N7.En n) - U11N1.np sp.b (0 - 0) = sp.b ⟨0, sp.hd⟩ at h0
      rw [sub_zero, np_zero_of_linIndep sp.b sp.hb, sub_zero] at h0
      exact sp.hb.ne_zero ⟨0, sp.hd⟩ h0.symm
    Dec := Dmodel sp hR d0 I
    gv := fun e => match e with
      | some v => v.1
      | none => 0
    s_pos := hs
    gv_mem := fun e he => by
      cases e with
      | none => exact absurd rfl he
      | some v => exact keptBall_subset_groupG X R hR sp.ρ v.2
    gv_inj := fun e e' he he' hgv => by
      cases e with
      | none => exact absurd rfl he
      | some v =>
        cases e' with
        | none => exact absurd rfl he'
        | some v' =>
          exact congrArg Option.some (Subtype.ext hgv)
    nu_ge := fun e he => by
      cases e with
      | none => exact absurd rfl he
      | some v =>
        rw [show (∑ o, truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) o *
              U11Q.ind (id o = some v)) =
            truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) (some v) from
          U11N13.push_id _ (some v)]
        exact le_rfl
    bucket_mass := by
      refine le_of_eq ?_
      trans (truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) none)
      · change 1 - _ = 1 - ∑ v : {v // v ∈ keptBall X R hR sp.ρ},
            (U11M2.dGauss s (U11M7.groupG X R) v.1).toReal
        refine congrArg (fun x => (1 : ℝ) - x) ?_
        rw [Finset.sum_filter, Fintype.sum_option]
        rw [ite_eq_right
          (show ¬ ¬ ((none : Option {v // v ∈ keptBall X R hR sp.ρ}) = none) from not_not.mpr rfl),
          zero_add]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact ite_eq_left (Option.some_ne_none v)
      · symm
        rw [Finset.sum_filter, Fintype.sum_option]
        rw [ite_eq_left (rfl : (none : Option {v // v ∈ keptBall X R hR sp.ρ}) = none)]
        rw [show (∑ o, truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) o *
              U11Q.ind (id o = none)) =
            truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) none from
          U11N13.push_id _ none]
        refine (congrArg (truncWeights (U11M7.groupG X R) s (keptBall X R hR sp.ρ) none + ·) ?_).trans
          (add_zero _)
        refine Finset.sum_eq_zero fun v _ => ?_
        exact ite_eq_right (Option.some_ne_none v)
    dec_succ := fun a e he => by
      cases e with
      | none => exact absurd rfl he
      | some v =>
        dsimp only
        rw [Dmodel_p]
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [show (∑ o, sp.lamC a (QuotientAddGroup.mk v.1) o * U11Q.ind (id o = τ)) =
            sp.lamC a (QuotientAddGroup.mk v.1) τ from U11N13.push_id _ τ]
        refine mul_le_mul_of_nonneg_left (U11Q.ind_mono fun hdec => ?_) (sp.lamC_nonneg a _ τ)
        have hout := congrArg (outVec sp hR) hdec
        rw [outVec_emb sp hR v.2] at hout
        exact hout }

/-- Concrete finite decoder model of a round, constructed via `U11N7.toDecoderModel` from
`concreteRoundData` at width `sPos s`. -/
@[reducible] def concreteM {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (hR : 0 < R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ) :
    U11Q.DecoderModel S_cnt (U11N7.En n) :=
  letI : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  U11N7.toDecoderModel (concreteRoundData hR sp (sPos_pos s) d0 I)

/-- `I_RoundDataLink` for the concrete round model `concreteM` and realized quantum decoders
`concreteUOf`, proved from `U11N1.np_spec` (`I_NP`), ball truncation on `G = R⁻¹ X*`, discrete
Gaussian weight domination, and `Q.realize` under `Lemma194Alg`. -/
theorem roundLink_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (hR : 0 < R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) {s : ℝ} (hs : 0 < s) (d0 : ℝ) (I : ℕ)
    (hAlg : Lemma194Alg Q sp hR d0 I) :
    U11N13.I_RoundDataLink (d := d) Q
      (concreteM hR sp s d0 I) (concreteUOf Q sp hR d0 I hAlg) s d0 I := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  have hL : U11N13.RoundLink (d := d) Q
      (concreteM hR sp s d0 I) (concreteUOf Q sp hR d0 I hAlg) (sPos s) d0 I :=
    U11N13.roundLink_of_roundData
      (concreteRoundData hR sp (sPos_pos s) d0 I)
      (concreteUOf Q sp hR d0 I hAlg)
      (law_concreteUOf Q sp hR d0 I hAlg)
  have htrans : ∀ s', sPos s = s' →
      U11N13.RoundLink (d := d) Q
        (concreteM hR sp s d0 I) (concreteUOf Q sp hR d0 I hAlg) s' d0 I := by
    rintro _ rfl
    exact hL
  exact ⟨htrans s (sPos_eq_of_pos hs)⟩

/-- Direct failure-probability dominance `U11N12.I_FailLe` for `concreteM` and `concreteUOf`,
obtained from `roundLink_concrete` via `U11N13.failLe_of_roundLink`. -/
theorem failLe_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) (hR : 0 < R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (sp : RoundSpec P X R S_cnt n d) {s : ℝ} (hs : 0 < s) (d0 : ℝ) (I : ℕ)
    (hAlg : Lemma194Alg Q sp hR d0 I) :
    U11N12.I_FailLe (concreteM hR sp s d0 I)
      (fun a => Q.law (concreteUOf Q sp hR d0 I hAlg a))
      (U11M7.groupG X R) s d0 I :=
  U11N13.failLe_of_roundLink (d := d) (concreteM hR sp s d0 I)
    (concreteUOf Q sp hR d0 I hAlg) hR (roundLink_concrete Q hR sp hs d0 I hAlg)

end U11N15

end
