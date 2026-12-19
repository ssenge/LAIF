import Mathlib
import U11N13_NearR2
import U11N15_Model

/-!
# Concrete `DecoderRoundData` and discharge of `hRoundLink`

Bundles the round parameters and concrete round specifications `spec r S : RoundSpec` together
with the single classical realization hypothesis `Lemma194Alg` ([1, Lemma 19.4]) into
`ConcreteRoundFamily`, constructs `decoderRoundData_concrete : U11N12.DecoderRoundData` with
`D.M r S = concreteM ...` and `D.UOf r S = concreteUOf ...`, and proves the corollary
`hRoundLink_of_concrete` discharging `U11N13.I_RoundDataLink` for every round.
-/

noncomputable section

namespace U11N15

/-- Concrete round-family parameters for `U11N12.DecoderRoundData` with `M` and `UOf` determined
by the round specifications `spec r S` and the realization hypothesis `hAlg` ([1, Lemma 19.4]). -/
structure ConcreteRoundFamily (P : MlweC.Par) [NeZero P.N] (X : U11M3.ModLat P)
    (R : ℕ) (Q : U11M7.QInterface X R)
    (S_cnt n d : ℕ) [NeZero S_cnt] where
  hR : 0 < R
  step : ℝ → ℝ
  sOf : ℝ → ℝ
  rMin : ℝ
  hi : ℝ
  N : ℕ
  I : ℕ
  N1 : ℕ
  θ0 : ℝ
  d0 : ℝ
  B : ℝ
  q0 : ℝ
  f0 : ℝ
  ε0 : ℝ
  spec : ℝ → U11M3.Sampler X → RoundSpec P X R S_cnt n d
  hAlg : ∀ r S, Lemma194Alg Q (spec r S) hR d0 I
  Θs : ℝ → U11M3.Sampler X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → ℝ
  As : ℝ → U11M3.Sampler X → ℕ → Fin S_cnt → (Fin S_cnt → U11N7.En n) → U11N7.En n
  nearP : (Σ (r : ℝ) (S : U11M3.Sampler X),
    (concreteM hR (spec r S) (sOf r) d0 I).W ×
      (Fin N1 → (concreteM hR (spec r S) (sOf r) d0 I).Err ×
        (concreteM hR (spec r S) (sOf r) d0 I).T)) → ℝ
  nearP_nonneg : ∀ g, 0 ≤ nearP g
  nearP_le_one : ∀ g, nearP g ≤ 1

/-- Concrete `U11N12.DecoderRoundData` whose model field `M` is `concreteM` and whose realized
quantum decoder field `UOf` is `concreteUOf`. -/
def decoderRoundData_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n d) :
    U11N12.DecoderRoundData P X R Q S_cnt (U11N7.En n) where
  step := F.step
  sOf := F.sOf
  rMin := F.rMin
  hi := F.hi
  N := F.N
  I := F.I
  N1 := F.N1
  θ0 := F.θ0
  d0 := F.d0
  B := F.B
  q0 := F.q0
  f0 := F.f0
  ε0 := F.ε0
  M := fun r S => concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I
  UOf := fun r S => concreteUOf Q (F.spec r S) F.hR F.d0 F.I (F.hAlg r S)
  Θs := F.Θs
  As := F.As
  nearP := F.nearP
  nearP_nonneg := F.nearP_nonneg
  nearP_le_one := F.nearP_le_one

/-- The `M` field of `decoderRoundData_concrete F` is `concreteM`. -/
lemma decoderRoundData_concrete_M {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n d) (r : ℝ) (S : U11M3.Sampler X) :
    (decoderRoundData_concrete F).M r S = concreteM F.hR (F.spec r S) (F.sOf r) F.d0 F.I :=
  rfl

/-- The `UOf` field of `decoderRoundData_concrete F` is `concreteUOf`. -/
lemma decoderRoundData_concrete_UOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n d) (r : ℝ) (S : U11M3.Sampler X) :
    (decoderRoundData_concrete F).UOf r S =
      concreteUOf Q (F.spec r S) F.hR F.d0 F.I (F.hAlg r S) :=
  rfl

/-- Corollary discharging `U11N13.I_RoundDataLink` for every round of
`decoderRoundData_concrete F` whenever `F.sOf r > 0` for `r ≥ F.rMin`. -/
theorem hRoundLink_of_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n d)
    (hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r) :
    ∀ r, (decoderRoundData_concrete F).rMin ≤ r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) (decoderRoundData_concrete F).hi
          (decoderRoundData_concrete F).N →
        U11N13.I_RoundDataLink (d := d) Q
          ((decoderRoundData_concrete F).M r S)
          ((decoderRoundData_concrete F).UOf r S)
          ((decoderRoundData_concrete F).sOf r)
          (decoderRoundData_concrete F).d0
          (decoderRoundData_concrete F).I :=
  fun r hr S _ =>
    roundLink_concrete Q F.hR (F.spec r S) (hspos r hr) F.d0 F.I (F.hAlg r S)

/-- Corollary discharging `U11N13.I_RoundDataLink` for `decoderRoundData_concrete F` after
equipping `nearP` with `U11N13.withNearP` from an Algorithm 21.11 family `NM`. -/
theorem hRoundLink_of_concrete_withNearP {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R : ℕ} {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n_slot d)
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r) :
    ∀ r, (U11N13.withNearP (decoderRoundData_concrete F) NM).rMin ≤ r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ))
          (U11N13.withNearP (decoderRoundData_concrete F) NM).hi
          (U11N13.withNearP (decoderRoundData_concrete F) NM).N →
        U11N13.I_RoundDataLink (d := d) Q
          ((U11N13.withNearP (decoderRoundData_concrete F) NM).M r S)
          ((U11N13.withNearP (decoderRoundData_concrete F) NM).UOf r S)
          ((U11N13.withNearP (decoderRoundData_concrete F) NM).sOf r)
          (U11N13.withNearP (decoderRoundData_concrete F) NM).d0
          (U11N13.withNearP (decoderRoundData_concrete F) NM).I :=
  hRoundLink_of_concrete F hspos

/-- Direct `U11N12.I_FailLe` corollary for every round of `decoderRoundData_concrete F`. -/
theorem failLe_of_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (F : ConcreteRoundFamily P X R Q S_cnt n d)
    (hspos : ∀ r, F.rMin ≤ r → 0 < F.sOf r) :
    ∀ r, (decoderRoundData_concrete F).rMin ≤ r →
      ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) (decoderRoundData_concrete F).hi
          (decoderRoundData_concrete F).N →
        U11N12.I_FailLe ((decoderRoundData_concrete F).M r S)
          (fun a => Q.law ((decoderRoundData_concrete F).UOf r S a))
          (U11M7.groupG X R)
          ((decoderRoundData_concrete F).sOf r)
          (decoderRoundData_concrete F).d0
          (decoderRoundData_concrete F).I :=
  fun r hr S hS =>
    U11N13.failLe_of_roundData (d := d) (decoderRoundData_concrete F) r S F.hR
      (hRoundLink_of_concrete F hspos r hr S hS)

end U11N15

end
