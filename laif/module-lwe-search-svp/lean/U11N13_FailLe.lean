import Mathlib
import U11N7_Main
import U11N12_Adapters

/-!
# Failure-probability dominance from finite round data

Connects the finite decoder model `D.M r S` and realized quantum decoders `D.UOf r S` of
`U11N12.DecoderRoundData` to `U11N7.RoundData` on the discretized dual group `G = R⁻¹ X*`.
From a `RoundLink` witness (nearest-plane rounding on a lattice basis, tail bucket, error
embedding into `G`, Gaussian mass domination, and pointwise decoder success domination),
constructs a `U11N7.RoundData` whose `toDecoderModel` agrees identically with `D.M r S` and
concludes `U11N12.I_FailLe` via `U11N7.RoundData.fail_le`.
-/

noncomputable section

open Finset Classical

namespace U11N13

/-- Pushforward of finite weights along the identity map recovers the original weights. -/
lemma push_id {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (a : Ω) :
    U11N7.push p id a = p a := by
  unfold U11N7.push
  rw [Finset.sum_eq_single a]
  · simp [U11Q.ind]
  · intro o _ hoa
    simp [U11Q.ind, hoa]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Round-data structure linking a finite decoder model `M` and a family of realized quantum
decoders `UOf` at width `s` to a `U11N7.RoundData` on `G = R⁻¹ X*`. -/
structure RoundLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (M : U11Q.DecoderModel S_cnt (U11N7.En n))
    (UOf : M.W → Q.UDec) (s d0 : ℝ) (I : ℕ) where
  /-- Lattice basis used by nearest-plane rounding. -/
  b : Fin d → U11N7.En n
  /-- Nearest-plane rounding map. -/
  np : U11N7.En n → U11N7.En n
  /-- Nearest-plane specification for `(b, np)`. -/
  hNP : U11N7.I_NP b np
  /-- Coset representative of each error modulo `lat b`. -/
  cos : M.Err → Fin S_cnt → U11N7.En n
  ev_cos : ∀ e j, M.ev e j - cos e j ∈ MlweJ.lat b
  dec_def : ∀ e x j, M.dec e x j = cos e j - np (cos e j - x j)
  /-- Truncation bucket of tail errors. -/
  bucket : M.Err → Prop
  bucket_th : ∀ e, bucket e → ∀ i j a τ, M.th i j a e τ ≤ 0
  bucket_dec : ∀ e, bucket e → M.dec e 0 ≠ M.ev e
  /-- Embedding of kept errors into `G = R⁻¹ X*`. -/
  gv : M.Err → U11M2.Eu P.n
  s_pos : 0 < s
  gv_mem : ∀ e, ¬ bucket e → gv e ∈ U11M7.groupG X R
  gv_inj : ∀ e e', ¬ bucket e → ¬ bucket e' → gv e = gv e' → e = e'
  /-- Kept error weights dominate the discrete Gaussian on `G`. -/
  nu_ge : ∀ e, ¬ bucket e →
    (U11M2.dGauss s (U11M7.groupG X R) (gv e)).toReal ≤ M.ν e
  /-- Bucket weights carry at least the tail Gaussian mass. -/
  bucket_mass :
    1 - ∑ e ∈ Finset.univ.filter (fun e => ¬ bucket e),
        (U11M2.dGauss s (U11M7.groupG X R) (gv e)).toReal ≤
      ∑ e ∈ Finset.univ.filter (fun e => bucket e), M.ν e
  /-- Realized decoder success probability dominates the model on every kept error. -/
  dec_succ : ∀ a e, ¬ bucket e →
    ∑ τ, M.lam a e τ *
      U11Q.ind (M.dec e (M.xi d0 a (e, τ) I) = M.ev e) ≤
    (Q.law (UOf a)).p (gv e)

/-- Existence of a `RoundLink` witness connecting a finite decoder model `M` and realized quantum
decoders `UOf` at width `s` to `U11N7.RoundData` on `G = R⁻¹ X*`. -/
def I_RoundDataLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (M : U11Q.DecoderModel S_cnt (U11N7.En n))
    (UOf : M.W → Q.UDec) (s d0 : ℝ) (I : ℕ) : Prop :=
  Nonempty (RoundLink (d := d) Q M UOf s d0 I)

/-- Constructs a `U11N7.RoundData` on `(dualX X, groupG X R)` directly from a `RoundLink`. -/
def toRoundData {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    [DiscreteTopology (U11M7.groupG X R)]
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    {M : U11Q.DecoderModel S_cnt (U11N7.En n)}
    {UOf : M.W → Q.UDec} {s d0 : ℝ} {I : ℕ}
    (L : RoundLink (d := d) Q M UOf s d0 I) :
    U11N7.RoundData S_cnt n d P.n (U11M7.dualX X) (U11M7.groupG X R) s d0 I where
  Ω0 := M.W
  Ωe := M.Err
  Ωt := M.T
  W := M.W
  Err := M.Err
  T := M.T
  fΩ0 := M.fW
  fΩe := M.fE
  fΩt := M.fT
  fW := M.fW
  fE := M.fE
  fT := M.fT
  p0 := M.μ
  pe := M.ν
  pt := M.lam
  p0_nonneg := M.μ_nonneg
  p0_sum := M.μ_sum
  pe_nonneg := M.ν_nonneg
  pe_sum := M.ν_sum
  pt_nonneg := M.lam_nonneg
  pt_sum := M.lam_sum
  w := id
  er := id
  run := fun _ _ => id
  ev := M.ev
  th := M.th
  A := M.A
  dec := M.dec
  b := L.b
  np := L.np
  hNP := L.hNP
  cos := L.cos
  ev_cos := L.ev_cos
  dec_def := L.dec_def
  bucket := L.bucket
  bucket_th := L.bucket_th
  bucket_dec := L.bucket_dec
  Dec := fun a => Q.law (UOf a)
  gv := L.gv
  s_pos := L.s_pos
  gv_mem := L.gv_mem
  gv_inj := L.gv_inj
  nu_ge := fun e he => by
    have hpush : (∑ o, M.ν o * U11Q.ind (id o = e)) = M.ν e := push_id M.ν e
    rw [hpush]
    exact L.nu_ge e he
  bucket_mass := by
    have hsum :
        (∑ e ∈ Finset.univ.filter (fun e => L.bucket e),
          ∑ o, M.ν o * U11Q.ind (id o = e)) =
        ∑ e ∈ Finset.univ.filter (fun e => L.bucket e), M.ν e :=
      Finset.sum_congr rfl fun e _ => push_id M.ν e
    rw [hsum]
    exact L.bucket_mass
  dec_succ := fun a e he => by
    have hsum :
        (∑ τ, (∑ o, M.lam a e o * U11Q.ind (id o = τ)) *
          U11Q.ind (M.dec e (U11Q.xiSeq d0 (fun i j => M.th i j a e τ)
            (fun i j => M.A i j a e τ) I) = M.ev e)) =
        ∑ τ, M.lam a e τ *
          U11Q.ind (M.dec e (M.xi d0 a (e, τ) I) = M.ev e) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [show (∑ o, M.lam a e o * U11Q.ind (id o = τ)) = M.lam a e τ from
        push_id (M.lam a e) τ]
      rfl
    rw [hsum]
    exact L.dec_succ a e he

private lemma decoderModel_eq_of_weights {S : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S F)
    (μ' : M.W → ℝ) (ν' : M.Err → ℝ) (lam' : M.W → M.Err → M.T → ℝ)
    (hμ'0 : ∀ a, 0 ≤ μ' a) (hμ'1 : ∑ a, μ' a = 1)
    (hν'0 : ∀ e, 0 ≤ ν' e) (hν'1 : ∑ e, ν' e = 1)
    (hlam'0 : ∀ a e τ, 0 ≤ lam' a e τ) (hlam'1 : ∀ a e, ∑ τ, lam' a e τ = 1)
    (hμ : μ' = M.μ) (hν : ν' = M.ν) (hlam : lam' = M.lam) :
    U11Q.DecoderModel.mk M.W M.T M.Err μ' ν' lam' M.ev M.th M.A M.dec
      hμ'0 hμ'1 hν'0 hν'1 hlam'0 hlam'1 = M := by
  subst hμ
  subst hν
  subst hlam
  cases M
  rfl

/-- The decoder model induced by `toRoundData L` equals `M`. -/
theorem toDecoderModel_toRoundData {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    [DiscreteTopology (U11M7.groupG X R)]
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    {M : U11Q.DecoderModel S_cnt (U11N7.En n)}
    {UOf : M.W → Q.UDec} {s d0 : ℝ} {I : ℕ}
    (L : RoundLink (d := d) Q M UOf s d0 I) :
    U11N7.toDecoderModel (toRoundData L) = M := by
  refine decoderModel_eq_of_weights M _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · funext a; exact push_id M.μ a
  · funext e; exact push_id M.ν e
  · funext a e τ; exact push_id (M.lam a e) τ

/-- Equality of failure probabilities between `toDecoderModel (toRoundData L)` and `M`. -/
lemma toDecoderModel_fail_eq {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    [DiscreteTopology (U11M7.groupG X R)]
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    {M : U11Q.DecoderModel S_cnt (U11N7.En n)}
    {UOf : M.W → Q.UDec} {s d0 : ℝ} {I : ℕ}
    (L : RoundLink (d := d) Q M UOf s d0 I) (a : M.W) :
    (U11N7.toDecoderModel (toRoundData L)).fail d0 I a = M.fail d0 I a := by
  unfold U11Q.DecoderModel.fail U11Q.DecoderModel.kap
  refine Finset.sum_congr rfl fun z _ => ?_
  have hν : (U11N7.toDecoderModel (toRoundData L)).ν z.1 = M.ν z.1 := push_id M.ν z.1
  have hlam : (U11N7.toDecoderModel (toRoundData L)).lam a z.1 z.2 = M.lam a z.1 z.2 :=
    push_id (M.lam a z.1) z.2
  rw [hν, hlam]
  rfl

/-- Any `U11N7.RoundData RD` whose realized decoders match `RD.Dec` yields a `RoundLink` for
`U11N7.toDecoderModel RD`. -/
def roundLink_of_roundData {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    [DiscreteTopology (U11M7.groupG X R)]
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    {s d0 : ℝ} {I : ℕ}
    (RD : U11N7.RoundData S_cnt n d P.n (U11M7.dualX X) (U11M7.groupG X R) s d0 I)
    (UOf : RD.W → Q.UDec) (hU : ∀ a, Q.law (UOf a) = RD.Dec a) :
    RoundLink (d := d) Q (U11N7.toDecoderModel RD) UOf s d0 I where
  b := RD.b
  np := RD.np
  hNP := RD.hNP
  cos := RD.cos
  ev_cos := RD.ev_cos
  dec_def := RD.dec_def
  bucket := RD.bucket
  bucket_th := RD.bucket_th
  bucket_dec := RD.bucket_dec
  gv := RD.gv
  s_pos := RD.s_pos
  gv_mem := RD.gv_mem
  gv_inj := RD.gv_inj
  nu_ge := RD.nu_ge
  bucket_mass := RD.bucket_mass
  dec_succ := fun a e he => by
    rw [hU a]
    exact RD.dec_succ a e he

/-- Failure-probability dominance `U11N12.I_FailLe` for an arbitrary model `M` and realized
decoder family `UOf` linked by `I_RoundDataLink`, proved via `U11N7.RoundData.fail_le`. -/
theorem failLe_of_roundLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (M : U11Q.DecoderModel S_cnt (U11N7.En n))
    (UOf : M.W → Q.UDec) {s d0 : ℝ} {I : ℕ}
    (hR : 0 < R) (hL : I_RoundDataLink (d := d) Q M UOf s d0 I) :
    U11N12.I_FailLe M (fun a => Q.law (UOf a)) (U11M7.groupG X R) s d0 I := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  obtain ⟨L⟩ := hL
  intro a
  have hle := (toRoundData L).fail_le a
  rwa [toDecoderModel_fail_eq L a] at hle

/-- Failure-probability dominance `U11N12.I_FailLe` for a round `(r, S)` of
`U11N12.DecoderRoundData D`, constructed from `U11N7.RoundData` and `U11N7.RoundData.fail_le`.

Additional hypotheses beyond `U11N12.DecoderRoundData`:
* `hR : 0 < R` (discreteness of `G = R⁻¹ X*` via `U11M7.scaledDual_discrete`);
* `hL : I_RoundDataLink Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I` (existence of a
  `U11N7.RoundData` witness matching `D.M r S` and `fun a => Q.law (D.UOf r S a)`). -/
theorem failLe_of_roundData {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11N7.En n))
    (r : ℝ) (S : U11M3.Sampler X)
    (hR : 0 < R)
    (hL : I_RoundDataLink (d := d) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I) :
    U11N12.I_FailLe (D.M r S) (fun a => Q.law (D.UOf r S a))
      (U11M7.groupG X R) (D.sOf r) D.d0 D.I :=
  failLe_of_roundLink (D.M r S) (D.UOf r S) hR hL

end U11N13

end
