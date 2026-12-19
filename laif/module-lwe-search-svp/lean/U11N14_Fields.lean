import Mathlib
import U11N1_Main
import U11N2_Main
import U11N3_Main
import U11N7_Main
import U11N12_Adapters
import U11N13_FailLe
import U11N13_NearR2

/-!
# Structural derivations of the four decoder-branch model fields

Derives the four decoder-model interface predicates of `U11N12_Iface` on a round `(r, S)` of
`U11N12.DecoderRoundData` from the decoder-branch theorems under structural hypotheses:

* `hF23b_of` derives `U11N12.I_Fact23b` from `U11N2.fact23b_of_slot_concentration` and a
  `SlotConcLink` witness;
* `hBab_of` derives `U11N12.I_Babai` from `U11N1.np_spec` and `U11N7.RoundData.babai_of_NP` via
  `RoundLinkNP`;
* `hMoM_of` derives `U11N12.I_MoMFail` from `U11N3.momfail_of_stageSplit` and a `MoMLink` witness;
* `hL213e_of` derives `U11N12.I_Lemma213e` from `U11N2.lemma213e_of_5e` on smooth slot segments.
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal

namespace U11N14

/-! ## (1) Slot-norm concentration (`hF23b_of`) -/

/-- Structural witness linking the error law of a finite decoder model `M` to the slot-norm
concentration framework `U11E.Slot`: an ambient inner product space `E`, error vectors `x`,
orthonormal slots `Sl`, parameter bounds matching `U11N2.fact23b_of_slot_concentration`,
domination of the model slot norm by `U11E.tripleNorm`, and the exponential moment bound
`U11N12.Fact23cFinite`. -/
structure SlotConcLink {S_cnt : ℕ} [NeZero S_cnt] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (f0 d0 : ℝ) where
  E : Type
  [instNACG : NormedAddCommGroup E]
  [instIPS : InnerProductSpace ℝ E]
  N_err : ℕ
  d_err : ℕ
  hN_err : 2 ≤ N_err
  hd_err : 1 ≤ d_err
  C1_err : ℝ
  κ_err : ℝ
  s_err : ℝ
  hC1_err : 2 ≤ C1_err
  hκ_err : 1 ≤ κ_err
  hk_err : Real.log (40 * (N_err : ℝ) / f0) ≤ κ_err ^ 2
  hs_err : s_err = d0 / (C1_err * Real.sqrt ((N_err * d_err : ℕ) : ℝ) * κ_err)
  x : M.Err → E
  Sl : Fin (N_err / 2) → U11E.Slot E d_err
  hev : ∀ e, U11Q.tn (M.ev e) ≤ U11E.tripleNorm N_err Sl (x e)
  hF : U11N12.Fact23cFinite M.ν x s_err

/-- Derives `U11N12.I_Fact23b (D.M r S) D.d0 D.q0` from `U11N2.fact23b_of_slot_concentration`
under a `SlotConcLink` witness and `D.f0 / 10 ≤ D.q0`. -/
theorem hF23b_of {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : U11N12.DecoderRoundData P X R Q S_cnt F)
    (r : ℝ) (S : U11M3.Sampler X)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1) (hd0 : 0 < D.d0)
    (hq0_ge : D.f0 / 10 ≤ D.q0)
    (hL : Nonempty (SlotConcLink (D.M r S) D.f0 D.d0)) :
    U11N12.I_Fact23b (D.M r S) D.d0 D.q0 := by
  obtain ⟨L⟩ := hL
  let := L.instNACG
  let := L.instIPS
  have hconc : (D.M r S).Fact23b D.d0 (D.f0 / 10) :=
    U11N2.fact23b_of_slot_concentration (D.M r S) L.x L.N_err L.d_err L.hN_err L.hd_err
      L.C1_err L.κ_err D.f0 D.d0 L.s_err L.hC1_err L.hκ_err hf0 hf1 hd0 L.hk_err L.hs_err
      L.Sl L.hev L.hF
  exact hconc.trans hq0_ge

/-! ## (2) Nearest-plane rounding (`hBab_of`) -/

/-- Round-data witness strengthening `U11N13.RoundLink` by fixing the rounding map to the concrete
nearest-plane map `U11N1.np b` on a linearly independent basis `b`. -/
structure RoundLinkNP {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (Q : U11M7.QInterface X R) {S_cnt n d : ℕ} [NeZero S_cnt]
    (M : U11Q.DecoderModel S_cnt (U11N7.En n))
    (UOf : M.W → Q.UDec) (s d0 : ℝ) (I : ℕ) where
  b : Fin d → U11N7.En n
  hb : LinearIndependent ℝ b
  cos : M.Err → Fin S_cnt → U11N7.En n
  ev_cos : ∀ e j, M.ev e j - cos e j ∈ MlweJ.lat b
  dec_def : ∀ e x j, M.dec e x j = cos e j - U11N1.np b (cos e j - x j)
  bucket : M.Err → Prop
  bucket_th : ∀ e, bucket e → ∀ i j a τ, M.th i j a e τ ≤ 0
  bucket_dec : ∀ e, bucket e → M.dec e 0 ≠ M.ev e
  gv : M.Err → U11M2.Eu P.n
  s_pos : 0 < s
  gv_mem : ∀ e, ¬ bucket e → gv e ∈ U11M7.groupG X R
  gv_inj : ∀ e e', ¬ bucket e → ¬ bucket e' → gv e = gv e' → e = e'
  nu_ge : ∀ e, ¬ bucket e →
    (U11M2.dGauss s (U11M7.groupG X R) (gv e)).toReal ≤ M.ν e
  bucket_mass :
    1 - ∑ e ∈ Finset.univ.filter (fun e => ¬ bucket e),
        (U11M2.dGauss s (U11M7.groupG X R) (gv e)).toReal ≤
      ∑ e ∈ Finset.univ.filter (fun e => bucket e), M.ν e
  dec_succ : ∀ a e, ¬ bucket e →
    ∑ τ, M.lam a e τ *
      U11Q.ind (M.dec e (M.xi d0 a (e, τ) I) = M.ev e) ≤
    (Q.law (UOf a)).p (gv e)

/-- Converts a `RoundLinkNP` witness to `U11N13.RoundLink` using `U11N1.np_spec`. -/
def RoundLinkNP.toRoundLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    {M : U11Q.DecoderModel S_cnt (U11N7.En n)}
    {UOf : M.W → Q.UDec} {s d0 : ℝ} {I : ℕ}
    (L : RoundLinkNP (d := d) Q M UOf s d0 I) :
    U11N13.RoundLink (d := d) Q M UOf s d0 I where
  b := L.b
  np := U11N1.np L.b
  hNP := U11N1.np_spec L.b L.hb
  cos := L.cos
  ev_cos := L.ev_cos
  dec_def := L.dec_def
  bucket := L.bucket
  bucket_th := L.bucket_th
  bucket_dec := L.bucket_dec
  gv := L.gv
  s_pos := L.s_pos
  gv_mem := L.gv_mem
  gv_inj := L.gv_inj
  nu_ge := L.nu_ge
  bucket_mass := by convert L.bucket_mass
  dec_succ := L.dec_succ

/-- Derives `U11N12.I_Babai (D.M r S) D.B` from `U11N1.np_spec` and `U11N7.RoundData.babai_of_NP`
when `D.M r S` carries a `RoundLinkNP` witness whose orthogonalized basis norms are bounded below
by `m0 > 0` with `√S_cnt / m0 ≤ D.B`. -/
theorem hBab_of {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n d : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11N7.En n))
    (r : ℝ) (S : U11M3.Sampler X)
    (hR : 0 < R)
    (L : RoundLinkNP (d := d) Q (D.M r S) (D.UOf r S) (D.sOf r) D.d0 D.I)
    {m0 : ℝ} (hm0 : 0 < m0)
    (hmi : ∀ i : Fin d, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ L.b i‖)
    (hB : Real.sqrt (S_cnt : ℝ) / m0 ≤ D.B) :
    U11N12.I_Babai (D.M r S) D.B := by
  let : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  intro e x hx
  exact (U11N13.toRoundData L.toRoundLink).babai_of_NP hm0 hmi hB e x hx

/-! ## (3) Stagewise median-of-means (`hMoM_of`) -/

/-- Positivity and strict upper bound `< 1` for the per-stage median-of-means failure probability
`ε0 / (5 * (I + 1) * N1)` from the round parameter bounds. -/
lemma momP_pos_lt_one {f0 ε0 : ℝ} {I N1 : ℕ}
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1 / 4) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ (N1 : ℝ)) :
    0 < ε0 / (5 * ((I : ℝ) + 1) * (N1 : ℝ)) ∧
      ε0 / (5 * ((I : ℝ) + 1) * (N1 : ℝ)) < 1 := by
  have h20 : (20 : ℝ) ≤ 5 / ε0 := (le_div_iff₀ hε0).mpr (by linarith)
  have hexp : Real.exp 1 < 5 / ε0 := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h20
  have hlog : (1 : ℝ) < Real.log (5 / ε0) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hN1_ge1 : (1 : ℝ) ≤ (N1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log (5 / ε0) / f0 := (le_div_iff₀ hf0).mpr (by linarith)
    exact h1.trans hN1
  have hI_ge1 : (1 : ℝ) ≤ (I : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) I]
  have hden_ge5 : (5 : ℝ) ≤ 5 * ((I : ℝ) + 1) * (N1 : ℝ) := by nlinarith
  have hden_pos : 0 < 5 * ((I : ℝ) + 1) * (N1 : ℝ) := by linarith
  exact ⟨div_pos hε0 hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Structural witness linking a finite decoder model `M` to the median-of-means stage-batch
decomposition `U11N3.StageBatches` and `U11N3.StageSplit` at failure parameter `p`. -/
structure MoMLink {S_cnt : ℕ} [NeZero S_cnt] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (θ0 d0 p : ℝ)
    (Θs : ℕ → Fin S_cnt → (Fin S_cnt → F) → ℝ)
    (As : ℕ → Fin S_cnt → (Fin S_cnt → F) → F) (I : ℕ) where
  d_mom : ℕ
  v_mom : ℝ
  ε_mom : ℝ
  B : U11N3.StageBatches (d := d_mom) M d0 v_mom ε_mom p I
  hv : 0 < v_mom
  hε : 0 < ε_mom
  hε3 : 3 * ε_mom ≤ B.scale * (θ0 / 400)
  hsplit : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j, Nonempty (U11N3.StageSplit B e i j)
  hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
    U11N3.Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v_mom
  hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
    U11N3.Reachable M d0 e i x →
    B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
    B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i)
  hbatch : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
    U11N3.Reachable M d0 e i x →
    ∀ k : Fin (U11M8.momNumBatches (p / (S_cnt : ℝ))),
      ∀ A : Set (Fin (U11M8.momBatchSize v_mom ε_mom) → U11M8.Euc d_mom), MeasurableSet A →
        |(B.batchLaw e i j x k).real A -
          (Measure.pi fun _ : Fin (U11M8.momBatchSize v_mom ε_mom) =>
            U11N3.finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8

/-- Derives `U11N12.I_MoMFail` on round `(r, S)` of `D` from `U11N3.momfail_of_stageSplit` under
a `MoMLink` witness and the round parameter bounds. -/
theorem hMoM_of {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : U11N12.DecoderRoundData P X R Q S_cnt F)
    (r : ℝ) (S : U11M3.Sampler X)
    (hf0 : 0 < D.f0) (hf1 : D.f0 ≤ 1 / 4) (hε0 : 0 < D.ε0) (hε1 : D.ε0 ≤ 1 / 4)
    (hN1 : 2 * Real.log (5 / D.ε0) / D.f0 ≤ (D.N1 : ℝ))
    (hL : Nonempty (MoMLink (D.M r S) D.θ0 D.d0
      (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ))) (D.Θs r S) (D.As r S) D.I)) :
    U11N12.I_MoMFail (D.M r S) D.θ0 D.d0
      (D.ε0 / (5 * ((D.I : ℝ) + 1) * (D.N1 : ℝ))) (D.Θs r S) (D.As r S) D.I := by
  obtain ⟨L⟩ := hL
  obtain ⟨hp0, hp1⟩ := momP_pos_lt_one hf0 hf1 hε0 hε1 hN1
  exact U11N3.momfail_of_stageSplit L.B L.hv L.hε hp0 hp1 L.hε3 L.hsplit L.hvar L.hmean L.hbatch

/-! ## (4) Smoothness-implies-decodability (`hL213e_of`) -/

/-- Positivity of the slot-segment length `U11G.hh N` for `2 ≤ N`. -/
lemma hh_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < U11G.hh N := by
  unfold U11G.hh
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : (2 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  exact Real.log_pos (by linarith)

/-- Injectivity of `U11G.theta0 N` on positive parameters `ϖ` for `2 ≤ N`. -/
lemma varpi_eq_of_theta0_eq {N : ℕ} {ϖ₁ ϖ₂ : ℝ} (hN : 2 ≤ N) (h1 : 0 < ϖ₁) (h2 : 0 < ϖ₂)
    (heq : U11G.theta0 N ϖ₁ = U11G.theta0 N ϖ₂) : ϖ₁ = ϖ₂ := by
  have hh : 0 < U11G.hh N := hh_pos_of_two_le hN
  have h2h : 0 < 2 * U11G.hh N := by positivity
  unfold U11G.theta0 at heq
  have hmul : (ϖ₁ / (2 * U11G.hh N) - ϖ₂ / (2 * U11G.hh N)) *
      (ϖ₁ / (2 * U11G.hh N) + ϖ₂ / (2 * U11G.hh N)) = 0 := by
    have hring : (ϖ₁ / (2 * U11G.hh N) - ϖ₂ / (2 * U11G.hh N)) *
        (ϖ₁ / (2 * U11G.hh N) + ϖ₂ / (2 * U11G.hh N)) =
        (ϖ₁ / (2 * U11G.hh N)) ^ 2 - (ϖ₂ / (2 * U11G.hh N)) ^ 2 := by ring
    rw [hring, heq, sub_self]
  have hsum : 0 < ϖ₁ / (2 * U11G.hh N) + ϖ₂ / (2 * U11G.hh N) := by positivity
  have hsub : ϖ₁ / (2 * U11G.hh N) - ϖ₂ / (2 * U11G.hh N) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hsum.ne'
  have hdiv : ϖ₁ / (2 * U11G.hh N) = ϖ₂ / (2 * U11G.hh N) := sub_eq_zero.mp hsub
  have h2hne : 2 * U11G.hh N ≠ 0 := h2h.ne'
  calc ϖ₁ = (ϖ₁ / (2 * U11G.hh N)) * (2 * U11G.hh N) := (div_mul_cancel₀ _ h2hne).symm
    _ = (ϖ₂ / (2 * U11G.hh N)) * (2 * U11G.hh N) := by rw [hdiv]
    _ = ϖ₂ := div_mul_cancel₀ _ h2hne

/-- Derives `U11N12.I_Lemma213e D.θ0 (D.Θs r S) (D.As r S)` from `U11N2.lemma213e_of_5e` when the
slot models `(NM r S i j u).seg` match `(D.θ0, D.Θs r S, D.As r S)` and satisfy the smoothness,
full-span, gap, and Proposition 20.9(b, c) hypotheses for all `(i, j, u)` with `U11Q.tn u ≤ 1`. -/
theorem hL213e_of {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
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
      D.θ0 = U11G.theta0 N_slot (NM r S i j u).ϖ ∧
      (NM r S i j u).seg.Θ = D.Θs r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg (NM r S i j u).seg.A = D.As r S i j u ∧
      U11AD.slotEmb (NM r S i j u).seg ((NM r S i j u).seg.Pi (NM r S i j u).seg.u0) = u j)
    (hb : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209b m' ε')
    (hc : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Prop209c m' ε')
    (hsm : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.Smooth)
    (hspan : ∀ i j u, U11Q.tn u ≤ 1 → (NM r S i j u).seg.spanX = ⊤)
    (hgap : ∀ i j u, U11Q.tn u ≤ 1 →
      (NM r S i j u).ϖ ≤
        |(NM r S i j u).seg.lnF0 (U11G.hh N_slot) - (NM r S i j u).seg.lnF0 0|) :
    U11N12.I_Lemma213e D.θ0 (D.Θs r S) (D.As r S) := by
  let j0 : Fin S_cnt := ⟨0, Nat.pos_of_ne_zero (NeZero.ne S_cnt)⟩
  have h0 : U11Q.tn (0 : Fin S_cnt → U11G.VS n_slot) ≤ 1 := by
    rw [U11Q.tn_le_iff]
    intro j
    simp
  set ϖ0 : ℝ := (NM r S 0 j0 0).ϖ
  have hϖ0 : 0 < ϖ0 := hϖ 0 j0 0 h0
  have hθ0_eq : D.θ0 = U11G.theta0 N_slot ϖ0 := (hmatch 0 j0 0 h0).1
  have hε'0 : ε' ≤ ϖ0 / (C * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot) := hε' 0 j0 0 h0
  rw [hθ0_eq]
  refine U11N2.lemma213e_of_5e hn h2N hN hϖ0 hC hm' hε'pos hε'0 (D.Θs r S) (D.As r S) ?_
  intro i j u hu
  have hϖ_eq : (NM r S i j u).ϖ = ϖ0 :=
    varpi_eq_of_theta0_eq hN (hϖ i j u hu) hϖ0 ((hmatch i j u hu).1.symm.trans hθ0_eq)
  obtain ⟨_, hΘ, hA, hu0⟩ := hmatch i j u hu
  refine ⟨(NM r S i j u).seg, hb i j u hu, hc i j u hu, hsm i j u hu, hspan i j u hu, ?_,
    hΘ.symm, hA.symm, hu0.symm⟩
  rw [← hϖ_eq]
  exact hgap i j u hu

end U11N14

end
