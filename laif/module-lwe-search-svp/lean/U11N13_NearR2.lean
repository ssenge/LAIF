import Mathlib
import U11N4_Main
import U11N12_Adapters

/-!
# Near-orthogonal segment guarantee from the Algorithm 21.11 model

Defines the segment near-orthogonal success probability `segNearP` for `U11N12.DecoderRoundData`
from a family of Algorithm 21.11 models (`U11N4.NearOrthModel`), equips `DecoderRoundData` with
that probability via `withNearP`, and proves `R2_of_nearProb` (`U11N12.I_R2`) directly from
`U11N4.NearOrthModel.nearProb_ge` and the decodability equivalence `U11AD.decodable_iff_dec`.
-/

noncomputable section

open Finset

namespace U11N13

/-- Every Algorithm 21.11 model has nonnegative near-orthogonal success probability. -/
theorem nearOrthProb_nonneg {n N : ℕ} (g : U11N4.NearOrthModel n N) :
    0 ≤ g.nearOrthProb := by
  unfold U11N4.NearOrthModel.nearOrthProb
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact g.wt_nonneg ω
  · exact le_rfl

/-- Every Algorithm 21.11 model has near-orthogonal success probability at most `1`. -/
theorem nearOrthProb_le_one {n N : ℕ} (g : U11N4.NearOrthModel n N) :
    g.nearOrthProb ≤ 1 := by
  unfold U11N4.NearOrthModel.nearOrthProb
  refine (Finset.sum_le_sum fun ω _ => ?_).trans_eq g.wt_sum
  split_ifs
  · exact le_rfl
  · exact g.wt_nonneg ω

/-- Witness that repetition `t.1`, stage `t.2.1 < D.I`, and slot `t.2.2` of segment outcome `g`
yield a returned non-decodable slot segment with offset bound `tn (e - xi) <= dd d0 i`. -/
def SegNDWitness {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : U11N12.DecoderRoundData P X R Q S_cnt F)
    (g : Σ (r : ℝ) (S : U11M3.Sampler X),
      (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T))
    (t : Fin D.N1 × ℕ × Fin S_cnt) : Prop :=
  let M := D.M g.1 g.2.1
  let z := g.2.2.2 t.1
  let e := M.ev z.1
  let ξ := M.xi D.d0 g.2.2.1 z t.2.1
  M.Ret D.d0 D.I g.2.2.1 z ∧
  t.2.1 < D.I ∧
  U11Q.tn (e - ξ) ≤ U11Q.dd D.d0 t.2.1 ∧
  ¬ U11Q.Dec D.θ0 (D.Θs g.1 g.2.1) (D.As g.1 g.2.1) t.2.1 t.2.2 (U11Q.ubar D.d0 e ξ t.2.1)

/-- Existence of a returned non-decodable slot segment in `g`. -/
def HasSegND {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt : ℕ} [NeZero S_cnt]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : U11N12.DecoderRoundData P X R Q S_cnt F)
    (g : Σ (r : ℝ) (S : U11M3.Sampler X),
      (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)) : Prop :=
  ∃ t : Fin D.N1 × ℕ × Fin S_cnt, SegNDWitness D g t

/-- Near-orthogonal success probability of a segment outcome `g`, defined from a family `NM` of
Algorithm 21.11 models (`U11N4.NearOrthModel`): when a repetition returns a non-decodable slot
segment `(k, i, j)`, evaluates `(NM r S i j u).nearOrthProb` at the normalized offset `u`; when a
repetition triggers `Ret` without a non-decodable segment, returns `0`; on unreachable outcomes
where no repetition triggers `Ret`, returns `1`. -/
def segNearP {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (g : Σ (r : ℝ) (S : U11M3.Sampler X),
      (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)) : ℝ :=
  open Classical in
  if _hRet : ∃ k : Fin D.N1, (D.M g.1 g.2.1).Ret D.d0 D.I g.2.2.1 (g.2.2.2 k) then
    if hND : HasSegND D g then
      let t := Classical.choose hND
      let M := D.M g.1 g.2.1
      let z := g.2.2.2 t.1
      let u := U11Q.ubar D.d0 (M.ev z.1) (M.xi D.d0 g.2.2.1 z t.2.1) t.2.1
      (NM g.1 g.2.1 t.2.1 t.2.2 u).nearOrthProb
    else
      0
  else
    1

/-- `segNearP` is nonnegative on every segment outcome. -/
theorem segNearP_nonneg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (g : Σ (r : ℝ) (S : U11M3.Sampler X),
      (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)) :
    0 ≤ segNearP D NM g := by
  unfold segNearP
  split_ifs
  · exact nearOrthProb_nonneg _
  · exact le_rfl
  · exact zero_le_one

/-- `segNearP` is at most `1` on every segment outcome. -/
theorem segNearP_le_one {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    (g : Σ (r : ℝ) (S : U11M3.Sampler X),
      (D.M r S).W × (Fin D.N1 → (D.M r S).Err × (D.M r S).T)) :
    segNearP D NM g ≤ 1 := by
  unfold segNearP
  split_ifs
  · exact nearOrthProb_le_one _
  · exact zero_le_one
  · exact le_rfl

/-- Replaces the abstract `nearP` field of `D : U11N12.DecoderRoundData` with `segNearP D NM`,
defined from the Algorithm 21.11 family `NM`. -/
def withNearP {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot) :
    U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot) :=
  { D with
    nearP := segNearP D NM
    nearP_nonneg := segNearP_nonneg D NM
    nearP_le_one := segNearP_le_one D NM }

/-- The `nearP` field of `withNearP D NM` is definitionally `segNearP (withNearP D NM) NM`. -/
theorem withNearP_eq {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot) :
    (withNearP D NM).nearP = segNearP (withNearP D NM) NM := rfl

/-- Second one-round guarantee `U11N12.I_R2` for `U11N12.decoderRoundSys D`, obtained from
`U11N4.NearOrthModel.nearProb_ge` when `D.nearP` is defined as `segNearP D NM`.

Additional hypotheses beyond the hypotheses of `U11N4.NearOrthModel.nearProb_ge`:
* `hd0 : 0 < D.d0` (positivity of the initial stage radius for rescaling `u = ubar`);
* `hε0_nn : 0 ≤ ε0` (nonnegativity of the failure probability parameter on unreachable
  segment outcomes where no repetition triggers `Ret`);
* `hnearP : D.nearP = segNearP D NM` (identifies the abstract `nearP` field with the
  Algorithm 21.11 segment probability);
* `hmatch` (identifies the slot-model invariants `(theta0, Θ, slotEmb A, slotEmb (Pi u0))`
  of `NM r S i j u` with `(D.θ0, D.Θs r S i j u, D.As r S i j u, u j)`). -/
theorem R2_of_nearProb {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (D : U11N12.DecoderRoundData P X R Q S_cnt (U11G.VS n_slot))
    (NM : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N4.NearOrthModel n_slot N_slot)
    {m' ε' C ρ σmin ε0 : ℝ}
    (hd0 : 0 < D.d0) (hε0_nn : 0 ≤ ε0)
    (hnearP : D.nearP = segNearP D NM)
    (hn : 16 ≤ n_slot) (hN : 2 ≤ N_slot) (h2N : 2 * N_slot ≤ n_slot)
    (hϖ : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 → 0 < (NM r S i j u).ϖ)
    (hm : 0 < m') (hε'0 : 0 ≤ ε') (hC : 100000 ≤ C)
    (hε' : ∀ r S i j u, i < D.I → U11Q.tn u ≤ 1 →
      ε' ≤ (NM r S i j u).ϖ / (C * (n_slot : ℝ) ^ 3 * m' * U11G.hh N_slot))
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
      U11N4.I_NearMoM (NM r S i j u).wt (NM r S i j u).Good ε0) :
    U11N12.I_R2 (U11N12.decoderRoundSys D) ε0 := by
  intro g hbad
  change 1 - ε0 ≤ D.nearP g
  rw [hnearP]
  unfold segNearP
  by_cases hRet : ∃ k : Fin D.N1, (D.M g.1 g.2.1).Ret D.d0 D.I g.2.2.1 (g.2.2.2 k)
  · have hND : HasSegND D g := by
      obtain ⟨k0, hk0⟩ := hRet
      have hseg := hbad k0 hk0
      obtain ⟨i0, hi0, htn0, _, _, j0, _, hnd0⟩ := hseg
      exact ⟨(k0, i0, j0), hk0, hi0, htn0, hnd0⟩
    rw [dite_eq_left hRet, dite_eq_left hND]
    dsimp only
    set t := Classical.choose hND
    have ht : SegNDWitness D g t := Classical.choose_spec hND
    obtain ⟨_, hi, htn, hndQ⟩ := ht
    set M := D.M g.1 g.2.1
    set z := g.2.2.2 t.1
    set u := U11Q.ubar D.d0 (M.ev z.1) (M.xi D.d0 g.2.2.1 z t.2.1) t.2.1
    have hu : U11Q.tn u ≤ 1 :=
      U11Q.tn_ubar_le hd0 (M.ev z.1) (M.xi D.d0 g.2.2.1 z t.2.1) t.2.1 htn
    obtain ⟨hθ0, hΘ, hA, hu0⟩ := hmatch g.1 g.2.1 t.2.1 t.2.2 u hi hu
    have hnd : ¬ (NM g.1 g.2.1 t.2.1 t.2.2 u).seg.Decodable (NM g.1 g.2.1 t.2.1 t.2.2 u).ϖ := by
      intro hdec
      apply hndQ
      have hD := (U11AD.decodable_iff_dec (NM g.1 g.2.1 t.2.1 t.2.2 u).seg
        (NM g.1 g.2.1 t.2.1 t.2.2 u).ϖ).mp hdec
      rw [hΘ, hA, hu0, ← hθ0] at hD
      exact (U11AD.dec_Q_iff_D D.θ0 (D.Θs g.1 g.2.1) (D.As g.1 g.2.1) t.2.1 t.2.2 u).mpr hD
    exact (NM g.1 g.2.1 t.2.1 t.2.2 u).nearProb_ge hn hN h2N
      (hϖ g.1 g.2.1 t.2.1 t.2.2 u hi hu) hm hε'0 hC
      (hε' g.1 g.2.1 t.2.1 t.2.2 u hi hu) hnd
      (hσ0 g.1 g.2.1 t.2.1 t.2.2 u hi hu) (hσ g.1 g.2.1 t.2.1 t.2.2 u hi hu)
      (hgap g.1 g.2.1 t.2.1 t.2.2 u hi hu) (hb g.1 g.2.1 t.2.1 t.2.2 u hi hu)
      (ha g.1 g.2.1 t.2.1 t.2.2 u hi hu) (hc g.1 g.2.1 t.2.1 t.2.2 u hi hu)
      (hbG g.1 g.2.1 t.2.1 t.2.2 u hi hu) (hmom g.1 g.2.1 t.2.1 t.2.2 u hi hu)
  · rw [dite_eq_right hRet]
    linarith

end U11N13

end
