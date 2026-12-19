import Mathlib
import U11N14_Main
import U11N15_Concrete

/-!
# Slot concentration for the concrete round model from discrete Gaussian Fact 2.3(c)

Provides:
* `Fact23cDGauss`: the discrete Gaussian exponential moment bound of [1, Fact 2.3(c)] on a
  discrete additive subgroup `G` of `ℝ^m` (`E exp(2 pi <x, y> / s) <= exp(pi ||y||^2)`);
* `keptSubLaw` and `SlotConcLinkKept`: the slot-concentration link restricted to the kept-error
  sub-law `keptSubLaw M kept`;
* `SlotConcSpec` and `slotConcLinkKept_concrete`: constructs `SlotConcLinkKept` for
  `U11N15.concreteM` from `Fact23cDGauss` using exact equality of the kept weights with
  `U11M2.dGauss`;
* `hF23b_of_kept` and `hF23b_concrete`: derive `U11N12.I_Fact23b` from `SlotConcLinkKept` and
  a tail-bucket mass bound;
* `fact23cFinite_sum_smul_eq_zero` and `not_fact23cFinite_concreteM`: show that the uncorrected
  `Fact23cFinite` on the full law `M.ν` (including the single nonzero tail bucket `none`) fails
  whenever the tail-bucket weight is positive and the kept errors have mean zero.
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace U11N16

/-! ## `Fintype` instances and basic projections of `U11N15.concreteM` -/

section ConcreteMProps

variable {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R S_cnt n d : ℕ} [NeZero S_cnt]

instance concreteM_fintypeW {hR : 0 < R} {sp : U11N15.RoundSpec P X R S_cnt n d}
    {s d0 : ℝ} {I : ℕ} :
    Fintype (U11N15.concreteM hR sp s d0 I).W :=
  (U11N15.concreteM hR sp s d0 I).fW

instance concreteM_fintypeT {hR : 0 < R} {sp : U11N15.RoundSpec P X R S_cnt n d}
    {s d0 : ℝ} {I : ℕ} :
    Fintype (U11N15.concreteM hR sp s d0 I).T :=
  (U11N15.concreteM hR sp s d0 I).fT

instance concreteM_fintypeErr {hR : 0 < R} {sp : U11N15.RoundSpec P X R S_cnt n d}
    {s d0 : ℝ} {I : ℕ} :
    Fintype (U11N15.concreteM hR sp s d0 I).Err :=
  (U11N15.concreteM hR sp s d0 I).fE

lemma concreteM_sum_err (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    {M : Type*} [AddCommMonoid M]
    (f : (U11N15.concreteM hR sp s d0 I).Err → M) :
    ∑ e : (U11N15.concreteM hR sp s d0 I).Err, f e =
      f none + ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}, f (some v) := by
  have h1 : ∑ e : (U11N15.concreteM hR sp s d0 I).Err, f e =
      ∑ e : Option {v // v ∈ U11N15.keptBall X R hR sp.ρ}, f e :=
    Fintype.sum_equiv (Equiv.refl _) f f fun _ => rfl
  exact h1.trans (Fintype.sum_option (α := {v // v ∈ U11N15.keptBall X R hR sp.ρ}) f)

lemma concreteM_μ (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (a : sp.W) :
    (U11N15.concreteM hR sp s d0 I).μ a = sp.μ a :=
  U11N13.push_id sp.μ a

lemma concreteM_ν_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) :
    (U11N15.concreteM hR sp s d0 I).ν (some v) =
      (U11M2.dGauss (U11N15.sPos s) (U11M7.groupG X R) v.1).toReal :=
  U11N13.push_id _ (some v)

lemma concreteM_ν_none (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ) :
    (U11N15.concreteM hR sp s d0 I).ν none =
      U11N15.truncWeights (U11M7.groupG X R) (U11N15.sPos s) (U11N15.keptBall X R hR sp.ρ) none :=
  U11N13.push_id _ none

lemma concreteM_lam_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (a : sp.W) (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) (τ : sp.T) :
    (U11N15.concreteM hR sp s d0 I).lam a (some v) τ =
      sp.lamC a (QuotientAddGroup.mk v.1) τ :=
  U11N13.push_id _ τ

lemma concreteM_ev_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) :
    (U11N15.concreteM hR sp s d0 I).ev (some v) = sp.emb v.1 :=
  rfl

lemma concreteM_ev_none (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ) :
    (U11N15.concreteM hR sp s d0 I).ev none = fun _ => sp.b ⟨0, sp.hd⟩ :=
  rfl

lemma concreteM_tn_none (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ) :
    U11Q.tn ((U11N15.concreteM hR sp s d0 I).ev none) = ‖sp.b ⟨0, sp.hd⟩‖ := by
  apply le_antisymm
  · rw [U11Q.tn_le_iff]
    intro _
    exact le_rfl
  · exact U11Q.norm_le_tn ((U11N15.concreteM hR sp s d0 I).ev none)
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne S_cnt)⟩

lemma concreteM_xi_some (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (a : sp.W) (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) (τ : sp.T) (i : ℕ) :
    (U11N15.concreteM hR sp s d0 I).xi d0 a (some v, τ) i =
      U11N15.xiC sp d0 i a (QuotientAddGroup.mk v.1) τ :=
  rfl

end ConcreteMProps

/-! ## Named classical hypothesis: discrete Gaussian Fact 2.3(c) -/

/-- Fact 2.3(c), exponential moment bound for the discrete Gaussian `D_{Lambda,s}`:
"Let n >= 1 be an integer, Lambda a lattice of rank r <= n with span V, and s > 0.
For x ~ D_{Lambda,s} and all y, E exp(2 pi <x, y> / s) <= exp(pi ||y||^2)." -/
def Fact23cDGauss : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (G : AddSubgroup (U11M2.Eu m)), [DiscreteTopology G] →
    ∀ (s : ℝ), 0 < s → ∀ (y : U11M2.Eu m),
      ∑' x : G, U11M2.dGauss s G x.1 *
        ENNReal.ofReal (Real.exp (2 * Real.pi * inner ℝ x.1 y / s)) ≤
        ENNReal.ofReal (Real.exp (Real.pi * ‖y‖ ^ 2))

/-! ## Sub-law restriction to kept errors and restated `SlotConcLinkKept` -/

/-- Sub-probability weight function obtained by restricting `M.ν` to the kept-error predicate
`kept` and zeroing out bucket errors. -/
def keptSubLaw {S_cnt : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (kept : M.Err → Prop) : M.Err → ℝ :=
  fun e => if kept e then M.ν e else 0

lemma keptSubLaw_nonneg {S_cnt : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (kept : M.Err → Prop) (e : M.Err) :
    0 ≤ keptSubLaw M kept e := by
  unfold keptSubLaw
  split_ifs
  · exact M.ν_nonneg e
  · exact le_rfl

/-- Structural witness linking the kept-error sub-law `keptSubLaw M kept` of a finite decoder
model `M` to the slot-norm concentration framework `U11E.Slot`. Restates `U11N14.SlotConcLink`
so that `hev` and `hF` apply to the kept-error sub-law rather than to the full law including
the tail bucket. -/
structure SlotConcLinkKept {S_cnt : ℕ} [NeZero S_cnt] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (f0 d0 : ℝ) where
  kept : M.Err → Prop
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
  hev : ∀ e, kept e → U11Q.tn (M.ev e) ≤ U11E.tripleNorm N_err Sl (x e)
  hF : U11N12.Fact23cFinite (keptSubLaw M kept) x s_err

/-- Parameter and slot-decomposition hypotheses for `U11N15.RoundSpec` producing a
`SlotConcLinkKept` witness for `U11N15.concreteM` from `Fact23cDGauss`. -/
structure SlotConcSpec {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s f0 d0 : ℝ) where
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
  hs_le : s ≤ s_err
  Sl : Fin (N_err / 2) → U11E.Slot (U11M2.Eu P.n) d_err
  hev_kept : ∀ v ∈ U11N15.keptBall X R hR sp.ρ,
    U11Q.tn (sp.emb v) ≤ U11E.tripleNorm N_err Sl v

/-- Error vector map extracting `gv e` (`v.1` on kept errors `some v`, `0` on `none`). -/
def concreteErrVec {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ) :
    (U11N15.concreteM hR sp s d0 I).Err → U11M2.Eu P.n
  | some v => v.1
  | none => 0

/-- Exponential moment bound `Fact23cFinite` for the kept-error sub-law of `U11N15.concreteM`
at width `s_err >= s > 0`, derived from the discrete Gaussian hypothesis `Fact23cDGauss` via
pointwise equality of the kept weights with `U11M2.dGauss`. -/
theorem fact23cFinite_keptSubLaw_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hF23c : Fact23cDGauss) (hn : 1 ≤ P.n)
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    {s s_err : ℝ} (hs : 0 < s) (hs_le : s ≤ s_err) (d0 : ℝ) (I : ℕ) :
    U11N12.Fact23cFinite
      (keptSubLaw (U11N15.concreteM hR sp s d0 I) (fun e => e ≠ none))
      (concreteErrVec hR sp s d0 I) s_err := by
  have : DiscreteTopology (U11M7.groupG X R) := U11M7.scaledDual_discrete X.isLat_L R hR
  have hs_err : 0 < s_err := lt_of_lt_of_le hs hs_le
  intro y
  set y' : U11M2.Eu P.n := (s / s_err) • y
  have hsum_eq :
      ∑ e : (U11N15.concreteM hR sp s d0 I).Err,
        keptSubLaw (U11N15.concreteM hR sp s d0 I) (fun e => e ≠ none) e *
          Real.exp (2 * Real.pi / s_err * inner ℝ (concreteErrVec hR sp s d0 I e) y) =
      ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
        (U11M2.dGauss s (U11M7.groupG X R) v.1).toReal *
          Real.exp (2 * Real.pi * inner ℝ v.1 y' / s) := by
    refine (concreteM_sum_err hR sp s d0 I _).trans ?_
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
    · have h0 : keptSubLaw (U11N15.concreteM hR sp s d0 I) (fun e => e ≠ none) none = 0 := by
        unfold keptSubLaw
        exact ite_eq_right (not_not.mpr rfl)
      exact (congrArg (· * _) h0).trans (zero_mul _)
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hnu : keptSubLaw (U11N15.concreteM hR sp s d0 I) (fun e => e ≠ none) (some v) =
          (U11M2.dGauss s (U11M7.groupG X R) v.1).toReal := by
        unfold keptSubLaw
        refine (ite_eq_left (Option.some_ne_none v)).trans ?_
        refine (concreteM_ν_some hR sp s d0 I v).trans ?_
        rw [U11N15.sPos_eq_of_pos hs]
      have hexp : 2 * Real.pi / s_err * inner ℝ (concreteErrVec hR sp s d0 I (some v)) y =
          2 * Real.pi * inner ℝ v.1 y' / s := by
        change 2 * Real.pi / s_err * inner ℝ v.1 y =
          2 * Real.pi * inner ℝ v.1 ((s / s_err) • y) / s
        rw [real_inner_smul_right]
        have hmul : 2 * Real.pi * (s / s_err * inner ℝ v.1 y) =
            (2 * Real.pi / s_err * inner ℝ v.1 y) * s := by ring
        rw [hmul, mul_div_cancel_right₀ _ hs.ne']
      exact congrArg₂ (· * ·) hnu (congrArg Real.exp hexp)
  refine le_trans (le_of_eq hsum_eq) ?_
  let φ : {v // v ∈ U11N15.keptBall X R hR sp.ρ} → U11M7.groupG X R :=
    fun v => ⟨v.1, U11N15.keptBall_subset_groupG X R hR sp.ρ v.2⟩
  have hφ : Function.Injective φ := fun _ _ h =>
    Subtype.ext (congrArg (fun g : U11M7.groupG X R => (g : U11M2.Eu P.n)) h)
  let fE : U11M7.groupG X R → ℝ≥0∞ := fun g =>
    U11M2.dGauss s (U11M7.groupG X R) g.1 *
      ENNReal.ofReal (Real.exp (2 * Real.pi * inner ℝ g.1 y' / s))
  have hleE : ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}, fE (φ v) ≤
      ENNReal.ofReal (Real.exp (Real.pi * ‖y'‖ ^ 2)) := by
    have h1 := ENNReal.tsum_comp_le_tsum_of_injective hφ fE
    rw [tsum_fintype] at h1
    exact h1.trans (hF23c P.n hn (U11M7.groupG X R) s hs y')
  have hterm : ∀ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
      fE (φ v) = ENNReal.ofReal ((U11M2.dGauss s (U11M7.groupG X R) v.1).toReal *
        Real.exp (2 * Real.pi * inner ℝ v.1 y' / s)) := by
    intro v
    dsimp only [fE, φ]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (U11N7.dGauss_ne_top hs ⟨v.1, U11N15.keptBall_subset_groupG X R hR sp.ρ v.2⟩)]
  simp_rw [hterm] at hleE
  have hsum_nn : ∀ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
      0 ≤ (U11M2.dGauss s (U11M7.groupG X R) v.1).toReal *
        Real.exp (2 * Real.pi * inner ℝ v.1 y' / s) :=
    fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hsum_nn v)] at hleE
  have hleR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hleE
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun v _ => hsum_nn v)),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hleR
  refine hleR.trans (Real.exp_le_exp.mpr ?_)
  have hrat_nn : 0 ≤ s / s_err := div_nonneg hs.le hs_err.le
  have hrat_le : s / s_err ≤ 1 := (div_le_one hs_err).mpr hs_le
  have hny : ‖y'‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    dsimp only [y']
    rw [norm_smul, Real.norm_of_nonneg hrat_nn, mul_pow]
    have hsq : (s / s_err) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖y‖]
  exact mul_le_mul_of_nonneg_left hny Real.pi_pos.le

/-- Constructs a `SlotConcLinkKept` witness for `U11N15.concreteM hR sp s d0 I` from
`Fact23cDGauss` and a `SlotConcSpec` witness. -/
theorem slotConcLinkKept_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hF23c : Fact23cDGauss) (hn : 1 ≤ P.n)
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    {s f0 d0 : ℝ} (hs : 0 < s) (I : ℕ)
    (S : SlotConcSpec hR sp s f0 d0) :
    Nonempty (SlotConcLinkKept (U11N15.concreteM hR sp s d0 I) f0 d0) :=
  ⟨{ kept := fun e => e ≠ none
     E := U11M2.Eu P.n
     N_err := S.N_err
     d_err := S.d_err
     hN_err := S.hN_err
     hd_err := S.hd_err
     C1_err := S.C1_err
     κ_err := S.κ_err
     s_err := S.s_err
     hC1_err := S.hC1_err
     hκ_err := S.hκ_err
     hk_err := S.hk_err
     hs_err := S.hs_err
     x := concreteErrVec hR sp s d0 I
     Sl := S.Sl
     hev := fun e he => by
       cases e with
       | none => exact absurd rfl he
       | some v => exact S.hev_kept v.1 v.2
     hF := fact23cFinite_keptSubLaw_concrete hF23c hn hR sp hs S.hs_le d0 I }⟩

/-! ## Deriving `I_Fact23b` from `SlotConcLinkKept` and tail-bucket mass -/

/-- Derives `U11N12.I_Fact23b M d0 q0` from a `SlotConcLinkKept` witness via
`U11E.slot_concentration` on `keptSubLaw M L.kept`, accounting for the remaining bucket mass
outside `L.kept`. -/
theorem hF23b_of_kept {S_cnt : ℕ} [NeZero S_cnt] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : U11Q.DecoderModel S_cnt F) (f0 d0 q0 : ℝ)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0)
    (L : SlotConcLinkKept M f0 d0)
    (hq0_ge : f0 / 10 + ∑ e ∈ Finset.univ.filter (fun e => ¬ L.kept e), M.ν e ≤ q0) :
    U11N12.I_Fact23b M d0 q0 := by
  let := L.instNACG
  let := L.instIPS
  have hconc :
      U11E.prob (keptSubLaw M L.kept) (fun e => d0 < U11E.tripleNorm L.N_err L.Sl (L.x e)) ≤
        f0 / 10 :=
    U11E.slot_concentration (keptSubLaw M L.kept) (keptSubLaw_nonneg M L.kept) L.x
      L.N_err L.d_err L.hN_err L.hd_err L.C1_err L.κ_err f0 d0 L.s_err
      L.hC1_err L.hκ_err hf0 hf1 hd0 L.hk_err L.hs_err L.Sl L.hF
  have hkept_le :
      ∑ e ∈ Finset.univ.filter (fun e => L.kept e), M.ν e * U11Q.ind (d0 < U11Q.tn (M.ev e)) ≤
        U11E.prob (keptSubLaw M L.kept) (fun e => d0 < U11E.tripleNorm L.N_err L.Sl (L.x e)) := by
    rw [Finset.sum_filter]
    unfold U11E.prob
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hk : L.kept e
    · simp only [hk, ite_true, keptSubLaw]
      by_cases ht : d0 < U11Q.tn (M.ev e)
      · have htr : d0 < U11E.tripleNorm L.N_err L.Sl (L.x e) :=
          lt_of_lt_of_le ht (L.hev e hk)
        simp [U11Q.ind, ht, htr]
      · simp only [U11Q.ind, ht, ite_false, mul_zero]
        split_ifs
        · exact M.ν_nonneg e
        · exact le_rfl
    · simp [hk, keptSubLaw]
  have hbuck_le :
      ∑ e ∈ Finset.univ.filter (fun e => ¬ L.kept e), M.ν e * U11Q.ind (d0 < U11Q.tn (M.ev e)) ≤
        ∑ e ∈ Finset.univ.filter (fun e => ¬ L.kept e), M.ν e := by
    refine Finset.sum_le_sum fun e _ => ?_
    calc M.ν e * U11Q.ind (d0 < U11Q.tn (M.ev e))
        ≤ M.ν e * 1 := mul_le_mul_of_nonneg_left (U11Q.ind_le_one _) (M.ν_nonneg e)
      _ = M.ν e := mul_one _
  unfold U11N12.I_Fact23b U11Q.DecoderModel.Fact23b
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => L.kept e)]
  linarith

/-- Derives `U11N12.I_Fact23b` for `U11N15.concreteM hR sp s d0 I` from `Fact23cDGauss`,
a `SlotConcSpec` witness, and the tail-bucket mass bound
`f0 / 10 + truncWeights (groupG X R) s (keptBall X R hR sp.ρ) none <= q0`. -/
theorem hF23b_concrete {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hF23c : Fact23cDGauss) (hn : 1 ≤ P.n)
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d)
    {s f0 d0 q0 : ℝ} (hs : 0 < s) (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0) (I : ℕ)
    (S : SlotConcSpec hR sp s f0 d0)
    (hq0_ge : f0 / 10 +
      U11N15.truncWeights (U11M7.groupG X R) s (U11N15.keptBall X R hR sp.ρ) none ≤ q0) :
    U11N12.I_Fact23b (U11N15.concreteM hR sp s d0 I) d0 q0 := by
  let L : SlotConcLinkKept (U11N15.concreteM hR sp s d0 I) f0 d0 :=
    { kept := fun e => e ≠ none
      E := U11M2.Eu P.n
      N_err := S.N_err
      d_err := S.d_err
      hN_err := S.hN_err
      hd_err := S.hd_err
      C1_err := S.C1_err
      κ_err := S.κ_err
      s_err := S.s_err
      hC1_err := S.hC1_err
      hκ_err := S.hκ_err
      hk_err := S.hk_err
      hs_err := S.hs_err
      x := concreteErrVec hR sp s d0 I
      Sl := S.Sl
      hev := fun e he => by
        cases e with
        | none => exact absurd rfl he
        | some v => exact S.hev_kept v.1 v.2
      hF := fact23cFinite_keptSubLaw_concrete hF23c hn hR sp hs S.hs_le d0 I }
  refine hF23b_of_kept (U11N15.concreteM hR sp s d0 I) f0 d0 q0 hf0 hf1 hd0 L ?_
  refine le_trans (add_le_add le_rfl (le_of_eq ?_)) hq0_ge
  rw [Finset.sum_filter]
  refine (concreteM_sum_err hR sp s d0 I _).trans ?_
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine (ite_eq_left (not_not.mpr rfl)).trans ?_
    refine (concreteM_ν_none hR sp s d0 I).trans ?_
    rw [U11N15.sPos_eq_of_pos hs]
  · refine Finset.sum_eq_zero fun v _ => ?_
    exact ite_eq_right (not_not_intro (Option.some_ne_none v))

/-! ## Impossibility of full-law `Fact23cFinite` on `U11N15.concreteM` -/

/-- Any finite probability law `p` (`sum p = 1`) satisfying `Fact23cFinite p x s` at `s > 0`
must have zero expectation `sum p(omega) x(omega) = 0`. -/
theorem fact23cFinite_sum_smul_eq_zero {Ω E : Type} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    {x : Ω → E} {s : ℝ} (hs : 0 < s) (hF : U11N12.Fact23cFinite p x s) :
    ∑ ω, p ω • x ω = 0 := by
  set v : E := ∑ ω, p ω • x ω
  by_contra hv
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  set t : ℝ := min (1 / (2 * Real.pi * ‖v‖ ^ 2 + 2)) (1 / (2 * s))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ 1 / (2 * Real.pi * ‖v‖ ^ 2 + 2) := min_le_left _ _
  have ht2 : t ≤ 1 / (2 * s) := min_le_right _ _
  have ht_half : t ≤ 1 / 2 :=
    ht1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos])
  set u : ℝ := Real.pi * ‖t • v‖ ^ 2
  have hu_eq : u = Real.pi * t ^ 2 * ‖v‖ ^ 2 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    ring
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hu_le : u ≤ 1 / 2 := by
    have hmul : t * (2 * Real.pi * ‖v‖ ^ 2 + 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht1
    have hpi_t : Real.pi * ‖v‖ ^ 2 * t ≤ 1 / 2 := by nlinarith
    rw [hu_eq]
    have hsq : Real.pi * t ^ 2 * ‖v‖ ^ 2 = (Real.pi * ‖v‖ ^ 2 * t) * t := by ring
    rw [hsq]
    nlinarith
  have hexp_u : Real.exp u ≤ 1 + 2 * u := by
    have h1 : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      linarith
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos u).ne'] at hmul
    have h3 : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have h4 : 0 < 1 - u := by linarith
    nlinarith
  have hlow : 1 + 2 * Real.pi / s * t * ‖v‖ ^ 2 ≤
      ∑ ω, p ω * Real.exp (2 * Real.pi / s * inner ℝ (x ω) (t • v)) := by
    have hpt : ∀ ω, p ω * (1 + 2 * Real.pi / s * inner ℝ (x ω) (t • v)) ≤
        p ω * Real.exp (2 * Real.pi / s * inner ℝ (x ω) (t • v)) := fun ω =>
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * Real.pi / s * inner ℝ (x ω) (t • v))]) (hp ω)
    refine le_trans ?_ (Finset.sum_le_sum fun ω _ => hpt ω)
    have hsum_id : ∑ ω, p ω * (1 + 2 * Real.pi / s * inner ℝ (x ω) (t • v)) =
        1 + 2 * Real.pi / s * t * ‖v‖ ^ 2 := by
      have hlin : ∑ ω, p ω * (1 + 2 * Real.pi / s * inner ℝ (x ω) (t • v)) =
          (∑ ω, p ω) + (2 * Real.pi / s * t) * ∑ ω, inner ℝ (p ω • x ω) v := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, real_inner_smul_right,
          real_inner_smul_left, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
      rw [hlin, hsum, ← sum_inner, real_inner_self_eq_norm_sq]
    exact le_of_eq hsum_id.symm
  have hup := (hF (t • v)).trans hexp_u
  rw [hu_eq] at hup
  have hcomb : 2 * Real.pi / s * t * ‖v‖ ^ 2 ≤ 2 * Real.pi * t ^ 2 * ‖v‖ ^ 2 := by linarith
  have hpos_fac : 0 < 2 * Real.pi * t * ‖v‖ ^ 2 := by positivity
  have hinv_le : 1 / s ≤ t := by
    have hrew1 : 2 * Real.pi / s * t * ‖v‖ ^ 2 = (1 / s) * (2 * Real.pi * t * ‖v‖ ^ 2) := by ring
    have hrew2 : 2 * Real.pi * t ^ 2 * ‖v‖ ^ 2 = t * (2 * Real.pi * t * ‖v‖ ^ 2) := by ring
    rw [hrew1, hrew2] at hcomb
    exact le_of_mul_le_mul_right hcomb hpos_fac
  have hlt : 1 / (2 * s) < 1 / s := by
    rw [div_lt_div_iff₀ (by positivity) hs]
    linarith
  linarith

lemma tripleNorm_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} (Sl : Fin (N / 2) → U11E.Slot E d) :
    U11E.tripleNorm N Sl (0 : E) = 0 := by
  unfold U11E.tripleNorm U11E.slotSq
  have hproj : ∀ j, (Sl j).proj (0 : E) = 0 := fun j => by
    unfold U11E.Slot.proj
    simp
  simp_rw [hproj, norm_zero, sq, mul_zero, Real.sqrt_zero]
  cases isEmpty_or_nonempty (Fin (N / 2)) with
  | inl _ =>
    change sSup (Set.range fun _ : Fin (N / 2) => (0 : ℝ)) = 0
    rw [Set.range_eq_empty, Real.sSup_empty]
  | inr _ => exact ciSup_const

/-- The kept ball `keptBall X R hR ρ` is closed under negation. -/
lemma neg_mem_keptBall {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    (hR : 0 < R) (ρ : ℝ) {v : U11M2.Eu P.n} (hv : v ∈ U11N15.keptBall X R hR ρ) :
    -v ∈ U11N15.keptBall X R hR ρ := by
  rw [U11N15.mem_keptBall] at hv ⊢
  exact ⟨(U11M7.groupG X R).neg_mem hv.1, by simpa using hv.2⟩

/-- Symmetry of the kept error weights: `concreteM.ν (some (-v)) = concreteM.ν (some v)`. -/
lemma concreteM_ν_some_neg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (v : {v // v ∈ U11N15.keptBall X R hR sp.ρ}) :
    (U11N15.concreteM hR sp s d0 I).ν (some ⟨-v.1, neg_mem_keptBall hR sp.ρ v.2⟩) =
      (U11N15.concreteM hR sp s d0 I).ν (some v) := by
  rw [concreteM_ν_some, concreteM_ν_some]
  congr 1
  unfold U11M2.dGauss U11M2.rhoE U11M2.rho
  simp

/-- Any odd vector map on the kept ball has zero weighted sum under `concreteM.ν`. -/
lemma kept_sum_smul_eq_zero_of_odd {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    {E : Type} [NormedAddCommGroup E] [Module ℝ E]
    (f : {v // v ∈ U11N15.keptBall X R hR sp.ρ} → E)
    (hodd : ∀ v, f ⟨-v.1, neg_mem_keptBall hR sp.ρ v.2⟩ = -f v) :
    ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
      (U11N15.concreteM hR sp s d0 I).ν (some v) • f v = 0 := by
  let inv : {v // v ∈ U11N15.keptBall X R hR sp.ρ} ≃ {v // v ∈ U11N15.keptBall X R hR sp.ρ} :=
    { toFun := fun v => ⟨-v.1, neg_mem_keptBall hR sp.ρ v.2⟩
      invFun := fun v => ⟨-v.1, neg_mem_keptBall hR sp.ρ v.2⟩
      left_inv := fun v => Subtype.ext (neg_neg v.1)
      right_inv := fun v => Subtype.ext (neg_neg v.1) }
  set S : E := ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
    (U11N15.concreteM hR sp s d0 I).ν (some v) • f v
  have hneg : S = -S := by
    calc S = ∑ v, (U11N15.concreteM hR sp s d0 I).ν (some (inv v)) • f (inv v) :=
          (Equiv.sum_comp inv _).symm
      _ = ∑ v, (U11N15.concreteM hR sp s d0 I).ν (some v) • (-f v) :=
          Finset.sum_congr rfl fun v _ =>
            congrArg₂ (· • ·) (concreteM_ν_some_neg hR sp s d0 I v) (hodd v)
      _ = ∑ v, -((U11N15.concreteM hR sp s d0 I).ν (some v) • f v) :=
          Finset.sum_congr rfl fun v _ => smul_neg _ _
      _ = -S := Finset.sum_neg_distrib _
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    calc S + S = (-S) + S := by rw [← hneg]
      _ = 0 := neg_add_cancel S
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Refutation of the uncorrected full-law `Fact23cFinite` on `U11N15.concreteM`: if the
tail-bucket weight `M.ν none` is strictly positive, `x` is odd on kept errors, and `hev` holds
at `e = none`, then `Fact23cFinite M.ν x s_err` is false for every `s_err > 0`. -/
theorem not_fact23cFinite_concreteM {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {R S_cnt n d : ℕ} [NeZero S_cnt]
    (hR : 0 < R) (sp : U11N15.RoundSpec P X R S_cnt n d) (s d0 : ℝ) (I : ℕ)
    (hbucket_pos : 0 < (U11N15.concreteM hR sp s d0 I).ν none)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : (U11N15.concreteM hR sp s d0 I).Err → E)
    (hodd : ∀ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
      x (some ⟨-v.1, neg_mem_keptBall hR sp.ρ v.2⟩) = -x (some v))
    {N_err d_err : ℕ} (Sl : Fin (N_err / 2) → U11E.Slot E d_err)
    (hev_none : U11Q.tn ((U11N15.concreteM hR sp s d0 I).ev none) ≤
      U11E.tripleNorm N_err Sl (x none))
    {s_err : ℝ} (hs_err : 0 < s_err) :
    ¬ U11N12.Fact23cFinite (U11N15.concreteM hR sp s d0 I).ν x s_err := by
  intro hF
  have hmean := fact23cFinite_sum_smul_eq_zero
    (U11N15.concreteM hR sp s d0 I).ν_nonneg
    (U11N15.concreteM hR sp s d0 I).ν_sum hs_err hF
  have hkept0 := kept_sum_smul_eq_zero_of_odd hR sp s d0 I (fun v => x (some v)) hodd
  have hnone0 : (U11N15.concreteM hR sp s d0 I).ν none • x none = 0 := by
    have hsplit := concreteM_sum_err hR sp s d0 I
      (fun e => (U11N15.concreteM hR sp s d0 I).ν e • x e)
    calc (U11N15.concreteM hR sp s d0 I).ν none • x none
        = (U11N15.concreteM hR sp s d0 I).ν none • x none + 0 := (add_zero _).symm
      _ = (U11N15.concreteM hR sp s d0 I).ν none • x none +
            ∑ v : {v // v ∈ U11N15.keptBall X R hR sp.ρ},
              (U11N15.concreteM hR sp s d0 I).ν (some v) • x (some v) :=
          congrArg _ hkept0.symm
      _ = ∑ e : (U11N15.concreteM hR sp s d0 I).Err,
            (U11N15.concreteM hR sp s d0 I).ν e • x e := hsplit.symm
      _ = 0 := hmean
  have hx_none_zero : x none = 0 := (smul_eq_zero.mp hnone0).resolve_left hbucket_pos.ne'
  have hle : ‖sp.b ⟨0, sp.hd⟩‖ ≤ 0 := by
    calc ‖sp.b ⟨0, sp.hd⟩‖
        = U11Q.tn ((U11N15.concreteM hR sp s d0 I).ev none) := (concreteM_tn_none hR sp s d0 I).symm
      _ ≤ U11E.tripleNorm N_err Sl (x none) := hev_none
      _ = U11E.tripleNorm N_err Sl 0 := congrArg (U11E.tripleNorm N_err Sl) hx_none_zero
      _ = 0 := tripleNorm_zero Sl
  have hb_pos : 0 < ‖sp.b ⟨0, sp.hd⟩‖ := norm_pos_iff.mpr (sp.hb.ne_zero ⟨0, sp.hd⟩)
  linarith

end U11N16

end
