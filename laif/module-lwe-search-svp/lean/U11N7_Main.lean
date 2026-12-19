import Mathlib
import U11N7_Iface

/-!
# Finite model of one round and its comparison with the decoder

A round is described by finite probability spaces: the choices `ω` (a grid point and finite
random data), the error numbers, and the outcomes of the runs, each pushed forward to the finite
types `W`, `Err`, `T`.  The decoder model `U11Q.DecoderModel` is built from these pushforward
weights.  Errors in the bucket `bucket` stand for the errors beyond the truncation radius: the run
makes no update and the output is wrong, so they count as failures.  The family `Dec` of
coset-invariant decoders has success probability at least that of the model on every error kept,
and the law of the kept errors dominates the discrete Gaussian on `G`.
-/

noncomputable section
open Finset Classical U11Q

namespace U11N7

/-- Pushforward of the weights `p` along `f`. -/
def push {Ω X : Type} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) (a : X) : ℝ :=
  ∑ o, p o * ind (f o = a)

lemma push_nonneg {Ω X : Type} [Fintype Ω] [Fintype X] {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o)
    (f : Ω → X) (a : X) : 0 ≤ push p f a :=
  Finset.sum_nonneg (fun o _ => mul_nonneg (hp o) (ind_nonneg _))

lemma push_sum {Ω X : Type} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) :
    ∑ a, push p f a = ∑ o, p o := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [← Finset.mul_sum]
  have : ∑ a, ind (f o = a) = 1 := by simp [ind]
  rw [this, mul_one]

/-- The states of a run with no update stay at `0`. -/
lemma xiSeq_zero {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d0 : ℝ)
    (th : ℕ → Fin S → ℝ) (A : ℕ → Fin S → F) (h : ∀ i j, th i j ≤ 0) (I : ℕ) :
    xiSeq d0 th A I = 0 := by
  induction I with
  | zero => rfl
  | succ i ih =>
    funext j
    simp only [xiSeq, ih, Pi.zero_apply]
    rw [if_neg (not_lt.2 (h i j))]

/-- The finite data of one round of the test of a decoder, with `S` slots in `ℝ^n`, the lattice
basis `b` of the rounding, and the link to the decoders `Dec ω` of the lattice `Λ` of `ℝ^m`.
The stage count is `I` and the width is `d0`. -/
structure RoundData (S n d m : ℕ) [NeZero S] (Λ G : AddSubgroup (U11M2.Eu m))
    [DiscreteTopology G] (s d0 : ℝ) (I : ℕ) where
  Ω0 : Type
  Ωe : Type
  Ωt : Type
  W : Type
  Err : Type
  T : Type
  [fΩ0 : Fintype Ω0]
  [fΩe : Fintype Ωe]
  [fΩt : Fintype Ωt]
  [fW : Fintype W]
  [fE : Fintype Err]
  [fT : Fintype T]
  /-- weights of the choices -/
  p0 : Ω0 → ℝ
  /-- weights of the error numbers -/
  pe : Ωe → ℝ
  /-- weights of the run randomness, given the choice and the error -/
  pt : W → Err → Ωt → ℝ
  p0_nonneg : ∀ o, 0 ≤ p0 o
  p0_sum : ∑ o, p0 o = 1
  pe_nonneg : ∀ o, 0 ≤ pe o
  pe_sum : ∑ o, pe o = 1
  pt_nonneg : ∀ a e o, 0 ≤ pt a e o
  pt_sum : ∀ a e, ∑ o, pt a e o = 1
  /-- the choice realised by a point of the first space -/
  w : Ω0 → W
  /-- the error realised by a point of the second space -/
  er : Ωe → Err
  /-- the run outcome realised by a point of the third space -/
  run : W → Err → Ωt → T
  ev : Err → Fin S → En n
  th : ℕ → Fin S → W → Err → T → ℝ
  A : ℕ → Fin S → W → Err → T → En n
  /-- the rounding of the final state -/
  dec : Err → (Fin S → En n) → (Fin S → En n)
  /-- the lattice basis of the rounding -/
  b : Fin d → En n
  /-- nearest plane rounding -/
  np : En n → En n
  hNP : I_NP b np
  /-- a representative of the class of the error modulo the lattice -/
  cos : Err → Fin S → En n
  ev_cos : ∀ e j, ev e j - cos e j ∈ MlweJ.lat b
  dec_def : ∀ e x j, dec e x j = cos e j - np (cos e j - x j)
  /-- the errors beyond the truncation radius -/
  bucket : Err → Prop
  bucket_th : ∀ e, bucket e → ∀ i j a τ, th i j a e τ ≤ 0
  bucket_dec : ∀ e, bucket e → dec e 0 ≠ ev e
  /-- the decoders realised from the run outcomes -/
  Dec : W → U11M2.Decoder Λ
  /-- the vector of `ℝ^m` of an error kept -/
  gv : Err → U11M2.Eu m
  s_pos : 0 < s
  gv_mem : ∀ e, ¬ bucket e → gv e ∈ G
  gv_inj : ∀ e e', ¬ bucket e → ¬ bucket e' → gv e = gv e' → e = e'
  /-- the law of the errors kept dominates the discrete Gaussian on `G` -/
  nu_ge : ∀ e, ¬ bucket e → (U11M2.dGauss s G (gv e)).toReal ≤
    ∑ o, pe o * ind (er o = e)
  /-- the bucket carries at least the Gaussian mass of the errors not kept -/
  bucket_mass : 1 - ∑ e ∈ Finset.univ.filter (fun e => ¬ bucket e),
      (U11M2.dGauss s G (gv e)).toReal ≤
    ∑ e ∈ Finset.univ.filter (fun e => bucket e), ∑ o, pe o * ind (er o = e)
  /-- the success probability of the decoder dominates that of the model on the errors kept -/
  dec_succ : ∀ a e, ¬ bucket e →
    ∑ τ, (∑ o, pt a e o * ind (run a e o = τ)) *
      ind (dec e (xiSeq d0 (fun i j => th i j a e τ) (fun i j => A i j a e τ) I) = ev e)
      ≤ (Dec a).p (gv e)

attribute [instance] RoundData.fΩ0 RoundData.fΩe RoundData.fΩt RoundData.fW RoundData.fE
  RoundData.fT

variable {S n d m : ℕ} [NeZero S] {Λ G : AddSubgroup (U11M2.Eu m)} [DiscreteTopology G]
  {s d0 : ℝ} {I : ℕ}

/-- The decoder model of a round, with the pushforward probability weights. -/
@[reducible] def toDecoderModel (R : RoundData S n d m Λ G s d0 I) : U11Q.DecoderModel S (En n) where
  W := R.W
  T := R.T
  Err := R.Err
  μ := push R.p0 R.w
  ν := push R.pe R.er
  lam := fun a e => push (R.pt a e) (R.run a e)
  ev := R.ev
  th := R.th
  A := R.A
  dec := R.dec
  μ_nonneg := push_nonneg R.p0_nonneg _
  μ_sum := by rw [push_sum, R.p0_sum]
  ν_nonneg := push_nonneg R.pe_nonneg _
  ν_sum := by rw [push_sum, R.pe_sum]
  lam_nonneg := fun a e => push_nonneg (R.pt_nonneg a e) _
  lam_sum := fun a e => by rw [push_sum, R.pt_sum]

/-! ### Comparison of the failure probabilities -/

lemma dGauss_le_one {m : ℕ} {G : AddSubgroup (U11M2.Eu m)} [DiscreteTopology G] {s : ℝ}
    (hs : 0 < s) (g : G) : U11M2.dGauss s G g.1 ≤ 1 := by
  have := ENNReal.le_tsum (f := fun e : G => U11M2.dGauss s G e.1) g
  rw [U11M2.dGauss_tsum_eq_one G hs] at this
  exact this

lemma dGauss_ne_top {m : ℕ} {G : AddSubgroup (U11M2.Eu m)} [DiscreteTopology G] {s : ℝ}
    (hs : 0 < s) (g : G) : U11M2.dGauss s G g.1 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (dGauss_le_one hs g)

/-- Finitely many distinct points of `G`: the Gaussian-weighted success probability is at least
the finite sum. -/
lemma sum_le_S {m : ℕ} {Λ G : AddSubgroup (U11M2.Eu m)} [DiscreteTopology G] {s : ℝ}
    (hs : 0 < s) (D : U11M2.Decoder Λ) {ι : Type} [Fintype ι] (g : ι → U11M2.Eu m)
    (hmem : ∀ i, g i ∈ G) (hinj : Function.Injective g) :
    ∑ i, (U11M2.dGauss s G (g i)).toReal * D.p (g i) ≤ D.S G s := by
  set φ : ι → G := fun i => ⟨g i, hmem i⟩ with hφ
  have hφi : Function.Injective φ := fun i j h => hinj (congrArg Subtype.val h)
  set F : G → ENNReal := fun x => U11M2.dGauss s G x.1 * D.pE x.1 with hF
  have hpE1 : ∀ e, D.pE e ≤ 1 := fun e => by
    have := D.prob e
    exact MeasureTheory.prob_le_one
  have hSE : D.SE G s ≤ 1 := by
    unfold U11M2.Decoder.SE U11M2.successProb
    calc ∑' e : G, U11M2.dGauss s G e.1 * D.pE e.1 ≤ ∑' e : G, U11M2.dGauss s G e.1 :=
          ENNReal.tsum_le_tsum (fun e => mul_le_of_le_one_right' (hpE1 _))
      _ = 1 := U11M2.dGauss_tsum_eq_one G hs
  have hne : D.SE G s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hSE
  have h1 : ∑ i, F (φ i) ≤ D.SE G s := by
    have := ENNReal.tsum_comp_le_tsum_of_injective hφi F
    rwa [tsum_fintype] at this
  have h2 : ∀ i, F (φ i) = ENNReal.ofReal ((U11M2.dGauss s G (g i)).toReal * D.p (g i)) := by
    intro i
    simp only [hF, hφ]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (dGauss_ne_top hs (φ i)),
      D.pE_eq_ofReal_p]
  simp_rw [h2] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg
    (D.p_nonneg _))] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1

namespace RoundData
variable (R : RoundData S n d m Λ G s d0 I)

/-- Success probability of the model on the error `e` for the choice `a`. -/
def psucc (a : R.W) (e : R.Err) : ℝ :=
  ∑ τ, (toDecoderModel R).lam a e τ *
    ind ((toDecoderModel R).dec e ((toDecoderModel R).xi d0 a (e, τ) I) = (toDecoderModel R).ev e)

lemma failE_eq (a : R.W) (e : R.Err) :
    ∑ τ, (toDecoderModel R).lam a e τ * ind ((toDecoderModel R).Fl d0 I a (e, τ))
      = 1 - R.psucc a e := by
  unfold psucc
  have h := (toDecoderModel R).lam_sum a e
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  rw [← h]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← mul_add]
  have : ind ((toDecoderModel R).Fl d0 I a (e, τ)) +
      ind ((toDecoderModel R).dec e ((toDecoderModel R).xi d0 a (e, τ) I) = (toDecoderModel R).ev e) = 1 := by
    unfold DecoderModel.Fl ind
    by_cases hh : R.dec e ((toDecoderModel R).xi d0 a (e, τ) I) = R.ev e <;>
      simp [hh, toDecoderModel]
  rw [this, mul_one]

lemma failE_bucket (a : R.W) (e : R.Err) (he : R.bucket e) :
    ∑ τ, (toDecoderModel R).lam a e τ * ind ((toDecoderModel R).Fl d0 I a (e, τ)) = 1 := by
  have hFl : ∀ τ, (toDecoderModel R).Fl d0 I a (e, τ) := by
    intro τ
    unfold DecoderModel.Fl DecoderModel.xi
    have : xiSeq d0 (fun i j => (toDecoderModel R).th i j a e τ)
        (fun i j => (toDecoderModel R).A i j a e τ) I = 0 :=
      xiSeq_zero d0 _ _ (fun i j => R.bucket_th e he i j a τ) I
    rw [this]
    exact R.bucket_dec e he
  simp_rw [show ∀ τ, ind ((toDecoderModel R).Fl d0 I a (e, τ)) = 1 from
    fun τ => by simp [ind, hFl τ], mul_one]
  exact (toDecoderModel R).lam_sum a e

lemma fail_eq (a : R.W) :
    (toDecoderModel R).fail d0 I a = ∑ e, (toDecoderModel R).ν e *
      ∑ τ, (toDecoderModel R).lam a e τ * ind ((toDecoderModel R).Fl d0 I a (e, τ)) := by
  unfold DecoderModel.fail DecoderModel.kap
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  ring

/-- The failure probability of the decoder `Dec a` is at most that of the model. -/
theorem fail_le (a : R.W) : (R.Dec a).f G s ≤ (toDecoderModel R).fail d0 I a := by
  set N : Finset R.Err := Finset.univ.filter (fun e => ¬ R.bucket e) with hN
  set Bk : Finset R.Err := Finset.univ.filter (fun e => R.bucket e) with hBk
  set Dr : R.Err → ℝ := fun e => (U11M2.dGauss s G (R.gv e)).toReal with hDr
  have hν : ∀ e, (toDecoderModel R).ν e = ∑ o, R.pe o * ind (R.er o = e) := fun e => rfl
  -- the model failure probability
  have hfail : (toDecoderModel R).fail d0 I a =
      ∑ e ∈ N, (toDecoderModel R).ν e * (1 - R.psucc a e) +
      ∑ e ∈ Bk, (toDecoderModel R).ν e := by
    rw [fail_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => R.bucket e)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [failE_eq]
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [failE_bucket R a e (Finset.mem_filter.1 he).2, mul_one]
  -- lower bound on the success probability
  have hS : ∑ e ∈ N, Dr e * (R.Dec a).p (R.gv e) ≤ (R.Dec a).S G s := by
    have := sum_le_S (G := G) R.s_pos (R.Dec a) (ι := {e // ¬ R.bucket e}) (fun e => R.gv e.1)
      (fun e => R.gv_mem e.1 e.2)
      (fun e e' h => Subtype.ext (R.gv_inj e.1 e'.1 e.2 e'.2 h))
    rw [← Finset.sum_subtype N (fun e => by simp [hN]) (fun e => Dr e * (R.Dec a).p (R.gv e))]
      at this
    exact this
  have hp1 := fun e => (R.Dec a).p_le_one e
  have hp0 := fun e => (R.Dec a).p_nonneg e
  have hDr0 : ∀ e, 0 ≤ Dr e := fun e => ENNReal.toReal_nonneg
  have hps0 : ∀ e, 0 ≤ R.psucc a e := fun e =>
    Finset.sum_nonneg (fun τ _ => mul_nonneg ((toDecoderModel R).lam_nonneg _ _ _) (ind_nonneg _))
  have hterm : ∀ e ∈ N, Dr e * (1 - (R.Dec a).p (R.gv e)) ≤
      (toDecoderModel R).ν e * (1 - R.psucc a e) := by
    intro e he
    have hne : ¬ R.bucket e := (Finset.mem_filter.1 he).2
    have h1 : Dr e ≤ (toDecoderModel R).ν e := R.nu_ge e hne
    have h2 := R.dec_succ a e hne
    have h3 : R.psucc a e ≤ (R.Dec a).p (R.gv e) := h2
    have h4 : 0 ≤ 1 - (R.Dec a).p (R.gv e) := by linarith [hp1 (R.gv e)]
    calc Dr e * (1 - (R.Dec a).p (R.gv e)) ≤ (toDecoderModel R).ν e *
          (1 - (R.Dec a).p (R.gv e)) := mul_le_mul_of_nonneg_right h1 h4
      _ ≤ (toDecoderModel R).ν e * (1 - R.psucc a e) :=
          mul_le_mul_of_nonneg_left (by linarith) ((toDecoderModel R).ν_nonneg e)
  have hsum : ∑ e ∈ N, Dr e * (1 - (R.Dec a).p (R.gv e)) ≤
      ∑ e ∈ N, (toDecoderModel R).ν e * (1 - R.psucc a e) := Finset.sum_le_sum hterm
  have hsplit : ∑ e ∈ N, Dr e * (R.Dec a).p (R.gv e) =
      ∑ e ∈ N, Dr e - ∑ e ∈ N, Dr e * (1 - (R.Dec a).p (R.gv e)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  have hbk : 1 - ∑ e ∈ N, Dr e ≤ ∑ e ∈ Bk, (toDecoderModel R).ν e := R.bucket_mass
  unfold U11M2.Decoder.f
  rw [hfail]
  linarith

/-- The model satisfies the interface `I_FailLe`. -/
theorem failLe_iface : I_FailLe (toDecoderModel R) R.Dec G s d0 I := R.fail_le

end RoundData

/-! ### Rounding -/

lemma norm_le_sqrt_en {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (v : Fin S → F) (j : Fin S) : ‖v j‖ ≤ Real.sqrt S * en v := by
  have hS : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  unfold en
  calc ‖v j‖ = Real.sqrt (‖v j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j))
    _ = Real.sqrt S * Real.sqrt ((∑ i, ‖v i‖ ^ 2) / S) := by
        rw [← Real.sqrt_mul hS.le]; congr 1; field_simp

namespace RoundData
variable (R : RoundData S n d m Λ G s d0 I)

/-- Nearest plane rounding gives the rounding property of the model.  If every Gram-Schmidt
vector of the basis has norm at least `m0 > 0` and `√S / m0 ≤ B`, a state within Euclidean
distance `1/(2B)` of the error is rounded to the error. -/
theorem babai_of_NP {m0 B : ℝ} (hm0 : 0 < m0)
    (hmi : ∀ i, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ R.b i‖) (hB : Real.sqrt S / m0 ≤ B) :
    (toDecoderModel R).Babai B := by
  intro e x hx
  have hS : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  have hsS : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hB0 : 0 < B := lt_of_lt_of_le (div_pos hsS hm0) hB
  have hx' : en (R.ev e - x) < 1 / (2 * B) := hx
  have hj : ∀ j, ‖R.ev e j - x j‖ < m0 / 2 := by
    intro j
    have h1 := norm_le_sqrt_en (R.ev e - x) j
    have h2 : Real.sqrt S * en (R.ev e - x) < Real.sqrt S * (1 / (2 * B)) :=
      mul_lt_mul_of_pos_left hx' hsS
    have h3 : Real.sqrt S * (1 / (2 * B)) ≤ m0 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : Real.sqrt S ≤ B * m0 := by
        have := (div_le_iff₀ hm0).1 hB
        exact this
      nlinarith
    simpa using lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  funext j
  show R.dec e x j = R.ev e j
  rw [R.dec_def]
  have hl : R.cos e j - R.ev e j ∈ MlweJ.lat R.b := by
    have := (Submodule.neg_mem _ (R.ev_cos e j))
    simpa using this
  have := R.hNP.2.2 _ hl (R.cos e j - x j) (fun i => by
    have e1 : R.cos e j - x j - (R.cos e j - R.ev e j) = R.ev e j - x j := by abel
    rw [e1]
    have := hj j
    have := hmi i
    linarith)
  rw [this]; abel

/-- For one slot the constant is `1 / m0`. -/
theorem babai_of_NP_one (hS : S = 1) {m0 : ℝ} (hm0 : 0 < m0)
    (hmi : ∀ i, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ R.b i‖) :
    (toDecoderModel R).Babai (1 / m0) :=
  R.babai_of_NP hm0 hmi (by subst hS; simp)

end RoundData

/-! ### Statistical distance of pushforwards of independent draws -/

open MeasureTheory in
/-- If one draw is within `ε` of another in statistical distance, then any measurable function of
`N` independent draws is within `N ε`. -/
theorem tv_push_pi (hmap : I_sd_map) (hpi : I_sd_pi) {α X : Type} [MeasurableSpace α]
    [MeasurableSpace X] (N : ℕ) (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : (Fin N → α) → X) (hf : Measurable f) {ε : ℝ}
    (hε : U11M3.sdM μ ν ≤ ε) :
    U11M3.sdM ((Measure.pi fun _ : Fin N => μ).map f)
      ((Measure.pi fun _ : Fin N => ν).map f) ≤ N * ε := by
  refine le_trans (hmap f hf _ _) (le_trans (hpi (fun _ : Fin N => μ) (fun _ => ν)) ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg N)

end U11N7
