import Mathlib
import U11N7_Main

/-!
# Instances of the finite round model in dimension one

The lattice `ℤ` in `ℝ`, nearest integer rounding, a model with one error and the rounding decoder
(the failure probabilities agree), a model with a bucket of positive mass (the inequality is
strict), and the failure of the rounding property at the boundary radius and, for `S ≥ 2` slots,
for the constant `1 / m0`.
-/

noncomputable section
open Finset Classical U11Q

namespace U11N7

/-- The unit vector of `ℝ^1`. -/
def e0 : En 1 := EuclideanSpace.single 0 1

/-- The basis `(1)` of the lattice `ℤ`. -/
def bas : Fin 1 → En 1 := fun _ => e0

/-- Nearest integer rounding in `ℝ^1`. -/
def npZ (t : En 1) : En 1 := ((⌊t 0 + 1 / 2⌋ : ℤ) : ℝ) • e0

lemma norm1 (v : En 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma e0_apply : e0 0 = 1 := by simp [e0]

lemma norm_e0 : ‖e0‖ = 1 := by rw [norm1, e0_apply]; simp

lemma lat_mem {x : En 1} : x ∈ MlweJ.lat bas ↔ ∃ k : ℤ, x = (k : ℝ) • e0 := by
  have hr : Set.range bas = {e0} := by
    ext y; simp [bas, eq_comm]
  unfold MlweJ.lat
  rw [hr, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (Int.cast_smul_eq_zsmul ℝ k e0).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, (Int.cast_smul_eq_zsmul ℝ k e0).symm⟩

lemma gs_bas (i : Fin 1) : InnerProductSpace.gramSchmidt ℝ bas i = e0 := by
  rw [InnerProductSpace.gramSchmidt_def]
  have : Finset.Iio i = ∅ := by
    ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact le_of_eq (Subsingleton.elim _ _)
  simp [this, bas]

lemma npZ_I : I_NP bas npZ := by
  refine ⟨fun t => lat_mem.2 ⟨_, rfl⟩, ?_, ?_⟩
  · intro t x hx
    obtain ⟨k, rfl⟩ := lat_mem.1 hx
    unfold npZ
    have h1 : ((t + (k : ℝ) • e0) 0) = t 0 + k := by simp [e0_apply]
    rw [h1]
    have : ⌊t 0 + k + 1 / 2⌋ = ⌊t 0 + 1 / 2⌋ + k := by
      rw [show t 0 + k + 1 / 2 = (t 0 + 1 / 2) + k by ring, Int.floor_add_intCast]
    rw [this]; push_cast; rw [add_smul]
  · intro x hx t ht
    obtain ⟨k, rfl⟩ := lat_mem.1 hx
    have h0 := ht 0
    rw [gs_bas, norm_e0, norm1] at h0
    have h1 : (t - (k : ℝ) • e0) 0 = t 0 - k := by simp [e0_apply]
    rw [h1, abs_lt] at h0
    unfold npZ
    have : ⌊t 0 + 1 / 2⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith [h0.1, h0.2]
    rw [this]

lemma npZ_zero : npZ 0 = 0 := by
  have : ⌊(0 : En 1) 0 + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num
  have h2 : (((⌊(0 : En 1) 0 + 1 / 2⌋ : ℤ)) : ℝ) = 0 := by exact_mod_cast this
  unfold npZ; rw [h2, zero_smul]

/-- A one-dimensional round: one choice, one run outcome, no update in any stage, the lattice `ℤ`
with nearest integer rounding, errors `evE e ∈ ℤ`, and the given law and link. -/
@[reducible] def oneDim (S : ℕ) [NeZero S] {Λ G : AddSubgroup (U11M2.Eu 1)} [DiscreteTopology G] (s : ℝ)
    (Err : Type) [Fintype Err] (pe : Err → ℝ) (hpe0 : ∀ e, 0 ≤ pe e) (hpe1 : ∑ e, pe e = 1)
    (evE : Err → En 1) (hev : ∀ e, evE e ∈ MlweJ.lat bas) (bucket : Err → Prop)
    (hbk : ∀ e, bucket e → evE e ≠ 0) (Dec : U11M2.Decoder Λ) (gv : Err → U11M2.Eu 1)
    (hs : 0 < s) (hmem : ∀ e, ¬ bucket e → gv e ∈ G)
    (hinj : ∀ e e', ¬ bucket e → ¬ bucket e' → gv e = gv e' → e = e')
    (hnu : ∀ e, ¬ bucket e → (U11M2.dGauss s G (gv e)).toReal ≤ pe e)
    (hmass : 1 - ∑ e ∈ Finset.univ.filter (fun e => ¬ bucket e),
        (U11M2.dGauss s G (gv e)).toReal ≤ ∑ e ∈ Finset.univ.filter (fun e => bucket e), pe e)
    (hp : ∀ e, ¬ bucket e → 1 ≤ Dec.p (gv e)) :
    RoundData S 1 1 1 Λ G s 1 1 where
  Ω0 := Unit
  Ωe := Err
  Ωt := Unit
  W := Unit
  Err := Err
  T := Unit
  p0 := fun _ => 1
  pe := pe
  pt := fun _ _ _ => 1
  p0_nonneg := fun _ => zero_le_one
  p0_sum := by simp
  pe_nonneg := hpe0
  pe_sum := hpe1
  pt_nonneg := fun _ _ _ => zero_le_one
  pt_sum := fun _ _ => by simp
  w := fun _ => ()
  er := id
  run := fun _ _ _ => ()
  ev := fun e _ => evE e
  th := fun _ _ _ _ _ => 0
  A := fun _ _ _ _ _ => 0
  dec := fun _ x j => 0 - npZ (0 - x j)
  b := bas
  np := npZ
  hNP := npZ_I
  cos := fun _ _ => 0
  ev_cos := fun e _ => by simpa using hev e
  dec_def := fun _ _ _ => rfl
  bucket := bucket
  bucket_th := fun _ _ _ _ _ _ => le_rfl
  bucket_dec := fun e he h => hbk e he (by
    have := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne S)⟩
    rw [← this]; simp [npZ_zero])
  Dec := fun _ => Dec
  gv := gv
  s_pos := hs
  gv_mem := hmem
  gv_inj := hinj
  nu_ge := fun e he => by simpa [ind, push] using hnu e he
  bucket_mass := by simpa [ind] using hmass
  dec_succ := fun a e he => by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have h1 : ind True = 1 := by simp [ind]
    rw [h1, one_mul, one_mul]
    exact le_trans (ind_le_one _) (hp e he)

/-! ### The model with one error: equality -/

lemma dGauss_bot_zero {s : ℝ} (hs : 0 < s) : U11M2.dGauss s (⊥ : AddSubgroup (U11M2.Eu 1)) 0 = 1 := by
  have h := U11M2.dGauss_tsum_eq_one (⊥ : AddSubgroup (U11M2.Eu 1)) hs
  rw [tsum_eq_single ⟨0, AddSubgroup.zero_mem _⟩ (fun b hb => absurd (Subsingleton.elim b _) hb)]
    at h
  exact h

lemma roundDecoder_p_zero : U11M2.roundDecoder.p 0 = 1 := by
  have := U11M2.roundDecoder_pE_zero
  have h2 := U11M2.roundDecoder.pE_eq_ofReal_p 0
  rw [this] at h2
  have h3 : (U11M2.roundDecoder.p 0) = 1 := by
    have := (ENNReal.ofReal_eq_one).1 h2
    exact this
  exact h3

/-- The round with one error `0`, the decoder `roundDecoder`, and `G = {0}`. -/
@[reducible] def instA (S : ℕ) [NeZero S] : RoundData S 1 1 1 U11M2.zLat ⊥ 1 1 1 :=
  oneDim S (Λ := U11M2.zLat) (G := ⊥) 1 Unit (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ => False) (fun _ h => h.elim)
    U11M2.roundDecoder (fun _ => 0) one_pos (fun _ _ => AddSubgroup.zero_mem _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun e _ => by
      have := dGauss_le_one (G := (⊥ : AddSubgroup (U11M2.Eu 1))) (s := 1) one_pos 0
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top this)
    (by
      have h := dGauss_bot_zero (s := 1) one_pos
      simp [h])
    (fun _ _ => by rw [roundDecoder_p_zero])

lemma instA_xi (S : ℕ) [NeZero S] (a : Unit) (z : Unit × Unit) :
    (toDecoderModel (instA S)).xi 1 a z 1 = 0 :=
  xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1

/-- The failure probabilities of the decoder and of the model agree (both vanish). -/
theorem instA_fail_eq (S : ℕ) [NeZero S] (a : Unit) :
    ((instA S).Dec a).f ⊥ 1 = (toDecoderModel (instA S)).fail 1 1 a := by
  have h0 : (toDecoderModel (instA S)).fail 1 1 a = 0 := by
    unfold DecoderModel.fail
    refine Finset.sum_eq_zero (fun z _ => ?_)
    have : ¬ (toDecoderModel (instA S)).Fl 1 1 a z := by
      unfold DecoderModel.Fl
      rw [instA_xi]
      intro h
      apply h
      funext j
      show (0 : En 1) - npZ (0 - 0) = 0
      simp [npZ_zero]
    simp [ind, this]
  rw [h0]
  show (U11M2.roundDecoder).f ⊥ 1 = 0
  unfold U11M2.Decoder.f U11M2.Decoder.S U11M2.Decoder.SE U11M2.successProb
  rw [tsum_eq_single ⟨0, AddSubgroup.zero_mem _⟩ (fun b hb => absurd (Subsingleton.elim b _) hb)]
  show 1 - (U11M2.dGauss 1 ⊥ 0 * U11M2.roundDecoder.pE 0).toReal = 0
  rw [dGauss_bot_zero one_pos, U11M2.roundDecoder_pE_zero]
  simp

/-! ### A bucket of positive mass: the inequality is strict -/

/-- The decoder returning its input, for the trivial lattice. -/
def idDec : U11M2.Decoder (⊥ : AddSubgroup (U11M2.Eu 1)) where
  out e := MeasureTheory.Measure.dirac e
  prob e := MeasureTheory.Measure.dirac.isProbabilityMeasure
  coset e w hw := by
    have : w = 0 := (AddSubgroup.mem_bot).1 hw
    simp [this]

lemma idDec_p (e : U11M2.Eu 1) : idDec.p e = 1 := by
  simp [U11M2.Decoder.p, idDec]

/-- The mass at the origin of the discrete Gaussian on `ℤ` of width `1`. -/
def D0 : ℝ := (U11M2.dGauss 1 U11M2.zLat 0).toReal

lemma D0_nonneg : 0 ≤ D0 := ENNReal.toReal_nonneg

lemma D0_lt_one : D0 < 1 := by
  have h1 : U11M2.dGauss 1 U11M2.zLat 0 < 1 := by
    unfold U11M2.dGauss
    rw [U11M2.rhoE_zero, one_div]
    exact ENNReal.inv_lt_one.2 U11M2.one_lt_rhoMass_zLat
  have := (ENNReal.toReal_lt_toReal (ne_top_of_lt h1) ENNReal.one_ne_top).2 h1
  simpa [D0] using this

/-- The law on `{false, true}` with the bucket `true` of mass `1 - D0`. -/
def peB (b : Bool) : ℝ := if b then 1 - D0 else D0

/-- A round with a bucket of positive mass, `G = ℤ`, and the decoder returning its input. -/
@[reducible] def instB (S : ℕ) [NeZero S] : RoundData S 1 1 1 ⊥ U11M2.zLat 1 1 1 :=
  oneDim S (Λ := ⊥) (G := U11M2.zLat) 1 Bool peB
    (fun b => by cases b <;> simp [peB, D0_nonneg, D0_lt_one.le])
    (by rw [Fintype.sum_bool]; simp [peB])
    (fun b => if b then e0 else 0)
    (fun b => by
      cases b
      · exact Submodule.zero_mem _
      · exact lat_mem.2 ⟨1, by simp⟩)
    (fun b => b = true)
    (fun b hb => by
      simp only [hb, if_true]
      intro h
      have := norm_e0
      rw [h] at this; simp at this)
    idDec (fun _ => 0) one_pos
    (fun _ _ => AddSubgroup.zero_mem _)
    (fun e e' h h' _ => by cases e <;> cases e' <;> simp_all)
    (fun e he => by
      cases e
      · simp [peB, D0]
      · simp at he)
    (by
      rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_bool, Fintype.sum_bool]
      simp [peB, D0])
    (fun e _ => by rw [idDec_p])

/-- The real decoder succeeds on all of `ℤ`: its failure probability is `0`. -/
lemma instB_f (S : ℕ) [NeZero S] (a : Unit) : ((instB S).Dec a).f U11M2.zLat 1 = 0 := by
  show idDec.f U11M2.zLat 1 = 0
  unfold U11M2.Decoder.f U11M2.Decoder.S U11M2.Decoder.SE U11M2.successProb
  have : ∀ e : U11M2.zLat, U11M2.dGauss 1 U11M2.zLat e.1 * idDec.pE e.1 =
      U11M2.dGauss 1 U11M2.zLat e.1 := by
    intro e
    have : idDec.pE e.1 = 1 := by
      have h := idDec.pE_eq_ofReal_p e.1
      rw [idDec_p] at h; simpa using h.symm
    rw [this, mul_one]
  simp_rw [this]
  rw [U11M2.dGauss_tsum_eq_one U11M2.zLat one_pos]
  simp

/-- The model counts the bucket as failure: its failure probability is at least `1 - D0 > 0`. -/
lemma instB_fail (S : ℕ) [NeZero S] (a : Unit) :
    1 - D0 ≤ (toDecoderModel (instB S)).fail 1 1 a := by
  unfold DecoderModel.fail
  have hz : ((true : Bool), (() : Unit)) ∈ (Finset.univ : Finset (Bool × Unit)) :=
    Finset.mem_univ _
  have h := Finset.single_le_sum (f := fun z : Bool × Unit =>
      (toDecoderModel (instB S)).kap a z * ind ((toDecoderModel (instB S)).Fl 1 1 a z))
    (fun z _ => mul_nonneg ((toDecoderModel (instB S)).kap_nonneg a z) (ind_nonneg _)) hz
  refine le_trans ?_ h
  have hFl : (toDecoderModel (instB S)).Fl 1 1 a (true, ()) := by
    unfold DecoderModel.Fl
    have hx : (toDecoderModel (instB S)).xi 1 a (true, ()) 1 = 0 :=
      xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hx]
    intro h
    have h' := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne S)⟩
    have h'' : (0 : En 1) - npZ (0 - 0) = e0 := h'
    rw [show (0 : En 1) - 0 = 0 by simp, npZ_zero] at h''
    have := norm_e0
    rw [← h''] at this; simp at this
  have hk : (toDecoderModel (instB S)).kap a (true, ()) = 1 - D0 := by
    simp [DecoderModel.kap, push, peB, ind]
  have : ind ((toDecoderModel (instB S)).Fl 1 1 a (true, ())) = 1 := by simp [ind, hFl]
  simp only [hk, this, mul_one, le_refl]

/-- The inequality `fail_le` is strict for the model with a bucket of positive mass. -/
theorem instB_strict (S : ℕ) [NeZero S] (a : Unit) :
    ((instB S).Dec a).f U11M2.zLat 1 < (toDecoderModel (instB S)).fail 1 1 a := by
  rw [instB_f]; linarith [instB_fail S a, D0_lt_one]

/-! ### The rounding radius -/

lemma npZ_smul_e0 (c : ℝ) : npZ (c • e0) = ((⌊c + 1 / 2⌋ : ℤ) : ℝ) • e0 := by
  unfold npZ; simp [e0_apply]

lemma ne_e0_neg (k : ℤ) (hk : k ≠ 0) : (((k : ℤ) : ℝ) • e0 : En 1) ≠ 0 := by
  intro h
  have := congrArg (fun v : En 1 => v 0) h
  simp [e0_apply] at this
  exact hk this

lemma instA_Babai_one : (toDecoderModel (instA 1)).Babai 1 := by
  refine (instA 1).babai_of_NP (m0 := 1) one_pos (fun i => ?_) (by simp)
  show 1 ≤ ‖InnerProductSpace.gramSchmidt ℝ bas i‖
  rw [gs_bas, norm_e0]

/-- At the radius `(1/2) min ‖b~_i‖` the rounding of the model fails: the strict inequality in
the rounding property cannot be replaced by `≤`. -/
theorem instA_Babai_boundary :
    ¬ ∀ (e : Unit) (x : Fin 1 → En 1),
      en ((toDecoderModel (instA 1)).ev e - x) ≤ 1 / (2 * 1) →
        (toDecoderModel (instA 1)).dec e x = (toDecoderModel (instA 1)).ev e := by
  intro h
  have hx := h () (fun _ => (-(1 / 2 : ℝ)) • e0) (by
    unfold en
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, div_one]
    show Real.sqrt (‖(0 : En 1) - (-(1 / 2 : ℝ)) • e0‖ ^ 2) ≤ 1 / (2 * 1)
    rw [Real.sqrt_sq (norm_nonneg _)]
    simp [norm_smul, norm_e0])
  have := congrFun hx 0
  have h2 : (0 : En 1) - npZ (0 - (-(1 / 2 : ℝ)) • e0) = 0 := this
  rw [show (0 : En 1) - (-(1 / 2 : ℝ)) • e0 = (1 / 2 : ℝ) • e0 by simp, npZ_smul_e0] at h2
  have h3 : ⌊(1 / 2 : ℝ) + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [h3] at h2
  have := ne_e0_neg (-1) (by norm_num)
  apply this
  rw [← h2]; simp

/-- For two slots the constant `1 / m0` does not suffice: a state at normalised Euclidean distance
`< 1/2` from the error, but at slot distance `3/5 > 1/2`, is rounded to a wrong point. -/
theorem instA_Babai_two_slots : ¬ (toDecoderModel (instA 2)).Babai (1 / 1) := by
  intro h
  have hx := h () (fun j => if j = 0 then (-(3 / 5 : ℝ)) • e0 else 0) (by
    unfold en
    rw [Fin.sum_univ_two]
    show Real.sqrt ((‖(0 : En 1) - (-(3 / 5 : ℝ)) • e0‖ ^ 2 + ‖(0 : En 1) - 0‖ ^ 2) / ((2 : ℕ) : ℝ)) <
      1 / (2 * (1 / 1))
    rw [Real.sqrt_lt' (by norm_num)]
    simp [norm_smul, norm_e0]
    norm_num)
  have := congrFun hx 0
  have h2 : (0 : En 1) - npZ (0 - (-(3 / 5 : ℝ)) • e0) = 0 := by simpa using this
  rw [show (0 : En 1) - (-(3 / 5 : ℝ)) • e0 = (3 / 5 : ℝ) • e0 by simp, npZ_smul_e0] at h2
  have h3 : ⌊(3 / 5 : ℝ) + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [h3] at h2
  have := ne_e0_neg (-1) (by norm_num)
  apply this
  rw [← h2]; simp

end U11N7
