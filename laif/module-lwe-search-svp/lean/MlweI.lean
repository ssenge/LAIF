import Mathlib
import MlweB
import MlweC
import MlweD
import MlweE
import MlweG
import MlweH0
import MlweH1
import MlweH2a
import MlweH2b
import MlweH3a
import MlweH3b
import MlweH3c
/-! Non-vacuity of the world of `MlweH0`, and the remaining steps of Lemma 8 and Theorem 7.

Part 1.  A concrete solver world `mkW O` with one-point instance spaces and point-mass laws, for
an arbitrary output predicate `O`.  For `O c d ε f := 0 ≤ f` all cited hypotheses
(`WorldOK`, `PinskerAll`, `GaussKL`, `OutMonoW`, `InitOut`, `Prop22`) hold together
(`exists_world`).  Without `InitOut` (output predicate `False`) and without `OutMonoW`
(output predicate `f ≤ 1`) the conclusion `Cor6Spec` fails.

Part 2.  The world of Lemma 8: algebraic data `Alg8` (residue field, slot group, torus, noise law),
the solver world `Data8.toW`, with the search law and the real and uniform decision laws defined
from the data.  Proved: the smoothing step `hclose_of_smooth` (from the single-sample bound
`Smooth8` by the pushforward identity and the tensorization of the statistical distance), the
extraction `extract` of the circuit's guess from the product space of runs, the admissible solver
and `lemma8Stmt_world`, and the assembly `theorem7_model`.  Cited as a named hypothesis:
`Smooth8` (smoothing parameter estimate).  The instance `inst8` shows that the hypotheses hold
together (assuming Pinsker's inequality on finite spaces). -/
open Real MlweC MlweE MlweH

namespace MlweI

/-- The world with one-point instance spaces, point-mass laws and output predicate `O`. -/
noncomputable def mkW (O : ℕ → ℕ → ℝ → ℝ → Prop) : SWorld where
  Ωs := fun _ _ _ _ => Unit
  fs := fun _ _ _ _ => inferInstance
  Ωd := fun _ _ _ _ => Unit
  fd := fun _ _ _ _ => inferInstance
  DG := fun _ _ _ _ _ _ => 1
  DS := fun _ _ _ _ _ _ => 1
  Dreal := fun _ _ _ _ _ _ => 1
  Dunif := fun _ _ _ _ _ => 1
  Y := fun _ _ => 1
  OutW := O
  Adm := fun _ _ _ _ _ => True
  AdmD := fun _ _ _ _ _ => True

lemma isLaw_one : IsLaw (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩

lemma mkW_worldOK (O) : (mkW O).WorldOK := by
  intro c P _
  exact ⟨isLaw_one, isLaw_one, fun _ => one_pos, one_pos⟩

lemma pinsker_unit : Pinsker Unit := by
  intro p r hp hr _
  have h1 : p () = 1 := by simpa using hp.2
  have h2 : r () = 1 := by simpa using hr.2
  have : tv p r = 0 := by simp [tv, h1, h2]
  rw [this]; exact Real.sqrt_nonneg _

lemma mkW_pinsker (O) : (mkW O).PinskerAll := fun _ _ _ _ => pinsker_unit

lemma mkW_gaussKL (O) : (mkW O).GaussKL := by
  intro c P _
  have h0 : kl (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) = 0 := by simp [kl]
  have h1 : (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2 := by positivity
  exact h0.le.trans h1

/-- A one-point solver of success probability `1` exists in `mkW O`. -/
lemma mkW_solv (O) (c k q m : ℕ) (α δ : ℝ) (hδ : δ ≤ 1) : (mkW O).Solv c k q α m δ :=
  ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, trivial, by
    show δ ≤ ∑ x : Unit, (1 : ℝ) * 1
    simpa using hδ⟩

/-- Output predicate of the satisfiable world: a nonnegative factor. -/
def Onn : ℕ → ℕ → ℝ → ℝ → Prop := fun _ _ _ f => 0 ≤ f

/-- **Non-vacuity**: all cited hypotheses of `cor6Spec_world` hold together in one concrete world. -/
theorem exists_world : ∃ (W : SWorld) (Ce : ℝ), 0 < Ce ∧ W.WorldOK ∧ W.PinskerAll ∧ W.GaussKL ∧
    W.OutMonoW ∧ W.InitOut ∧ W.Prop22 Ce := by
  refine ⟨mkW Onn, 1, one_pos, mkW_worldOK _, mkW_pinsker _, mkW_gaussKL _, ?_, ?_, ?_⟩
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le

/-- The conclusion `Cor6Spec` of the satisfiable world holds (here with every `C₆`). -/
theorem cor6Spec_pos (C₆ : ℝ) (hC : 0 ≤ C₆) : MlweD.Cor6Spec (mkW Onn).iface C₆ := by
  intro c N d k m q α δ ε κ ℓ hc hN hd hdk hm1 hq hα0 hα1 hδ0 hδ1 hℓ hε hκ hcond hsolv
  show 0 ≤ _
  have hq' : (0 : ℝ) ≤ ((m : ℝ) + log (2 / δ)) * N := by
    have : 0 ≤ log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    positivity
  have hR := Real.rpow_nonneg hq' ((1 : ℝ) / 4)
  have hκ0 : 0 ≤ κ := hκ ▸ Real.sqrt_nonneg _
  exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hκ0)
    hα0.le) hR) (Real.sqrt_nonneg _)

/-! ### The conclusion is not trivial: failure without one hypothesis -/

/-- If the output predicate fails at the explicit instance (`c = 3`, `d = k = m = 1`, `α = 1/2`,
`δ = 1`, `q` large), then `Cor6Spec` fails in `mkW O`. -/
lemma not_cor6 (O : ℕ → ℕ → ℝ → ℝ → Prop) (C₆ ℓ : ℝ) (hC : 0 ≤ C₆) (hℓ : 1 ≤ ℓ)
    (hbad : ∀ ε κ : ℝ, ε = (1 / (((2 * 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * log (2 / (1 / 2 : ℝ)))) ^ C₆ →
      κ = sqrt (log (1 / ε) + log ℓ) →
      ¬ O 3 1 ε (C₆ * ((2 * 1 : ℕ) : ℝ) * κ / (1 / 2) *
        ((((1 : ℕ) : ℝ) + log (2 / 1)) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) / sqrt 1)) :
    ¬ MlweD.Cor6Spec (mkW O).iface C₆ := by
  intro H
  set ε : ℝ := (1 / (((2 * 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * log (2 / (1 / 2 : ℝ)))) ^ C₆ with hε
  set κ : ℝ := sqrt (log (1 / ε) + log ℓ) with hκ
  set L : ℝ := C₆ * sqrt ((2 * 1 : ℕ) : ℝ) * κ * ((((1 : ℕ) : ℝ) + log (2 / 1)) * ((2 : ℕ) : ℝ)) ^
    ((1 : ℝ) / 4) / sqrt 1 with hL
  have h3 : Nat.totient 3 = 2 := by decide
  have := H 3 2 1 1 1 (⌈2 * L⌉₊ + 2) (1 / 2) 1 ε κ ℓ le_rfl h3.symm le_rfl le_rfl le_rfl
    (by omega) (by norm_num) (by norm_num) one_pos le_rfl hℓ hε hκ
    (by
      have := Nat.le_ceil (2 * L)
      push_cast
      linarith)
    (mkW_solv O _ _ _ _ _ _ le_rfl)
  exact hbad ε κ hε hκ this

/-- Without `InitOut` the step fails: the output predicate `False` satisfies every other cited
hypothesis, yet the conclusion `Cor6Spec` fails for every constant. -/
theorem cor6_fails_without_InitOut :
    (mkW (fun _ _ _ _ => False)).WorldOK ∧ (mkW (fun _ _ _ _ => False)).PinskerAll ∧
    (mkW (fun _ _ _ _ => False)).GaussKL ∧ (mkW (fun _ _ _ _ => False)).OutMonoW ∧
    (∀ Ce, (mkW (fun _ _ _ _ => False)).Prop22 Ce) ∧ ¬ (mkW (fun _ _ _ _ => False)).InitOut ∧
    ∀ C₆ : ℝ, 0 ≤ C₆ → ¬ MlweD.Cor6Spec (mkW (fun _ _ _ _ => False)).iface C₆ := by
  refine ⟨mkW_worldOK _, mkW_pinsker _, mkW_gaussKL _, ?_, ?_, ?_, ?_⟩
  · intro c d _ _ _ _ _ _ h; exact h
  · intro Ce c P _ s _ _ _ r sw _ _ _ h; exact h
  · intro h; obtain ⟨r, _, hr⟩ := h 0 0 0; exact hr
  · intro C₆ hC
    exact not_cor6 _ C₆ 1 hC le_rfl fun _ _ _ _ h => h

/-- With the output predicate `f ≤ 1`, every output factor of `Cor6Spec` at the explicit instance
exceeds `1`. -/
lemma factor_gt_one (C₆ : ℝ) (hC : 1 ≤ C₆) (ε κ : ℝ)
    (hε : ε = (1 / (((2 * 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * log (2 / (1 / 2 : ℝ)))) ^ C₆)
    (hκ : κ = sqrt (log (1 / ε) + log (exp 1))) :
    1 < C₆ * ((2 * 1 : ℕ) : ℝ) * κ / (1 / 2) *
        ((((1 : ℕ) : ℝ) + log (2 / 1)) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) / sqrt 1 := by
  have hlog : 1 < log (2 / (1 / 2 : ℝ)) := by
    have : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
    rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast; linarith
  have hb : 1 / (((2 * 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * log (2 / (1 / 2 : ℝ))) ≤ 1 := by
    rw [div_le_one (by push_cast; positivity)]
    push_cast; nlinarith
  have hb0 : 0 < 1 / (((2 * 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * log (2 / (1 / 2 : ℝ))) := by
    apply div_pos one_pos; push_cast; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]; exact Real.rpow_le_one hb0.le hb (by linarith)
  have hε0 : 0 < ε := by rw [hε]; exact Real.rpow_pos_of_pos hb0 _
  have hl : 0 ≤ log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hκ1 : 1 ≤ κ := by
    rw [hκ, Real.log_exp]
    exact Real.one_le_sqrt.2 (by linarith)
  have hR : 1 ≤ ((((1 : ℕ) : ℝ) + log (2 / 1)) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
    apply Real.one_le_rpow _ (by norm_num)
    have : 0 ≤ log (2 / 1 : ℝ) := Real.log_nonneg (by norm_num)
    push_cast; nlinarith
  rw [Real.sqrt_one, div_one]
  push_cast
  have h1 : 1 * (2 * 1) * 1 / (1 / 2 : ℝ) * 1 ≤
      C₆ * (2 * 1) * κ / (1 / 2) * ((1 + log (2 / 1)) * 2) ^ ((1 : ℝ) / 4) := by
    have hk0 : (0:ℝ) ≤ κ := by linarith
    have hR0 : (0:ℝ) ≤ ((1 + log (2 / 1)) * 2) ^ ((1 : ℝ) / 4) := by linarith
    have hC0 : (0:ℝ) ≤ C₆ := by linarith
    have a1 : 1 * (2 * 1) * 1 ≤ C₆ * (2 * 1) * κ := by nlinarith
    have a2 : 1 * (2 * 1) * 1 / (1 / 2 : ℝ) ≤ C₆ * (2 * 1) * κ / (1 / 2) :=
      div_le_div_of_nonneg_right a1 (by norm_num)
    nlinarith
  norm_num at h1 ⊢
  linarith

/-- Without `OutMonoW` the step fails: the output predicate `f ≤ 1` satisfies every other cited
hypothesis, yet the conclusion `Cor6Spec` fails for every constant `C₆ ≥ 1`. -/
theorem cor6_fails_without_OutMono :
    (mkW (fun _ _ _ f => f ≤ 1)).WorldOK ∧ (mkW (fun _ _ _ f => f ≤ 1)).PinskerAll ∧
    (mkW (fun _ _ _ f => f ≤ 1)).GaussKL ∧ (mkW (fun _ _ _ f => f ≤ 1)).InitOut ∧
    (∀ Ce, (mkW (fun _ _ _ f => f ≤ 1)).Prop22 Ce) ∧ ¬ (mkW (fun _ _ _ f => f ≤ 1)).OutMonoW ∧
    ∀ C₆ : ℝ, 1 ≤ C₆ → ¬ MlweD.Cor6Spec (mkW (fun _ _ _ f => f ≤ 1)).iface C₆ := by
  refine ⟨mkW_worldOK _, mkW_pinsker _, mkW_gaussKL _, ?_, ?_, ?_, ?_⟩
  · intro c d ε; exact ⟨1, one_pos, le_rfl⟩
  · intro Ce c P _ s _ _ _ r sw hr hsw hcon h
    have h1 : (r : ℝ) ≤ 1 := h
    show 1 / sw ≤ 1
    have : r / sqrt 2 ≤ r := div_le_self hr.le (by
        rw [show (1:ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
    linarith
  · intro h
    have := h 0 0 0 0 1 2 le_rfl (by norm_num) (show (1:ℝ) ≤ 1 from le_rfl)
    exact absurd (show (2:ℝ) ≤ 1 from this) (by norm_num)
  · intro C₆ hC
    exact not_cor6 _ C₆ (exp 1) (by linarith) (Real.one_le_exp (by norm_num)) fun ε κ hε hκ h =>
      absurd h (not_le.2 (factor_gt_one C₆ hC ε κ hε hκ))

/-! ## Part 2: extraction of an admissible solver from the circuit of Lemma 8 -/

open MeasureTheory
set_option synthInstance.maxSize 1024

section Ext
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k m N : ℕ}

/-- Mass of a point of the product of the two run spaces. -/
lemma real_singleton_pp (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    {J1 J2 : Type} [Fintype J1] [Fintype J2] [DecidableEq J1] [DecidableEq J2] (ω : (J1 → QR F U T k m) × (J2 → QR F U T k m)) :
    ((Measure.pi fun _ : J1 => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1).prod
      (Measure.pi fun _ : J2 => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1)).real {ω} =
      (∏ j, wR ν k m (ω.1 j)) * ∏ j, wR ν k m (ω.2 j) := by
  classical
  rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_
  · have := lawMeasure_real_singleton (wR ν k m) (wR_nonneg ν hν0) (sum_wR ν hν1) (ω.1 j)
    rwa [measureReal_def] at this
  · have := lawMeasure_real_singleton (wR ν k m) (wR_nonneg ν hν0) (sum_wR ν hν1) (ω.2 j)
    rwa [measureReal_def] at this

/-- The probability of an event in the product of run spaces as a weighted finite sum. -/
lemma real_pp_eq (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    {J1 J2 : Type} [Fintype J1] [Fintype J2] [DecidableEq J1] [DecidableEq J2] (E : (J1 → QR F U T k m) × (J2 → QR F U T k m) → Prop) :
    ((Measure.pi fun _ : J1 => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1).prod
      (Measure.pi fun _ : J2 => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1)).real {ω | E ω} =
      ∑ ω : (J1 → QR F U T k m) × (J2 → QR F U T k m),
        (∏ j, wR ν k m (ω.1 j)) * (∏ j, wR ν k m (ω.2 j)) * (open Classical in if E ω then 1 else 0) := by
  classical
  have h := sum_measureReal_singleton (μ := (Measure.pi fun _ : J1 =>
      lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1).prod
      (Measure.pi fun _ : J2 => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1))
    (Finset.univ.filter fun ω => E ω)
  rw [Finset.coe_filter] at h
  simp only [Finset.mem_univ, true_and] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [real_singleton_pp]
  split_ifs <;> simp

/-- An observed sample `(a, b)` or a noise sample `(a, e)`. -/
abbrev XX (F U T : Type) (k : ℕ) := (Fin k → U → F) × T

/-- Own randomness of one run: the secret `s'` and the pairs `(w, y0)` of the `m` samples. -/
abbrev Own (F U : Type) (k m : ℕ) := (Fin k → U → F) × (Fin m → F × (U → F))

/-- Put the own randomness and the `m` noise samples together to a run. -/
def combine (o : Own F U k m) (y : Fin m → XX F U T k) : QR F U T k m :=
  (o.1, fun i => (y i, o.2 i))

/-- The observed samples `b = ι⟨a, s0⟩ + e` of a search instance with secret `s0`. -/
def obsOf {κ : Type} (ι : (U → F) →+ T) (s0 : Fin k → U → F) (y : κ → XX F U T k) :
    κ → XX F U T k :=
  fun i => ((y i).1, ι (ip (y i).1 s0) + (y i).2)

lemma ip_zero_right (a : Fin k → U → F) : ip a (0 : Fin k → U → F) = 0 := by
  funext u; simp [ip]

lemma obsOf_zero {κ : Type} (ι : (U → F) →+ T) (y : κ → XX F U T k) : obsOf ι 0 y = y := by
  funext i; simp [obsOf, ip_zero_right]

lemma XpA_obs (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T)
    (D : (Fin m → XX F U T k) → ℝ) (s0 : Fin k → U → F) (i : Fin N) (j : Fin N × Fin k × F)
    (o : Own F U k m) (y : Fin m → XX F U T k) :
    XpA e σ ι D s0 i j (combine o y) = XpA e σ ι D 0 i j (combine o (obsOf ι s0 y)) := by
  unfold XpA instP combine
  congr 1
  funext i'
  simp only [obsOf, ip_zero_right, map_zero, zero_add]

/-- The guess of the circuit from the observed samples and the own randomness. -/
noncomputable def guess (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T) (q : ℕ) (δ : ℝ)
    (hN : 1 ≤ N) (D : (Fin m → XX F U T k) → ℝ) {M : ℕ} (f : JP N k q δ F × Fin m ≃ Fin M)
    (x : Fin M → XX F U T k)
    (r : (JV N k q δ → QR F U T k m) × (JP N k q δ F → Own F U k m)) : Fin k → U → F :=
  decode (clsF e) (avgV (XvA e ι D) r.1 (idxOf hN (avgV (XvA e ι D) r.1)))
    (avgV (XvA e ι D) r.1 (idxOf hN (avgV (XvA e ι D) r.1) + 1))
    (avgP hN (XvA e ι D) (XpA e σ ι D 0)
      (r.1, fun j => combine (r.2 j) (fun i => x (f (j, i)))))

/-- Weight of the own randomness of one run. -/
noncomputable def wOwn (F U : Type) [Fintype F] [Fintype U] [DecidableEq U] (k m : ℕ) : ℝ :=
  (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ((Fintype.card F : ℝ) * Fintype.card (U → F))⁻¹ ^ m

/-- Weight of noise samples. -/
noncomputable def wSmp (ν : T → ℝ) {κ : Type} [Fintype κ] (y : κ → XX F U T k) : ℝ :=
  ∏ i, ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν (y i).2)

lemma wR_combine (ν : T → ℝ) (o : Own F U k m) (y : Fin m → XX F U T k) :
    wR ν k m (combine o y) = wOwn F U k m * wSmp ν y := by
  unfold wR wOwn wSmp wS combine
  have h : ∀ i : Fin m, ((Fintype.card (Fin k → U → F) : ℝ) * Fintype.card F *
      Fintype.card (U → F))⁻¹ * ν (y i).2 =
      ((Fintype.card F : ℝ) * Fintype.card (U → F))⁻¹ *
        ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν (y i).2) := fun i => by ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Probability that the circuit with own randomness `r` guesses `s0`, averaged over `r`. -/
noncomputable def succP (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T) (q : ℕ) (δ : ℝ)
    (ν : T → ℝ) (hN : 1 ≤ N) (D : (Fin m → XX F U T k) → ℝ) {M : ℕ}
    (f : JP N k q δ F × Fin m ≃ Fin M) (x : Fin M → XX F U T k) (s0 : Fin k → U → F) : ℝ :=
  ∑ r : (JV N k q δ → QR F U T k m) × (JP N k q δ F → Own F U k m),
    ((∏ j, wR ν k m (r.1 j)) * ∏ _j : JP N k q δ F, wOwn F U k m) *
      (open Classical in if guess e σ ι q δ hN D f x r = s0 then 1 else 0)


/-- A run space is the product of its own randomness and its noise samples. -/
def Theta (J : Type) : (J → Own F U k m) × (J → Fin m → XX F U T k) ≃ (J → QR F U T k m) where
  toFun p j := combine (p.1 j) (p.2 j)
  invFun ωP := (fun j => ((ωP j).1, fun i => ((ωP j).2 i).2), fun j i => ((ωP j).2 i).1)
  left_inv p := by rfl
  right_inv ωP := by rfl

lemma avgP_obs (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T) (q : ℕ) (δ : ℝ) (hN : 1 ≤ N)
    (D : (Fin m → XX F U T k) → ℝ) (s0 : Fin k → U → F) (ωV : JV N k q δ → QR F U T k m)
    (own : JP N k q δ F → Own F U k m) (yb : JP N k q δ F → Fin m → XX F U T k) :
    avgP hN (XvA e ι D) (XpA e σ ι D s0) (ωV, fun j => combine (own j) (yb j)) =
      avgP hN (XvA e ι D) (XpA e σ ι D 0) (ωV, fun j => combine (own j) (obsOf ι s0 (yb j))) := by
  funext a l g
  unfold avgP
  congr 1
  exact Finset.sum_congr rfl fun t _ => XpA_obs e σ ι D s0 _ _ _ _

/-- **Extraction.**  For every secret `s0`, the circuit run on the observed samples of the search
instance guesses `s0` with probability at least `3/4`, averaged over the noise samples, the
`M = m |JP|` samples being split into the blocks of the runs. -/
theorem extract (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T) (ν : T → ℝ)
    (hσ : ∀ t x, σ t (ι x) = ι (σV t x)) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (hνσ : ∀ t x, ν (σ t x) = ν x) {q : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (hF : Fintype.card F = q) (hm : 0 < m) (hδ : 0 < δ)
    (D : (Fin m → XX F U T k) → ℝ) (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hdist : δ ≤ |vA e ι ν D 0 - u|) (hclose : |vA e ι ν D N - u| ≤ m * (δ / (20 * m) / 2))
    {M : ℕ} (f : JP N k q δ F × Fin m ≃ Fin M) (s0 : Fin k → U → F) :
    3 / 4 ≤ ∑ y : Fin M → XX F U T k, wSmp ν y * succP e σ ι q δ ν hN D f (obsOf ι s0 y) s0 := by
  classical
  have h := lemma8_alg e σ ι ν hσ hν0 hν1 hνσ hN hk hq hF hm hδ D hD s0 u hdist hclose
  rw [real_pp_eq] at h
  refine h.trans (le_of_eq ?_)
  let Ψ : (Fin M → XX F U T k) ≃ (JP N k q δ F → Fin m → XX F U T k) :=
    (Equiv.arrowCongr f.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have hΨ : ∀ y j i, Ψ y j i = y (f (j, i)) := fun y j i => rfl
  -- the weight of a run on the blocks of `y`
  have hw : ∀ (own : JP N k q δ F → Own F U k m) (y : Fin M → XX F U T k),
      ∏ j, wR ν k m (Theta (JP N k q δ F) (own, Ψ y) j) = (∏ _j : JP N k q δ F, wOwn F U k m) * wSmp ν y := by
    intro own y
    have h1 : ∀ j, wR ν k m (Theta (JP N k q δ F) (own, Ψ y) j) = wOwn F U k m * wSmp ν (Ψ y j) := fun j =>
      wR_combine ν _ _
    simp only [h1, Finset.prod_mul_distrib]
    congr 1
    unfold wSmp
    simp only [hΨ]
    rw [← Fintype.prod_prod_type (fun p : JP N k q δ F × Fin m =>
      ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν (y (f p)).2))]
    exact Fintype.prod_equiv f _ _ fun _ => rfl
  have hE : ∀ (ωV : JV N k q δ → QR F U T k m) (own : JP N k q δ F → Own F U k m)
      (y : Fin M → XX F U T k),
      (decode (clsF e) (avgV (XvA e ι D) (ωV, Theta (JP N k q δ F) (own, Ψ y)).1
          ↑(idxOf hN (avgV (XvA e ι D) (ωV, Theta (JP N k q δ F) (own, Ψ y)).1)))
        (avgV (XvA e ι D) (ωV, Theta (JP N k q δ F) (own, Ψ y)).1
          (↑(idxOf hN (avgV (XvA e ι D) (ωV, Theta (JP N k q δ F) (own, Ψ y)).1)) + 1))
        (avgP hN (XvA e ι D) (XpA e σ ι D s0) (ωV, Theta (JP N k q δ F) (own, Ψ y))) = s0) ↔
      guess e σ ι q δ hN D f (obsOf ι s0 y) (ωV, own) = s0 := by
    intro ωV own y
    unfold guess
    have := avgP_obs e σ ι q δ hN D s0 ωV own (Ψ y)
    have e1 : Theta (F := F) (U := U) (T := T) (k := k) (m := m) (JP N k q δ F) (own, Ψ y) =
        fun j => combine (own j) (Ψ y j) := rfl
    rw [e1, this]
    rfl
  rw [Fintype.sum_prod_type]
  have hR : ∑ y : Fin M → XX F U T k, wSmp ν y * succP e σ ι q δ ν hN D f (obsOf ι s0 y) s0 =
      ∑ ωV : JV N k q δ → QR F U T k m, ∑ own : JP N k q δ F → Own F U k m,
        ∑ y : Fin M → XX F U T k, ((∏ j, wR ν k m (ωV j)) * ∏ _j : JP N k q δ F, wOwn F U k m) *
          wSmp ν y * (if guess e σ ι q δ hN D f (obsOf ι s0 y) (ωV, own) = s0 then 1 else 0) := by
    unfold succP
    simp only [Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ωV _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun own _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hR]
  refine Finset.sum_congr rfl fun ωV _ => ?_
  refine (Equiv.sum_comp (Theta (JP N k q δ F)) _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun own _ => ?_
  refine (Equiv.sum_comp Ψ _).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  show (∏ j, wR ν k m (ωV j)) * (∏ j, wR ν k m (Theta (JP N k q δ F) (own, Ψ y) j)) * _ = _
  rw [hw]
  by_cases hg : guess e σ ι q δ hN D f (obsOf ι s0 y) (ωV, own) = s0
  · rw [if_pos hg, if_pos ((hE ωV own y).2 hg)]; ring
  · rw [if_neg hg, if_neg (fun h => hg ((hE ωV own y).1 h))]; ring


/-! ### The smoothing step: the hybrid `N` is close to uniform -/

/-- Law of `ι y + e` on the torus, `y` uniform in `U → F` and `e` with law `ν`. -/
noncomputable def Pnu (ι : (U → F) →+ T) (ν : T → ℝ) (b : T) : ℝ :=
  ∑ y : U → F, ((Fintype.card (U → F) : ℝ)⁻¹ * ν (b - ι y))

/-- One sample of the hybrid with all slots masked. -/
noncomputable def law1 (ι : (U → F) →+ T) (ν : T → ℝ) (x : XX F U T k) : ℝ :=
  (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * Pnu ι ν x.2

/-- One uniform sample. -/
noncomputable def unif1 (F U T : Type) [Fintype F] [Fintype U] [DecidableEq U] [Fintype T]
    (k : ℕ) (_x : XX F U T k) : ℝ :=
  (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹

lemma fiber_sum (ι : (U → F) →+ T) (ν : T → ℝ) (s' a : Fin k → U → F) (b : T) :
    ∑ q : QS F U T k, (if ((q.1.1, ι (ip q.1.1 s' + q.2.2) + q.1.2) : XX F U T k) = (a, b)
      then wS ν k q else 0) = (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * Pnu ι ν b := by
  classical
  unfold wS Pnu
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    set C : ℝ := ((Fintype.card (Fin k → U → F) : ℝ) * Fintype.card F *
      Fintype.card (U → F))⁻¹ with hC
    have h1 : ∀ y0 : U → F, ∑ x : T, (if ι (ip a s' + y0) + x = b then C * ν x else 0) =
        C * ν (b - ι (ip a s' + y0)) := by
      intro y0
      rw [Finset.sum_eq_single (b - ι (ip a s' + y0))]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro h; apply hx; rw [← h]; abel
      · simp
    simp_rw [h1]
    have h2 : ∑ x : U → F, C * ν (b - ι (ip a s' + x)) = ∑ y : U → F, C * ν (b - ι y) :=
      Equiv.sum_comp (Equiv.addLeft (ip a s')) (fun y => C * ν (b - ι y))
    rw [h2, ← Finset.mul_sum, ← Finset.mul_sum]
    have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
    have a2 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
    rw [hC]
    field_simp
  · intro a' _ ha'
    simp [ha']
  · simp


lemma fiber_sum' (ι : (U → F) →+ T) (ν : T → ℝ) (s' : Fin k → U → F) (x : XX F U T k) :
    ∑ q : QS F U T k, (if ((q.1.1, ι (ip q.1.1 s' + q.2.2) + q.1.2) : XX F U T k) = x
      then wS ν k q else 0) = law1 ι ν x := by
  obtain ⟨a, b⟩ := x
  exact fiber_sum ι ν s' a b

lemma mask_univ (y : U → F) : mask Finset.univ y = y := by
  funext u; simp [mask]

/-- The hybrid `N` (all slots masked) is the `m`-fold product of `law1`. -/
lemma vA_univ (e : Fin N ≃ U) (ι : (U → F) →+ T) (ν : T → ℝ) (D : (Fin m → XX F U T k) → ℝ) :
    vA e ι ν D N = Epow (law1 ι ν) m D := by
  classical
  unfold vA
  rw [Sset_N]
  unfold wR
  rw [Fintype.sum_prod_type]
  have hs : ∀ s' : Fin k → U → F,
      ∑ qs : Fin m → QS F U T k, ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ∏ i, wS ν k (qs i)) *
        D (instV ι Finset.univ m (s', qs)) =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * Epow (law1 ι ν) m D := by
    intro s'
    have h := mean_pi_map (wS ν k)
      (fun q : QS F U T k => ((q.1.1, ι (ip q.1.1 s' + q.2.2) + q.1.2) : XX F U T k)) m D
    have h2 : ∀ qs : Fin m → QS F U T k, instV ι Finset.univ m (s', qs) =
        fun i => ((qs i).1.1, ι (ip (qs i).1.1 s' + (qs i).2.2) + (qs i).1.2) := by
      intro qs; funext i; simp [instV, transV, mask_univ]
    simp only [h2, mul_assoc, ← Finset.mul_sum]
    rw [h]
    unfold Epow
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    exact fiber_sum' ι ν s' (x i)
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma Pnu_nonneg (ι : (U → F) →+ T) (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (b : T) : 0 ≤ Pnu ι ν b :=
  Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (hν0 _)

lemma sum_Pnu (ι : (U → F) →+ T) (ν : T → ℝ) (hν1 : ∑ x, ν x = 1) : ∑ b, Pnu ι ν b = 1 := by
  unfold Pnu
  rw [Finset.sum_comm]
  have h : ∀ y : U → F, ∑ b : T, (Fintype.card (U → F) : ℝ)⁻¹ * ν (b - ι y) =
      (Fintype.card (U → F) : ℝ)⁻¹ := by
    intro y
    have h2 : ∑ i : T, ν (i - ι y) = ∑ i : T, ν i := Equiv.sum_comp (Equiv.subRight (ι y)) ν
    rw [← Finset.mul_sum, h2, hν1, mul_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma isLaw_law1 (ι : (U → F) →+ T) (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) :
    IsLaw (law1 (F := F) (U := U) (T := T) (k := k) ι ν) := by
  refine ⟨fun x => mul_nonneg (by positivity) (Pnu_nonneg ι ν hν0 _), ?_⟩
  unfold law1
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_Pnu ι ν hν1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma isLaw_unif1 : IsLaw (unif1 F U T k) := by
  refine ⟨fun x => by unfold unif1; positivity, ?_⟩
  unfold unif1
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have a2 : (0 : ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma tv_law1 (ι : (U → F) →+ T) (ν : T → ℝ) :
    tv (law1 (F := F) (U := U) (T := T) (k := k) ι ν) (unif1 F U T k) =
      tv (Pnu ι ν) (fun _ : T => (Fintype.card T : ℝ)⁻¹) := by
  unfold tv law1 unif1
  rw [Fintype.sum_prod_type]
  congr 1
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have h : ∑ b : T, |(Fintype.card (Fin k → U → F) : ℝ)⁻¹ * Pnu ι ν b -
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹| =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ∑ b : T, |Pnu ι ν b - (Fintype.card T : ℝ)⁻¹| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h, ← mul_assoc, mul_inv_cancel₀ a1.ne', one_mul]


/-- Pushforward of a finite weight along a map. -/
noncomputable def pushW {Q X : Type} [Fintype Q] [DecidableEq X] (w : Q → ℝ) (g : Q → X) :
    X → ℝ := fun x => ∑ q, if g q = x then w q else 0

lemma mean_pushW {Q X : Type} [Fintype Q] [Fintype X] [DecidableEq X] (w : Q → ℝ) (g : Q → X)
    (G : X → ℝ) : mean (pushW w g) G = ∑ q, w q * G (g q) := by
  unfold mean pushW
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (g q)]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma isLaw_pushW {Q X : Type} [Fintype Q] [Fintype X] [DecidableEq X] {w : Q → ℝ}
    (hw : IsLaw w) (g : Q → X) : IsLaw (pushW w g) := by
  refine ⟨fun x => Finset.sum_nonneg fun q _ => by split_ifs <;> simp [hw.1 q], ?_⟩
  have := mean_pushW w g (fun _ => 1)
  simp only [mean, mul_one] at this
  rw [this, hw.2]

/-- **`hclose`**: the hybrid `N` is within `m * (δ/(20m)/2)` of the uniform value, from the
smoothing bound `tv(P_ν, uniform) ≤ δ/(20m)/2` for one torus sample, by the tensorization of the
statistical distance (`tv_pi_le`) and the pushforward identity (`mean_pi_map`). -/
theorem hclose_of_smooth (e : Fin N ≃ U) (ι : (U → F) →+ T) (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) {δ : ℝ} (D : (Fin m → XX F U T k) → ℝ) (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1)
    (hs : tv (Pnu ι ν) (fun _ : T => (Fintype.card T : ℝ)⁻¹) ≤ δ / (20 * m) / 2) :
    |vA e ι ν D N - ∑ x : Fin m → XX F U T k, (∏ i, unif1 F U T k (x i)) * D x| ≤
      m * (δ / (20 * m) / 2) := by
  rw [vA_univ]
  have h := tv_pi_le (isLaw_law1 (k := k) ι ν hν0 hν1) (isLaw_unif1 (F := F) (U := U) (T := T) (k := k))
    m D (fun x => ⟨(hD x).1, (hD x).2⟩)
  rw [tv_law1] at h
  refine h.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m))

end Ext


/-! ## The world of Lemma 8 -/

/-- Algebraic data of the problems of conductor `c` over the prime field of size `q`:
the residue field `F`, the group `U` of the automorphisms (acting simply transitively on the
`N = φ(c)` slots), the torus `T`, the map `ι : x ↦ x/q`, the action `σ` on the torus compatible
with `ι`, and the noise law `ν α` on the torus for the rate `α`. -/
structure Alg8 (c q : ℕ) where
  F : Type
  U : Type
  T : Type
  [fF : Field F]
  [fFi : Fintype F]
  [dF : DecidableEq F]
  [gU : CommGroup U]
  [fU : Fintype U]
  [dU : DecidableEq U]
  [aT : AddCommGroup T]
  [fT : Fintype T]
  [dT : DecidableEq T]
  he : 3 ≤ c → Nonempty (Fin (Nat.totient c) ≃ U)
  hF : q.Prime → Fintype.card F = q
  σ : U → T ≃+ T
  ι : (U → F) →+ T
  hσ : ∀ t x, σ t (ι x) = ι (σV t x)
  ν : ℝ → T → ℝ
  hν0 : ∀ α x, 0 ≤ ν α x
  hνpos : ∀ α x, 0 < ν α x
  hν1 : ∀ α, ∑ x, ν α x = 1
  hνσ : ∀ α t x, ν α (σ t x) = ν α x

attribute [instance] Alg8.fF Alg8.fFi Alg8.dF Alg8.gU Alg8.fU Alg8.dU Alg8.aT Alg8.fT Alg8.dT

/-- Search instances: the secret and the noise samples `(a_i, e_i)` (the solver sees `b_i`). -/
abbrev Sx {c q : ℕ} (A : Alg8 c q) (k m : ℕ) := (Fin k → A.U → A.F) × (Fin m → XX A.F A.U A.T k)

/-- Decision instances: `m` samples `(a_i, b_i)`. -/
abbrev Dx {c q : ℕ} (A : Alg8 c q) (k m : ℕ) := Fin m → XX A.F A.U A.T k

/-- Admissible solvers: the success probability of a randomized guess that sees only the observed
samples `(a_i, b_i)`, with `b_i = ι⟨a_i, s⟩ + e_i`. -/
def Adm8 {c q : ℕ} (A : Alg8 c q) (k m : ℕ) (s : Sx A k m → ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (w : R → ℝ) (g : Dx A k m → R → (Fin k → A.U → A.F)),
    IsLaw w ∧ ∀ x : Sx A k m, s x =
      ∑ r, w r * (open Classical in if g (obsOf A.ι x.1 x.2) r = x.1 then 1 else 0)

/-- Data of a world of Lemma 8: the algebra, the Gaussian-noise law, the divergence parameter and
the output predicate. -/
structure Data8 where
  A : ∀ c q, Alg8 c q
  DG : ∀ c k q m, ℝ → Sx (A c q) k m → ℝ
  Y : ℕ → Par → ℝ
  OutW : ℕ → ℕ → ℝ → ℝ → Prop

/-- The solver world of `MlweH0` built from the data: the search law `DS` is the law of
`(s, (a_i, e_i))` with `s` and `a_i` uniform and `e_i ~ ν α`; the real decision law is the law of
`(a_i, ι⟨a_i, s⟩ + e_i)`; the uniform decision law is the uniform law of `(a_i, b_i)`. -/
noncomputable def Data8.toW (X : Data8) : SWorld where
  Ωs := fun c k q m => Sx (X.A c q) k m
  fs := fun c k q m => inferInstance
  Ωd := fun c k q m => Dx (X.A c q) k m
  fd := fun c k q m => inferInstance
  DG := X.DG
  DS := fun c k q m α x =>
    (Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ * wSmp ((X.A c q).ν α) x.2
  Dreal := fun c k q m α =>
    pushW (wR ((X.A c q).ν α) k m) (instV (X.A c q).ι (∅ : Finset (X.A c q).U) m)
  Dunif := fun c k q m x => ∏ i, unif1 (X.A c q).F (X.A c q).U (X.A c q).T k (x i)
  Y := X.Y
  OutW := X.OutW
  Adm := fun c k q m s => Adm8 (X.A c q) k m s
  AdmD := fun _ _ _ _ _ => True


section Laws
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k m N : ℕ}

lemma sum_pi_prod {J Q : Type} [Fintype J] [DecidableEq J] [Fintype Q] (g : Q → ℝ) :
    ∑ f : J → Q, ∏ j, g (f j) = (∑ q, g q) ^ Fintype.card J := by
  classical
  have := (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset Q)) (fun _ x => g x)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]; simp

lemma wOwn_pos : 0 < wOwn F U k m := by
  unfold wOwn
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have a2 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
  positivity

lemma sum_wOwn : ∑ _o : Own F U k m, wOwn F U k m = 1 := by
  have hc : Fintype.card (Own F U k m) = Fintype.card (Fin k → U → F) *
      (Fintype.card F * Fintype.card (U → F)) ^ m := by
    unfold Own
    rw [Fintype.card_prod, @Fintype.card_fun (Fin m) (F × (U → F)), Fintype.card_prod,
      Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  unfold wOwn
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have a2 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
  push_cast
  field_simp
  rw [← mul_pow, one_div, mul_inv_cancel₀ (by positivity), one_pow]

lemma sum_wRun (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (q : ℕ) (δ : ℝ) :
    ∑ r : (JV N k q δ → QR F U T k m) × (JP N k q δ F → Own F U k m),
      ((∏ j, wR ν k m (r.1 j)) * ∏ _j : JP N k q δ F, wOwn F U k m) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := sum_pi_prod (J := JV N k q δ) (wR ν k m (F := F) (U := U) (T := T))
  have h2 := sum_pi_prod (J := JP N k q δ F) (fun _ : Own F U k m => wOwn F U k m)
  rw [h1, h2, sum_wR ν hν1, sum_wOwn]
  simp

lemma wRun_nonneg (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (q : ℕ) (δ : ℝ)
    (r : (JV N k q δ → QR F U T k m) × (JP N k q δ F → Own F U k m)) :
    0 ≤ (∏ j, wR ν k m (r.1 j)) * ∏ _j : JP N k q δ F, wOwn F U k m :=
  mul_nonneg (Finset.prod_nonneg fun j _ => wR_nonneg ν hν0 _)
    (Finset.prod_nonneg fun _ _ => wOwn_pos.le)

lemma succP_mem (e : Fin N ≃ U) (σ : U → T ≃+ T) (ι : (U → F) →+ T) (q : ℕ) (δ : ℝ)
    (ν : T → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (hN : 1 ≤ N)
    (D : (Fin m → XX F U T k) → ℝ) {M : ℕ} (f : JP N k q δ F × Fin m ≃ Fin M)
    (x : Fin M → XX F U T k) (s0 : Fin k → U → F) :
    0 ≤ succP e σ ι q δ ν hN D f x s0 ∧ succP e σ ι q δ ν hN D f x s0 ≤ 1 := by
  classical
  unfold succP
  constructor
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (wRun_nonneg ν hν0 q δ r) (by split_ifs <;> simp)
  · calc _ ≤ ∑ r : (JV N k q δ → QR F U T k m) × (JP N k q δ F → Own F U k m),
          ((∏ j, wR ν k m (r.1 j)) * ∏ _j : JP N k q δ F, wOwn F U k m) :=
        Finset.sum_le_sum fun r _ => by
          have := wRun_nonneg ν hν0 q δ r
          split_ifs <;> nlinarith
      _ = 1 := sum_wRun ν hν0 hν1 q δ

end Laws


section Lemma8World

/-- **Smoothing hypothesis** (classical smoothing-parameter estimate used in the step "Hybrids" of
Lemma 8): when `α² q² ≥ (2/π)(N ln 5 + ln(20m/δ) + 1)`, the statistical distance of the torus
law `P_ν` of `ι y + e` (`y` uniform in `U → F`, `e ~ ν_α`) from the uniform law on the torus is at
most `ε_u / 2` with `ε_u = δ/(20 m)`. -/
def Smooth8 (X : Data8) : Prop :=
  ∀ (c N k m q : ℕ) (α δ : ℝ), 3 ≤ c → N = Nat.totient c → q.Prime → Nat.ModEq c q 1 → 1 ≤ k →
    1 ≤ m → 0 < α → α ≤ 1 → 0 < δ → δ ≤ 1 → MlweD.Lemma8Cond N m q α δ →
    tv (Pnu (X.A c q).ι ((X.A c q).ν α)) (fun _ => (Fintype.card (X.A c q).T : ℝ)⁻¹) ≤
      δ / (20 * m) / 2

variable (X : Data8)

lemma toW_DS_pos (c k q m : ℕ) (α : ℝ) (x : Sx (X.A c q) k m) : 0 < X.toW.DS c k q m α x := by
  show 0 < (Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ *
    ∏ i, ((Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ * (X.A c q).ν α (x.2 i).2)
  have a1 : (0 : ℝ) < Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) :=
    Nat.cast_pos.2 Fintype.card_pos
  exact mul_pos (by positivity) (Finset.prod_pos fun i _ => mul_pos (by positivity)
    ((X.A c q).hνpos α _))

lemma toW_DS_isLaw (c k q m : ℕ) (α : ℝ) : IsLaw (X.toW.DS c k q m α) := by
  refine ⟨fun x => (toW_DS_pos X c k q m α x).le, ?_⟩
  show ∑ x : Sx (X.A c q) k m, (Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ *
    ∏ i, ((Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ * (X.A c q).ν α (x.2 i).2) = 1
  have a1 : (0 : ℝ) < Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) :=
    Nat.cast_pos.2 Fintype.card_pos
  have h1 := sum_pi_prod (J := Fin m) (fun xx : XX (X.A c q).F (X.A c q).U (X.A c q).T k =>
    (Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ * (X.A c q).ν α xx.2)
  have h2 : ∑ xx : XX (X.A c q).F (X.A c q).U (X.A c q).T k,
      (Fintype.card (Fin k → (X.A c q).U → (X.A c q).F) : ℝ)⁻¹ * (X.A c q).ν α xx.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (X.A c q).hν1 α, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    field_simp
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, h1, h2, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Lemma 8 in the world**: a `δ`-distinguisher gives a `3/4`-solver for `M8` samples, with an
admissible solver extracted from the circuit. -/
theorem lemma8Stmt_world (hS : Smooth8 X) : MlweD.Lemma8Stmt X.toW.iface := by
  classical
  intro c N k m q α δ hc hN hq hqc hk hm hα0 hα1 hδ0 hδ1 hcond hD
  obtain ⟨D0, hDs0, -, hdist0⟩ := hD
  have hSm := hS c N k m q α δ hc hN hq hqc hk hm hα0 hα1 hδ0 hδ1 hcond
  set A := X.A c q with hA
  obtain ⟨e0⟩ := A.he hc
  subst hN
  have hN1 : 1 ≤ Nat.totient c := by have := two_le_totient hc; omega
  have hF := A.hF hq
  have hq2 := hq.two_le
  have hm0 : 0 < m := hm
  let D : (Fin m → XX A.F A.U A.T k) → ℝ := D0
  have hD01 : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1 := fun x => hDs0 x
  let f : JP (Nat.totient c) k q δ A.F × Fin m ≃ Fin (MlweD.M8 m (Nat.totient c) k q δ) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin, hF]
      unfold MlweD.M8; ring)
  have hv0 : vA e0 A.ι (A.ν α) D 0 = mean (X.toW.Dreal c k q m α) D0 := by
    have h := mean_pushW (wR (A.ν α) k m) (instV A.ι (∅ : Finset A.U) m) D
    unfold vA
    rw [Sset_zero]
    exact h.symm
  have hdist' : δ ≤ |vA e0 A.ι (A.ν α) D 0 - mean (X.toW.Dunif c k q m) D0| := by
    rw [hv0]; exact hdist0
  have hcl := hclose_of_smooth e0 A.ι (A.ν α) (A.hν0 α) (A.hν1 α) D hD01 hSm
  have hext := fun s0 => extract e0 A.σ A.ι (A.ν α) A.hσ (A.hν0 α) (A.hν1 α) (A.hνσ α)
    hN1 hk hq2 hF hm0 hδ0 D hD01 (mean (X.toW.Dunif c k q m) D0) hdist' hcl f s0
  let sol : Sx A k (MlweD.M8 m (Nat.totient c) k q δ) → ℝ := fun x =>
    succP e0 A.σ A.ι q δ (A.ν α) hN1 D f (obsOf A.ι x.1 x.2) x.1
  show ∃ s : Sx A k (MlweD.M8 m (Nat.totient c) k q δ) → ℝ, IsSolver s ∧
    Adm8 A k (MlweD.M8 m (Nat.totient c) k q δ) s ∧
    3 / 4 ≤ mean (X.toW.DS c k q (MlweD.M8 m (Nat.totient c) k q δ) α) s
  refine ⟨sol, fun x => succP_mem e0 A.σ A.ι q δ (A.ν α) (A.hν0 α) (A.hν1 α) hN1 D f _ _, ?_, ?_⟩
  · refine ⟨(JV (Nat.totient c) k q δ → QR A.F A.U A.T k m) × (JP (Nat.totient c) k q δ A.F →
      Own A.F A.U k m), inferInstance,
      fun r => (∏ j, wR (A.ν α) k m (r.1 j)) * ∏ _j : JP (Nat.totient c) k q δ A.F,
        wOwn A.F A.U k m,
      guess e0 A.σ A.ι q δ hN1 D f, ⟨fun r => wRun_nonneg (A.ν α) (A.hν0 α) q δ r,
        sum_wRun (A.ν α) (A.hν0 α) (A.hν1 α) q δ⟩, fun x => rfl⟩
  · show 3 / 4 ≤ ∑ x : Sx A k (MlweD.M8 m (Nat.totient c) k q δ),
      ((Fintype.card (Fin k → A.U → A.F) : ℝ)⁻¹ * wSmp (A.ν α) x.2) * sol x
    rw [Fintype.sum_prod_type]
    have a1 : (0 : ℝ) < Fintype.card (Fin k → A.U → A.F) := Nat.cast_pos.2 Fintype.card_pos
    calc (3 / 4 : ℝ) = ∑ _s0 : Fin k → A.U → A.F, (Fintype.card (Fin k → A.U → A.F) : ℝ)⁻¹ * (3 / 4) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ ≤ _ := by
          refine Finset.sum_le_sum fun s0 _ => ?_
          have := hext s0
          calc (Fintype.card (Fin k → A.U → A.F) : ℝ)⁻¹ * (3 / 4) ≤
              (Fintype.card (Fin k → A.U → A.F) : ℝ)⁻¹ *
                ∑ y : Fin (MlweD.M8 m (Nat.totient c) k q δ) → XX A.F A.U A.T k,
                  wSmp (A.ν α) y * succP e0 A.σ A.ι q δ (A.ν α) hN1 D f (obsOf A.ι s0 y) s0 :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                show _ = ((Fintype.card (Fin k → A.U → A.F) : ℝ)⁻¹ * wSmp (A.ν α) y) *
                  succP e0 A.σ A.ι q δ (A.ν α) hN1 D f (obsOf A.ι s0 y) s0
                ring

open MlweD in
/-- **Theorem 7 in the model.**  In a world of Lemma 8 satisfying the cited hypotheses
(`WorldOK`, `PinskerAll`, `GaussKL`, `OutMonoW`, `InitOut`, `Prop22`, `Smooth8`), a
`δ`-distinguisher for `MLWE^c_{k,m,q,α}` gives the output of Theorem 5 with the factor
`(C n κ/α)(M₁N)^{1/4}`, `M₁ = M + 1`, `M = m N k q T`, and `(M₁N)^{1/4} ≤ 4N(mkq ln(16Nkq))^{1/4}δ^{-1/2}`,
for every `C ≥ 2 C₆`. -/
theorem theorem7_model {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hW : X.toW.WorldOK)
    (hP : X.toW.PinskerAll) (hK : X.toW.GaussKL) (hm : X.toW.OutMonoW) (hI : X.toW.InitOut)
    (h22 : X.toW.Prop22 Ce) (hS : Smooth8 X) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        X.toW.Dist c k q α m δ →
        X.toW.OutW c d ε (C * (N * d : ℕ) * κ / α * (((M8 m N k q δ : ℕ) + 1) * N) ^
          ((1 : ℝ) / 4)) ∧
        (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ := by
  obtain ⟨C₆, hC6, hCor⟩ := SWorld.cor6Spec_world hC1 hCe hW hP hK hm hI h22
  have hL8 := lemma8Stmt_world X hS
  have hmono : OutMono X.toW.iface := fun c d ε₁ ε₂ f₁ f₂ h1 h2 h3 => hm c d ε₁ ε₂ f₁ f₂ h1 h2 h3
  refine ⟨C₆, hC6, fun C hC c N d k m q hc hN hd hdk hm1 hq hqc α δ ε κ ℓ hα0 hα1 hδ0 hδ1 hℓ hε hκ
    hcond hD => ?_⟩
  exact theorem7 X.toW.iface hC6 hC hCor hL8 hmono c N d k m q hc hN hd hdk hm1 hq hqc α δ ε κ ℓ
    hα0 hα1 hδ0 hδ1 hℓ hε hκ hcond hD

/-! ## A concrete world of Lemma 8: the hypotheses hold together -/

/-- A prime used for the residue field: `q` if `q` is prime, else `2`. -/
def pr (q : ℕ) : ℕ := if q.Prime then q else 2

instance pr_fact (q : ℕ) : Fact (Nat.Prime (pr q)) :=
  ⟨by unfold pr; split_ifs with h; exact h; exact Nat.prime_two⟩

/-- The slot group: cyclic of order `max φ(c) 1`. -/
abbrev Ufam (c : ℕ) := Multiplicative (ZMod (max (Nat.totient c) 1))

instance (c : ℕ) : NeZero (max (Nat.totient c) 1) := ⟨by omega⟩

lemma card_Ufam (c : ℕ) : Fintype.card (Ufam c) = max (Nat.totient c) 1 := by
  rw [Fintype.card_congr (Multiplicative.ofAdd (α := ZMod (max (Nat.totient c) 1))).symm]
  exact ZMod.card _

/-- The slot permutation as an additive equivalence of `U → F`. -/
def σEquiv {F U : Type} [AddCommGroup F] [CommGroup U] (t : U) : (U → F) ≃+ (U → F) where
  toFun := σV t
  invFun := σV t⁻¹
  left_inv x := by funext u; simp [σV]
  right_inv x := by funext u; simp [σV]
  map_add' x y := rfl

/-- The algebra of the instance: the torus is `V = U → F`, `ι` is the identity, the noise is
uniform. -/
noncomputable def alg8 (c q : ℕ) : Alg8 c q where
  F := ZMod (pr q)
  U := Ufam c
  T := Ufam c → ZMod (pr q)
  he := fun hc => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_Ufam]
    have := two_le_totient hc
    omega)⟩
  hF := fun hq => by
    rw [ZMod.card]; unfold pr; simp [hq]
  σ := fun t => σEquiv t
  ι := AddMonoidHom.id _
  hσ := fun t x => rfl
  ν := fun _ _ => (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹
  hν0 := fun _ _ => by positivity
  hνpos := fun _ _ => by
    have : (0 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  hν1 := fun _ => by
    have : (0 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := Nat.cast_pos.2 Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  hνσ := fun _ _ _ => rfl

/-- The data of the instance. -/
noncomputable def inst8 : Data8 where
  A := alg8
  DG := fun c k q m α x => (Fintype.card (Fin k → (alg8 c q).U → (alg8 c q).F) : ℝ)⁻¹ *
    wSmp ((alg8 c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := fun _ _ _ f => 0 ≤ f

lemma kl_self {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 < p ω) : kl p p = 0 := by
  unfold kl
  simp [div_self (hp _).ne']

lemma inst8_DG (c k q m : ℕ) (α' α : ℝ) : inst8.toW.DG c k q m α' = inst8.toW.DS c k q m α := rfl

lemma inst8_Pnu (c q : ℕ) (α : ℝ) :
    Pnu (alg8 c q).ι ((alg8 c q).ν α) = fun _ => (Fintype.card (alg8 c q).T : ℝ)⁻¹ := by
  funext b
  have a3 : (0 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := Nat.cast_pos.2 Fintype.card_pos
  show ∑ y : Ufam c → ZMod (pr q), (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
    (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ = (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **Non-vacuity of the world of Lemma 8**: in the instance `inst8` all cited hypotheses of
`theorem7_model` hold together, given Pinsker's inequality on finite spaces (classical). -/
theorem exists_world8 (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ (X : Data8) (Ce : ℝ), 0 < Ce ∧ X.toW.WorldOK ∧ X.toW.PinskerAll ∧ X.toW.GaussKL ∧
      X.toW.OutMonoW ∧ X.toW.InitOut ∧ X.toW.Prop22 Ce ∧ Smooth8 X := by
  refine ⟨inst8, 1, one_pos, ?_, fun c k q m => hPins _, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P _
    exact ⟨toW_DS_isLaw inst8 c P.k P.q P.m _, toW_DS_isLaw inst8 c P.k P.q P.m _,
      toW_DS_pos inst8 c P.k P.q P.m _, one_pos⟩
  · intro c P _
    rw [inst8_DG c P.k P.q P.m (sphPar P).α P.α]
    refine le_trans (le_of_eq (kl_self _ (toW_DS_pos inst8 c P.k P.q P.m P.α))) ?_
    show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
    positivity
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le
  · intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
    have hP := inst8_Pnu c q α
    show tv (Pnu (alg8 c q).ι ((alg8 c q).ν α)) (fun _ => (Fintype.card (alg8 c q).T : ℝ)⁻¹) ≤ _
    rw [hP]
    have : tv (fun _ : (alg8 c q).T => (Fintype.card (alg8 c q).T : ℝ)⁻¹)
        (fun _ : (alg8 c q).T => (Fintype.card (alg8 c q).T : ℝ)⁻¹) = 0 := by simp [tv]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [this]
    positivity

end Lemma8World

end MlweI

#print axioms MlweI.exists_world
#print axioms MlweI.cor6Spec_pos
#print axioms MlweI.cor6_fails_without_InitOut
#print axioms MlweI.cor6_fails_without_OutMono
#print axioms MlweI.extract
#print axioms MlweI.hclose_of_smooth
#print axioms MlweI.lemma8Stmt_world
#print axioms MlweI.theorem7_model
#print axioms MlweI.exists_world8
