import U08X_Count
import LegCirc

/-! # Joint laws of the two measurements and the hidden constant circuit -/

open Finset Polynomial LegG LegCirc U08T2
open scoped Matrix ComplexOrder
noncomputable section
namespace U08X

variable {p m N : ℕ} [Fact p.Prime]

/-- The measurement guarantee of [5, Theorem 1.1] on independent uniform labels. -/
def Dihedral (dec : Decoder p N) : Prop :=
  ∀ t : ZMod p, 1 / 2 ≤ dihedralSuccess dec t

def encode (s D : ZMod p) (A : Draw p m) (b : Bool) (x : ZMod p) : Draw p m :=
  if b then LegendreRecon.f1 LegH.legVal s D A x else LegendreRecon.f0 LegH.legVal s D A x

theorem shift (s D : ZMod p) (A : Draw p m) (x : ZMod p) :
    encode s D A true x = encode s D A false (x - 2*s) :=
  LegendreRecon.f1_eq_shift LegH.legVal s D A x

theorem encoded_inj (hp : p ≠ 2) {s D : ZMod p} {A : Draw p m} (hg : Good s D A) :
    Function.Injective (encode s D A false) := by
  intro x y he
  apply hg
  funext i
  exact (leg_eq hp _ _).mp (congrFun he i)

/-- The relative phase of the qubit is independent of collisions in the value register. -/
theorem phase (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) :
    cosetFinal psi (encode s D A) (k, true, w) =
      psi (k * (2*s)) * cosetFinal psi (encode s D A) (k, false, w) := by
  unfold cosetFinal fourierGate encGate cosetPrep
  simp only [one_mul, shift]
  rw [mul_left_comm (psi (k * (2*s))) (isq (ZMod p))]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (2*s)) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
  ring

def reading (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) : ℝ :=
  ∑ b : Bool, Complex.normSq (cosetFinal psi (encode s D A) (k, b, w))

theorem reading_nn (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) :
    0 ≤ reading s D A k w := sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem reading_total (s D : ZMod p) (A : Draw p m) :
    ∑ k, ∑ w, reading s D A k w = 1 := by
  have h := cosetFinal_nrm psi (ZMod.isPrimitive_stdAddChar p) (encode s D A)
  rw [nrm, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type_right] at h
  unfold reading
  exact h

theorem label_lower (hp : p ≠ 2) {s D : ZMod p} {A : Draw p m} (hg : Good s D A)
    (k : ZMod p) : 1 / (p : ℝ) ≤ ∑ w, reading s D A k w := by
  have hi := encoded_inj hp hg
  have hr : ∀ x, reading s D A k (encode s D A false x) = 1 / (p : ℝ) ^ 2 := by
    intro x
    have h := (coset_state psi (encode s D A) (2*s) hi (shift s D A) x k).2
    simpa only [reading, Fintype.sum_bool, ZMod.card, add_comm] using h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ = ∑ w ∈ univ.image (encode s D A false), reading s D A k w := by
      rw [sum_image hi.injOn]
      simp only [hr, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => reading_nn _ _ _ _ w)

abbrev Measurements (p m N : ℕ) := Draw p N × (Fin N → Draw p m)

def measure (s D : ZMod p) (A : Draw p m) (N : ℕ) : Law (Measurements p m N) where
  mass z := ∏ i, reading s D A (z.1 i) (z.2 i)
  nn _ := prod_nonneg fun _ _ => reading_nn _ _ _ _ _
  total := by
    rw [Fintype.sum_prod_type]
    have hw : ∀ k : Draw p N, (∑ w : Fin N → Draw p m, ∏ i, reading s D A (k i) (w i)) =
        ∏ i, ∑ w, reading s D A (k i) w := fun k =>
      (Fintype.prod_sum (fun i w => reading s D A (k i) w)).symm
    simp_rw [hw]
    rw [← Fintype.sum_pow (fun k => ∑ w, reading s D A k w), reading_total, one_pow]

/-- Born probabilities for all guesses of the shift. -/
def decode (dec : Decoder p N) (t : ZMod p) (k : Draw p N) : Law (ZMod p) where
  mass u := (star (tensorVec t k) ⬝ᵥ (dec.M k u *ᵥ tensorVec t k)).re
  nn u := (Complex.nonneg_iff.mp ((dec.psd k u).dotProduct_mulVec_nonneg (tensorVec t k))).1
  total := by
    let v := tensorVec t k
    have h : star v ⬝ᵥ ((∑ u, dec.M k u) *ᵥ v) = 1 := by
      rw [dec.sum_one k, Matrix.one_mulVec]
      exact tensorVec_norm t k
    rw [Matrix.sum_mulVec, dotProduct_sum] at h
    have hr := congrArg Complex.re h
    rw [Complex.re_sum] at hr
    exact hr

abbrev ShiftTrace (p m N : ℕ) := Measurements p m N × ZMod p

def shiftLaw (dec : Decoder p N) (s D : ZMod p) (A : Draw p m) : Law (ShiftTrace p m N) :=
  (measure s D A N).joint fun z => decode dec (2*s) z.1

def factor (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) : ℂ :=
  cosetFinal psi (encode s D A) (k, false, w) / hsq

theorem amplitude_factor (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) (b : Bool) :
    cosetFinal psi (encode s D A) (k, b, w) = factor s D A k w * coset (2*s) k b := by
  have hn : hsq ≠ 0 := by
    intro h
    have := normSq_hsq
    rw [h] at this
    norm_num at this
  have hr : ((1 / Real.sqrt 2 : ℝ) : ℂ) = hsq := by simp [hsq]
  cases b
  · rw [factor, coset, hr, div_mul_cancel₀ _ hn]
  · rw [phase, factor, coset, hr]
    rw [mul_left_comm _ (psi (k * (2*s))) hsq, div_mul_cancel₀ _ hn]

theorem reading_factor (s D : ZMod p) (A : Draw p m) (k : ZMod p) (w : Draw p m) :
    reading s D A k w = Complex.normSq (factor s D A k w) := by
  simp only [reading, amplitude_factor, Complex.normSq_mul, ← mul_sum]
  simp only [Complex.normSq_eq_norm_sq, coset_norm, mul_one]

def branch (s D : ZMod p) (A : Draw p m) (z : Measurements p m N) (b : Fin N → Bool) : ℂ :=
  ∏ i, cosetFinal psi (encode s D A) (z.1 i, b i, z.2 i)

def bornMass (dec : Decoder p N) (s D : ZMod p) (A : Draw p m)
    (z : Measurements p m N) (u : ZMod p) : ℝ :=
  (star (branch s D A z) ⬝ᵥ (dec.M z.1 u *ᵥ branch s D A z)).re

/-- The factorized joint law equals the measurement of the actual oracle state
for all offsets, including branches of zero mass. -/
theorem shift_born (dec : Decoder p N) (s D : ZMod p) (A : Draw p m)
    (z : Measurements p m N) (u : ZMod p) :
    (shiftLaw dec s D A).mass (z,u) = bornMass dec s D A z u := by
  let c := ∏ i, factor s D A (z.1 i) (z.2 i)
  have he : branch s D A z = c • tensorVec (2*s) z.1 := by
    funext b
    simp only [branch, amplitude_factor, prod_mul_distrib, c, Pi.smul_apply, smul_eq_mul, tensorVec]
  have hc : star c * c = (Complex.normSq c : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hm : (measure s D A N).mass z = Complex.normSq c := by
    change (∏ i, reading s D A (z.1 i) (z.2 i)) = _
    simp only [reading_factor, c, map_prod]
  change (measure s D A N).mass z * (decode dec (2*s) z.1).mass u = _
  rw [hm, bornMass, he, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, Complex.mul_re]
  simp [decode]

theorem shift_success (hp : p ≠ 2) {dec : Decoder p N} (hd : Dihedral dec)
    {s D : ZMod p} {A : Draw p m} (hg : Good s D A) :
    1 / 2 ≤ (shiftLaw dec s D A).prob (fun z => z.2 = 2*s) := by
  refine (hd (2*s)).trans ?_
  rw [shiftLaw, Law.joint_prob, Fintype.sum_prod_type, dihedralSuccess, mul_sum]
  refine sum_le_sum fun k _ => ?_
  change _ ≤ ∑ w : Fin N → Draw p m, (∏ i, reading s D A (k i) (w i)) *
    (decode dec (2*s) k).prob (fun u => u = 2*s)
  rw [Law.point, ← sum_mul, ← Fintype.prod_sum (fun i w => reading s D A (k i) w)]
  refine mul_le_mul_of_nonneg_right ?_ ((decode dec (2*s) k).nn (2*s))
  calc
    1 / (p : ℝ) ^ N = ∏ _i : Fin N, 1 / (p : ℝ) := by
      rw [prod_const, card_univ, Fintype.card_fin, one_div_pow]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => label_lower hp hg (k i))

def square (a : ZMod p) : (ZMod p)[X] := (X + C a) ^ 2

theorem ranks_exist (a : ZMod p) : ∃ r : ZMod p → Fin 2, RankLabelling (square a) r := by
  have hd : (square a).natDegree = 2 := natDegree_sq p a
  have h := exists_rankLabelling (square a) (by omega)
  rw [hd] at h
  exact h

def ranks (a : ZMod p) : ZMod p → Fin 2 := (ranks_exist a).choose

abbrev Step (p : ℕ) := ZMod p × ((Fin 2 × Bool) × Bool)

/-- The guessed centre determines the rank map. The original oracle supplies the phase. -/
def finalState (s D a : ZMod p) : Step p → ℂ :=
  fourierGate psi (-1) (chiFlagGate (chiC p) (fourierGate psi 1
    (permGate (fun x => (square a).eval x) (ranks a) (stateQuery (chiC p) (square s) D))))

set_option maxHeartbeats 800000 in
/-- The rank map preserves the norm for every guessed centre, including an incorrect one. -/
theorem finalState_nrm (s D a : ZMod p) : nrm (finalState s D a) = 1 := by
  have hr : RankLabelling (square a) (ranks a) := (ranks_exist a).choose_spec
  have hψ : (psi (p := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  let q := stateQuery (chiC p) (square s) D
  let v := permGate (fun x => (square a).eval x) (ranks a) q
  let w := fourierGate psi 1 v
  have hq : nrm q = 1 :=
    (oracleFlagGate_nrm (chiC p) (fun x => (square s).eval x - D) (unif (ZMod p))).trans
      (nrm_unif (F := ZMod p))
  have hv : nrm v = 1 :=
    (permGate_nrm (fun x => (square a).eval x) (ranks a) hr.inj q).trans hq
  have hw : nrm w = 1 :=
    (fourierGate_nrm (psi (p := p)) hψ 1 one_ne_zero v).trans hv
  exact (fourierGate_nrm (psi (p := p)) hψ (-1) (neg_ne_zero.mpr one_ne_zero)
    (chiFlagGate (chiC p) w)).trans ((chiFlagGate_nrm (chiC p) w).trans hw)

def stepLaw (s D a : ZMod p) : Law (Step p) where
  mass z := Complex.normSq (finalState s D a z)
  nn z := Complex.normSq_nonneg (finalState s D a z)
  total := finalState_nrm s D a

def Hit (D : ZMod p) (z : Step p) : Prop := z.1 = D ∧ z.2.1.2 = false ∧ z.2.2 = false

theorem hit_prob (μ : Law (Step p)) (D : ZMod p) :
    μ.prob (Hit D) = ∑ j : Fin 2, μ.mass (D, (j, false), false) := by
  rw [Law.prob, Fintype.sum_prod_type, sum_eq_single D]
  · simp [Hit, Fintype.sum_prod_type]
  · intro x _ hx
    simp [Hit, hx]
  · simp

theorem rank_total (hp : 3 ≤ p) (s D : ZMod p) {d : ℕ} (he : (square s).natDegree = d)
    (r : ZMod p → Fin d) (hr : RankLabelling (square s) r) :
    ∑ j : Fin d, Complex.normSq (stateFinal (chiC p) psi (square s) r D (D, (j, false), false)) =
      theta s D := by
  subst d
  have hd : (square s).natDegree = 2 := natDegree_sq p s
  exact circuit_success (chiC p) (chiC_ne_one (by omega)) psi (ZMod.isPrimitive_stdAddChar p)
    (square s) (by omega) (by rw [ZMod.card]; omega) r hr D

theorem step_success (hp : 3 ≤ p) (s D : ZMod p) :
    (stepLaw s D s).prob (Hit D) = theta s D := by
  rw [hit_prob]
  exact rank_total hp s D (show (square s).natDegree = 2 from natDegree_sq p s)
    (ranks s) (ranks_exist s).choose_spec

end U08X
