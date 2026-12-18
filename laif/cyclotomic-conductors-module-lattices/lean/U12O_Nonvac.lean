import Mathlib
import CycA
import U12L22_Main
import U12O_Ring
import U12O_Form
import U12O_Pairing

/-!
# Non-vacuity of the overlattice pairing at conductor 4

For `c = 4` (`a = 2`, `N = 2`, `O = Z[x]/(x^2 + 1)`), `k = 1`, `Lambda = Z^2` with the standard
dot product and `zeta` = 90-degree rotation `(u_0, u_1) |-> (-u_1, u_0)`, `q = 3`, and `g = e_1`:
1. All hypotheses of `overlattice_pairing` hold (`(Dmat modZ2 basisZ2 gZ2).det = 1`, coprime to 3).
2. For `w = (1, 2) in X* = Z^2`, `s(w)_0 = 1 - 2x = 1 + x mod 3O` (nonzero in `O_3`).
3. For `z = (1/3)(2, 1) in Y = (1/3)Lambda`, `aMapQ [z]_0 = 2 + x mod 3O`,
   `dotRq (aMapQ [z]) (s w) = 1 mod 3O`, `formO z w` has coordinates `(4/3, -1)`, and
   `pairingMod w [z] = thetaR 1 != 0`.
4. Failing case: for `w_bad = (1/2, 0)` not in `X*`, `BQ (1, 0) w_bad = 1/2`, so `w_bad` is not in
   `X*`, `formO (1, 0) w_bad` is not in `O`, and its image in `(R/Z)^2` is nonzero on `Lambda`.
-/

open Polynomial Finset U12L22

namespace U12O

noncomputable section

/-- The Euclidean lattice `Z^2` with the standard dot product. -/
def eucZ2 : CycA.EucLat where
  Λ := Fin 2 → ℤ
  B := LinearMap.mk₂ ℤ (fun x y => ((x 0 * y 0 + x 1 * y 1 : ℤ) : ℚ))
    (by intro x x' y; simp; ring)
    (by intro r x y; simp; ring)
    (by intro x y y'; simp; ring)
    (by intro r x y; simp; ring)
  symm := by intro x y; simp only [LinearMap.mk₂_apply]; push_cast; ring
  pos := by
    intro x hx
    simp only [LinearMap.mk₂_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hpos : (0 : ℤ) < x 0 * x 0 + x 1 * x 1 := by
      rcases hne with h0 | h1
      · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
      · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0)]
    exact_mod_cast hpos

lemma eucZ2_B (x y : eucZ2.Λ) : eucZ2.B x y = ((x 0 * y 0 + x 1 * y 1 : ℤ) : ℚ) := rfl

/-- Rotation by 90 degrees on `Z^2`: `(x_0, x_1) |-> (-x_1, x_0)`. -/
def rot90 : Module.End ℤ eucZ2.Λ where
  toFun x i := if i = 0 then -(x 1) else x 0
  map_add' x y := by
    funext i
    fin_cases i
    · change -((x 1 : ℤ) + y 1) = -(x 1) + -(y 1); ring
    · change (x 0 : ℤ) + y 0 = x 0 + y 0; rfl
  map_smul' r x := by
    funext i
    fin_cases i
    · change -(r * x 1) = r * -(x 1); ring
    · change r * x 0 = r * x 0; rfl

lemma rot90_0 (x : eucZ2.Λ) : rot90 x 0 = -(x 1) := rfl

lemma rot90_1 (x : eucZ2.Λ) : rot90 x 1 = x 0 := rfl

lemma rot90_iso (x y : eucZ2.Λ) : eucZ2.B (rot90 x) (rot90 y) = eucZ2.B x y := by
  rw [eucZ2_B, eucZ2_B, rot90_0, rot90_1, rot90_0, rot90_1]
  push_cast
  ring

lemma rot90_sq_add_one : rot90 ^ 2 + 1 = 0 := by
  ext x
  rw [LinearMap.add_apply, pow_two, Module.End.mul_apply, Module.End.one_apply,
    LinearMap.zero_apply]
  funext i
  fin_cases i
  · change rot90 (rot90 x) 0 + x 0 = 0
    rw [rot90_0, rot90_1]
    ring
  · change rot90 (rot90 x) 1 + x 1 = 0
    rw [rot90_1, rot90_0]
    ring

/-- `Z^2` with 90-degree rotation as a module lattice of conductor `4 = 2^2` and rank `1`. -/
def modZ2 : CycA.ModLat eucZ2 (2 ^ 2) 1 where
  ζ := rot90
  iso := rot90_iso
  root := by
    rw [cyclotomic_two_pow_eq 2 le_rfl]
    simp only [map_add, map_pow, aeval_X, map_one]
    exact rot90_sq_add_one
  rank := by
    show Module.finrank ℤ (Fin 2 → ℤ) = 1 * Nat.totient (2 ^ 2)
    rw [Module.finrank_fintype_fun_eq_card ℤ, totient_two_pow_eq 2 le_rfl]
    simp

lemma totient_four : Nat.totient (2 ^ 2) = 2 :=
  (totient_two_pow_eq 2 le_rfl).trans (by decide)

/-- Equivalence between `Fin 2` and `Fin 1 × Fin (phi 4)`. -/
def equivFin2 : Fin 2 ≃ Fin 1 × Fin (Nat.totient (2 ^ 2)) where
  toFun i := (0, ⟨i.1, Nat.lt_of_lt_of_eq i.2 totient_four.symm⟩)
  invFun p := ⟨p.2.1, Nat.lt_of_lt_of_eq p.2.2 totient_four⟩
  left_inv i := Fin.ext rfl
  right_inv p := Prod.ext (Subsingleton.elim _ _) (Fin.ext rfl)

/-- The standard `Z`-basis of `Z^2`, indexed by `Fin 1 × Fin (phi 4)`. -/
def basisZ2 : Module.Basis (Fin 1 × Fin (Nat.totient (2 ^ 2))) ℤ eucZ2.Λ :=
  (Pi.basisFun ℤ (Fin 2)).reindex equivFin2

lemma basisZ2_repr (x : eucZ2.Λ) (p : Fin 1 × Fin (Nat.totient (2 ^ 2))) :
    basisZ2.repr x p = x (equivFin2.symm p) := by
  let x' : Fin 2 → ℤ := x
  change ((Pi.basisFun ℤ (Fin 2)).reindex equivFin2).repr x' p = x' (equivFin2.symm p)
  rw [Module.Basis.repr_reindex_apply, Pi.basisFun_repr]

/-- The single generator `g = e_1 = (1, 0)`. -/
def gZ2 : Fin 1 → eucZ2.Λ :=
  fun _ i => if i = 0 then 1 else 0

lemma gZ2_0 : gZ2 0 0 = 1 := rfl

lemma gZ2_1 : gZ2 0 1 = 0 := rfl

lemma Dmat_Z2_eq_one : Dmat modZ2 basisZ2 gZ2 = 1 := by
  ext r l
  rcases r with ⟨r1, r2⟩
  rcases l with ⟨l1, l2⟩
  obtain rfl : r1 = 0 := Subsingleton.elim _ _
  obtain rfl : l1 = 0 := Subsingleton.elim _ _
  have hr2 : r2.1 < 2 := Nat.lt_of_lt_of_eq r2.2 totient_four
  have hl2 : l2.1 < 2 := Nat.lt_of_lt_of_eq l2.2 totient_four
  have hr : r2.1 = 0 ∨ r2.1 = 1 := by omega
  have hl : l2.1 = 0 ∨ l2.1 = 1 := by omega
  have hl0 : l2.1 = 0 → equivFin2.symm (0, l2) = 0 := fun h => Fin.ext h
  have hl1 : l2.1 = 1 → equivFin2.symm (0, l2) = 1 := fun h => Fin.ext h
  change basisZ2.repr ((modZ2.ζ ^ (r2 : ℕ)) (gZ2 0)) (0, l2) =
    (1 : Matrix (Fin 1 × Fin (Nat.totient (2 ^ 2))) (Fin 1 × Fin (Nat.totient (2 ^ 2))) ℤ)
      (0, r2) (0, l2)
  rw [basisZ2_repr, Matrix.one_apply]
  rcases hr with hr | hr <;> rcases hl with hl | hl
  · have heq : ((0 : Fin 1), r2) = ((0 : Fin 1), l2) := Prod.ext rfl (Fin.ext (hr.trans hl.symm))
    conv_rhs => simp [heq]
    have hpow : modZ2.ζ ^ (r2 : ℕ) = 1 := by
      change modZ2.ζ ^ r2.1 = 1; rw [hr, pow_zero]
    rw [hpow, Module.End.one_apply, hl0 hl, gZ2_0]
  · have hne : ((0 : Fin 1), r2) ≠ ((0 : Fin 1), l2) := by
      intro h
      have h' : r2.1 = l2.1 := congrArg (fun p : Fin 1 × Fin (Nat.totient (2 ^ 2)) => p.2.1) h
      omega
    conv_rhs => simp [hne]
    have hpow : modZ2.ζ ^ (r2 : ℕ) = 1 := by
      change modZ2.ζ ^ r2.1 = 1; rw [hr, pow_zero]
    rw [hpow, Module.End.one_apply, hl1 hl, gZ2_1]
  · have hne : ((0 : Fin 1), r2) ≠ ((0 : Fin 1), l2) := by
      intro h
      have h' : r2.1 = l2.1 := congrArg (fun p : Fin 1 × Fin (Nat.totient (2 ^ 2)) => p.2.1) h
      omega
    conv_rhs => simp [hne]
    have hpow : modZ2.ζ ^ (r2 : ℕ) = rot90 := by
      change modZ2.ζ ^ r2.1 = rot90; rw [hr, pow_one]; rfl
    rw [hpow, hl0 hl, rot90_0, gZ2_1, neg_zero]
  · have heq : ((0 : Fin 1), r2) = ((0 : Fin 1), l2) := Prod.ext rfl (Fin.ext (hr.trans hl.symm))
    conv_rhs => simp [heq]
    have hpow : modZ2.ζ ^ (r2 : ℕ) = rot90 := by
      change modZ2.ζ ^ r2.1 = rot90; rw [hr, pow_one]; rfl
    rw [hpow, hl1 hl, rot90_1, gZ2_0]

instance neZeroThree : NeZero (3 : ℕ) := ⟨by decide⟩

lemma coprimeZ2 : IsCoprime (Dmat modZ2 basisZ2 gZ2).det ((3 : ℕ) : ℤ) := by
  rw [Dmat_Z2_eq_one, Matrix.det_one]
  exact isCoprime_one_left

/-- The vector `w = (1, 2) in Z^2`. -/
def wVec : eucZ2.Λ := fun i => if i = 0 then 1 else 2

lemma wVec_0 : wVec 0 = 1 := rfl

lemma wVec_1 : wVec 1 = 2 := rfl

/-- `w = (1, 2)` lies in `X* = dualLat modZ2`. -/
def wZ2 : dualLat (le_rfl : 2 ≤ 2) modZ2 :=
  ⟨locQ modZ2 (toR modZ2 wVec), fun x => by
    rw [BQ_locQ_toR]
    exact ⟨x 0 * wVec 0 + x 1 * wVec 1, rfl⟩⟩

lemma rootO_pow_one_smul_wZ2 :
    ((rootO 2) ^ (1 : ℕ)) • wZ2.1 = locQ modZ2 (toR modZ2 (rot90 wVec)) := by
  rw [pow_one]
  change rootO 2 • locQ modZ2 (toR modZ2 wVec) = locQ modZ2 (toR modZ2 (rot90 wVec))
  rw [← map_smul, rootO_smul_toR]
  rfl

lemma formOInt_gZ2_wZ2 :
    formOInt (le_rfl : 2 ≤ 2) modZ2 (toR modZ2 (gZ2 0)) wZ2 = 1 - 2 * rootO 2 := by
  apply fR_injective (c := 2 ^ 2)
  apply coeffQ_ext 2 le_rfl
  intro j
  rw [fR_formOInt, coeffQ_formO]
  have h1 : (1 : Rc (2 ^ 2)) = pbO 2 le_rfl ⟨0, two_pow_pred_pos 2⟩ := by
    rw [pbO_apply]; simp
  have hx : rootO 2 = pbO 2 le_rfl ⟨1, by decide⟩ := by
    rw [pbO_apply]; simp
  have hrepr : (1 - 2 * rootO 2 : Rc (2 ^ 2)) =
      (1 : ℤ) • pbO 2 le_rfl ⟨0, two_pow_pred_pos 2⟩ +
        (-2 : ℤ) • pbO 2 le_rfl ⟨1, by decide⟩ := by
    rw [← h1, ← hx]
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    ring
  rw [coeffQ_fR, hrepr, map_add, map_zsmul, map_zsmul,
    Module.Basis.repr_self, Module.Basis.repr_self]
  have hj : j = ⟨0, two_pow_pred_pos 2⟩ ∨ j = ⟨1, by decide⟩ := by
    rcases j with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hj with rfl | rfl
  · change BQ modZ2 (locQ modZ2 (toR modZ2 (gZ2 0)))
      (((rootO 2) ^ (0 : ℕ)) • locQ modZ2 (toR modZ2 wVec)) = _
    rw [pow_zero, one_smul, BQ_locQ_toR, eucZ2_B, gZ2_0, gZ2_1, wVec_0, wVec_1]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    have hne : (⟨0, two_pow_pred_pos 2⟩ : Fin (2 ^ (2 - 1))) ≠ ⟨1, by decide⟩ := by simp
    rw [Finsupp.single_eq_of_ne hne]
    push_cast
    norm_num
  · change BQ modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) (((rootO 2) ^ (1 : ℕ)) • wZ2.1) = _
    rw [rootO_pow_one_smul_wZ2, BQ_locQ_toR, eucZ2_B, gZ2_0, gZ2_1, rot90_0, rot90_1, wVec_0, wVec_1]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    have hne : (⟨1, by decide⟩ : Fin (2 ^ (2 - 1))) ≠ ⟨0, two_pow_pred_pos 2⟩ := by simp
    rw [Finsupp.single_eq_of_ne hne]
    push_cast
    norm_num

lemma secret_wZ2_eq :
    secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2 0 =
      Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (1 - 2 * rootO 2) := by
  unfold secretMap
  rw [formOInt_gZ2_wZ2]

lemma secret_wZ2_eq_add :
    secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2 0 =
      Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (1 + rootO 2) := by
  rw [secret_wZ2_eq, Ideal.Quotient.eq]
  rw [qIdeal_mem_iff]
  refine ⟨-(rootO 2), ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

lemma secret_wZ2_ne_zero :
    secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2 0 ≠ 0 := by
  rw [secret_wZ2_eq_add]
  intro h0
  rw [Ideal.Quotient.eq_zero_iff_mem, qIdeal_mem_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hcoord := congrArg (fun r => (pbO 2 le_rfl).repr r ⟨0, two_pow_pred_pos 2⟩) hy
  have h1 : (1 : Rc (2 ^ 2)) = pbO 2 le_rfl ⟨0, two_pow_pred_pos 2⟩ := by
    rw [pbO_apply]; simp
  have hx : rootO 2 = pbO 2 le_rfl ⟨1, by decide⟩ := by
    rw [pbO_apply]; simp
  rw [h1, hx, map_add, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self] at hcoord
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Nat.cast_ofNat] at hcoord
  have hne : (⟨0, two_pow_pred_pos 2⟩ : Fin (2 ^ (2 - 1))) ≠ ⟨1, by decide⟩ := by simp
  rw [Finsupp.single_eq_of_ne hne, add_zero] at hcoord
  omega

/-- The vector `(2, 1) in Z^2`. -/
def zVec : eucZ2.Λ := fun i => if i = 0 then 2 else 1

lemma zVec_0 : zVec 0 = 2 := rfl

lemma zVec_1 : zVec 1 = 1 := rfl

/-- The overlattice point `z = (1/3)(2, 1) in Y = (1/3)Lambda`. -/
def zY : qinvSub (locQ modZ2) 3 :=
  theta0 (locQ modZ2) 3 (bij_VQ modZ2 3 (NeZero.ne 3)) (toR modZ2 zVec)

lemma zVec_eq_smul_gZ2 :
    toR modZ2 zVec = (2 + rootO 2) • toR modZ2 (gZ2 0) := by
  rw [add_smul, rootO_smul_toR]
  have h2 : (2 : Rc (2 ^ 2)) • toR modZ2 (gZ2 0) = (2 : ℤ) • toR modZ2 (gZ2 0) := by
    rw [← Int.cast_smul_eq_zsmul (Rc (2 ^ 2))]
    simp only [Int.cast_ofNat]
  rw [h2]
  change (zVec : Fin 2 → ℤ) = (2 : ℤ) • gZ2 0 + rot90 (gZ2 0)
  funext i
  fin_cases i
  · change zVec 0 = 2 * gZ2 0 0 + rot90 (gZ2 0) 0
    rw [zVec_0, gZ2_0, rot90_0, gZ2_1]
    norm_num
  · change zVec 1 = 2 * gZ2 0 1 + rot90 (gZ2 0) 1
    rw [zVec_1, gZ2_1, rot90_1, gZ2_0]
    norm_num

lemma aMapQ_zY :
    aMapQ modZ2 basisZ2 3 gZ2 coprimeZ2 (Submodule.Quotient.mk zY) 0 =
      Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2) := by
  have hpsi : Psi modZ2 3 (fun i => toR modZ2 (gZ2 i))
      (fun _ => thetaR (c := 2 ^ 2) 3 (NeZero.ne 3)
        (Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2))) =
      Submodule.Quotient.mk zY := by
    rw [Psi_theta, Fintype.linearCombination_apply, Fin.sum_univ_one]
    have hsmul : (Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2)) •
        (Submodule.Quotient.mk (toR modZ2 (gZ2 0)) : MQ modZ2 3) =
        Submodule.Quotient.mk ((2 + rootO 2) • toR modZ2 (gZ2 0)) := by
      have h1 : Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2) =
          (2 + rootO 2) • (1 : Rq (2 ^ 2) 3) := by
        rw [Algebra.smul_def]; simp
      rw [h1, smul_assoc, one_smul, ← Submodule.Quotient.mk_smul]
    rw [hsmul, ← zVec_eq_smul_gZ2]
    rfl
  have ha : aMap modZ2 basisZ2 3 gZ2 coprimeZ2 (Submodule.Quotient.mk zY) =
      fun _ => thetaR (c := 2 ^ 2) 3 (NeZero.ne 3)
        (Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2)) := by
    rw [← hpsi]
    exact (psiEquiv modZ2 basisZ2 3 gZ2 coprimeZ2).symm_apply_apply _
  apply (thetaR_bijective (c := 2 ^ 2) 3 (NeZero.ne 3)).1
  rw [thetaR_aMapQ, ha]

lemma dotRq_zY_wZ2 :
    dotRq (aMapQ modZ2 basisZ2 3 gZ2 coprimeZ2 (Submodule.Quotient.mk zY))
      (secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2) = 1 := by
  unfold dotRq
  rw [Fin.sum_univ_one, aMapQ_zY, secret_wZ2_eq, ← map_mul]
  change Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) ((2 + rootO 2) * (1 - 2 * rootO 2)) =
    Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) 1
  rw [Ideal.Quotient.eq, qIdeal_mem_iff]
  refine ⟨1 - rootO 2, ?_⟩
  have hsq : (rootO 2) ^ 2 = -1 := rootO_pow_N 2 le_rfl
  have hcalc : (2 + rootO 2) * (1 - 2 * rootO 2) - 1 = 3 * (1 - rootO 2) := by
    linear_combination -2 * hsq
  rw [zsmul_eq_mul]
  push_cast
  exact hcalc.symm

lemma formO_zY_wZ2_coords :
    coeffQ 2 le_rfl (formO 2 modZ2 zY.1 wZ2.1) ⟨0, two_pow_pred_pos 2⟩ = 4 / 3 ∧
    coeffQ 2 le_rfl (formO 2 modZ2 zY.1 wZ2.1) ⟨1, by decide⟩ = -1 := by
  have hz3 : ((3 : ℕ) : Rc (2 ^ 2)) • zY.1 = locQ modZ2 (toR modZ2 zVec) := by
    show ((3 : ℕ) : Rc (2 ^ 2)) •
      divq 3 (bij_VQ modZ2 3 (NeZero.ne 3)) (locQ modZ2 (toR modZ2 zVec)) = _
    exact smul_divq 3 (bij_VQ modZ2 3 (NeZero.ne 3)) _
  have hform3 : qRat (2 ^ 2) (3 : ℚ) * formO 2 modZ2 zY.1 wZ2.1 =
      formO 2 modZ2 (locQ modZ2 (toR modZ2 zVec)) wZ2.1 := by
    have h3 : qRat (2 ^ 2) (3 : ℚ) = fR (2 ^ 2) ((3 : ℕ) : Rc (2 ^ 2)) := by
      have h3' := qRat_intCast (2 ^ 2) ((3 : ℕ) : ℤ)
      rw [Int.cast_natCast, Int.cast_natCast] at h3'
      have h3q : ((3 : ℕ) : ℚ) = (3 : ℚ) := by norm_num
      rwa [h3q] at h3'
    rw [h3, ← formO_smul_left (le_rfl : 2 ≤ 2) modZ2 ((3 : ℕ) : Rc (2 ^ 2)) zY.1 wZ2.1, hz3]
  constructor
  · have hc := congrArg (fun u => coeffQ 2 le_rfl u ⟨0, two_pow_pred_pos 2⟩) hform3
    rw [coeffQ_qRat_mul] at hc
    have hrhs : coeffQ 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 zVec)) wZ2.1)
        ⟨0, two_pow_pred_pos 2⟩ = 4 := by
      rw [coeffQ_formO]
      change BQ modZ2 (locQ modZ2 (toR modZ2 zVec))
        (((rootO 2) ^ (0 : ℕ)) • locQ modZ2 (toR modZ2 wVec)) = 4
      rw [pow_zero, one_smul, BQ_locQ_toR, eucZ2_B, zVec_0, zVec_1, wVec_0, wVec_1]
      norm_num
    rw [hrhs] at hc
    linarith
  · have hc := congrArg (fun u => coeffQ 2 le_rfl u ⟨1, by decide⟩) hform3
    rw [coeffQ_qRat_mul] at hc
    have hrhs : coeffQ 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 zVec)) wZ2.1)
        ⟨1, by decide⟩ = -3 := by
      rw [coeffQ_formO]
      change BQ modZ2 (locQ modZ2 (toR modZ2 zVec)) (((rootO 2) ^ (1 : ℕ)) • wZ2.1) = -3
      rw [rootO_pow_one_smul_wZ2, BQ_locQ_toR, eucZ2_B, zVec_0, zVec_1, rot90_0, rot90_1,
        wVec_0, wVec_1]
      norm_num
    rw [hrhs] at hc
    linarith

lemma thetaR_one_ne_zero_Z2 :
    thetaR (c := 2 ^ 2) 3 (NeZero.ne 3) (1 : Rq (2 ^ 2) 3) ≠ 0 := by
  intro h0
  have h1 : (1 : Rq (2 ^ 2) 3) = 0 :=
    (thetaR_bijective (c := 2 ^ 2) 3 (NeZero.ne 3)).1 (by rw [h0, map_zero])
  change Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (1 : Rc (2 ^ 2)) = 0 at h1
  rw [Ideal.Quotient.eq_zero_iff_mem, qIdeal_mem_iff] at h1
  obtain ⟨y, hy⟩ := h1
  have hcoord := congrArg (fun r => (pbO 2 le_rfl).repr r ⟨0, two_pow_pred_pos 2⟩) hy
  have h1' : (1 : Rc (2 ^ 2)) = pbO 2 le_rfl ⟨0, two_pow_pred_pos 2⟩ := by
    rw [pbO_apply]; simp
  rw [h1', map_zsmul, Module.Basis.repr_self] at hcoord
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    Nat.cast_ofNat] at hcoord
  omega

/-- Concrete non-vacuity instance at `c = 4`, `k = 1`, `q = 3`, `Lambda = Z^2`, `g = (1, 0)`,
`w = (1, 2) in X*`, `z = (1/3)(2, 1) in Y`:
`s(w)_0 = 1 + x != 0` in `O_3`, `aMapQ [z]_0 = 2 + x`, `dotRq (aMapQ [z]) (s w) = 1`,
`formO z w` has coordinates `(4/3, -1)`, and `pairingMod w [z] = thetaR 1 != 0`. -/
theorem overlattice_pairing_nonvac :
    IsCoprime (Dmat modZ2 basisZ2 gZ2).det ((3 : ℕ) : ℤ) ∧
    secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2 0 =
      Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (1 + rootO 2) ∧
    secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2 0 ≠ 0 ∧
    aMapQ modZ2 basisZ2 3 gZ2 coprimeZ2 (Submodule.Quotient.mk zY) 0 =
      Ideal.Quotient.mk (qIdeal (2 ^ 2) 3) (2 + rootO 2) ∧
    dotRq (aMapQ modZ2 basisZ2 3 gZ2 coprimeZ2 (Submodule.Quotient.mk zY))
      (secretMap (le_rfl : 2 ≤ 2) modZ2 3 gZ2 wZ2) = 1 ∧
    coeffQ 2 le_rfl (formO 2 modZ2 zY.1 wZ2.1) ⟨0, two_pow_pred_pos 2⟩ = 4 / 3 ∧
    coeffQ 2 le_rfl (formO 2 modZ2 zY.1 wZ2.1) ⟨1, by decide⟩ = -1 ∧
    pairingMod (le_rfl : 2 ≤ 2) modZ2 3 wZ2 (Submodule.Quotient.mk zY) =
      thetaR (c := 2 ^ 2) 3 (NeZero.ne 3) 1 ∧
    pairingMod (le_rfl : 2 ≤ 2) modZ2 3 wZ2 (Submodule.Quotient.mk zY) ≠ 0 := by
  have hcong : pairingMod (le_rfl : 2 ≤ 2) modZ2 3 wZ2 (Submodule.Quotient.mk zY) =
      thetaR (c := 2 ^ 2) 3 (NeZero.ne 3) 1 := by
    rw [pairingMod_eq_thetaR_dotRq (le_rfl : 2 ≤ 2) modZ2 basisZ2 3 gZ2 coprimeZ2 wZ2,
      dotRq_zY_wZ2]
  exact ⟨coprimeZ2, secret_wZ2_eq_add, secret_wZ2_ne_zero, aMapQ_zY, dotRq_zY_wZ2,
    formO_zY_wZ2_coords.1, formO_zY_wZ2_coords.2, hcong, by rw [hcong]; exact thetaR_one_ne_zero_Z2⟩

/-! ### Failing case: `w = (1/2, 0)` not in `X*` -/

/-- The element `2 in Sq 4`. -/
def sqTwo : Sq (2 ^ 2) := ⟨((2 : ℕ) : Rc (2 ^ 2)), natCast_mem_Sq 2 two_ne_zero⟩

lemma intOfSq_sqTwo : intOfSq sqTwo = 2 := by
  apply FaithfulSMul.algebraMap_injective ℤ (Rc (2 ^ 2))
  simpa [sqTwo] using intOfSq_spec sqTwo

/-- The non-dual vector `w_bad = (1/2, 0) in Lambda_Q`. -/
def wBad : VQ modZ2 := LocalizedModule.mk (toR modZ2 (gZ2 0)) sqTwo

/-- Failing case when `w` is not in the dual lattice `X*`: for `z = (1, 0) in Lambda` and
`w_bad = (1/2, 0) in Lambda_Q`, `BQ z w_bad = 1/2`, so `w_bad` does not belong to `X*`,
`formO z w_bad` is not in `O`, and `toTorus (formO z w_bad) != 0` (the map modulo `O` does not
vanish on `Lambda`, hence does not descend to `Y / Lambda`). -/
theorem overlattice_pairing_fails_nondual :
    BQ modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad = 1 / 2 ∧
    wBad ∉ dualLat (le_rfl : 2 ≤ 2) modZ2 ∧
    formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad ∉ LinearMap.range (fR (2 ^ 2)) ∧
    toTorus 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad) ≠ 0 := by
  have hBQ : BQ modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad = 1 / 2 := by
    change BQ modZ2 (LocalizedModule.mk (toR modZ2 (gZ2 0)) 1)
      (LocalizedModule.mk (toR modZ2 (gZ2 0)) sqTwo) = 1 / 2
    rw [BQ_mk, ofR_toR, intOfSq_one, intOfSq_sqTwo, eucZ2_B, gZ2_0, gZ2_1]
    norm_num
  have hhalf : ∀ n : ℤ, (1 / 2 : ℚ) ≠ (n : ℚ) := by
    intro n hn
    have h2 : (1 : ℚ) = 2 * (n : ℚ) := by linarith
    have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have hnotDual : wBad ∉ dualLat (le_rfl : 2 ≤ 2) modZ2 := by
    intro hw
    obtain ⟨n, hn⟩ := hw (gZ2 0)
    rw [hBQ] at hn
    exact hhalf n hn
  have hnotRange : formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad ∉
      LinearMap.range (fR (2 ^ 2)) := by
    intro hr
    have hc := (mem_range_fR_iff 2 le_rfl _).mp hr ⟨0, two_pow_pred_pos 2⟩
    obtain ⟨n, hn⟩ := hc
    have h0 : coeffQ 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad)
        ⟨0, two_pow_pred_pos 2⟩ = 1 / 2 := by
      rw [coeffQ_formO]
      simpa using hBQ
    rw [h0] at hn
    exact hhalf n hn
  have hnotZero : toTorus 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad) ≠ 0 := by
    intro h0
    have hj := congrFun h0 ⟨0, two_pow_pred_pos 2⟩
    change QuotientAddGroup.mk
      (coeffQ 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad)
        ⟨0, two_pow_pred_pos 2⟩ : ℝ) = 0 at hj
    have hval : coeffQ 2 le_rfl (formO 2 modZ2 (locQ modZ2 (toR modZ2 (gZ2 0))) wBad)
        ⟨0, two_pow_pred_pos 2⟩ = 1 / 2 := by
      rw [coeffQ_formO]
      simpa using hBQ
    rw [hval, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hj
    obtain ⟨n, hn⟩ := hj
    simp only [zsmul_eq_mul, mul_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hn
    have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  exact ⟨hBQ, hnotDual, hnotRange, hnotZero⟩

end

end U12O
