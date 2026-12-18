import Mathlib
import CycA
import U12L22_Main
import U12O_Ring

/-!
# The `O`-valued sesquilinear form and the dual lattice

For `c = 2^a` (`a >= 2`), `N = 2^(a-1)`, and a module lattice `M` of conductor `c` and rank `k`,
the rational bilinear form `L.B` extends to `BQ` on `Lambda_Q = VQ M`. The `O_Q`-valued form
`formO M z w = sum_{j < N} BQ M z (zeta^j w) x^j` has constant coefficient `BQ M z w`, is
`O`-linear in `z`, conjugate-`O`-linear in `w`, and Hermitian symmetric (`formO M w z = conj (formO M z w)`).
On `Lambda x X*`, where `X* = dualLat M` is the dual lattice, `formO` takes values in `O`.
-/

open Polynomial Finset U12L22

namespace U12O

noncomputable section

variable {L : CycA.EucLat} {a k : ℕ}

/-- Underlying lattice element of `x : RMod M` as an additive group homomorphism. -/
def ofR {c : ℕ} (M : CycA.ModLat L c k) : RMod M →+ L.Λ where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ofR_toR {c : ℕ} (M : CycA.ModLat L c k) (x : L.Λ) : ofR M (toR M x) = x := rfl

@[simp] lemma toR_ofR {c : ℕ} (M : CycA.ModLat L c k) (x : RMod M) : toR M (ofR M x) = x := rfl

/-- Action of `rootO a` on `RMod M` coincides with the isometry `M.ζ`. -/
lemma rootO_smul_toR (M : CycA.ModLat L (2 ^ a) k) (x : L.Λ) :
    rootO a • toR M x = toR M (M.ζ x) := by
  rw [U12L22.smul_def, rootO, AdjoinRoot.root, U12L22.actHom_mk, Polynomial.aeval_X]

lemma ofR_rootO_smul (M : CycA.ModLat L (2 ^ a) k) (x : RMod M) :
    ofR M (rootO a • x) = M.ζ (ofR M x) := by
  have h := rootO_smul_toR M (ofR M x)
  rw [toR_ofR] at h
  exact (congrArg (ofR M) h).trans (ofR_toR M _)

lemma rootO_pow_smul_toR (M : CycA.ModLat L (2 ^ a) k) (n : ℕ) (x : L.Λ) :
    ((rootO a) ^ n) • toR M x = toR M ((M.ζ ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, rootO_smul_toR, pow_succ', Module.End.mul_apply]

lemma rc_smul_mk {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (r : Rc c) (x : RMod M) (s : Sq c) :
    r • LocalizedModule.mk x s = LocalizedModule.mk (r • x) s := by
  have h : r • LocalizedModule.mk x s = Localization.mk r (1 : Sq c) • LocalizedModule.mk x s := by
    rw [Localization.mk_one_eq_algebraMap, algebraMap_smul]
  rw [h, LocalizedModule.mk_smul_mk, one_mul]

/-- Extension of the rational bilinear form `L.B` to `Lambda_Q = VQ M`. -/
def BQ {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z w : VQ M) : ℚ :=
  LocalizedModule.liftOn₂ z w
    (fun p q => L.B (ofR M p.1) (ofR M q.1) / ((intOfSq p.2 : ℚ) * (intOfSq q.2 : ℚ))) (by
    rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ ⟨u₁, e₁⟩ ⟨u₂, e₂⟩
    dsimp only
    have he1 : (intOfSq u₁ * intOfSq t₁) • ofR M a₁ =
        (intOfSq u₁ * intOfSq s₁) • ofR M b₁ := by
      have e1' : u₁.1 • t₁.1 • a₁ = u₁.1 • s₁.1 • b₁ := e₁
      rw [smul_Sq_eq_zsmul, smul_Sq_eq_zsmul, smul_Sq_eq_zsmul, smul_Sq_eq_zsmul] at e1'
      have e1'' := congrArg (ofR M) e1'
      simp only [map_zsmul] at e1''
      rw [mul_smul, mul_smul]
      exact e1''
    have he2 : (intOfSq u₂ * intOfSq t₂) • ofR M a₂ =
        (intOfSq u₂ * intOfSq s₂) • ofR M b₂ := by
      have e2' : u₂.1 • t₂.1 • a₂ = u₂.1 • s₂.1 • b₂ := e₂
      rw [smul_Sq_eq_zsmul, smul_Sq_eq_zsmul, smul_Sq_eq_zsmul, smul_Sq_eq_zsmul] at e2'
      have e2'' := congrArg (ofR M) e2'
      simp only [map_zsmul] at e2''
      rw [mul_smul, mul_smul]
      exact e2''
    have hB : L.B ((intOfSq u₁ * intOfSq t₁) • ofR M a₁)
        ((intOfSq u₂ * intOfSq t₂) • ofR M a₂) =
        L.B ((intOfSq u₁ * intOfSq s₁) • ofR M b₁)
        ((intOfSq u₂ * intOfSq s₂) • ofR M b₂) := by
      rw [he1, he2]
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul] at hB
    have hu1 : (intOfSq u₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero u₁
    have hu2 : (intOfSq u₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero u₂
    have hs1 : (intOfSq s₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₁
    have hs2 : (intOfSq s₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₂
    have ht1 : (intOfSq t₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero t₁
    have ht2 : (intOfSq t₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero t₂
    rw [div_eq_div_iff (mul_ne_zero hs1 hs2) (mul_ne_zero ht1 ht2)]
    have hq : ((intOfSq u₁ : ℚ) * (intOfSq u₂ : ℚ)) *
        (L.B (ofR M a₁) (ofR M a₂) * ((intOfSq t₁ : ℚ) * (intOfSq t₂ : ℚ))) =
        ((intOfSq u₁ : ℚ) * (intOfSq u₂ : ℚ)) *
        (L.B (ofR M b₁) (ofR M b₂) * ((intOfSq s₁ : ℚ) * (intOfSq s₂ : ℚ))) := by
      push_cast at hB
      linear_combination hB
    exact mul_left_cancel₀ (mul_ne_zero hu1 hu2) hq)

lemma BQ_mk {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (x y : RMod M) (s t : Sq c) :
    BQ M (LocalizedModule.mk x s) (LocalizedModule.mk y t) =
      L.B (ofR M x) (ofR M y) / ((intOfSq s : ℚ) * (intOfSq t : ℚ)) := by
  exact LocalizedModule.liftOn₂_mk _ _ x y s t

lemma BQ_locQ {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (x y : RMod M) :
    BQ M (locQ M x) (locQ M y) = L.B (ofR M x) (ofR M y) := by
  change BQ M (LocalizedModule.mk x 1) (LocalizedModule.mk y 1) = L.B (ofR M x) (ofR M y)
  rw [BQ_mk, intOfSq_one]
  simp

lemma BQ_locQ_toR {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (x y : L.Λ) :
    BQ M (locQ M (toR M x)) (locQ M (toR M y)) = L.B x y := by
  rw [BQ_locQ, ofR_toR, ofR_toR]

lemma BQ_symm {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z w : VQ M) :
    BQ M z w = BQ M w z := by
  induction z, w using LocalizedModule.induction_on₂ with
  | h x y s t =>
    rw [BQ_mk, BQ_mk, L.symm, mul_comm]

lemma BQ_add_left {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z₁ z₂ w : VQ M) :
    BQ M (z₁ + z₂) w = BQ M z₁ w + BQ M z₂ w := by
  induction z₁ using LocalizedModule.induction_on with
  | h x₁ s₁ =>
    induction z₂ using LocalizedModule.induction_on with
    | h x₂ s₂ =>
      induction w using LocalizedModule.induction_on with
      | h y t =>
        rw [LocalizedModule.mk_add_mk, BQ_mk, BQ_mk, BQ_mk]
        have hsum : ofR M (s₂ • x₁ + s₁ • x₂) =
            intOfSq s₂ • ofR M x₁ + intOfSq s₁ • ofR M x₂ := by
          rw [map_add, Submonoid.smul_def, Submonoid.smul_def,
            smul_Sq_eq_zsmul, smul_Sq_eq_zsmul, map_zsmul, map_zsmul]
        rw [hsum, map_add, LinearMap.add_apply, map_zsmul, map_zsmul, LinearMap.smul_apply,
          LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul, intOfSq_mul]
        have hs1 : (intOfSq s₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₁
        have hs2 : (intOfSq s₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₂
        have ht : (intOfSq t : ℚ) ≠ 0 := intOfSq_cast_ne_zero t
        push_cast
        field_simp [hs1, hs2, ht]

lemma BQ_add_right {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z w₁ w₂ : VQ M) :
    BQ M z (w₁ + w₂) = BQ M z w₁ + BQ M z w₂ := by
  rw [BQ_symm, BQ_add_left, BQ_symm M w₁ z, BQ_symm M w₂ z]

lemma BQ_zero_left {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (w : VQ M) :
    BQ M 0 w = 0 := by
  have h := BQ_add_left M 0 0 w
  rw [add_zero] at h
  linarith

lemma BQ_zero_right {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z : VQ M) :
    BQ M z 0 = 0 := by
  rw [BQ_symm, BQ_zero_left]

lemma BQ_neg_left {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z w : VQ M) :
    BQ M (-z) w = -BQ M z w := by
  have h := BQ_add_left M (-z) z w
  rw [neg_add_cancel, BQ_zero_left] at h
  linarith

lemma BQ_neg_right {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (z w : VQ M) :
    BQ M z (-w) = -BQ M z w := by
  rw [BQ_symm, BQ_neg_left, BQ_symm]

lemma BQ_zsmul_left {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (n : ℤ) (z w : VQ M) :
    BQ M (n • z) w = (n : ℚ) * BQ M z w := by
  induction z, w using LocalizedModule.induction_on₂ with
  | h x y s t =>
    have hsmul : n • LocalizedModule.mk x s = LocalizedModule.mk (n • x) s := by
      rw [← Int.cast_smul_eq_zsmul (Rc c), rc_smul_mk, Int.cast_smul_eq_zsmul]
    rw [hsmul, BQ_mk, BQ_mk, map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    ring

lemma BQ_zsmul_right {c : ℕ} [NeZero c] (M : CycA.ModLat L c k) (n : ℤ) (z w : VQ M) :
    BQ M z (n • w) = (n : ℚ) * BQ M z w := by
  rw [BQ_symm, BQ_zsmul_left, BQ_symm]

lemma BQ_rootO_smul_both (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    BQ M (rootO a • z) (rootO a • w) = BQ M z w := by
  induction z, w using LocalizedModule.induction_on₂ with
  | h x y s t =>
    rw [rc_smul_mk, rc_smul_mk, BQ_mk, BQ_mk, ofR_rootO_smul, ofR_rootO_smul, M.iso]

lemma BQ_rootO_pow_smul_both (M : CycA.ModLat L (2 ^ a) k) (n : ℕ) (z w : VQ M) :
    BQ M ((rootO a ^ n) • z) ((rootO a ^ n) • w) = BQ M z w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, mul_smul, BQ_rootO_smul_both, ih]

lemma BQ_rootO_smul_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    BQ M (rootO a • z) w = BQ M z (conjO a ha (rootO a) • w) := by
  have hw : w = rootO a • (conjO a ha (rootO a) • w) := by
    rw [← mul_smul, rootO_mul_conjO_root a ha, one_smul]
  conv_lhs => rw [hw]
  exact BQ_rootO_smul_both M z (conjO a ha (rootO a) • w)

/-- Adjointness of the `O`-action for `BQ`: `BQ(r z, w) = BQ(z, conj(r) w)`. -/
theorem BQ_smul_adjoint (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (r : Rc (2 ^ a)) (z w : VQ M) :
    BQ M (r • z) w = BQ M z (conjO a ha r • w) := by
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_smul, BQ_add_left, BQ_add_right, hp, hq]
    | monomial n c =>
      rw [mk_monomial_eq]
      simp only [map_mul, map_intCast, map_pow, mul_smul, Int.cast_smul_eq_zsmul,
        BQ_zsmul_left, BQ_zsmul_right]
      congr 1
      clear c
      induction n generalizing z w with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_smul, mul_smul, BQ_rootO_smul_left ha, ih]
        rw [← mul_smul, mul_comm (conjO a ha (rootO a) ^ n), mul_smul]

/-- The `O_Q`-valued form on `Lambda_Q`:
`formO M z w = sum_{j < N} BQ M z (zeta^j w) x^j`.
This convention is `O`-linear in `z` and conjugate-`O`-linear in `w`, with constant coefficient
`BQ M z w`. -/
def formO (a : ℕ) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) : RQ (2 ^ a) :=
  ∑ j : Fin (2 ^ (a - 1)),
    qRat (2 ^ a) (BQ M z (((rootO a) ^ j.1) • w)) * fR (2 ^ a) ((rootO a) ^ j.1)

lemma coeffQ_formO (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M)
    (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (formO a M z w) j = BQ M z (((rootO a) ^ j.1) • w) := by
  unfold formO
  rw [coeffQ_sum]
  simp only [coeffQ_qRat_mul_rootO_pow]
  simp

/-- The constant coefficient of `formO M z w` is `BQ M z w`. -/
theorem constCoeffQ_formO (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    constCoeffQ a ha (formO a M z w) = BQ M z w := by
  unfold constCoeffQ
  rw [coeffQ_formO]
  simp

lemma formO_add_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z₁ z₂ w : VQ M) :
    formO a M (z₁ + z₂) w = formO a M z₁ w + formO a M z₂ w := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_add, coeffQ_formO, coeffQ_formO, coeffQ_formO, BQ_add_left]

lemma formO_add_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w₁ w₂ : VQ M) :
    formO a M z (w₁ + w₂) = formO a M z w₁ + formO a M z w₂ := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_add, coeffQ_formO, coeffQ_formO, coeffQ_formO, smul_add, BQ_add_right]

lemma formO_zero_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (w : VQ M) :
    formO a M 0 w = 0 := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_formO, coeffQ_zero, BQ_zero_left]

lemma formO_zero_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z : VQ M) :
    formO a M z 0 = 0 := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_formO, coeffQ_zero, smul_zero, BQ_zero_right]

lemma formO_zsmul_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (n : ℤ) (z w : VQ M) :
    formO a M (n • z) w = fR (2 ^ a) (n : Rc (2 ^ a)) * formO a M z w := by
  apply coeffQ_ext a ha
  intro j
  rw [← qRat_intCast, coeffQ_qRat_mul, coeffQ_formO, coeffQ_formO, BQ_zsmul_left]

lemma coeffQ_rootO_mul (ha : 2 ≤ a) (u : RQ (2 ^ a)) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (fR (2 ^ a) (rootO a) * u) j =
      if _h0 : j.1 = 0 then
        -(coeffQ a ha u ⟨2 ^ (a - 1) - 1, Nat.sub_lt (two_pow_pred_pos a) one_pos⟩)
      else
        coeffQ a ha u ⟨j.1 - 1, by omega⟩ := by
  conv_lhs => rw [← sum_coeffQ_eq a ha u]
  rw [Finset.mul_sum, coeffQ_sum]
  have hterm : ∀ i : Fin (2 ^ (a - 1)),
      coeffQ a ha (fR (2 ^ a) (rootO a) *
        (qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) ((rootO a) ^ i.1))) j =
      if hlast : i.1 + 1 = 2 ^ (a - 1) then
        if j.1 = 0 then -(coeffQ a ha u i) else 0
      else
        if i.1 + 1 = j.1 then coeffQ a ha u i else 0 := by
    intro i
    have hmul : fR (2 ^ a) (rootO a) *
        (qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) ((rootO a) ^ i.1)) =
        qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) ((rootO a) ^ (i.1 + 1)) := by
      have hfr : fR (2 ^ a) (rootO a) * fR (2 ^ a) ((rootO a) ^ i.1) =
          fR (2 ^ a) ((rootO a) ^ (i.1 + 1)) := by
        change algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) (rootO a) *
          algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) ((rootO a) ^ i.1) =
          algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) ((rootO a) ^ (i.1 + 1))
        rw [← map_mul, pow_succ']
      rw [← hfr]; ring
    rw [hmul]
    split_ifs with hlast hj hj
    · rw [hlast, rootO_pow_N a ha]
      have hneg : qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) (-1 : Rc (2 ^ a)) =
          qRat (2 ^ a) (-(coeffQ a ha u i)) * fR (2 ^ a) ((rootO a) ^ (0 : ℕ)) := by
        rw [map_neg, map_neg, fR_one, pow_zero, fR_one]; ring
      rw [hneg]
      have h0 := coeffQ_qRat_mul_rootO_pow a ha (-(coeffQ a ha u i)) ⟨0, two_pow_pred_pos a⟩ j
      exact h0.trans (by simp [Fin.ext_iff, hj])
    · rw [hlast, rootO_pow_N a ha]
      have hneg : qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) (-1 : Rc (2 ^ a)) =
          qRat (2 ^ a) (-(coeffQ a ha u i)) * fR (2 ^ a) ((rootO a) ^ (0 : ℕ)) := by
        rw [map_neg, map_neg, fR_one, pow_zero, fR_one]; ring
      rw [hneg]
      have h0 := coeffQ_qRat_mul_rootO_pow a ha (-(coeffQ a ha u i)) ⟨0, two_pow_pred_pos a⟩ j
      exact h0.trans (by simp [Fin.ext_iff, Ne.symm hj])
    · have hlt : i.1 + 1 < 2 ^ (a - 1) := by omega
      have h0 := coeffQ_qRat_mul_rootO_pow a ha (coeffQ a ha u i) ⟨i.1 + 1, hlt⟩ j
      exact h0.trans (by simp [hj])
    · have hlt : i.1 + 1 < 2 ^ (a - 1) := by omega
      have h0 := coeffQ_qRat_mul_rootO_pow a ha (coeffQ a ha u i) ⟨i.1 + 1, hlt⟩ j
      exact h0.trans (by simp [Fin.ext_iff, hj])
  simp_rw [hterm]
  split_ifs with h0
  · rw [Finset.sum_eq_single ⟨2 ^ (a - 1) - 1, Nat.sub_lt (two_pow_pred_pos a) one_pos⟩]
    · have hN := two_pow_pred_pos a
      have h1 : 2 ^ (a - 1) - 1 + 1 = 2 ^ (a - 1) := Nat.sub_add_cancel hN
      simp [h1]
    · intro i _ hi
      have hne : i.1 + 1 ≠ 2 ^ (a - 1) := by
        intro heq
        apply hi
        apply Fin.ext
        dsimp only
        omega
      have hne2 : i.1 + 1 ≠ j.1 := by omega
      simp [hne, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
    · have h2 : j.1 - 1 + 1 = j.1 := by omega
      have h1 : j.1 ≠ 2 ^ (a - 1) := by omega
      simp [h2, h1]
    · intro i _ hi
      have hne2 : i.1 + 1 ≠ j.1 := by
        intro heq
        apply hi
        apply Fin.ext
        dsimp only
        omega
      by_cases hlast : i.1 + 1 = 2 ^ (a - 1)
      · simp [hlast]
      · simp [hlast, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `formO` is `x`-linear in the first argument: `formO M (zeta z) w = x * formO M z w`. -/
theorem formO_zeta_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    formO a M (rootO a • z) w = fR (2 ^ a) (rootO a) * formO a M z w := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_formO, coeffQ_rootO_mul]
  split_ifs with h0
  · rw [coeffQ_formO, h0, pow_zero, one_smul, BQ_rootO_smul_left ha, conjO_root, neg_smul,
      BQ_neg_right]
  · rw [coeffQ_formO]
    have hj : j.1 = (j.1 - 1) + 1 := by omega
    conv_lhs => rw [hj, pow_succ', mul_smul]
    exact BQ_rootO_smul_both M z (((rootO a) ^ (j.1 - 1)) • w)

/-- `formO` is `O`-linear in the first argument: `formO M (r • z) w = r * formO M z w`. -/
theorem formO_smul_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (r : Rc (2 ^ a)) (z w : VQ M) :
    formO a M (r • z) w = fR (2 ^ a) r * formO a M z w := by
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_smul, formO_add_left ha, add_mul, hp, hq]
    | monomial n c =>
      rw [mk_monomial_eq, mul_smul, Int.cast_smul_eq_zsmul, formO_zsmul_left ha]
      rw [fR_mul, mul_assoc]
      congr 1
      clear c
      induction n generalizing z with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_smul, formO_zeta_left ha, ih, fR_mul, mul_assoc]

/-- `formO` is `O_Q`-linear in the first argument. -/
theorem formO_rq_smul_left (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (u : RQ (2 ^ a)) (z w : VQ M) :
    formO a M (u • z) w = u * formO a M z w := by
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    have hu : IsUnit (fR (2 ^ a) s.1) := IsLocalization.map_units (RQ (2 ^ a)) s
    apply hu.mul_left_cancel
    have hms : fR (2 ^ a) s.1 * Localization.mk r s = fR (2 ^ a) r := by
      change algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) s.1 * Localization.mk r s =
        algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) r
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    calc fR (2 ^ a) s.1 * formO a M (Localization.mk r s • z) w
        = formO a M (s.1 • (Localization.mk r s • z)) w := (formO_smul_left ha M s.1 _ w).symm
      _ = formO a M ((fR (2 ^ a) s.1 * Localization.mk r s) • z) w := by
          rw [← algebraMap_smul (RQ (2 ^ a)) s.1, ← mul_smul]; rfl
      _ = formO a M (fR (2 ^ a) r • z) w := by rw [hms]
      _ = formO a M (r • z) w := by rw [Algebra.linearMap_apply, algebraMap_smul]
      _ = fR (2 ^ a) r * formO a M z w := formO_smul_left ha M r z w
      _ = (fR (2 ^ a) s.1 * Localization.mk r s) * formO a M z w := by rw [hms]
      _ = fR (2 ^ a) s.1 * (Localization.mk r s * formO a M z w) := by ring

lemma constCoeffQ_conjQ (ha : 2 ≤ a) (v : RQ (2 ^ a)) :
    constCoeffQ a ha (conjQ a ha v) = constCoeffQ a ha v := by
  have h := constCoeffQ_mul_conjQ a ha (fR (2 ^ a) 1) v
  rw [fR_one, one_mul] at h
  rw [h]
  have h1 : (1 : RQ (2 ^ a)) = fR (2 ^ a) (pbO a ha ⟨0, two_pow_pred_pos a⟩) := by
    rw [pbO_apply, pow_zero, fR_one]
  rw [Finset.sum_eq_single ⟨0, two_pow_pred_pos a⟩]
  · rw [h1, coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp [constCoeffQ]
  · intro j _ hj
    rw [h1, coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj]
    simp
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Hermitian symmetry of `formO`: `formO M w z = conj(formO M z w)`. -/
theorem formO_symm (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    formO a M w z = conjQ a ha (formO a M z w) := by
  apply coeffQ_ext a ha
  intro j
  have h1 : coeffQ a ha (conjQ a ha (formO a M z w)) j =
      constCoeffQ a ha (conjQ a ha (formO a M z w) * conjQ a ha (fR (2 ^ a) (pbO a ha j))) := by
    rw [constCoeffQ_mul_conjQ]
    rw [Finset.sum_eq_single j]
    · rw [coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_same]; simp
    · intro i _ hij
      rw [coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]; simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, ← map_mul, constCoeffQ_conjQ, mul_comm, pbO_apply, ← formO_smul_left ha,
    constCoeffQ_formO, BQ_symm, coeffQ_formO]

/-- `formO` is conjugate-`x`-linear in the second argument:
`formO M z (zeta w) = conj(x) * formO M z w`. -/
theorem formO_zeta_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    formO a M z (rootO a • w) = fR (2 ^ a) (conjO a ha (rootO a)) * formO a M z w := by
  rw [← conjQ_conjQ a ha (formO a M z (rootO a • w)), ← formO_symm ha,
    formO_zeta_left ha, map_mul, conjQ_fR, ← formO_symm ha]

/-- `formO` is conjugate-`O`-linear in the second argument:
`formO M z (r • w) = conj(r) * formO M z w`. -/
theorem formO_smul_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (r : Rc (2 ^ a)) (z w : VQ M) :
    formO a M z (r • w) = fR (2 ^ a) (conjO a ha r) * formO a M z w := by
  rw [← conjQ_conjQ a ha (formO a M z (r • w)), ← formO_symm ha,
    formO_smul_left ha, map_mul, conjQ_fR, ← formO_symm ha]

/-- `formO` is conjugate-`O_Q`-linear in the second argument. -/
theorem formO_rq_smul_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (u : RQ (2 ^ a))
    (z w : VQ M) :
    formO a M z (u • w) = conjQ a ha u * formO a M z w := by
  rw [← conjQ_conjQ a ha (formO a M z (u • w)), ← formO_symm ha,
    formO_rq_smul_left ha, map_mul, ← formO_symm ha]

/-- Relation with the opposite convention `sum_{j < N} BQ M (zeta^j z) w x^j`: it is the
conjugate of `formO M z w`. -/
lemma sum_BQ_left_pow_eq_conjQ_formO (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (z w : VQ M) :
    ∑ j : Fin (2 ^ (a - 1)),
      qRat (2 ^ a) (BQ M (((rootO a) ^ j.1) • z) w) * fR (2 ^ a) ((rootO a) ^ j.1) =
    conjQ a ha (formO a M z w) := by
  rw [← formO_symm ha]
  unfold formO
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BQ_symm]

/-! ### The dual lattice `X*` and integrality of `formO` on `Lambda x X*` -/

/-- The dual lattice `X* = {w in Lambda_Q : B(Lambda, w) <= Z}`, as an `O`-submodule of `Lambda_Q`. -/
def dualLat (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) : Submodule (Rc (2 ^ a)) (VQ M) where
  carrier := {w : VQ M | ∀ x : L.Λ, ∃ n : ℤ, BQ M (locQ M (toR M x)) w = (n : ℚ)}
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂ x
    obtain ⟨n₁, h₁⟩ := hw₁ x
    obtain ⟨n₂, h₂⟩ := hw₂ x
    exact ⟨n₁ + n₂, by rw [BQ_add_right, h₁, h₂, Int.cast_add]⟩
  zero_mem' := by
    intro x
    exact ⟨0, by simp [BQ_zero_right]⟩
  smul_mem' := by
    intro r w hw x
    obtain ⟨n, hn⟩ := hw (ofR M (conjO a ha r • toR M x))
    refine ⟨n, ?_⟩
    rw [toR_ofR] at hn
    rw [← hn]
    have h1 : BQ M (locQ M (toR M x)) (r • w) =
        BQ M (conjO a ha r • locQ M (toR M x)) w := by
      rw [BQ_smul_adjoint ha, conjO_conjO]
    rw [h1, ← map_smul]

lemma mem_dualLat_iff (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (w : VQ M) :
    w ∈ dualLat ha M ↔ ∀ x : L.Λ, ∃ n : ℤ, BQ M (locQ M (toR M x)) w = (n : ℚ) := Iff.rfl

/-- Characterization of the dual lattice via `formO` (using unimodularity of `O` for the
coefficient form): `w ∈ X*` if and only if `formO M (locQ M x) w ∈ O` for all `x ∈ Lambda`. -/
theorem mem_dualLat_iff_formO_mem_range (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (w : VQ M) :
    w ∈ dualLat ha M ↔ ∀ x : RMod M, formO a M (locQ M x) w ∈ LinearMap.range (fR (2 ^ a)) := by
  constructor
  · intro hw x
    rw [mem_range_fR_iff_constCoeff a ha]
    intro r
    have hmul : formO a M (locQ M x) w * fR (2 ^ a) (conjO a ha r) =
        formO a M (locQ M (conjO a ha r • x)) w := by
      rw [mul_comm, ← formO_smul_left ha, map_smul]
    rw [hmul, constCoeffQ_formO ha]
    exact hw (show L.Λ from conjO a ha r • x)
  · intro h x
    obtain ⟨r, hr⟩ := h (toR M x)
    refine ⟨constCoeffO a ha r, ?_⟩
    rw [← constCoeffQ_fR a ha r, hr, constCoeffQ_formO ha]

lemma formO_mem_range_fR (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (x : RMod M)
    {w : VQ M} (hw : w ∈ dualLat ha M) :
    formO a M (locQ M x) w ∈ LinearMap.range (fR (2 ^ a)) :=
  (mem_dualLat_iff_formO_mem_range ha M w).mp hw x

/-- The integral value in `O` of `formO M (locQ M x) w` for `x ∈ Lambda` and `w ∈ X*`. -/
def formOInt (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (x : RMod M) (w : dualLat ha M) :
    Rc (2 ^ a) :=
  (formO_mem_range_fR ha M x w.2).choose

lemma fR_formOInt (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (x : RMod M) (w : dualLat ha M) :
    fR (2 ^ a) (formOInt ha M x w) = formO a M (locQ M x) w.1 :=
  (formO_mem_range_fR ha M x w.2).choose_spec

lemma formOInt_add_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (x : RMod M)
    (w₁ w₂ : dualLat ha M) :
    formOInt ha M x (w₁ + w₂) = formOInt ha M x w₁ + formOInt ha M x w₂ := by
  apply fR_injective (c := 2 ^ a)
  rw [map_add, fR_formOInt, fR_formOInt, fR_formOInt]
  exact formO_add_right ha M (locQ M x) w₁.1 w₂.1

lemma formOInt_zero_right (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k) (x : RMod M) :
    formOInt ha M x 0 = 0 := by
  apply fR_injective (c := 2 ^ a)
  rw [map_zero, fR_formOInt]
  exact formO_zero_right ha M (locQ M x)

end

end U12O
