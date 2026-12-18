import Mathlib
import CycA
import U12L22_Main

/-!
# Power-of-two cyclotomic ring, conjugation, and coefficient duality

For `c = 2^a` (`a >= 2`) and `N = 2^(a-1) = phi(c)`, the ring `O = Z[x]/(x^N + 1) = Rc (2^a)`
carries the conjugation involution `x |-> -x^(N-1) = x^(-1)`, extending to `O_Q = RQ (2^a)` and
`O_q = Rq (2^a) q`. The bilinear form `(u, v) |-> constCoeff (u * conj v)` equals the standard
dot product in the power basis `1, x, ..., x^(N-1)`, so `O` is unimodular for this form.
-/

open Polynomial Finset U12L22

namespace U12O

noncomputable section

instance twoPowNeZero (a : ℕ) : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩

lemma two_pow_pred_pos (a : ℕ) : 0 < 2 ^ (a - 1) := pow_pos two_pos _

/-- For `a >= 2`, `Phi_(2^a)(X) = X^(2^(a-1)) + 1`. -/
lemma cyclotomic_two_pow_eq (a : ℕ) (ha : 2 ≤ a) :
    cyclotomic (2 ^ a) ℤ = X ^ (2 ^ (a - 1)) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  simpa using CycA.cyclotomic_two_pow j

/-- For `a >= 2`, `phi(2^a) = 2^(a-1)`. -/
lemma totient_two_pow_eq (a : ℕ) (ha : 2 ≤ a) :
    Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos j)]
  simp

/-- The distinguished generator `x = AdjoinRoot.root (Phi_(2^a))` of `O = Rc (2^a)`. -/
def rootO (a : ℕ) : Rc (2 ^ a) := AdjoinRoot.root (cyclotomic (2 ^ a) ℤ)

/-- In `O = Z[x]/(x^N + 1)`, `x^N = -1`. -/
lemma rootO_pow_N (a : ℕ) (ha : 2 ≤ a) : (rootO a) ^ (2 ^ (a - 1)) = -1 := by
  have h1 : (X ^ (2 ^ (a - 1)) + 1 : ℤ[X]) = cyclotomic (2 ^ a) ℤ :=
    (cyclotomic_two_pow_eq a ha).symm
  have h0 : AdjoinRoot.mk (cyclotomic (2 ^ a) ℤ) (X ^ (2 ^ (a - 1)) + 1) = 0 := by
    rw [h1]
    exact AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma rootO_mul_neg_pow (a : ℕ) (ha : 2 ≤ a) :
    rootO a * (-(rootO a ^ (2 ^ (a - 1) - 1))) = 1 := by
  have hN : 1 ≤ 2 ^ (a - 1) := two_pow_pred_pos a
  rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hN, rootO_pow_N a ha, neg_neg]

lemma neg_pow_pow_N (a : ℕ) (ha : 2 ≤ a) :
    (-(rootO a ^ (2 ^ (a - 1) - 1))) ^ (2 ^ (a - 1)) = -1 := by
  have h1 : (rootO a) ^ (2 ^ (a - 1)) * (-(rootO a ^ (2 ^ (a - 1) - 1))) ^ (2 ^ (a - 1)) = 1 := by
    rw [← mul_pow, rootO_mul_neg_pow a ha, one_pow]
  rw [rootO_pow_N a ha, neg_one_mul] at h1
  exact neg_eq_iff_eq_neg.mp h1

/-- Complex conjugation on `O = Z[x]/(x^N + 1)`, sending `x` to `x^(-1) = -x^(N-1)`. -/
def conjO (a : ℕ) (ha : 2 ≤ a) : Rc (2 ^ a) →+* Rc (2 ^ a) :=
  AdjoinRoot.lift (AdjoinRoot.of (cyclotomic (2 ^ a) ℤ)) (-(rootO a ^ (2 ^ (a - 1) - 1))) (by
    have hev : (X ^ (2 ^ (a - 1)) + 1 : ℤ[X]).eval₂ (AdjoinRoot.of (cyclotomic (2 ^ a) ℤ))
        (-(rootO a ^ (2 ^ (a - 1) - 1))) = 0 := by
      simp only [eval₂_add, eval₂_X_pow, eval₂_one, neg_pow_pow_N a ha, neg_add_cancel]
    rwa [← cyclotomic_two_pow_eq a ha] at hev)

lemma conjO_root (a : ℕ) (ha : 2 ≤ a) :
    conjO a ha (rootO a) = -(rootO a ^ (2 ^ (a - 1) - 1)) := by
  exact AdjoinRoot.lift_root _

lemma rootO_mul_conjO_root (a : ℕ) (ha : 2 ≤ a) :
    rootO a * conjO a ha (rootO a) = 1 := by
  rw [conjO_root]
  exact rootO_mul_neg_pow a ha

lemma conjO_root_mul_rootO (a : ℕ) (ha : 2 ≤ a) :
    conjO a ha (rootO a) * rootO a = 1 := by
  rw [mul_comm, rootO_mul_conjO_root a ha]

lemma conjO_conjO_root (a : ℕ) (ha : 2 ≤ a) :
    conjO a ha (conjO a ha (rootO a)) = rootO a := by
  have h1 : conjO a ha (rootO a) * conjO a ha (conjO a ha (rootO a)) = 1 := by
    rw [← map_mul, rootO_mul_conjO_root a ha, map_one]
  have h2 : rootO a * (conjO a ha (rootO a) * conjO a ha (conjO a ha (rootO a))) = rootO a * 1 :=
    congrArg (rootO a * ·) h1
  rw [← mul_assoc, rootO_mul_conjO_root a ha, one_mul, mul_one] at h2
  exact h2

lemma mk_monomial_eq (a n : ℕ) (c : ℤ) :
    AdjoinRoot.mk (cyclotomic (2 ^ a) ℤ) (monomial n c) =
      (c : Rc (2 ^ a)) * (rootO a) ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
  have hC : AdjoinRoot.mk (cyclotomic (2 ^ a) ℤ) (C c) = (c : Rc (2 ^ a)) := by
    simp
  rw [hC]
  rfl

/-- Conjugation on `O` is an involution. -/
lemma conjO_conjO (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) :
    conjO a ha (conjO a ha r) = r := by
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | monomial n c =>
      rw [mk_monomial_eq]
      simp only [map_mul, map_intCast, map_pow, conjO_conjO_root a ha]

/-- The power basis `1, x, ..., x^(N-1)` of `O = Rc (2^a)` over `Z`, indexed by `Fin (2^(a-1))`. -/
def pbO (a : ℕ) (ha : 2 ≤ a) : Module.Basis (Fin (2 ^ (a - 1))) ℤ (Rc (2 ^ a)) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic (2 ^ a) ℤ)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, totient_two_pow_eq a ha]))

lemma pbO_apply (a : ℕ) (ha : 2 ≤ a) (j : Fin (2 ^ (a - 1))) :
    pbO a ha j = (rootO a) ^ (j : ℕ) := by
  unfold pbO
  rw [Module.Basis.reindex_apply]
  simp [rootO]

/-- The constant coefficient of an element of `O` in the power basis. -/
def constCoeffO (a : ℕ) (ha : 2 ≤ a) : Rc (2 ^ a) →ₗ[ℤ] ℤ :=
  (pbO a ha).coord ⟨0, two_pow_pred_pos a⟩

lemma constCoeffO_apply (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) :
    constCoeffO a ha r = (pbO a ha).repr r ⟨0, two_pow_pred_pos a⟩ := rfl

lemma constCoeffO_pow (a : ℕ) (ha : 2 ≤ a) (j : Fin (2 ^ (a - 1))) :
    constCoeffO a ha ((rootO a) ^ (j : ℕ)) = if (j : ℕ) = 0 then 1 else 0 := by
  rw [← pbO_apply a ha j, constCoeffO_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hj : (j : ℕ) = 0
  · have hjeq : j = ⟨0, two_pow_pred_pos a⟩ := Fin.ext hj
    simp [hjeq]
  · simp [Fin.ext_iff, hj]

lemma rootO_pow_mul_conjO_pow (a : ℕ) (ha : 2 ≤ a) (i j : Fin (2 ^ (a - 1))) :
    constCoeffO a ha ((rootO a) ^ (i : ℕ) * conjO a ha ((rootO a) ^ (j : ℕ))) =
      if i = j then 1 else 0 := by
  have hinv : ∀ m : ℕ, (rootO a) ^ m * conjO a ha ((rootO a) ^ m) = 1 := by
    intro m
    rw [map_pow, ← mul_pow, rootO_mul_conjO_root a ha, one_pow]
  by_cases hij : i = j
  · subst hij
    rw [hinv i.1]
    have h0 := constCoeffO_pow a ha ⟨0, two_pow_pred_pos a⟩
    simpa using h0
  · have hite : (if i = j then (1 : ℤ) else 0) = 0 := by simp [hij]
    rw [hite]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · -- i < j: x^i * conj(x^j) = -x^(N + i - j) with 1 <= N + i - j < N
      set k : ℕ := 2 ^ (a - 1) + i.1 - j.1
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 2 ^ (a - 1) := by omega
      have heq : (rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1) = -((rootO a) ^ k) := by
        have hmul : (rootO a) ^ j.1 * ((rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1)) =
            (rootO a) ^ j.1 * (-((rootO a) ^ k)) := by
          calc (rootO a) ^ j.1 * ((rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1))
              = (rootO a) ^ i.1 * ((rootO a) ^ j.1 * conjO a ha ((rootO a) ^ j.1)) := by ring
            _ = (rootO a) ^ i.1 := by rw [hinv j.1, mul_one]
            _ = -(-((rootO a) ^ i.1)) := by ring
            _ = -((rootO a) ^ (2 ^ (a - 1)) * (rootO a) ^ i.1) := by rw [rootO_pow_N a ha]; ring
            _ = -((rootO a) ^ (2 ^ (a - 1) + i.1)) := by rw [pow_add]
            _ = -((rootO a) ^ (j.1 + k)) := by congr 2; omega
            _ = (rootO a) ^ j.1 * (-((rootO a) ^ k)) := by rw [pow_add]; ring
        have hmul2 := congrArg (conjO a ha ((rootO a) ^ j.1) * ·) hmul
        simp only [← mul_assoc] at hmul2
        have hinv' : conjO a ha ((rootO a) ^ j.1) * (rootO a) ^ j.1 = 1 := by
          rw [mul_comm]; exact hinv j.1
        rw [hinv', one_mul, one_mul] at hmul2
        exact hmul2
      rw [heq, map_neg]
      have hc := constCoeffO_pow a ha ⟨k, hk_lt⟩
      simp [hk_pos.ne'] at hc
      simp [hc]
    · -- j < i: x^i * conj(x^j) = x^(i - j) with 1 <= i - j < N
      set k : ℕ := i.1 - j.1
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 2 ^ (a - 1) := by omega
      have heq : (rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1) = (rootO a) ^ k := by
        calc (rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1)
            = (rootO a) ^ (k + j.1) * conjO a ha ((rootO a) ^ j.1) := by congr 2; omega
          _ = (rootO a) ^ k * ((rootO a) ^ j.1 * conjO a ha ((rootO a) ^ j.1)) := by
              rw [pow_add, mul_assoc]
          _ = (rootO a) ^ k := by rw [hinv j.1, mul_one]
      rw [heq]
      have hc := constCoeffO_pow a ha ⟨k, hk_lt⟩
      simp [hk_pos.ne'] at hc
      exact hc

/-- Unimodularity identity on `O`: the constant coefficient of `u * conj(v)` is the standard
dot product of the power-basis coordinate vectors of `u` and `v`. -/
theorem constCoeffO_mul_conjO (a : ℕ) (ha : 2 ≤ a) (u v : Rc (2 ^ a)) :
    constCoeffO a ha (u * conjO a ha v) =
      ∑ j : Fin (2 ^ (a - 1)), (pbO a ha).repr u j * (pbO a ha).repr v j := by
  have hu : u = ∑ i : Fin (2 ^ (a - 1)), (pbO a ha).repr u i • pbO a ha i :=
    ((pbO a ha).sum_repr u).symm
  have hv : v = ∑ j : Fin (2 ^ (a - 1)), (pbO a ha).repr v j • pbO a ha j :=
    ((pbO a ha).sum_repr v).symm
  conv_lhs => rw [hu, hv]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · simp only [zsmul_eq_mul, map_mul, map_intCast, pbO_apply]
    have hmul : ((pbO a ha).repr u i : Rc (2 ^ a)) * (rootO a) ^ i.1 *
        (((pbO a ha).repr v i : Rc (2 ^ a)) * conjO a ha ((rootO a) ^ i.1)) =
        (((pbO a ha).repr u i * (pbO a ha).repr v i : ℤ) •
          ((rootO a) ^ i.1 * conjO a ha ((rootO a) ^ i.1))) := by
      simp only [zsmul_eq_mul, Int.cast_mul]; ring
    rw [hmul, map_zsmul, rootO_pow_mul_conjO_pow a ha i i]
    simp
  · intro j _ hji
    simp only [zsmul_eq_mul, map_mul, map_intCast, pbO_apply]
    have hmul : ((pbO a ha).repr u i : Rc (2 ^ a)) * (rootO a) ^ i.1 *
        (((pbO a ha).repr v j : Rc (2 ^ a)) * conjO a ha ((rootO a) ^ j.1)) =
        (((pbO a ha).repr u i * (pbO a ha).repr v j : ℤ) •
          ((rootO a) ^ i.1 * conjO a ha ((rootO a) ^ j.1))) := by
      simp only [zsmul_eq_mul, Int.cast_mul]; ring
    rw [hmul, map_zsmul, rootO_pow_mul_conjO_pow a ha i j]
    simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Localization `O_Q = RQ (2^a)`, rational embedding, coordinates, and conjugation -/

/-- The nonzero integer represented by an element of `Sq c`. -/
def intOfSq {c : ℕ} [NeZero c] (s : Sq c) : ℤ :=
  (Submonoid.mem_map.mp s.2).choose

lemma intOfSq_ne_zero {c : ℕ} [NeZero c] (s : Sq c) : intOfSq s ≠ 0 :=
  nonZeroDivisors.ne_zero (Submonoid.mem_map.mp s.2).choose_spec.1

lemma intOfSq_spec {c : ℕ} [NeZero c] (s : Sq c) : ((intOfSq s : ℤ) : Rc c) = s.1 :=
  (Submonoid.mem_map.mp s.2).choose_spec.2

lemma intOfSq_one {c : ℕ} [NeZero c] : intOfSq (1 : Sq c) = 1 := by
  apply FaithfulSMul.algebraMap_injective ℤ (Rc c)
  simpa using intOfSq_spec (1 : Sq c)

lemma intOfSq_mul {c : ℕ} [NeZero c] (s t : Sq c) :
    intOfSq (s * t) = intOfSq s * intOfSq t := by
  apply FaithfulSMul.algebraMap_injective ℤ (Rc c)
  have h1 := intOfSq_spec (s * t)
  have h2 := intOfSq_spec s
  have h3 := intOfSq_spec t
  change ((intOfSq (s * t) : ℤ) : Rc c) = ((intOfSq s * intOfSq t : ℤ) : Rc c)
  rw [h1, Int.cast_mul, h2, h3]
  rfl

lemma intOfSq_cast_ne_zero {c : ℕ} [NeZero c] (s : Sq c) : (intOfSq s : ℚ) ≠ 0 := by
  exact_mod_cast intOfSq_ne_zero s

lemma smul_Sq_eq_zsmul {c : ℕ} [NeZero c] {M : Type*} [AddCommGroup M] [Module (Rc c) M]
    (s : Sq c) (x : M) : s.1 • x = intOfSq s • x := by
  rw [← intOfSq_spec s, ← Int.cast_smul_eq_zsmul (Rc c)]

lemma fR_one {c : ℕ} [NeZero c] : fR c 1 = 1 :=
  map_one (algebraMap (Rc c) (RQ c))

lemma fR_mul {c : ℕ} [NeZero c] (r s : Rc c) : fR c (r * s) = fR c r * fR c s :=
  map_mul (algebraMap (Rc c) (RQ c)) r s

lemma fR_pow {c : ℕ} [NeZero c] (r : Rc c) (n : ℕ) : fR c (r ^ n) = fR c r ^ n :=
  map_pow (algebraMap (Rc c) (RQ c)) r n

/-- Ring homomorphism `Q -> RQ c`. -/
def qRat (c : ℕ) [NeZero c] : ℚ →+* RQ c :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := algebraMap ℤ (RQ c)) fun d => by
    have hd : algebraMap ℤ (Rc c) d.1 ∈ Sq c := Submonoid.mem_map.mpr ⟨d.1, d.2, rfl⟩
    have h := IsLocalization.map_units (RQ c) ⟨algebraMap ℤ (Rc c) d.1, hd⟩
    rwa [← IsScalarTower.algebraMap_apply ℤ (Rc c) (RQ c)] at h

lemma qRat_intCast (c : ℕ) [NeZero c] (n : ℤ) :
    qRat c (n : ℚ) = fR c (n : Rc c) := by
  simp [qRat, fR]

lemma qRat_div_intOfSq (c : ℕ) [NeZero c] (n : ℤ) (s : Sq c) :
    qRat c ((n : ℚ) / (intOfSq s : ℚ)) = Localization.mk (n : Rc c) s := by
  have hu : IsUnit (fR c s.1) := IsLocalization.map_units (RQ c) s
  apply hu.mul_right_cancel
  have hL : qRat c ((n : ℚ) / (intOfSq s : ℚ)) * fR c s.1 = fR c (n : Rc c) := by
    rw [← intOfSq_spec s, ← qRat_intCast c (intOfSq s), ← map_mul,
      div_mul_cancel₀ _ (intOfSq_cast_ne_zero s), qRat_intCast]
  have hR : Localization.mk (n : Rc c) s * fR c s.1 = fR c (n : Rc c) := by
    change Localization.mk (n : Rc c) s * algebraMap (Rc c) (RQ c) s.1 =
      algebraMap (Rc c) (RQ c) (n : Rc c)
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [mul_comm]
  rw [hL, hR]

lemma conjO_le_comap (a : ℕ) (ha : 2 ≤ a) :
    Sq (2 ^ a) ≤ (Sq (2 ^ a)).comap (conjO a ha) := by
  intro x hx
  change conjO a ha x ∈ Sq (2 ^ a)
  have hx' : x = ((intOfSq ⟨x, hx⟩ : ℤ) : Rc (2 ^ a)) := (intOfSq_spec ⟨x, hx⟩).symm
  rw [hx', map_intCast, ← hx']
  exact hx

/-- Complex conjugation extended to `O_Q = RQ (2^a)`. -/
def conjQ (a : ℕ) (ha : 2 ≤ a) : RQ (2 ^ a) →+* RQ (2 ^ a) :=
  IsLocalization.map (RQ (2 ^ a)) (conjO a ha) (conjO_le_comap a ha)

lemma conjQ_fR (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) :
    conjQ a ha (fR (2 ^ a) r) = fR (2 ^ a) (conjO a ha r) :=
  IsLocalization.map_eq (S := RQ (2 ^ a)) (Q := RQ (2 ^ a)) (g := conjO a ha)
    (conjO_le_comap a ha) r

lemma conjQ_mk (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) (s : Sq (2 ^ a)) :
    conjQ a ha (Localization.mk r s) = Localization.mk (conjO a ha r) s := by
  have hu : IsUnit (fR (2 ^ a) s.1) := IsLocalization.map_units (RQ (2 ^ a)) s
  apply hu.mul_right_cancel
  have hs : conjQ a ha (fR (2 ^ a) s.1) = fR (2 ^ a) s.1 := by
    rw [conjQ_fR, ← intOfSq_spec s, map_intCast]
  have hmul : ∀ t : Rc (2 ^ a), Localization.mk t s * fR (2 ^ a) s.1 = fR (2 ^ a) t := fun t => by
    change Localization.mk t s * algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) s.1 =
      algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) t
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  calc conjQ a ha (Localization.mk r s) * fR (2 ^ a) s.1
      = conjQ a ha (Localization.mk r s) * conjQ a ha (fR (2 ^ a) s.1) := by rw [hs]
    _ = conjQ a ha (Localization.mk r s * fR (2 ^ a) s.1) := (map_mul _ _ _).symm
    _ = conjQ a ha (fR (2 ^ a) r) := by rw [hmul]
    _ = fR (2 ^ a) (conjO a ha r) := conjQ_fR a ha r
    _ = Localization.mk (conjO a ha r) s * fR (2 ^ a) s.1 := (hmul _).symm

lemma conjQ_conjQ (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) :
    conjQ a ha (conjQ a ha u) = u := by
  have hcomp : (conjQ a ha).comp (conjQ a ha) = RingHom.id (RQ (2 ^ a)) := by
    apply IsLocalization.ringHom_ext (Sq (2 ^ a))
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change conjQ a ha (conjQ a ha (fR (2 ^ a) r)) = fR (2 ^ a) r
    rw [conjQ_fR, conjQ_fR, conjO_conjO]
  exact RingHom.congr_fun hcomp u

lemma conjQ_qRat (a : ℕ) (ha : 2 ≤ a) (q : ℚ) :
    conjQ a ha (qRat (2 ^ a) q) = qRat (2 ^ a) q := by
  have hcomp : (conjQ a ha).comp (qRat (2 ^ a)) = qRat (2 ^ a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
    apply RingHom.ext
    intro n
    simp only [RingHom.comp_apply]
    change conjQ a ha (qRat (2 ^ a) (n : ℚ)) = qRat (2 ^ a) (n : ℚ)
    rw [qRat_intCast, conjQ_fR, map_intCast]
  exact RingHom.congr_fun hcomp q

/-- Complex conjugation induced on `O_q = Rq (2^a) q`. -/
def conjRq (a : ℕ) (ha : 2 ≤ a) (q : ℕ) : Rq (2 ^ a) q →+* Rq (2 ^ a) q :=
  Ideal.Quotient.lift (qIdeal (2 ^ a) q) ((Ideal.Quotient.mk (qIdeal (2 ^ a) q)).comp (conjO a ha))
    (by
      intro r hr
      rw [qIdeal_mem_iff] at hr
      obtain ⟨y, rfl⟩ := hr
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, qIdeal_mem_iff]
      exact ⟨conjO a ha y, (map_zsmul (conjO a ha) (q : ℤ) y).symm⟩)

lemma conjRq_mk (a : ℕ) (ha : 2 ≤ a) (q : ℕ) (r : Rc (2 ^ a)) :
    conjRq a ha q (Ideal.Quotient.mk (qIdeal (2 ^ a) q) r) =
      Ideal.Quotient.mk (qIdeal (2 ^ a) q) (conjO a ha r) := rfl

lemma conjRq_conjRq (a : ℕ) (ha : 2 ≤ a) (q : ℕ) (u : Rq (2 ^ a) q) :
    conjRq a ha q (conjRq a ha q u) = u := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [conjRq_mk, conjRq_mk, conjO_conjO]

/-- Rational power-basis coordinates on `O_Q = RQ (2^a)`. -/
def coeffQ (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) (j : Fin (2 ^ (a - 1))) : ℚ :=
  Localization.liftOn u (fun r s => ((pbO a ha).repr r j : ℚ) / (intOfSq s : ℚ)) (by
    intro r₁ r₂ s₁ s₂ hr
    rw [Localization.r_iff_exists] at hr
    obtain ⟨t, ht⟩ := hr
    have hmul : (intOfSq t * intOfSq s₂) • r₁ = (intOfSq t * intOfSq s₁) • r₂ := by
      simp only [zsmul_eq_mul, Int.cast_mul, intOfSq_spec]
      simpa [mul_assoc] using ht
    have hrepr := congrArg (fun x => (pbO a ha).repr x j) hmul
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
    have hq : ((intOfSq t : ℚ) * (intOfSq s₂ : ℚ)) * ((pbO a ha).repr r₁ j : ℚ) =
        ((intOfSq t : ℚ) * (intOfSq s₁ : ℚ)) * ((pbO a ha).repr r₂ j : ℚ) := by
      exact_mod_cast hrepr
    have ht0 : (intOfSq t : ℚ) ≠ 0 := intOfSq_cast_ne_zero t
    have hs1 : (intOfSq s₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₁
    have hs2 : (intOfSq s₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₂
    rw [div_eq_div_iff hs1 hs2]
    have hq' : (intOfSq t : ℚ) * (((pbO a ha).repr r₁ j : ℚ) * (intOfSq s₂ : ℚ)) =
        (intOfSq t : ℚ) * (((pbO a ha).repr r₂ j : ℚ) * (intOfSq s₁ : ℚ)) := by
      linear_combination hq
    exact mul_left_cancel₀ ht0 hq')

lemma coeffQ_mk (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) (s : Sq (2 ^ a)) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (Localization.mk r s) j = ((pbO a ha).repr r j : ℚ) / (intOfSq s : ℚ) := rfl

lemma coeffQ_fR (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (fR (2 ^ a) r) j = ((pbO a ha).repr r j : ℚ) := by
  change coeffQ a ha (algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) r) j = _
  rw [← Localization.mk_one_eq_algebraMap, coeffQ_mk, intOfSq_one]
  simp

lemma coeffQ_zero (a : ℕ) (ha : 2 ≤ a) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha 0 j = 0 := by
  have h : (0 : RQ (2 ^ a)) = fR (2 ^ a) 0 := by simp
  rw [h, coeffQ_fR]
  simp

lemma coeffQ_add (a : ℕ) (ha : 2 ≤ a) (u v : RQ (2 ^ a)) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (u + v) j = coeffQ a ha u j + coeffQ a ha v j := by
  induction u using Localization.induction_on with
  | H p =>
    induction v using Localization.induction_on with
    | H q =>
      rcases p with ⟨r₁, s₁⟩
      rcases q with ⟨r₂, s₂⟩
      rw [Localization.add_mk, coeffQ_mk, coeffQ_mk, coeffQ_mk]
      have h1 : (s₁ : Rc (2 ^ a)) * r₂ + (s₂ : Rc (2 ^ a)) * r₁ =
          intOfSq s₁ • r₂ + intOfSq s₂ • r₁ := by
        simp only [zsmul_eq_mul, intOfSq_spec]
      rw [h1, map_add, map_zsmul, map_zsmul, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, intOfSq_mul]
      have hs1 : (intOfSq s₁ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₁
      have hs2 : (intOfSq s₂ : ℚ) ≠ 0 := intOfSq_cast_ne_zero s₂
      push_cast
      field_simp [hs1, hs2]
      ring

lemma coeffQ_sum {ι : Type*} (a : ℕ) (ha : 2 ≤ a) (s : Finset ι) (f : ι → RQ (2 ^ a))
    (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (∑ i ∈ s, f i) j = ∑ i ∈ s, coeffQ a ha (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffQ_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coeffQ_add, ih]

lemma coeffQ_qRat_mul (a : ℕ) (ha : 2 ≤ a) (q : ℚ) (u : RQ (2 ^ a)) (j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (qRat (2 ^ a) q * u) j = q * coeffQ a ha u j := by
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℕ) ≠ 0 := q.den_nz
  let sd : Sq (2 ^ a) := ⟨(q.den : Rc (2 ^ a)), natCast_mem_Sq q.den hden0⟩
  have hsd : intOfSq sd = (q.den : ℤ) := by
    apply FaithfulSMul.algebraMap_injective ℤ (Rc (2 ^ a))
    simpa [sd] using intOfSq_spec sd
  have hqrat : qRat (2 ^ a) q = Localization.mk (q.num : Rc (2 ^ a)) sd := by
    conv_lhs => rw [hq, ← Int.cast_natCast q.den, ← hsd]
    exact qRat_div_intOfSq (2 ^ a) q.num sd
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    rw [hqrat, Localization.mk_mul, coeffQ_mk, coeffQ_mk, intOfSq_mul, hsd]
    have hmul : (q.num : Rc (2 ^ a)) * r = q.num • r := by rw [zsmul_eq_mul]
    rw [hmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [hq]
    push_cast
    exact (div_mul_div_comm _ _ _ _).symm

lemma coeffQ_ext (a : ℕ) (ha : 2 ≤ a) {u v : RQ (2 ^ a)}
    (h : ∀ j, coeffQ a ha u j = coeffQ a ha v j) : u = v := by
  induction u using Localization.induction_on with
  | H p =>
    induction v using Localization.induction_on with
    | H q =>
      rcases p with ⟨r₁, s₁⟩
      rcases q with ⟨r₂, s₂⟩
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul]
      have heq : intOfSq s₂ • r₁ = intOfSq s₁ • r₂ := by
        apply (pbO a ha).ext_elem
        intro j
        have hj := h j
        rw [coeffQ_mk, coeffQ_mk, div_eq_div_iff (intOfSq_cast_ne_zero s₁)
          (intOfSq_cast_ne_zero s₂)] at hj
        have hrepr : intOfSq s₂ * (pbO a ha).repr r₁ j = intOfSq s₁ * (pbO a ha).repr r₂ j := by
          exact_mod_cast (by linear_combination hj : (intOfSq s₂ : ℚ) * ((pbO a ha).repr r₁ j : ℚ) =
            (intOfSq s₁ : ℚ) * ((pbO a ha).repr r₂ j : ℚ))
        rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Finsupp.coe_smul,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact hrepr
      simpa only [zsmul_eq_mul, intOfSq_spec] using heq

lemma coeffQ_qRat_mul_rootO_pow (a : ℕ) (ha : 2 ≤ a) (q : ℚ) (i j : Fin (2 ^ (a - 1))) :
    coeffQ a ha (qRat (2 ^ a) q * fR (2 ^ a) ((rootO a) ^ i.1)) j = if i = j then q else 0 := by
  rw [coeffQ_qRat_mul, coeffQ_fR, ← pbO_apply a ha i, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Every element of `O_Q` equals the sum of its power-basis coordinates times powers of `x`. -/
lemma sum_coeffQ_eq (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) :
    ∑ i : Fin (2 ^ (a - 1)), qRat (2 ^ a) (coeffQ a ha u i) * fR (2 ^ a) ((rootO a) ^ i.1) = u := by
  apply coeffQ_ext a ha
  intro j
  rw [coeffQ_sum]
  simp only [coeffQ_qRat_mul_rootO_pow]
  simp

/-- Constant coefficient on `O_Q = RQ (2^a)`. -/
def constCoeffQ (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) : ℚ :=
  coeffQ a ha u ⟨0, two_pow_pred_pos a⟩

lemma constCoeffQ_fR (a : ℕ) (ha : 2 ≤ a) (r : Rc (2 ^ a)) :
    constCoeffQ a ha (fR (2 ^ a) r) = (constCoeffO a ha r : ℚ) :=
  coeffQ_fR a ha r ⟨0, two_pow_pred_pos a⟩

/-- Unimodularity identity on `O_Q`: the constant coefficient of `u * conj(v)` equals the
standard dot product of the rational power-basis coordinates of `u` and `v`. -/
theorem constCoeffQ_mul_conjQ (a : ℕ) (ha : 2 ≤ a) (u v : RQ (2 ^ a)) :
    constCoeffQ a ha (u * conjQ a ha v) =
      ∑ j : Fin (2 ^ (a - 1)), coeffQ a ha u j * coeffQ a ha v j := by
  induction u using Localization.induction_on with
  | H p =>
    induction v using Localization.induction_on with
    | H q =>
      rcases p with ⟨r₁, s₁⟩
      rcases q with ⟨r₂, s₂⟩
      rw [conjQ_mk, Localization.mk_mul]
      simp only [constCoeffQ, coeffQ_mk, intOfSq_mul]
      have hcc := constCoeffO_mul_conjO a ha r₁ r₂
      simp only [constCoeffO_apply] at hcc
      rw [hcc]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (div_mul_div_comm _ _ _ _).symm

/-- An element of `O_Q` lies in `O` if and only if all its power-basis coordinates are integers. -/
theorem mem_range_fR_iff (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) :
    u ∈ LinearMap.range (fR (2 ^ a)) ↔ ∀ j : Fin (2 ^ (a - 1)), ∃ n : ℤ, coeffQ a ha u j = (n : ℚ) := by
  constructor
  · rintro ⟨r, rfl⟩ j
    exact ⟨(pbO a ha).repr r j, coeffQ_fR a ha r j⟩
  · intro h
    choose n hn using h
    refine ⟨∑ i : Fin (2 ^ (a - 1)), n i • pbO a ha i, ?_⟩
    apply coeffQ_ext a ha
    intro j
    rw [coeffQ_fR, map_sum]
    simp only [Finsupp.finsetSum_apply, map_zsmul, Module.Basis.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (hn j).symm

/-- Unimodularity of `O` for the coefficient form: `u ∈ O` if and only if
`constCoeff(u * conj(r)) ∈ Z` for every `r ∈ O`. -/
theorem mem_range_fR_iff_constCoeff (a : ℕ) (ha : 2 ≤ a) (u : RQ (2 ^ a)) :
    u ∈ LinearMap.range (fR (2 ^ a)) ↔
      ∀ r : Rc (2 ^ a), ∃ n : ℤ, constCoeffQ a ha (u * fR (2 ^ a) (conjO a ha r)) = (n : ℚ) := by
  constructor
  · rintro ⟨u₀, rfl⟩ r
    refine ⟨constCoeffO a ha (u₀ * conjO a ha r), ?_⟩
    change constCoeffQ a ha (algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) u₀ *
      algebraMap (Rc (2 ^ a)) (RQ (2 ^ a)) (conjO a ha r)) = _
    rw [← map_mul]
    exact constCoeffQ_fR a ha (u₀ * conjO a ha r)
  · intro h
    rw [mem_range_fR_iff a ha]
    intro j
    obtain ⟨n, hn⟩ := h (pbO a ha j)
    refine ⟨n, ?_⟩
    rw [← conjQ_fR, constCoeffQ_mul_conjQ] at hn
    have hsum : ∑ i : Fin (2 ^ (a - 1)), coeffQ a ha u i * coeffQ a ha (fR (2 ^ a) (pbO a ha j)) i =
        coeffQ a ha u j := by
      rw [Finset.sum_eq_single j]
      · rw [coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_same]; simp
      · intro i _ hij
        rw [coeffQ_fR, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rwa [hsum] at hn

end

end U12O
