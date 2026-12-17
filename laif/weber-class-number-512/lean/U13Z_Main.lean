import U13R5_Final

/-!
# Units of ℤ[x]/(x^256 + 1)

The torsion order of ℚ(ζ₅₁₂) is 512. The real cyclotomic units together with
ζ generate the same subgroup as ζ and the odd geometric sums. Its index is
the class number of the real subfield.

The primitive operations in the cost model are ring addition, multiplication,
negation, unit inversion, integer division with remainder and equality testing.
-/

open NumberField

namespace Weber512

/-- [4, Corollary 4.13]. Each integral unit is a root of unity times a real unit. -/
def UnitsTorsionTimesReal : Prop :=
  ∀ u : (𝓞 CycField)ˣ, ∃ w : CycFieldˣ, IsOfFinOrder (w : CycField) ∧
    ∃ v ∈ realUnits, unitsToField u = w * v

/-- The roots of unity of ℚ(ζ₅₁₂) are precisely the powers with exponents below 512. -/
lemma rootOfUnity_iff_zeta_pow (w : CycField) :
    IsOfFinOrder w ↔ ∃ k : ℕ, k < 512 ∧ w = zetaRoot ^ k := by
  constructor
  · intro hw
    letI : NeZero (orderOf w) := ⟨hw.orderOf_pos.ne'⟩
    have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
      (IsPrimitiveRoot.orderOf w)
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 512) (K := CycField),
      if_pos (show Even (512 : ℕ) from ⟨256, by norm_num⟩)] at hd
    obtain ⟨k, hk, he⟩ := zetaRoot_prim.eq_pow_of_pow_eq_one
      (orderOf_dvd_iff_pow_eq_one.mp hd)
    exact ⟨k, hk, he.symm⟩
  · rintro ⟨k, -, rfl⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨512, by norm_num, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, zeta_pow_512, one_pow]

lemma unitsRootTimesReal_of_torsion (hu : UnitsTorsionTimesReal) : UnitsRootTimesReal := by
  intro u
  obtain ⟨w, hw, v, hv, he⟩ := hu u
  obtain ⟨k, -, hk⟩ := (rootOfUnity_iff_zeta_pow w).mp hw
  have hwk : w = zetaUnit ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, zetaUnit_val]
    exact hk
  exact ⟨k, v, hv, by rw [he, hwk]⟩

/-- The factor ζ^((1-a)/2) and the sign ζ^256 belong to the cyclic subgroup. -/
lemma cyclotomicUnits_eq_sup :
    cyclotomicUnits = Subgroup.zpowers zetaUnit ⊔ realCyclotomicUnits := by
  exact le_antisymm cyclotomicUnits_le_sup
    (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inl rfl)))
      realCyclotomicUnits_le)

/-- The class of x is a primitive root of order 512. -/
lemma quotRoot_primitive : IsPrimitiveRoot (AdjoinRoot.root g256) 512 := by
  apply (IsPrimitiveRoot.map_iff_of_injective intEquiv.injective).mp
  rw [intEquiv_root]
  exact zetaRoot_prim.toInteger_isPrimitiveRoot

/-- The geometric sum is the unique quotient of 1-x^a by 1-x. -/
lemma quotSum_iff (a : ℕ) (s : Rq) :
    (1 - AdjoinRoot.root g256) * s = 1 - AdjoinRoot.root g256 ^ a ↔
      s = ∑ i ∈ Finset.range a, AdjoinRoot.root g256 ^ i := by
  letI : IsDomain Rq := intEquiv.injective.isDomain intEquiv
  have h : 1 - AdjoinRoot.root g256 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (quotRoot_primitive.ne_one (by norm_num)))
  constructor
  · intro hs
    apply mul_left_cancel₀ h
    rw [hs, mul_neg_geom_sum]
  · rintro rfl
    exact mul_neg_geom_sum _ _

/-- For odd a the inverse sum has ratio x^a and length b with ab ≡ 1 modulo 512. -/
lemma quotSum_inverse (a : ℕ) (ha : Odd a) :
    ∃ b : ℕ, a * b % 512 = 1 ∧
      (∑ i ∈ Finset.range a, AdjoinRoot.root g256 ^ i) *
        (∑ j ∈ Finset.range b, (AdjoinRoot.root g256 ^ a) ^ j) = 1 := by
  have hc : Nat.Coprime a 2 := Nat.coprime_comm.mp
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ha.not_two_dvd_nat)
  have hc' : Nat.Coprime a 512 := by simpa using Nat.Coprime.pow_right 9 hc
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc' (by norm_num)
  refine ⟨b, hb, ?_⟩
  have hp : (AdjoinRoot.root g256 ^ a) ^ b = AdjoinRoot.root g256 := by
    rw [← pow_mul, ← pow_mod_orderOf, ← quotRoot_primitive.eq_orderOf, hb, pow_one]
  letI : IsDomain Rq := intEquiv.injective.isDomain intEquiv
  have h : 1 - AdjoinRoot.root g256 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (quotRoot_primitive.ne_one (by norm_num)))
  apply mul_left_cancel₀ h
  rw [← mul_assoc, mul_neg_geom_sum, mul_neg_geom_sum, hp, mul_one]

lemma quotSum_isUnit (a : ℕ) (ha : Odd a) :
    IsUnit (∑ i ∈ Finset.range a, AdjoinRoot.root g256 ^ i) := by
  obtain ⟨b, -, hb⟩ := quotSum_inverse a ha
  exact isUnit_iff_exists_inv.mpr ⟨_, hb⟩

/-- The factorization E = W E⁺ in the field unit group. -/
lemma zeta_sup_realUnits (hu : UnitsTorsionTimesReal) :
    Subgroup.zpowers zetaUnit ⊔ realUnits = MonoidHom.range unitsToField := by
  apply le_antisymm
  · exact sup_le (Subgroup.zpowers_le.mpr
      (cyclotomicUnits_le_range (Subgroup.subset_closure (Or.inl rfl)))) inf_le_left
  · rintro _ ⟨u, rfl⟩
    obtain ⟨k, v, hv, he⟩ := unitsRootTimesReal_of_torsion hu u
    rw [he]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.npow_mem_zpowers _ _))
      (Subgroup.mem_sup_right hv)

/-- If E = W R and C has index h in R, then h = 1 gives E = W C. -/
lemma generation_of_real_index {A : Type*} [CommGroup A] {E W R C : Subgroup A} {h : ℕ}
    (hprod : W ⊔ R = E) (hi : C ≤ R ∧ C.relIndex R = h) (hh : h = 1) :
    W ⊔ C = E := by
  have he : C = R := le_antisymm hi.1 (Subgroup.relIndex_eq_one.mp (hi.2.trans hh))
  rw [he, hprod]

/-- Class number one for the real subfield implies generation by x and the odd sums. -/
lemma quotGens_of_classNumber_one (hh : classNumber realSubfield = 1)
    (hu : UnitsTorsionTimesReal) (hi : CyclotomicUnitIndex) :
    Subgroup.closure quotGens = ⊤ := by
  apply Subgroup.map_injective psi_injective
  rw [map_psi_closure_quotGens, ← MonoidHom.range_eq_map, range_psi, cyclotomicUnits_eq_sup]
  exact generation_of_real_index (zeta_sup_realUnits hu) hi hh

/-- The units of ℤ[x]/(x^256 + 1) are generated by x and (1-x^a)/(1-x)
for every positive odd a. The subgroup index equals the real class number
by [4, Lemma 8.1 and Theorem 8.2] and the unit factorization [4, Corollary 4.13]. -/
theorem row5_generation
    (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hCFT : HilbertClassFieldExists realSubfield) (hCN : ConditionalClassNumbers)
    (hu : UnitsTorsionTimesReal) (hi : CyclotomicUnitIndex) :
    IsUnit (AdjoinRoot.root g256) ∧
    (∀ a : ℕ, Odd a → IsUnit (∑ i ∈ Finset.range a, AdjoinRoot.root g256 ^ i)) ∧
    (Subgroup.closure quotGens).index = classNumber realSubfield ∧
    Subgroup.closure quotGens = ⊤ :=
  ⟨quotRoot_primitive.isUnit (by norm_num), quotSum_isUnit,
    index_quotGens (unitsRootTimesReal_of_torsion hu) hi,
    quotGens_of_classNumber_one (weber_class_number_512 hERH hFE hCFT hCN).1 hu hi⟩

/-- At conductor two the integer units are generated by -1 and the real class
number is one. In the product of two sign groups the first factor has index two
and fails to generate the product. At conductor 512 the even sum of length
512 vanishes. -/
lemma row5_generation_nonvacuous :
    (let W := Subgroup.zpowers (-1 : ℤˣ)
     let R : Subgroup ℤˣ := ⊤
     W ⊔ R = ⊤ ∧ (W ≤ R ∧ W.relIndex R = classNumber ℚ) ∧
       classNumber ℚ = 1 ∧ W ⊔ W = ⊤) ∧
    (let W := (⊤ : Subgroup ℤˣ).prod (⊥ : Subgroup ℤˣ)
     let R : Subgroup (ℤˣ × ℤˣ) := ⊤
     W ⊔ R = ⊤ ∧ (W ≤ R ∧ W.relIndex R = 2) ∧ (2 : ℕ) ≠ 1 ∧ W ⊔ W ≠ ⊤) ∧
    ¬ IsUnit (∑ i ∈ Finset.range 512, AdjoinRoot.root g256 ^ i) := by
  refine ⟨?_, ?_, ?_⟩
  · have hw : Subgroup.zpowers (-1 : ℤˣ) = ⊤ := by
      apply top_unique
      intro u _
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    simp [hw, classNumber_rat]
  · let W := (⊤ : Subgroup ℤˣ).prod (⊥ : Subgroup ℤˣ)
    have hi : W.relIndex ⊤ = 2 := by
      rw [Subgroup.relIndex_top_right]
      unfold W
      rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot,
        Nat.card_eq_fintype_card, Fintype.card_units_int, one_mul]
    refine ⟨sup_top_eq W, ⟨le_top, hi⟩, by norm_num, ?_⟩
    change W ⊔ W ≠ ⊤
    rw [sup_idem]
    intro he
    rw [he, Subgroup.relIndex_self] at hi
    norm_num at hi
  · letI : IsDomain Rq := intEquiv.injective.isDomain intEquiv
    have hz : (0 : Rq) = ∑ i ∈ Finset.range 512, AdjoinRoot.root g256 ^ i := by
      apply (quotSum_iff 512 0).mp
      rw [mul_zero, quotRoot_primitive.pow_eq_one, sub_self]
    rw [← hz]
    exact not_isUnit_zero

end Weber512
