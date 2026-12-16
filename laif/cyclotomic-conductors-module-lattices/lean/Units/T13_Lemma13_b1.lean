import Mathlib
import Targets.Common

/-!
# Lemma 13(b), step 1: invertibility of a uniform matrix over `R_q`, reduction to the residue rings

`R/qR` is the product of the rings `R/P^e` over the primes `P ∣ q`, and a square matrix over a
finite commutative ring is invertible iff its reduction modulo every maximal ideal is invertible.
Hence for uniform `A1 ∈ (R_q)^(d×d)` the probability that `A1` is invertible is the product over the primes
`P ∣ q` of the probabilities that a uniform matrix over `R/P` is invertible (reduction modulo the radical
is surjective with fibres of equal size).

No cited hypothesis.
-/

open scoped NumberField

namespace Targets

section Generic

/-- The fraction of good elements is invariant under a bijection that respects the predicate. -/
lemma prob_congr_equiv {α β : Type*} (e : α ≃ β) (P : α → Prop) (Q : β → Prop)
    (h : ∀ a, P a ↔ Q (e a)) : prob α P = prob β Q := by
  unfold prob
  rw [Nat.card_congr (e.subtypeEquiv h), Nat.card_congr e]

/-- The fraction of good elements in a finite product is the product of the fractions. -/
lemma prob_pi {ι : Type*} [Fintype ι] (α : ι → Type*) (P : ∀ i, α i → Prop) :
    prob (∀ i, α i) (fun x => ∀ i, P i (x i)) = ∏ i, prob (α i) (P i) := by
  unfold prob
  rw [Nat.card_congr (Equiv.subtypePiEquivPi), Nat.card_pi, Nat.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]

/-- Counting along a surjective additive homomorphism: every fibre has the size of the kernel. -/
lemma card_preimage_hom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (g : X →+ Y)
    (hg : Function.Surjective g) (S : Y → Prop) :
    Nat.card {x // S (g x)} = Nat.card {y // S y} * Nat.card g.ker := by
  classical
  choose s hs using hg
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨g x.1, x.2⟩, ⟨x.1 - s (g x.1), by simp [hs]⟩)
      invFun := fun p => ⟨s p.1.1 + p.2.1, by
        have h2 : g p.2.1 = 0 := p.2.2
        simpa [hs, h2] using p.1.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun p => by
        ext
        · simp [hs, show g p.2.1 = 0 from p.2.2]
        · simp [hs, show g p.2.1 = 0 from p.2.2] }

/-- The fraction of elements whose image under a surjective homomorphism of finite additive groups
lies in a set equals the fraction of that set. -/
lemma prob_surj_hom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite X] (g : X →+ Y)
    (hg : Function.Surjective g) (S : Y → Prop) :
    prob X (fun x => S (g x)) = prob Y S := by
  have hY : Finite Y := Finite.of_surjective g hg
  have h1 := card_preimage_hom g hg S
  have h2 := card_preimage_hom g hg (fun _ => True)
  have e1 : Nat.card {x : X // True} = Nat.card X := Nat.card_congr (Equiv.subtypeUnivEquiv (by simp))
  have e2 : Nat.card {y : Y // True} = Nat.card Y := Nat.card_congr (Equiv.subtypeUnivEquiv (by simp))
  rw [e1, e2] at h2
  have hk : 0 < Nat.card g.ker := Nat.card_pos
  have hYpos : 0 < Nat.card Y := Nat.card_pos
  unfold prob
  rw [h1, h2]
  push_cast
  have : (Nat.card g.ker : ℝ) ≠ 0 := by positivity
  have : (Nat.card Y : ℝ) ≠ 0 := by positivity
  field_simp

/-- A ring homomorphism that is surjective with nilpotent kernel reflects units. -/
lemma isUnit_iff_of_nilpotent {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (hn : ∀ x, f x = 0 → IsNilpotent x) (a : A) :
    IsUnit a ↔ IsUnit (f a) := by
  refine ⟨fun h => h.map f, fun h => ?_⟩
  obtain ⟨b', hb'⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := hf b'
  have h0 : f (a * b - 1) = 0 := by simp [hb']
  have := (hn _ h0).isUnit_one_add
  have h3 : IsUnit (a * b) := by simpa using this
  exact isUnit_of_mul_isUnit_left h3

/-- Matrices over a product of rings are families of matrices. -/
def matPiEquiv (d : ℕ) {ι : Type*} (S : ι → Type*) [∀ i, CommRing (S i)] :
    Matrix (Fin d) (Fin d) (∀ i, S i) ≃ ∀ i, Matrix (Fin d) (Fin d) (S i) where
  toFun A i r s := A r s i
  invFun B r s i := B i r s
  left_inv _ := rfl
  right_inv _ := rfl

lemma isUnit_det_matPi (d : ℕ) {ι : Type*} (S : ι → Type*) [∀ i, CommRing (S i)]
    (A : Matrix (Fin d) (Fin d) (∀ i, S i)) :
    IsUnit A.det ↔ ∀ i, IsUnit (matPiEquiv d S A i).det := by
  have h : A.det = fun i => (matPiEquiv d S A i).det := by
    funext i
    exact RingHom.map_det (Pi.evalRingHom S i) A
  rw [Pi.isUnit_iff.symm.trans (by rw [← h])]

end Generic


section Cyclotomic

variable (c : ℕ) [NeZero c]

instance : NumberField (Kc c) := IsCyclotomicExtension.numberField {c} ℚ (Kc c)

/-- Quotients of `R` by nonzero ideals are finite. -/
lemma finite_quot_Rc (I : Ideal (Rc c)) (hI : I ≠ ⊥) : Finite (Rc c ⧸ I) :=
  Ideal.finiteQuotientOfFreeOfNeBot I hI

/-- Reduction from `R/P^e` to `R/P` does not change the probability of invertibility. -/
lemma prob_matrix_pow (P : Ideal (Rc c)) (hP : P ≠ ⊥) (e : ℕ) (he : e ≠ 0) (d : ℕ) :
    prob (Matrix (Fin d) (Fin d) (Rc c ⧸ P ^ e)) (fun A => IsUnit A.det) =
      prob (Matrix (Fin d) (Fin d) (Rc c ⧸ P)) (fun A => IsUnit A.det) := by
  have hle : P ^ e ≤ P := Ideal.pow_le_self he
  have hPe : P ^ e ≠ ⊥ := pow_ne_zero e hP
  haveI : Finite (Rc c ⧸ P ^ e) := finite_quot_Rc c _ hPe
  haveI : Finite (Matrix (Fin d) (Fin d) (Rc c ⧸ P ^ e)) :=
    inferInstanceAs (Finite (Fin d → Fin d → Rc c ⧸ P ^ e))
  set f := Ideal.Quotient.factor hle with hfdef
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have hn : ∀ x, f x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ P := by
      have : f (Ideal.Quotient.mk (P ^ e) y) = Ideal.Quotient.mk P y := rfl
      rw [this, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact hx
    refine ⟨e, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hy e
  have hg : Function.Surjective (f.mapMatrix (m := Fin d)).toAddMonoidHom := by
    intro B
    refine ⟨Matrix.of fun i j => (hf (B i j)).choose, ?_⟩
    ext i j
    exact (hf (B i j)).choose_spec
  rw [← prob_surj_hom _ hg (fun A => IsUnit A.det)]
  refine congrArg (prob _) (funext fun A => propext ?_)
  have hdet : (f.mapMatrix (m := Fin d) A).det = f A.det := (RingHom.map_det f A).symm
  show IsUnit A.det ↔ IsUnit (f.mapMatrix (m := Fin d) A).det
  rw [hdet]
  exact isUnit_iff_of_nilpotent f hf hn _

end Cyclotomic


open UniqueFactorizationMonoid in
/-- `Pr[A1 invertible over R_q] = ∏_{P ∣ qR prime} Pr[uniform matrix over R/P invertible]`. -/
theorem prob_invertible_eq_prod (c : ℕ) [NeZero c] (q : ℕ) (hq : 2 ≤ q) (d : ℕ) :
    prob (Matrix (Fin d) (Fin d) (Rq c q)) (fun A => IsUnit A.det) =
      ∏ᶠ P ∈ {P : Ideal (Rc c) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ qI c q},
        prob (Matrix (Fin d) (Fin d) (Rc c ⧸ P)) (fun A => IsUnit A.det) := by
  classical
  have hqne : qI c q ≠ ⊥ := by
    rw [qI, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by omega)
  set s : Finset (Ideal (Rc c)) := (factors (qI c q)).toFinset with hs
  have hset : {P : Ideal (Rc c) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ qI c q} = ↑s := by
    ext P
    simp only [Set.mem_setOf_eq, hs, Finset.mem_coe, Multiset.mem_toFinset,
      factors_eq_normalizedFactors, Ideal.mem_normalizedFactors_iff hqne, ← Ideal.dvd_iff_le]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    rintro rfl
    exact hqne (by simpa using h.2)
  rw [hset, finprod_mem_coe_finset, ← Finset.prod_coe_sort]
  let E := IsDedekindDomain.quotientEquivPiFactors hqne
  rw [prob_congr_equiv (E.mapMatrix.toEquiv.trans (matPiEquiv d _))
    (fun A => IsUnit A.det)
    (fun B => ∀ P, IsUnit (B P).det) ?_]
  · rw [prob_pi (fun P : (factors (qI c q)).toFinset => Matrix (Fin d) (Fin d)
        (Rc c ⧸ (P : Ideal (Rc c)) ^ (Multiset.count (P : Ideal (Rc c)) (factors (qI c q)))))
      (fun _ B => IsUnit B.det)]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hPmem : (P : Ideal (Rc c)) ∈ factors (qI c q) := Multiset.mem_toFinset.mp P.2
    have hP : (P : Ideal (Rc c)) ≠ ⊥ := by
      have := (prime_of_factor _ hPmem).ne_zero
      rwa [Ideal.zero_eq_bot] at this
    exact prob_matrix_pow c _ hP _ (Multiset.count_ne_zero.mpr hPmem) d
  · intro A
    have h1 : (E.mapMatrix A).det = E A.det := (RingHom.map_det E.toRingHom A).symm
    have h2 : IsUnit A.det ↔ IsUnit (E A.det) :=
      ⟨fun h => h.map E, fun h => by simpa using h.map E.symm⟩
    show IsUnit A.det ↔ ∀ P, IsUnit ((matPiEquiv d _ (E.mapMatrix A)) P).det
    rw [← isUnit_det_matPi d _ (E.mapMatrix A), h1]
    exact h2


/-- For a finite field `F` the probability that a uniform `1 × 1` matrix is invertible is `(|F|-1)/|F|`. -/
lemma prob_matrix_one_field (F : Type*) [Field F] [Finite F] :
    prob (Matrix (Fin 1) (Fin 1) F) (fun A => IsUnit A.det) =
      ((Nat.card F : ℝ) - 1) / (Nat.card F : ℝ) := by
  classical
  haveI := Fintype.ofFinite F
  let e : Matrix (Fin 1) (Fin 1) F ≃ F :=
    { toFun := fun A => A 0 0
      invFun := fun a => Matrix.of fun _ _ => a
      left_inv := fun A => by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun a => rfl }
  rw [prob_congr_equiv e _ (fun a : F => a ≠ 0) (fun A => by
    rw [Matrix.det_unique, isUnit_iff_ne_zero]; exact Iff.rfl)]
  unfold prob
  have h : Nat.card {a : F // a ≠ 0} = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hpos : 1 ≤ Nat.card F := Nat.card_pos
  rw [h, Nat.cast_sub hpos]
  simp

/-- Non-vacuity: for `d = 1`, `c = 3`, `q = 3` the unique prime above `3` has residue field `F_3`, and the
probability that a uniform element of `R_3` is a unit is `2/3` (the units of `R/P^2` are those outside `P`). -/
theorem prob_invertible_instance :
    prob (Matrix (Fin 1) (Fin 1) (Rq 3 3)) (fun A => IsUnit A.det) = 2 / 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ (Kc 3)) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ (Kc 3)
  set z : Rc 3 := hζ.toInteger with hz
  have hzp : IsPrimitiveRoot z 3 := hζ.toInteger_isPrimitiveRoot
  have hz3 : z ^ 3 = 1 := hzp.pow_eq_one
  have hs : z ^ 2 + z + 1 = 0 := by
    have := hzp.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have hprime : Prime (z - 1) := hζ.zeta_sub_one_prime'
  have hnorm : Algebra.norm ℤ (z - 1) = 3 := by
    have := hζ.norm_toInteger_sub_one_of_prime_ne_two' (p := 3) (by norm_num)
    simpa using this
  have h3 : (3 : Rc 3) = (z - 1) * (-((z - 1) * z ^ 2)) := by
    linear_combination (z - 2) * hz3 + hs
  have hsq : (z - 1) ^ 2 = (3 : Rc 3) * (-z) := by
    linear_combination hs
  set Q : Ideal (Rc 3) := Ideal.span {z - 1} with hQ
  have hQprime : Q.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hQne : Q ≠ ⊥ := by
    rw [hQ, Ne, Ideal.span_singleton_eq_bot]; exact hprime.ne_zero
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQne
  have h3Q : ((3 : ℕ) : Rc 3) ∈ Q := by
    rw [Nat.cast_ofNat, h3]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hset : {P : Ideal (Rc 3) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ qI 3 3} = {Q} := by
    ext P
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hP, hPne, hdvd⟩
      have h3P : ((3 : ℕ) : Rc 3) ∈ P := by
        have := Ideal.dvd_iff_le.mp hdvd
        exact this (Ideal.mem_span_singleton_self _)
      rw [Nat.cast_ofNat] at h3P
      have hpow : (z - 1) ^ 2 ∈ P := by
        rw [hsq]; exact Ideal.mul_mem_right _ _ h3P
      have hmem : z - 1 ∈ P := hP.mem_of_pow_mem 2 hpow
      have hle : Q ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hmem
      exact ((‹Q.IsMaximal›.out.le_iff.mp hle).resolve_left hP.ne_top)
    · rintro rfl
      exact ⟨hQprime, hQne, Ideal.dvd_iff_le.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr h3Q)⟩
  rw [prob_invertible_eq_prod 3 3 (by norm_num) 1, hset, finprod_mem_singleton]
  letI : Field (Rc 3 ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (Rc 3 ⧸ Q) := finite_quot_Rc 3 Q hQne
  have hcard : Nat.card (Rc 3 ⧸ Q) = 3 := by
    have := hζ.card_quotient_toInteger_sub_one
    rw [hnorm] at this
    simpa using this
  rw [prob_matrix_one_field, hcard]
  norm_num

end Targets
