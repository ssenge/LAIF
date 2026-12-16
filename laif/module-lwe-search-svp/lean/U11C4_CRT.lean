import Mathlib
/-! The Chinese remainder isomorphism for `R_q = F_q[x]/(Φ_c)`.

For a prime `q` with `q ≡ 1 mod c`, the cyclotomic polynomial `Φ_c` splits over `F_q` into
`φ(c)` distinct linear factors, and `F_q[x]/(Φ_c) ≃ F_q^{φ(c)}` as rings, indexed by the primitive
`c`-th roots of unity of `F_q`.

* `crt_split`          for a field `F` and a finite set `S ⊆ F`:
                       `F[x]/(∏_{a ∈ S} (x - a)) ≃ (S → F)`.
* `exists_primitiveRoot_zmod`  `q ≡ 1 mod c` gives a primitive `c`-th root of unity in `F_q`.
* `crt_cyclotomic`     `F_q[x]/(Φ_c) ≃ (primitiveRoots c F_q → F_q)`, with `φ(c)` factors. -/
open Polynomial Function

namespace U11C4

/-- Chinese remainder theorem for a product of distinct linear factors over a field. -/
noncomputable def crt_split {F : Type*} [Field F] (S : Finset F) :
    (F[X] ⧸ Ideal.span {∏ a ∈ S, (X - C a)}) ≃+* (S → F) := by
  classical
  let J : S → Ideal F[X] := fun a => Ideal.span {X - C a.1}
  have hcop : Pairwise (IsCoprime on J) := by
    intro a b hab
    exact (Ideal.isCoprime_span_singleton_iff _ _).2
      (pairwise_coprime_X_sub_C (fun x y h => Subtype.ext h) hab)
  have hprod : Ideal.span {∏ a ∈ S, (X - C a)} = ⨅ i, J i := by
    rw [← Finset.prod_coe_sort S (fun a => (X - C a : F[X])), ← Ideal.prod_span_singleton]
    have := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset S)) (J := J)
      (fun a _ b _ hab => hcop hab)
    simpa using this
  exact (Ideal.quotEquivOfEq hprod).trans
    ((Ideal.quotientInfRingEquivPiQuotient J hcop).trans
      (RingEquiv.piCongrRight fun a => (quotientSpanXSubCAlgEquiv a.1).toRingEquiv))

/-- A prime `q ≡ 1 mod c` gives a primitive `c`-th root of unity in `F_q`. -/
lemma exists_primitiveRoot_zmod {q c : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]
  rw [hcard] at hg
  obtain ⟨t, ht⟩ := hq
  have hpos : 0 < q - 1 := by
    have := (Fact.out : q.Prime).two_le
    omega
  have ho : orderOf (g ^ t) = c := by
    rw [orderOf_pow_of_dvd (by rintro rfl; simp at ht; omega) ?_]
    · rw [hg, ht]
      have : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
      rw [Nat.mul_div_cancel _ this]
    · rw [hg, ht]; exact dvd_mul_left _ _
  refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), ?_⟩
  have h1 : IsPrimitiveRoot (g ^ t) c := IsPrimitiveRoot.iff_orderOf.2 ho
  exact IsPrimitiveRoot.coe_units_iff.2 h1

/-- **Chinese remainder isomorphism**: `F_q[x]/(Φ_c) ≃ F_q^{φ(c)}` for a prime `q ≡ 1 mod c`,
indexed by the primitive `c`-th roots of unity of `F_q`. -/
noncomputable def crt_cyclotomic {q c : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1) :
    ((ZMod q)[X] ⧸ Ideal.span {cyclotomic c (ZMod q)}) ≃+*
      (primitiveRoots c (ZMod q) → ZMod q) := by
  have hex := exists_primitiveRoot_zmod hc hq
  exact (Ideal.quotEquivOfEq (by rw [cyclotomic_eq_prod_X_sub_primitiveRoots hex.choose_spec])).trans
    (crt_split (primitiveRoots c (ZMod q)))

/-- The number of factors is `φ(c)`. -/
lemma card_crt_index {q c : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1) :
    Fintype.card (primitiveRoots c (ZMod q)) = Nat.totient c := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_zmod hc hq
  rw [Fintype.card_coe]
  exact hζ.card_primitiveRoots

/-- The inner product `∑ a_i s_i` of a Module-LWE sample, over `R_q`, is computed slotwise:
under the isomorphism the `j`-th coordinate of `⟨a, s⟩` is `∑ a_i(j) s_i(j)` in `F_q`. -/
lemma crt_inner {q c k : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1)
    (a s : Fin k → (ZMod q)[X] ⧸ Ideal.span {cyclotomic c (ZMod q)})
    (j : primitiveRoots c (ZMod q)) :
    crt_cyclotomic hc hq (∑ i, a i * s i) j =
      ∑ i, crt_cyclotomic hc hq (a i) j * crt_cyclotomic hc hq (s i) j := by
  simp [map_sum, map_mul, Finset.sum_apply]

/-- A secret shift acts slotwise: `⟨a, s + t⟩ = ⟨a, s⟩ + ⟨a, t⟩` in every slot. -/
lemma crt_inner_add {q c k : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1)
    (a s t : Fin k → (ZMod q)[X] ⧸ Ideal.span {cyclotomic c (ZMod q)})
    (j : primitiveRoots c (ZMod q)) :
    crt_cyclotomic hc hq (∑ i, a i * (s i + t i)) j =
      crt_cyclotomic hc hq (∑ i, a i * s i) j + crt_cyclotomic hc hq (∑ i, a i * t i) j := by
  simp only [crt_inner, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The isomorphism is not the zero map and the target is nontrivial: a nonzero residue has a
nonzero slot (the ring is reduced, with `φ(c)` slots). -/
lemma crt_injective {q c : ℕ} [Fact q.Prime] (hc : 0 < c) (hq : c ∣ q - 1) :
    Function.Injective (crt_cyclotomic hc hq) := (crt_cyclotomic hc hq).injective

end U11C4
