import Mathlib

/-!
# The Chinese remainder isomorphism for a prime `q ≡ 1 (mod c)`

For a prime `q` with `c ∣ q - 1`, the field `ZMod q` contains a primitive `c`-th root of unity, the
cyclotomic polynomial `Φ_c` splits into `φ(c)` distinct linear factors over `ZMod q`, and the ring
`(ZMod q)[X] / (Φ_c)` is isomorphic to the product of `φ(c)` copies of `ZMod q`, one for each
primitive `c`-th root of unity.
-/

open Polynomial

namespace U11T7

/-- A prime `q` with `c ∣ q - 1` has a primitive `c`-th root of unity in `ZMod q`. -/
theorem exists_primitiveRoot_zmod (q c : ℕ) [Fact q.Prime] (hc : 0 < c) (h : c ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [hcard] at hg
  obtain ⟨t, ht⟩ := h
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : 1 < q := (Fact.out : q.Prime).one_lt
      subst h0; omega
    · exact h0
  refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), ?_⟩
  have hord : orderOf (g ^ t) = c := by
    rw [orderOf_pow_of_dvd ht0.ne' (by rw [hg, ht]; exact Dvd.intro_left c rfl), hg, ht]
    simp [Nat.mul_div_cancel _ ht0]
  have := IsPrimitiveRoot.orderOf (g ^ t)
  rw [hord] at this
  exact (IsPrimitiveRoot.coe_units_iff).2 this

/-- The cyclotomic polynomial splits into distinct linear factors over `ZMod q`. -/
theorem cyclotomic_split (q c : ℕ) [Fact q.Prime] (hc : 0 < c) (h : c ∣ q - 1) :
    cyclotomic c (ZMod q) = ∏ μ ∈ primitiveRoots c (ZMod q), (X - C μ) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_zmod q c hc h
  exact cyclotomic_eq_prod_X_sub_primitiveRoots hζ

/-- The number of primitive `c`-th roots of unity in `ZMod q` is `φ(c)`. -/
theorem card_primitiveRoots_zmod (q c : ℕ) [Fact q.Prime] (_hc : 0 < c) (h : c ∣ q - 1) :
    (primitiveRoots c (ZMod q)).card = Nat.totient c := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_zmod q c _hc h
  exact hζ.card_primitiveRoots

/-- **Chinese remainder isomorphism.** `(ZMod q)[X] / (Φ_c) ≃ ∏_{μ} ZMod q`, the product over the
primitive `c`-th roots of unity `μ` of `ZMod q`; the map sends `p` to `(p(μ))_μ`. -/
noncomputable def crtEquiv (q c : ℕ) [Fact q.Prime] (hc : 0 < c) (h : c ∣ q - 1) :
    ((ZMod q)[X] ⧸ Ideal.span {cyclotomic c (ZMod q)}) ≃+*
      ((primitiveRoots c (ZMod q)) → ZMod q) := by
  classical
  have hcop : ∀ (i j : primitiveRoots c (ZMod q)), i ≠ j →
      IsCoprime (X - C (i : ZMod q) : (ZMod q)[X]) (X - C (j : ZMod q)) := by
    intro i j hij
    exact (pairwise_coprime_X_sub_C (s := fun i : primitiveRoots c (ZMod q) => (i : ZMod q))
      Subtype.val_injective) hij
  have hI : Ideal.span {cyclotomic c (ZMod q)} =
      ⨅ i : primitiveRoots c (ZMod q), Ideal.span {(X - C (i : ZMod q) : (ZMod q)[X])} := by
    rw [Ideal.iInf_span_singleton hcop, cyclotomic_split q c hc h,
      ← Finset.prod_coe_sort]
  refine (Ideal.quotEquivOfEq hI).trans ((Ideal.quotientInfRingEquivPiQuotient _ ?_).trans
    (RingEquiv.piCongrRight fun i => (quotientSpanXSubCAlgEquiv (i : ZMod q)).toRingEquiv))
  intro i j hij
  simp only [Function.onFun]
  rw [Ideal.isCoprime_span_singleton_iff]
  exact hcop i j hij

/-- The isomorphism evaluates a polynomial at each primitive root. -/
theorem crtEquiv_mk (q c : ℕ) [Fact q.Prime] (hc : 0 < c) (h : c ∣ q - 1) (p : (ZMod q)[X])
    (μ : primitiveRoots c (ZMod q)) :
    crtEquiv q c hc h (Ideal.Quotient.mk _ p) μ = p.eval (μ : ZMod q) := by
  exact quotientSpanXSubCAlgEquiv_mk (μ : ZMod q) p


/-- The slot of the unit `t` of `ZMod c`: the primitive root `ζ ^ t`. -/
noncomputable def slotRoot {q c : ℕ} (ζ : ZMod q) (t : (ZMod c)ˣ) : ZMod q :=
  ζ ^ ((t : ZMod c).val)

theorem slotRoot_primitive {q c : ℕ} [NeZero c] {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c)
    (t : (ZMod c)ˣ) : IsPrimitiveRoot (slotRoot ζ t) c :=
  hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime t)

theorem slotRoot_injective {q c : ℕ} [NeZero c] {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) :
    Function.Injective (slotRoot ζ : (ZMod c)ˣ → ZMod q) := by
  intro s t h
  have h1 := hζ.pow_inj (ZMod.val_lt (s : ZMod c)) (ZMod.val_lt (t : ZMod c)) h
  exact Units.ext (ZMod.val_injective c h1)

/-- **The Galois group `(ZMod c)ˣ` acts simply transitively on the slots**: the map
`t ↦ ζ ^ t` is a bijection from the units of `ZMod c` onto the primitive `c`-th roots of unity
of `ZMod q`. -/
theorem slotRoot_bijective (q c : ℕ) [Fact q.Prime] [NeZero c] (h : c ∣ q - 1) {ζ : ZMod q}
    (hζ : IsPrimitiveRoot ζ c) :
    Function.Bijective (fun t : (ZMod c)ˣ =>
      (⟨slotRoot ζ t, (mem_primitiveRoots (NeZero.pos c)).2 (slotRoot_primitive hζ t)⟩ :
        primitiveRoots c (ZMod q))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun s t hst => slotRoot_injective hζ (congrArg Subtype.val hst), ?_⟩
  rw [ZMod.card_units_eq_totient, Fintype.card_coe, card_primitiveRoots_zmod q c (NeZero.pos c) h]

end U11T7
