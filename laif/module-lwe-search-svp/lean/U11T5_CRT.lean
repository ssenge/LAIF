import Mathlib
/-! CRT for the cyclotomic ring modulo a prime `q ≡ 1 (mod c)`.

`Rq q c` is `(ZMod q)[X] / (Φ_c)`, the reduction modulo `q` of `ℤ[ζ_c]`.  Here `Φ_c` splits into
distinct linear factors over `ZMod q`, indexed by the units of `ZMod c`, and evaluation at the
roots gives a ring isomorphism `Rq q c ≃+* ((ZMod c)ˣ → ZMod q)`. -/
open Polynomial

namespace U11T5

variable (q : ℕ) [Fact q.Prime]

lemma exists_primitiveRoot (c : ℕ) (hc : 0 < c) (h : c ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hq1 : 0 < q - 1 := by have := (Fact.out : q.Prime).two_le; omega
  obtain ⟨r, hr⟩ := h
  refine ⟨((g ^ r : (ZMod q)ˣ) : ZMod q), ?_⟩
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp at hr; omega
    · exact h0
  have ho : orderOf (g ^ r) = c := by
    rw [orderOf_pow' _ hr0.ne', hord, hr, Nat.gcd_mul_left_left]
    exact Nat.mul_div_cancel c hr0
  have hp : IsPrimitiveRoot (g ^ r) c := by
    have := IsPrimitiveRoot.orderOf (g ^ r)
    rwa [ho] at this
  exact hp.map_of_injective (f := Units.coeHom (ZMod q)) Units.val_injective


variable (c : ℕ) [NeZero c]

/-- The reduction modulo `q` of the cyclotomic ring: `(ZMod q)[X] / (Φ_c)`. -/
abbrev Rq := AdjoinRoot (cyclotomic c (ZMod q))

variable {q c}

/-- The slot of a unit `u` of `ZMod c`: the root `ζ ^ u` of `Φ_c`. -/
def slot (ζ : ZMod q) (u : (ZMod c)ˣ) : ZMod q := ζ ^ (u : ZMod c).val

lemma slot_prim {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) (u : (ZMod c)ˣ) :
    IsPrimitiveRoot (slot ζ u) c := by
  apply hζ.pow_of_coprime
  have := (ZMod.isUnit_iff_coprime (u : ZMod c).val c).1 ?_
  · exact this
  · rw [ZMod.natCast_zmod_val]; exact u.isUnit

lemma slot_root {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) (u : (ZMod c)ˣ) :
    (cyclotomic c (ZMod q)).IsRoot (slot ζ u) :=
  (slot_prim hζ u).isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne c))

/-- Evaluation at all slots: the algebra map `Rq → (ZMod c)ˣ → ZMod q`. -/
noncomputable def evalSlots {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) :
    Rq q c →ₐ[ZMod q] ((ZMod c)ˣ → ZMod q) :=
  AlgHom.pi
    fun u => AdjoinRoot.liftAlgHom (cyclotomic c (ZMod q)) (AlgHom.id (ZMod q) (ZMod q))
      (slot ζ u) (by simpa using slot_root hζ u)

lemma evalSlots_mk {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) (g : (ZMod q)[X]) (u : (ZMod c)ˣ) :
    evalSlots hζ (AdjoinRoot.mk _ g) u = g.eval (slot ζ u) := by
  simp [evalSlots, AdjoinRoot.liftAlgHom_mk, aeval_def]


lemma exists_slot {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) {μ : ZMod q}
    (hμ : μ ∈ primitiveRoots c (ZMod q)) : ∃ u : (ZMod c)ˣ, slot ζ u = μ := by
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  have hμp := (mem_primitiveRoots hc).1 hμ
  obtain ⟨i, hi, hiμ⟩ := hζ.eq_pow_of_pow_eq_one hμp.pow_eq_one
  have hcop : i.Coprime c := (hζ.pow_iff_coprime hc i).1 (hiμ ▸ hμp)
  refine ⟨ZMod.unitOfCoprime i hcop, ?_⟩
  unfold slot
  simp [ZMod.unitOfCoprime, ZMod.val_natCast_of_lt hi, hiμ]

lemma evalSlots_injective {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) :
    Function.Injective (evalSlots hζ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.mk_eq_zero]
  by_cases hg : g = 0
  · simp [hg]
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hg (primitiveRoots c (ZMod q)).val).2 ?_
  · exact this
  · rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro μ hμ
    obtain ⟨u, rfl⟩ := exists_slot hζ hμ
    rw [mem_roots hg]
    have := congrFun hx u
    rw [evalSlots_mk] at this
    exact this


lemma finrank_Rq : Module.finrank (ZMod q) (Rq q c) = Nat.totient c := by
  have h : Module.finrank (ZMod q) (Rq q c) = (cyclotomic c (ZMod q)).natDegree :=
    finrank_quotient_span_eq_natDegree
  rw [h, natDegree_cyclotomic]

lemma finrank_slots : Module.finrank (ZMod q) ((ZMod c)ˣ → ZMod q) = Nat.totient c := by
  rw [Module.finrank_pi_fintype (R := ZMod q) (ι := (ZMod c)ˣ)]
  simp [ZMod.card_units_eq_totient]

/-- **Chinese remainder isomorphism**: `Rq ≃ ∏_{u ∈ (ZMod c)ˣ} ZMod q` as algebras. -/
noncomputable def crt {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) :
    Rq q c ≃ₐ[ZMod q] ((ZMod c)ˣ → ZMod q) :=
  AlgEquiv.ofBijective (evalSlots hζ) (by
    refine ⟨evalSlots_injective hζ, ?_⟩
    haveI : FiniteDimensional (ZMod q) (Rq q c) :=
      (AdjoinRoot.powerBasis (cyclotomic_ne_zero c (ZMod q))).finite
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (evalSlots hζ).toLinearMap) (by rw [finrank_Rq, finrank_slots])).1
      (evalSlots_injective hζ)
    exact this)

lemma crt_apply {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) (x : Rq q c) :
    crt hζ x = evalSlots hζ x := rfl

lemma card_Rq {ζ : ZMod q} (hζ : IsPrimitiveRoot ζ c) :
    Nat.card (Rq q c) = q ^ Nat.totient c := by
  rw [Nat.card_congr (crt hζ).toEquiv, Nat.card_fun, Nat.card_zmod, ← ZMod.card_units_eq_totient]
  simp

end U11T5
