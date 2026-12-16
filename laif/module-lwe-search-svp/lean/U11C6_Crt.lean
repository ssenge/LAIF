import Mathlib
/-!
# Chinese remainder isomorphism for the cyclotomic polynomial over a field

Let `K` be a field containing a primitive `c`-th root of unity `ζ` (for `K = ZMod q` with `q`
prime this holds when `c ∣ q - 1`).  The primitive `c`-th roots of unity of `K` are the powers
`ζ^u` with `u` a unit of `ZMod c`, the cyclotomic polynomial is `Φ_c = ∏_u (X - ζ^u)`, and
evaluation at these roots gives a ring isomorphism `K[X] / (Φ_c) ≃ (ZMod c)ˣ → K`.  The action
`X ↦ X^k` of the Galois group on `K[X]` corresponds to the permutation `u ↦ k u` of the slots.
-/
open Polynomial
open scoped Classical

namespace U11C6

section Generic
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- Evaluation at the points `ρ i` as a ring homomorphism. -/
noncomputable def evalIdx (ρ : ι → K) : K[X] →+* (ι → K) :=
  RingHom.pi fun i => Polynomial.evalRingHom (ρ i)

lemma evalIdx_apply (ρ : ι → K) (p : K[X]) (i : ι) : evalIdx ρ p i = p.eval (ρ i) := rfl

lemma evalIdx_surjective {ρ : ι → K} (hρ : Function.Injective ρ) :
    Function.Surjective (evalIdx ρ) := by
  intro v
  refine ⟨Lagrange.interpolate Finset.univ ρ v, ?_⟩
  funext i
  rw [evalIdx_apply]
  exact Lagrange.eval_interpolate_at_node v hρ.injOn (Finset.mem_univ i)

lemma ker_evalIdx {ρ : ι → K} (hρ : Function.Injective ρ) :
    RingHom.ker (evalIdx ρ) = Ideal.span {∏ i, (X - C (ρ i))} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  have hnd : (Finset.univ.val.map ρ).Nodup := Finset.univ.nodup.map hρ
  constructor
  · intro h
    by_cases hp : p = 0
    · simp [hp]
    · have h1 : ((Finset.univ.val.map ρ).map fun a => X - C a).prod ∣ p := by
        rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Multiset.le_iff_count]
        intro a
        rw [Multiset.count_eq_of_nodup hnd]
        split_ifs with ha
        · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
          have : p.eval (ρ i) = 0 := by rw [← evalIdx_apply, h]; rfl
          exact Multiset.one_le_count_iff_mem.2 ((mem_roots hp).2 this)
        · exact Nat.zero_le _
      rw [Multiset.map_map] at h1
      exact h1
  · rintro ⟨q, rfl⟩
    funext i
    rw [evalIdx_apply]
    have : (∏ j, (X - C (ρ j))).eval (ρ i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
    rw [eval_mul, this, zero_mul]
    rfl

/-- The Chinese remainder isomorphism for distinct points. -/
noncomputable def crtIdx {ρ : ι → K} (hρ : Function.Injective ρ) :
    K[X] ⧸ Ideal.span {∏ i, (X - C (ρ i))} ≃+* (ι → K) :=
  (Ideal.quotEquivOfEq (ker_evalIdx hρ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalIdx_surjective hρ))

lemma crtIdx_mk {ρ : ι → K} (hρ : Function.Injective ρ) (p : K[X]) (i : ι) :
    crtIdx hρ (Ideal.Quotient.mk _ p) i = p.eval (ρ i) := rfl

end Generic

section Cyclo
variable {K : Type*} [Field K] {c : ℕ} [NeZero c]

/-- The root of unity attached to a unit `u` of `ZMod c`. -/
def rootOf (ζ : K) (u : (ZMod c)ˣ) : K := ζ ^ (u : ZMod c).val

lemma rootOf_prim {ζ : K} (hζ : IsPrimitiveRoot ζ c) (u : (ZMod c)ˣ) :
    IsPrimitiveRoot (rootOf ζ u) c :=
  hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)

lemma rootOf_inj {ζ : K} (hζ : IsPrimitiveRoot ζ c) : Function.Injective (rootOf (c := c) ζ) := by
  intro u v h
  have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  exact Units.ext (ZMod.val_injective c this)

lemma rootOf_surj {ζ : K} (hζ : IsPrimitiveRoot ζ c) {a : K} (ha : IsPrimitiveRoot a c) :
    ∃ u : (ZMod c)ˣ, rootOf ζ u = a := by
  obtain ⟨j, hj, hcop, rfl⟩ := (hζ.isPrimitiveRoot_iff).1 ha
  refine ⟨ZMod.unitOfCoprime j hcop, ?_⟩
  simp [rootOf, ZMod.val_natCast_of_lt hj]

/-- The cyclotomic polynomial is the product of the factors `X - ζ^u`. -/
lemma cyclotomic_eq_prod_units {ζ : K} (hζ : IsPrimitiveRoot ζ c) :
    cyclotomic c K = ∏ u : (ZMod c)ˣ, (X - C (rootOf ζ u)) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  symm
  refine Finset.prod_nbij (rootOf ζ) (fun u _ => ?_) (fun u _ v _ h => rootOf_inj hζ h)
    (fun a ha => ?_) (fun _ _ => rfl)
  · exact (mem_primitiveRoots (Nat.pos_of_neZero c)).2 (rootOf_prim hζ u)
  · obtain ⟨u, hu⟩ := rootOf_surj hζ ((mem_primitiveRoots (Nat.pos_of_neZero c)).1 ha)
    exact ⟨u, Finset.mem_univ _, hu⟩

/-- **Chinese remainder isomorphism**: `K[X]/(Φ_c) ≃ ((ZMod c)ˣ → K)`, `p ↦ (p(ζ^u))_u`. -/
noncomputable def crtCyclo {ζ : K} (hζ : IsPrimitiveRoot ζ c) :
    K[X] ⧸ Ideal.span {cyclotomic c K} ≃+* ((ZMod c)ˣ → K) :=
  (Ideal.quotEquivOfEq (by rw [cyclotomic_eq_prod_units hζ])).trans (crtIdx (rootOf_inj hζ))

lemma crtCyclo_mk {ζ : K} (hζ : IsPrimitiveRoot ζ c) (p : K[X]) (u : (ZMod c)ˣ) :
    crtCyclo hζ (Ideal.Quotient.mk _ p) u = p.eval (rootOf ζ u) := rfl

/-- The Galois action `X ↦ X^k` on polynomials, `k` a unit of `ZMod c` lifted to a natural number,
becomes the slot permutation `u ↦ k u`: `(σ_k p)(ζ^u) = p(ζ^{k u})`. -/
lemma eval_galois {ζ : K} (hζ : IsPrimitiveRoot ζ c) (t u : (ZMod c)ˣ) (p : K[X]) :
    (p.comp (X ^ (t : ZMod c).val)).eval (rootOf ζ u) = p.eval (rootOf ζ (t * u)) := by
  rw [eval_comp, eval_pow, eval_X]
  congr 1
  unfold rootOf
  rw [← pow_mul, mul_comm ((u : ZMod c).val)]
  rw [Units.val_mul, ZMod.val_mul]
  conv_lhs => rw [← Nat.div_add_mod ((t : ZMod c).val * (u : ZMod c).val) c]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

end Cyclo

end U11C6
