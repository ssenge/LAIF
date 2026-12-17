import Mathlib

/-!
# The Chinese remainder isomorphism for a prime `q ≡ 1 (mod c)`

For a prime `q` with `c ∣ q - 1` the cyclotomic polynomial `Φ_c` splits over `ZMod q` into the
distinct linear factors `X - ω^u`, `u ∈ (ZMod c)ˣ`, where `ω` is a primitive `c`-th root of unity.
Hence `(ZMod q)[X]/(Φ_c)` is the product of `φ(c)` copies of `ZMod q`, indexed by the units of
`ZMod c`, and the substitution `X ↦ X^t` is the shift `u ↦ u t` of the index.
-/

open Polynomial

namespace U11L8

variable (q c : ℕ) [Fact q.Prime]

/-- A primitive `c`-th root of unity of `ZMod q`, when `c ∣ q - 1`. -/
lemma exists_prim (hc : c ∣ q - 1) : ∃ ω : ZMod q, IsPrimitiveRoot ω c := by
  have h2 := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have : NeZero c := ⟨fun h => by subst h; simp at hc; omega⟩
  have : HasEnoughRootsOfUnity (ZMod q) c := HasEnoughRootsOfUnity.of_dvd (ZMod q) hc
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ZMod q) c

variable {q c}

/-- The root of `Φ_c` attached to a unit `u` of `ZMod c`: `ω^(u.val)`. -/
def slotRoot (ω : ZMod q) (u : (ZMod c)ˣ) : ZMod q := ω ^ (u : ZMod c).val

lemma slotRoot_injective [NeZero c] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    Function.Injective (slotRoot ω : (ZMod c)ˣ → ZMod q) := by
  intro u v h
  have h1 := hω.pow_inj (ZMod.val_lt (u : ZMod c)) (ZMod.val_lt (v : ZMod c)) h
  exact Units.ext ((ZMod.val_injective c) h1)

lemma slotRoot_prim [NeZero c] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (u : (ZMod c)ˣ) :
    IsPrimitiveRoot (slotRoot ω u) c :=
  hω.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)

lemma cast_ne_zero (hc : c ∣ q - 1) (hc0 : 0 < c) : NeZero (c : ZMod q) := by
  refine ⟨fun h => ?_⟩
  have h1 := (ZMod.natCast_eq_zero_iff c q).1 h
  have h2 := Nat.le_of_dvd hc0 (dvd_trans h1 (by exact dvd_refl _))
  have := (Fact.out : q.Prime).two_le
  have h3 := Nat.le_of_dvd (by omega) hc
  omega

/-- `Φ_c` vanishes at each slot root. -/
lemma cyclo_slotRoot [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c)
    (u : (ZMod c)ˣ) : (cyclotomic c (ZMod q)).eval (slotRoot ω u) = 0 :=
  (Polynomial.isRoot_cyclotomic_iff.2 (slotRoot_prim hω u))

/-- Evaluation of a class of `(ZMod q)[X]/(Φ_c)` at all slot roots. -/
noncomputable def crtHom [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    AdjoinRoot (cyclotomic c (ZMod q)) →+* ((ZMod c)ˣ → ZMod q) :=
  RingHom.pi fun u => AdjoinRoot.lift (RingHom.id _) (slotRoot ω u)
    (by rw [Polynomial.eval₂_id]; exact cyclo_slotRoot hω u)

lemma crtHom_mk [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c)
    (f : (ZMod q)[X]) (u : (ZMod c)ˣ) :
    crtHom hω (AdjoinRoot.mk _ f) u = f.eval (slotRoot ω u) := by
  simp only [crtHom, RingHom.pi_apply, AdjoinRoot.lift_mk, Polynomial.eval₂_id]

lemma crtHom_injective [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    Function.Injective (crtHom hω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hf : ∀ u, f.eval (slotRoot ω u) = 0 := fun u => by
    rw [← crtHom_mk hω, hx]; rfl
  rw [AdjoinRoot.mk_eq_zero]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hω]
  refine Finset.prod_dvd_of_coprime
    (((pairwise_coprime_X_sub_C (K := ZMod q) Function.injective_id)).set_pairwise _) ?_
  intro μ hμ
  have hpr : IsPrimitiveRoot μ c := isPrimitiveRoot_of_mem_primitiveRoots hμ
  obtain ⟨i, hi, hiμ⟩ := hω.eq_pow_of_pow_eq_one hpr.pow_eq_one
  have hcop : i.Coprime c := by
    rw [← hω.pow_iff_coprime (Nat.pos_of_ne_zero (NeZero.ne c))]; rw [hiμ]; exact hpr
  rw [dvd_iff_isRoot]
  have : μ = slotRoot ω (ZMod.unitOfCoprime i hcop) := by
    unfold slotRoot
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi, hiμ]
  rw [this]; exact hf _

lemma crtHom_surjective [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    Function.Surjective (crtHom hω) := by
  intro g
  refine ⟨AdjoinRoot.mk _ (Lagrange.interpolate Finset.univ (slotRoot ω) g), funext fun u => ?_⟩
  rw [crtHom_mk]
  exact Lagrange.eval_interpolate_at_node g (fun a _ b _ h => slotRoot_injective hω h)
    (Finset.mem_univ u)

/-- **Chinese remainder isomorphism**: `(ZMod q)[X]/(Φ_c) ≃ Π_{u ∈ (ZMod c)ˣ} ZMod q`. -/
noncomputable def crt [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    AdjoinRoot (cyclotomic c (ZMod q)) ≃+* ((ZMod c)ˣ → ZMod q) :=
  RingEquiv.ofBijective (crtHom hω) ⟨crtHom_injective hω, crtHom_surjective hω⟩

/-- The substitution `X ↦ X^t` (`t` a unit of `ZMod c`) shifts the slot index: the value of
`f(X^t)` at the slot `u` is the value of `f` at the slot `u t`. -/
lemma crtHom_galois [NeZero c] [NeZero (c : ZMod q)] {ω : ZMod q} (hω : IsPrimitiveRoot ω c)
    (f : (ZMod q)[X]) (t u : (ZMod c)ˣ) :
    crtHom hω (AdjoinRoot.mk _ (f.comp (X ^ (t : ZMod c).val))) u =
      crtHom hω (AdjoinRoot.mk _ f) (u * t) := by
  rw [crtHom_mk, crtHom_mk, Polynomial.eval_comp]
  simp only [eval_pow, eval_X]
  unfold slotRoot
  rw [← pow_mul, pow_eq_pow_mod (ZMod.val (u : ZMod c) * ZMod.val (t : ZMod c)) hω.pow_eq_one,
    Units.val_mul, ZMod.val_mul]

end U11L8
