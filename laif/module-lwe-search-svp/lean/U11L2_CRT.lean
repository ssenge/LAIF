import Mathlib
/-!
# The Chinese remainder isomorphism for the residue module

For pairwise coprime moduli `a_i` with product `q`, the residue module `(Z / q)^U` of the `N`
slots is isomorphic, as an additive group, to the product over `i` of the residue modules
`(Z / a_i)^U`, by reduction modulo each `a_i`, slot by slot.  This is the identification
`R*/qR* ≅ ⊕_i R*/a_i R*` used to assemble the residues of the secret.
-/
open Finset

namespace U11L2

/-- Slot-wise Chinese remainder isomorphism `(Z / ∏ a_i)^U ≃ ∏_i (Z / a_i)^U`. -/
noncomputable def crtModule {ι U : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (coprime : Pairwise (Function.onFun Nat.Coprime a)) :
    (U → ZMod (∏ i, a i)) ≃+ ∀ i, U → ZMod (a i) :=
  { toFun := fun x i u => ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ (x u)
    invFun := fun y u => (ZMod.prodEquivPi a coprime).symm (fun i => y i u)
    left_inv := fun x => by
      funext u
      show (ZMod.prodEquivPi a coprime).symm
        (fun i => ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ (x u)) = x u
      have : (fun i => ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) (x u)) =
          ZMod.prodEquivPi a coprime (x u) := by
        funext i; rw [ZMod.prodEquivPi_apply]
      rw [this]; exact (ZMod.prodEquivPi a coprime).symm_apply_apply _
    right_inv := fun y => by
      funext i u
      show ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _
        ((ZMod.prodEquivPi a coprime).symm (fun i => y i u)) = y i u
      have := congrFun ((ZMod.prodEquivPi a coprime).apply_symm_apply (fun i => y i u)) i
      rw [ZMod.prodEquivPi_apply] at this
      exact this
    map_add' := fun x y => by
      funext i u
      exact map_add (ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i))) (x u) (y u) }

/-- The components of `crtModule` are the reductions modulo `a_i`. -/
lemma crtModule_apply {ι U : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (coprime : Pairwise (Function.onFun Nat.Coprime a)) (x : U → ZMod (∏ i, a i)) (i : ι) (u : U) :
    crtModule a coprime x i u = ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ (x u) := rfl

/-- Two residue vectors with the same reductions modulo every `a_i` are equal. -/
lemma crt_ext {ι U : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (coprime : Pairwise (Function.onFun Nat.Coprime a)) {x y : U → ZMod (∏ i, a i)}
    (h : ∀ i u, ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) (x u) =
      ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i)) (y u)) : x = y :=
  (crtModule a coprime).injective (funext fun i => funext fun u => h i u)

/-- Non-vacuity: for the moduli `2, 3` the isomorphism exists on `(Z / 6)^2`. -/
example : Nonempty ((Fin 2 → ZMod (∏ i : Fin 2, ![2, 3] i)) ≃+ ∀ i : Fin 2, Fin 2 → ZMod (![2, 3] i)) :=
  ⟨crtModule (U := Fin 2) ![2, 3] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> decide)⟩

end U11L2
