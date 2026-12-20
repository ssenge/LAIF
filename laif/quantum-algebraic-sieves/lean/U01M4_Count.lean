import Mathlib
import QuantumSieveRun
import U01ZB_KPath

open scoped Classical

/-!
# Marginal count of an admissible colouring along an injective path

For an injective placement `p` of `6 t` path positions in a finite vertex set `V`, the number of
two-colourings of `V` whose restriction to the path is admissible is the number of admissible
colourings of the path times `2` to the number of the remaining vertices.
-/

namespace U01M4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Colourings of `V` correspond to a colouring of the path positions together with a colouring
of the vertices off the path; the first component is the restriction along `p`. -/
noncomputable def splitEquiv {n : ℕ} (p : Fin n ↪ V) :
    (V → Bool) ≃ (Fin n → Bool) × ((↥(Set.range p)ᶜ) → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ Set.range p) (fun _ => Bool)).trans
    (Equiv.prodCongr
      ((Equiv.arrowCongr (Equiv.ofInjective p p.injective) (Equiv.refl Bool)).symm)
      (Equiv.refl _))

theorem splitEquiv_fst {n : ℕ} (p : Fin n ↪ V) (π : V → Bool) :
    (splitEquiv p π).1 = π ∘ p := by
  funext i
  simp [splitEquiv, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr, Equiv.ofInjective_apply]

theorem card_filter_split {n : ℕ} (p : Fin n ↪ V) (P : (Fin n → Bool) → Prop) :
    (Finset.univ.filter (fun π : V → Bool => P (π ∘ p))).card * 2 ^ n =
      Fintype.card (V → Bool) * (Finset.univ.filter P).card := by
  have h1 : (Finset.univ.filter (fun π : V → Bool => P (π ∘ p))).card =
      (Finset.univ.filter P).card * 2 ^ Fintype.card (↥(Set.range p)ᶜ) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have e : {π : V → Bool // P (π ∘ p)} ≃
        {x : (Fin n → Bool) × ((↥(Set.range p)ᶜ) → Bool) // P x.1} :=
      Equiv.subtypeEquiv (splitEquiv p) (fun π => by rw [splitEquiv_fst])
    rw [Fintype.card_congr e]
    have e2 : {x : (Fin n → Bool) × ((↥(Set.range p)ᶜ) → Bool) // P x.1} ≃
        {a : Fin n → Bool // P a} × ((↥(Set.range p)ᶜ) → Bool) :=
      { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
        invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [Fintype.card_congr e2, Fintype.card_prod]
    simp [Fintype.card_fun]
  have h2 : Fintype.card V = n + Fintype.card (↥(Set.range p)ᶜ) := by
    have h3 := Fintype.card_congr (Equiv.sumCompl (fun v : V => v ∈ Set.range p))
    have h4 : Fintype.card (Set.range p) = n := by
      rw [Fintype.card_congr (Equiv.ofInjective p p.injective).symm]; simp
    rw [← h3, Fintype.card_sum, h4]; congr 1
  rw [h1]
  simp only [Fintype.card_fun, Fintype.card_bool, h2, pow_add]
  ring

end U01M4
