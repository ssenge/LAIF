import Mathlib
import MultiFactorSBDefs
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The set `Ĝ^M` of `M`-th powers of Dirichlet characters modulo `N`. -/
noncomputable def Ghat (N M : ℕ) : Finset (DirichletCharacter ℂ N) :=
  Finset.univ.image (fun χ : DirichletCharacter ℂ N => χ ^ M)

lemma subOrd_le_card_Ghat (N M : ℕ) [NeZero N] {n : ℕ} (c : Fin n → (ZMod N)ˣ) :
    subOrd (fun i => c i ^ M) ≤ (Ghat N M).card := by
  set Q : Subgroup (ZMod N)ˣ := (powMonoidHom M : (ZMod N)ˣ →* (ZMod N)ˣ).range with hQ
  have h1 : subOrd (fun i => c i ^ M) ≤ Nat.card Q := by
    unfold subOrd
    apply Subgroup.card_le_of_le
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  refine h1.trans ?_
  have h2 : Nat.card (Q →* ℂˣ) = Nat.card Q :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ
  rw [← h2]
  have hfin : Finite (Q →* ℂˣ) := Nat.finite_of_card_ne_zero (by
    rw [h2]; exact Nat.card_pos.ne')
  have hsurj := MonoidHom.domRestrict_surjective (G := (ZMod N)ˣ) ℂ Q
  choose ext hext using fun ψ : Q →* ℂˣ => hsurj ψ
  let Ψ : (Q →* ℂˣ) → DirichletCharacter ℂ N := fun ψ => (MulChar.ofUnitHom (ext ψ)) ^ M
  have hΨ : Function.Injective Ψ := by
    intro ψ ψ' h
    ext ⟨q, g, rfl⟩
    have e1 : ∀ φ : Q →* ℂˣ, (φ ⟨(powMonoidHom M : (ZMod N)ˣ →* (ZMod N)ˣ) g, g, rfl⟩ : ℂ) =
        (Ψ φ : DirichletCharacter ℂ N) (g : ZMod N) := by
      intro φ
      have := congrArg (fun f => (f : Q →* ℂˣ) ⟨(powMonoidHom M : (ZMod N)ˣ →* (ZMod N)ˣ) g, g, rfl⟩)
        (hext φ)
      simp only [MonoidHom.domRestrictHom_apply] at this
      simp only [Ψ, MulChar.pow_apply_coe]
      rw [← this]
      simp [MonoidHom.domRestrict_apply, map_pow, MulChar.ofUnitHom_coe]
    rw [e1 ψ, e1 ψ', h]
  have : Nat.card (Q →* ℂˣ) ≤ Nat.card (Set.range Ψ) := by
    rw [Nat.card_range_of_injective hΨ]
  refine this.trans ?_
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset (Ghat N M)]
  apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
  rintro _ ⟨ψ, rfl⟩
  simp only [Ghat, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨_, rfl⟩

end MultiFactor
