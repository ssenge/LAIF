import Mathlib

/-!
# Summing over the extensions of embeddings

For a finite extension of number fields `L ⊆ K`, every embedding of `L` into `ℂ` has exactly
`[K : L]` extensions to `K`, so a sum over the embeddings of `K` of a function of the restriction
equals `[K : L]` times the sum over the embeddings of `L`.
-/

namespace Units

open scoped NumberField

open scoped Classical in
theorem card_fiber_restrict (L K : Type*) [Field L] [Field K] [NumberField L] [NumberField K]
    [Algebra L K] (τ : L →+* ℂ) :
    Fintype.card {σ : K →+* ℂ // σ.comp (algebraMap L K) = τ} = Module.finrank L K := by
  letI : Algebra L ℂ := τ.toAlgebra
  have : FiniteDimensional L K := Module.Finite.of_restrictScalars_finite ℚ L K
  rw [← AlgHom.card L K ℂ]
  let e : {σ : K →+* ℂ // σ.comp (algebraMap L K) = τ} ≃ (K →ₐ[L] ℂ) :=
    { toFun := fun σ => { σ.1 with commutes' := fun x => RingHom.congr_fun σ.2 x }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext fun x => σ.commutes x⟩
      left_inv := fun σ => rfl
      right_inv := fun σ => rfl }
  exact Fintype.card_congr e

theorem sum_restrict (L K : Type*) [Field L] [Field K] [NumberField L] [NumberField K]
    [Algebra L K] (f : (L →+* ℂ) → ℂ) :
    ∑ σ : K →+* ℂ, f (σ.comp (algebraMap L K)) =
      (Module.finrank L K : ℂ) * ∑ τ : L →+* ℂ, f τ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : K →+* ℂ => σ.comp (algebraMap L K)) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => σ.comp (algebraMap L K) = τ),
      f (σ.comp (algebraMap L K)) = f τ := fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← card_fiber_restrict L K τ, Fintype.card_subtype]

end Units
