import U12L16_Basis
/-! # Bound for the periods at every place of `F`

Every embedding of `F` into `C` extends to an embedding of `K`, so `|σ(η_i)| ≤ f` for all complex
embeddings `σ` of `F`. -/
open Classical CycD NumberField

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

/-- Every ring homomorphism `F → C` extends to `K → C`. -/
lemma exists_extend (F : IntermediateField ℚ K) (σ : F →+* ℂ) :
    ∃ τ : K →+* ℂ, ∀ x : F, τ (x : K) = σ x := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Algebra.IsAlgebraic F K := inferInstance
  let τ : K →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨τ.toRingHom, fun x => ?_⟩
  have := τ.commutes x
  exact this

/-- `|σ(η_i)| ≤ f` for every complex embedding `σ` of `F`. -/
theorem norm_etaF_le (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ)
    (σ : Ffix p (K := K) H →+* ℂ) : ‖σ (etaF p ζ hζ g H i)‖ ≤ (Nat.card H : ℝ) := by
  obtain ⟨τ, hτ⟩ := exists_extend (Ffix p (K := K) H) σ
  rw [← hτ]
  exact norm_eta_le p τ ζ hζ g H i

end U12L16
