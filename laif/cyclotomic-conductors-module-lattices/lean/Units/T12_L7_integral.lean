import Mathlib
import Targets.LatDefs

/-!
# Unit T12_L7_integral: Lemma 7, the descended form has values in `O`

Mathematics.  `F' ⊆ F`, `θ ∈ O_F`, `d b_j ∈ O_F` for the dual basis `b_j` of `1, θ, ...` (`T12_L7_different`), `M` an
`O_F`-stable subgroup of `V` and `T'` a form on `Res V` with values in `O_{F'}` on `M × M`.  Then
`T(x, y) = d^2 Σ T'(θ^j x, θ^l y) b_j b_l ∈ O_F` for `x, y ∈ M`: `θ^j x ∈ M`, `T'(θ^j x, θ^l y) ∈ O_{F'} ⊆ O_F` and
`d^2 b_j b_l = (d b_j)(d b_l) ∈ O_F`.  Proof: README, Lemma 7 (values in `O`).
-/

open Targets NumberField

namespace Targets

theorem lemma7_integral {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] {r : ℕ} (θ : 𝓞 F) (b : Fin r → F) (d : ℕ)
    (hb : ∀ j, ∃ z : 𝓞 F, (z : F) = (d : F) * b j) (M : Submodule ℤ V) (hM : IsOStable F M)
    (T' : ResV F' F V →ₗ[F'] ResV F' F V →ₗ[F'] F')
    (hT' : ∀ x ∈ M, ∀ y ∈ M, ∃ u : 𝓞 F', (u : F') = T' x y) (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
    ∃ z : 𝓞 F, (z : F) = descentForm (F' := F') d (θ : F) b T' x y := by
  have hbi : ∀ j, IsIntegral ℤ ((d : F) * b j) := fun j => by
    obtain ⟨z, hz⟩ := hb j
    rw [← hz]; exact z.isIntegral_coe
  have key : IsIntegral ℤ (descentForm (F' := F') d (θ : F) b T' x y) := by
    unfold descentForm
    have : (d : F) ^ 2 * ∑ j : Fin r, ∑ l : Fin r,
        algebraMap F' F (T' (show ResV F' F V from (θ : F) ^ (j : ℕ) • x)
          (show ResV F' F V from (θ : F) ^ (l : ℕ) • y)) * (b j * b l) =
        ∑ j : Fin r, ∑ l : Fin r,
        algebraMap F' F (T' (show ResV F' F V from (θ : F) ^ (j : ℕ) • x)
          (show ResV F' F V from (θ : F) ^ (l : ℕ) • y)) * (((d : F) * b j) * ((d : F) * b l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [this]
    refine IsIntegral.sum _ fun j _ => IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ ((hbi j).mul (hbi l))
    have h1 : (θ : F) ^ (j : ℕ) • x ∈ M := by
      have := hM (θ ^ (j : ℕ)) x hx
      simpa using this
    have h2 : (θ : F) ^ (l : ℕ) • y ∈ M := by
      have := hM (θ ^ (l : ℕ)) y hy
      simpa using this
    obtain ⟨u, hu⟩ := hT' _ h1 _ h2
    rw [← hu]
    exact IsIntegral.algebraMap u.isIntegral_coe
  exact ⟨⟨_, key⟩, rfl⟩

/-- Non-vacuity: for `V = F = F' = Q`, `θ = 1`, `b_0 = 1`, `d = 3`, `T'(x, y) = x y`, the value `d^2 b_0^2 x y = 9 x y` is
an integer for integer `x, y`; if `d b_0` is not integral (`b_0 = 1/(2d)`) the value `d^2 b_0^2 = 1/4` is not an
integer. -/
theorem lemma7_integral_content :
    (∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ 2 * (1 * 1)) ∧ ¬ ∃ z : ℤ, (z : ℚ) = 1 / 4 := by
  refine ⟨⟨9, by norm_num⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h1 : (4 * z : ℚ) = 1 := by rw [hz]; norm_num
  have h2 : (4 * z : ℤ) = 1 := by exact_mod_cast h1
  omega

end Targets
