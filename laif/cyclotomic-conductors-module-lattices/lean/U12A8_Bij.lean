import Mathlib
import U12A8_Space

/-!
# The bijection between solutions and lattice points near the target

A pair `(s̃, ẽ)` with `u ≡ A s̃ + ẽ (mod q)` corresponds to the point `(s̃, u - ẽ)` of `Λ_A`, and the distance from
`(s̃, u - ẽ)` to the target `(0, u)` equals the norm of `(s̃, ẽ)`.
-/

open NumberField RingOfIntegers U12L13

namespace U12A8

variable (K : Type*) [Field K] [NumberField K] (q : ℕ) {d m : ℕ}

/-- The solutions `(s̃, ẽ)` of `u ≡ A s̃ + ẽ` of weighted norm at most `ρ`. -/
def Sols (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ω ρ : ℝ) :
    Set ((Fin d → 𝓞 K) × (Fin m → 𝓞 K)) :=
  {p | (∀ i, Ideal.Quotient.mk (qI K q) (u i) =
      (A.mulVec (fun j => Ideal.Quotient.mk (qI K q) (p.1 j)) + fun i => Ideal.Quotient.mk (qI K q) (p.2 i)) i) ∧
    Real.sqrt (NrmW K ω p.1 p.2) ≤ ρ}

/-- The points of `Λ_A` within weighted distance `ρ` of the target `t = (0, u)`. -/
def Close (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ω ρ : ℝ) :
    Set ((Fin d → 𝓞 K) × (Fin m → 𝓞 K)) :=
  {p | p ∈ LamSet K q A ∧ Real.sqrt (NrmW K ω p.1 (u - p.2)) ≤ ρ}

/-- `(12.1)`: `(s̃, ẽ) ↦ (s̃, u - ẽ)` is a bijection from the solutions onto the points of `Λ_A` within `ρ` of
`t = (0, u)`. -/
def solutions_bij (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ω ρ : ℝ) :
    Sols K q A u ω ρ ≃ Close K q A u ω ρ where
  toFun p := ⟨(p.1.1, u - p.1.2), by
    obtain ⟨⟨p1, p2⟩, h1, h2⟩ := p
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      simp only [Pi.sub_apply, map_sub, this, Pi.add_apply]
      ring
    · simpa using h2⟩
  invFun p := ⟨(p.1.1, u - p.1.2), by
    obtain ⟨⟨p1, p2⟩, h1, h2⟩ := p
    refine ⟨fun i => ?_, h2⟩
    have := h1 i
    simp only [Pi.sub_apply, map_sub, Pi.add_apply, this]
    ring⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem solutions_bij_apply (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) (u : Fin m → 𝓞 K) (ω ρ : ℝ)
    (p : Sols K q A u ω ρ) : ((solutions_bij K q A u ω ρ p : Close K q A u ω ρ) : _) = (p.1.1, u - p.1.2) := rfl

end U12A8
