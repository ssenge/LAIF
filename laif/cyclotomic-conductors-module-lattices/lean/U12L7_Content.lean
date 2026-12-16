import Mathlib
import U12L7_Main
open Finset Module TensorProduct

/-!
# Lemma 7 (descent of forms): non-vacuity

The hypotheses of `lemma7_global` and `lemma7_places` hold together for `F' = F = ℚ`, `M = ℚ × ℚ`,
`θ = 1`, `d = 1`, `O' = O = ℤ` and `T'` the standard dot product.  The conclusion fails when symmetry of
`T'` or integrality of `T'` on `Λ` is dropped.
-/

namespace U12L7

namespace Content

/-- The power basis `1` of `ℚ` over `ℚ`. -/
noncomputable def pbQ : PowerBasis ℚ ℚ where
  gen := 1
  dim := 1
  basis := Basis.singleton (Fin 1) ℚ
  basis_eq_pow := by intro i; simp

lemma pbQ_dim : pbQ.dim = 1 := rfl

@[simp] lemma pbQ_gen : pbQ.gen = 1 := rfl

@[simp] lemma card_Q : (Finset.univ : Finset (Fin pbQ.dim)).card = 1 := by
  rw [Finset.card_univ, Fintype.card_fin]; rfl

lemma dual_Q : IsDualBasis pbQ (fun _ => (1 : ℚ)) := by
  intro i j
  have : i = j := by
    apply Fin.ext
    have := i.2; have := j.2; have := pbQ_dim; omega
  subst this
  have h1 : Algebra.trace ℚ ℚ ((1 : ℚ) * pbQ.gen ^ (i : ℕ)) = 1 := by simp
  rw [h1, if_pos rfl]

/-- The dot product on `ℚ × ℚ`. -/
def dot : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- A non-symmetric form. -/
def skew : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

lemma descent_Q (B : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ) (x y : ℚ × ℚ) :
    descent pbQ (fun _ => (1 : ℚ)) 1 B x y = B x y := by
  simp only [descent, pbQ_gen, pow_zero, one_pow, mul_one, one_smul, smul_eq_mul, Finset.sum_const, card_Q]
  simp

/-- The ring of integers `ℤ` of `ℚ`. -/
abbrev Z : Subring ℚ := (Int.castRingHom ℚ).range

/-- All hypotheses of the global part of Lemma 7 hold in this instance, so its conclusion holds. -/
theorem lemma7_global_instance :
    ∃ T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ, (∀ x y, T x y = T y x) ∧
      ∀ x ∈ Set.range (fun p : ℤ × ℤ => ((p.1 : ℚ), (p.2 : ℚ))),
        ∀ y ∈ Set.range (fun p : ℤ × ℤ => ((p.1 : ℚ), (p.2 : ℚ))), T x y ∈ Z := by
  obtain ⟨hdiff, hOF, hemb⟩ := CycB.dualTimesConductorIntegral_rat
  obtain ⟨T, -, hs, hi⟩ := lemma7_global (F' := ℚ) (F := ℚ) (M := ℚ × ℚ) Z Z pbQ (fun _ => 1) dual_Q 1
    hOF hOF
    (by
      intro y hy
      refine ⟨fun _ => y, fun _ => hy, ?_⟩
      simp
      rw [pbQ_dim]; simp)
    (by simp [pbQ])
    hemb hdiff dot
    (by intro x y; simp [dot]; ring)
    (Set.range (fun p : ℤ × ℤ => ((p.1 : ℚ), (p.2 : ℚ))))
    (by
      rintro a ⟨m, rfl⟩ x ⟨⟨p, q⟩, rfl⟩
      exact ⟨⟨m * p, m * q⟩, by simp [Prod.smul_def]⟩)
    (by
      rintro x ⟨⟨p, q⟩, rfl⟩ y ⟨⟨p', q'⟩, rfl⟩
      exact ⟨p * p' + q * q', by simp [dot]⟩)
  exact ⟨T, hs, hi⟩

/-- Without symmetry of `T'` the form `T` is not symmetric. -/
theorem fails_without_symmetry :
    ¬ ∀ x y : ℚ × ℚ, descent pbQ (fun _ => (1 : ℚ)) 1 skew x y = descent pbQ (fun _ => (1 : ℚ)) 1 skew y x := by
  intro h
  have := h (1, 0) (0, 1)
  rw [descent_Q, descent_Q] at this
  simp [skew] at this

/-- Without integrality of `T'` on `Λ` the values of `T` need not lie in `O`. -/
theorem fails_without_integrality :
    ¬ ∀ x ∈ Set.range (fun p : ℤ × ℤ => ((p.1 : ℚ), (p.2 : ℚ))),
      ∀ y ∈ Set.range (fun p : ℤ × ℤ => ((p.1 : ℚ), (p.2 : ℚ))),
        descent pbQ (fun _ => (1 : ℚ)) 1 ((1 / 2 : ℚ) • dot) x y ∈ Z := by
  intro h
  have := h (1, 0) ⟨(1, 0), by simp⟩ (1, 0) ⟨(1, 0), by simp⟩
  rw [descent_Q] at this
  obtain ⟨z, hz⟩ := this
  simp [dot] at hz
  have h2 : (2 : ℚ) * z = 1 := by linarith
  have h3 : (2 * z : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- The places of `ℚ` over its standard real place. -/
noncomputable def placesQ : Places (F' := ℚ) (F := ℚ) (Rat.castHom ℝ) where
  ι := Unit
  ev := fun _ => Rat.castHom ℝ
  above := fun _ => by ext; simp
  trace := fun x => by simp

/-- The place claim holds in this instance, for the standard real place of `ℚ`. -/
theorem places_instance : PlaceClaim pbQ (fun _ => (1 : ℚ)) 1 dot placesQ :=
  lemma7_places pbQ (fun _ => (1 : ℚ)) dual_Q 1 dot placesQ

end Content
end U12L7
