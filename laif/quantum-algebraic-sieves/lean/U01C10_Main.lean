import Mathlib
import U01C10_Tools
import U01C10_Run
import U01C10_Sieve

/-!
Abstract run theorem for the algebraic sieves. A run is the sieve value of a labeled family. If no
good term with full label set exists, the run is zero at every point of every field of characteristic
two. If one exists, the good monomials are pairwise distinct of degree at most `D` and the field has
at least `2 D` elements, the run is nonzero at at least half of the points.
-/

open Finset

namespace U01C10

variable {X K σ : Type*} [DecidableEq K] [DecidableEq σ] [Fintype σ]

/-- The good terms with full label set. -/
def goodSet (K' : Finset K) (Xs : Finset X) (S : X → Finset K) (good : X → Prop)
    [DecidablePred good] : Finset X :=
  Xs.filter (fun x => S x = K' ∧ good x)

theorem sieveVal_eq_monoVal {F : Type*} [CommRing F] [CharP F 2] (K' : Finset K) (Xs : Finset X)
    (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ K') (μ : X → σ →₀ ℕ) (good : X → Prop)
    [DecidablePred good] (φ : X → X)
    (hmem : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ∈ Xs ∧ S (φ x) = K' ∧ ¬ good (φ x))
    (hinv : ∀ x ∈ Xs, S x = K' → ¬ good x → φ (φ x) = x)
    (hne : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ≠ x)
    (hm : ∀ x ∈ Xs, S x = K' → ¬ good x → μ (φ x) = μ x) (p : σ → F) :
    sieveVal K' Xs S μ p = monoVal (goodSet K' Xs S good) μ p := by
  rw [sieveVal_eq K' Xs S hS μ good φ hmem hinv hne hm p]
  rfl

/-- **Run theorem.** Part one: no good term, run zero everywhere. Part two: with a good term, distinct
monomials of degree at most `D` and `2 D ≤ |F|`, the run is nonzero at at least half of the points. -/
theorem run_theorem {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (K' : Finset K) (Xs : Finset X) (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ K')
    (μ : X → σ →₀ ℕ) (good : X → Prop) [DecidablePred good] (φ : X → X)
    (hmem : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ∈ Xs ∧ S (φ x) = K' ∧ ¬ good (φ x))
    (hinv : ∀ x ∈ Xs, S x = K' → ¬ good x → φ (φ x) = x)
    (hne : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ≠ x)
    (hm : ∀ x ∈ Xs, S x = K' → ¬ good x → μ (φ x) = μ x)
    (hinj : Set.InjOn μ (goodSet K' Xs S good)) (D : ℕ)
    (hD : ∀ x ∈ goodSet K' Xs S good, (μ x).sum (fun _ e => e) ≤ D) :
    ((goodSet K' Xs S good = ∅) → ∀ p : σ → F, sieveVal K' Xs S μ p = 0) ∧
    ((goodSet K' Xs S good).Nonempty → 2 * D ≤ Fintype.card F →
      Fintype.card F ^ Fintype.card σ ≤
        2 * (Finset.univ.filter (fun p : σ → F => sieveVal K' Xs S μ p ≠ 0)).card) := by
  have h : ∀ p : σ → F, sieveVal K' Xs S μ p = monoVal (goodSet K' Xs S good) μ p :=
    sieveVal_eq_monoVal K' Xs S hS μ good φ hmem hinv hne hm
  refine ⟨fun h0 p => ?_, fun hn hF => ?_⟩
  · rw [h p, h0]; exact run_zero (F := F) μ p
  · simp_rw [h]
    exact run_half _ μ hinj hn D hD hF

/-! ### Non-vacuity -/

/-- A concrete instance in which all hypotheses hold: one term with empty label set over the field
with two elements; the run is nonzero at a point. -/
example : ∃ p : Unit → ZMod 2,
    sieveVal (∅ : Finset ℕ) ({0} : Finset ℕ) (fun _ => ∅) (fun _ => Finsupp.single () 1) p
      ≠ 0 := by
  refine ⟨fun _ => 1, ?_⟩
  simp [sieveVal, monVal]

/-- Dropping distinctness of the monomials: two equal monomials cancel in characteristic two and the
run is zero at every point although two good terms exist. -/
example : ∀ p : Unit → ZMod 2,
    sieveVal (∅ : Finset ℕ) ({0, 1} : Finset ℕ) (fun _ => ∅) (fun _ => Finsupp.single () 1) p
      = 0 := by
  intro p
  simp [sieveVal, monVal]
  left; decide

end U01C10
