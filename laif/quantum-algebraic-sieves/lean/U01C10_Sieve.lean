import Mathlib
import U01C10_Tools
import U01C10_Run

/-!
Sieve and cancellation, abstractly: summing over all subsets `I` of a label set the terms avoiding
`I` gives the terms with full label set; if the terms that are not good are paired off by a fixed
point free involution preserving the monomial, only the good terms remain; if the good monomials are
pairwise distinct the run vanishes without a good term and is nonzero at half of the points of a
large field otherwise.
-/

open Finset

namespace U01C10

variable {X K σ : Type*} [DecidableEq K] [DecidableEq σ] [Fintype σ]

/-- Value of a monomial at a point. -/
def monVal {F : Type*} [CommRing F] (μ : σ →₀ ℕ) (p : σ → F) : F := ∏ i, p i ^ (μ i)

/-- The run value of a labeled family: the sum over all subsets `I` of the label set `K'` of the
monomial values of the terms whose label set avoids `I`. -/
def sieveVal {F : Type*} [CommRing F] (K' : Finset K) (Xs : Finset X) (S : X → Finset K)
    (μ : X → σ →₀ ℕ) (p : σ → F) : F :=
  ∑ I ∈ K'.powerset, ∑ x ∈ Xs.filter (fun x => Disjoint (S x) I), monVal (μ x) p

/-- Sieve with cancellation: if the full label terms that are not good are paired off, the run value
is the sum over the good full label terms. -/
theorem sieveVal_eq {F : Type*} [CommRing F] [CharP F 2] (K' : Finset K) (Xs : Finset X)
    (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ K') (μ : X → σ →₀ ℕ) (good : X → Prop)
    [DecidablePred good] (φ : X → X)
    (hmem : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ∈ Xs ∧ S (φ x) = K' ∧ ¬ good (φ x))
    (hinv : ∀ x ∈ Xs, S x = K' → ¬ good x → φ (φ x) = x)
    (hne : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ≠ x)
    (hm : ∀ x ∈ Xs, S x = K' → ¬ good x → μ (φ x) = μ x) (p : σ → F) :
    sieveVal K' Xs S μ p
      = ∑ x ∈ Xs.filter (fun x => S x = K' ∧ good x), monVal (μ x) p := by
  classical
  unfold sieveVal
  rw [label_sieve K' Xs S hS (fun x => monVal (μ x) p)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Xs.filter (fun x => S x = K'))
    (fun x => good x) (fun x => monVal (μ x) p)
  have hz : ∑ x ∈ (Xs.filter (fun x => S x = K')).filter (fun x => ¬ good x),
      monVal (μ x) p = 0 := by
    refine pairing_sum _ φ ?_ ?_ ?_ _ ?_
    · intro x hx
      simp only [mem_filter] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      obtain ⟨a, b, c⟩ := hmem x h1 h2 h3
      exact ⟨⟨a, b⟩, c⟩
    · intro x hx
      simp only [mem_filter] at hx
      exact hinv x hx.1.1 hx.1.2 hx.2
    · intro x hx
      simp only [mem_filter] at hx
      exact hne x hx.1.1 hx.1.2 hx.2
    · intro x hx
      simp only [mem_filter] at hx
      rw [hm x hx.1.1 hx.1.2 hx.2]
  rw [hz, add_zero] at hsplit
  rw [← hsplit, Finset.filter_filter]

end U01C10
