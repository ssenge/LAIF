import Mathlib
import U01C2_Main

/-!
Non-vacuity of the main statement: the search hypothesis can hold, the sieve hypothesis holds for
suitable coefficient polynomials, and all hypotheses of the main theorem hold for the complete graph
on six vertices with unit weights.  Without the sieve hypothesis the test can be blind: for zero
coefficients no subset is marked although a tour exists.
-/

open Finset
open scoped Classical

namespace U01C2

/-- The statement of the search hypothesis is satisfiable. -/
theorem BBHT_exists : ∃ c₀ : ℝ, BBHT c₀ := by
  refine ⟨1, one_pos, fun q M hM _ => ?_⟩
  obtain ⟨z, hz⟩ := hM
  refine ⟨⟨Unit, fun _ => 1, fun _ => 0, fun _ => z⟩, ?_⟩
  refine ⟨fun _ => zero_le_one, by simp, fun _ => hz, ?_⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_zero, mul_zero]
  positivity

variable {n : ℕ} [NeZero n]

/-- Constant polynomials recording the existence of an admissible tour satisfy the properties of the
sieve coefficients. -/
theorem sieveCoeffs_exists (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w v : ℕ)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) :
    ∃ c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2), SieveCoeffs G ℓ w v c := by
  refine ⟨fun S j => if (∃ e, IsTour G e ∧ tourWt ℓ e = j ∧ Admissible e S) then 1 else 0,
    ⟨fun S j h => by simp [h], fun S j h => by simp [h], fun S j => ?_, fun S j hj => ?_⟩⟩
  · split_ifs <;> simp
  · have : ¬ ∃ e, IsTour G e ∧ tourWt ℓ e = j ∧ Admissible e S := by
      rintro ⟨e, he, hj', -⟩
      have := hwt e he
      omega
    simp [this]

/-- The complete graph on six vertices with unit weights: a tour exists. -/
theorem k6_tour : IsTour (⊤ : SimpleGraph (Fin 6)) (Equiv.refl (Fin 6)) := by
  intro i
  simp only [Equiv.refl_apply, SimpleGraph.top_adj]
  revert i; decide

theorem k6_weight (e : Fin 6 ≃ Fin 6) : tourWt (fun _ _ => 1) e = 6 := by
  simp [tourWt]

/-- Without the sieve hypothesis the test can be blind: zero coefficients are not sieve
coefficients for the complete graph on six vertices. -/
theorem zero_not_sieve (v : ℕ) :
    ¬ SieveCoeffs (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 v (fun _ _ => 0) := by
  intro h
  have hS : Admissible (Equiv.refl (Fin 6)) ({0, 1, 3} : Finset (Fin 6)) := by
    unfold Admissible
    refine ⟨by decide, ?_⟩
    decide
  exact h.complete {0, 1, 3} 6 ⟨Equiv.refl _, k6_tour, k6_weight _, hS⟩ rfl

/-- All hypotheses of the main theorem hold for the complete graph on six vertices. -/
theorem tsp_claim_k6 : ∃ c₀ : ℝ, BBHT c₀ ∧ ∃ (c : Finset (Fin 6) → ℕ → MvPolynomial (Fin 0) (ZMod 2)),
    SieveCoeffs (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 0 c ∧
    (∃ p : ℤ → ℝ,
      ((¬ ∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e) → ∀ W, p W = 0) ∧
      ((∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e) →
        OneSided p ((6 : ℕ) : ℤ) (1 / (3 * numTests 6)) ∧
        searchE p (fun x => if ((6 : ℕ) : ℤ) ≤ x then 1 else 0) (Nat.clog 2 (6 + 1)) (-1) 6 = 1 ∧
        2 / 3 ≤ p 6 * searchE p (fun x => if x = ((6 : ℕ) : ℤ) then 1 else 0)
          (Nat.clog 2 (6 + 1)) (-1) 6)) := by
  obtain ⟨c₀, hB⟩ := BBHT_exists
  obtain ⟨c, hc⟩ := sieveCoeffs_exists (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 0
    (fun e _ => (k6_weight e).le)
  refine ⟨c₀, hB, c, hc, ?_⟩
  have := tsp_claim hB (n := 6) (by norm_num) ⊤ (fun _ _ => 1) 6 (by norm_num)
    (fun e _ => (k6_weight e).le) 6 (by norm_num) (by norm_num) 0 c hc 6
    (fun e _ => (k6_weight e).ge) (fun _ => ⟨Equiv.refl _, k6_tour, k6_weight _⟩) 1 1 le_rfl
  exact this.1

end U01C2
