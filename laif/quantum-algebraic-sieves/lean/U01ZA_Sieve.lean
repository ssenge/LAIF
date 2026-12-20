import U01Q1_Main
import U01C2_NonVac

/-!
Existence of the graded sieve coefficients for every graph.

For a graph `G` on `Fin n`, edge lengths `ℓ`, a weight bound `w` and `v` variables, the
coefficient family `c S j = 1` if some tour of weight `j` is admissible for `S`, and `c S j = 0`
otherwise, satisfies the four defining properties of `SieveCoeffs`: it vanishes without an
admissible tour, it is nonzero with one, it has total degree at most `n`, and it vanishes beyond
the weight bound.  The bound `w` on the weights of all tours is necessary: a tour of weight above
`w` would force a coefficient above `w` to be nonzero and zero at once.
-/

namespace U01ZA
noncomputable section
open Finset U01Y U01C2
open scoped Classical

variable {n : ℕ} [NeZero n]

/-- Graded coefficients exist for every graph whose tours all weigh at most `w`. -/
theorem tourSieve_exists (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w v : ℕ)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) :
    ∃ p : Coeff n v, TourSieve G ℓ w p :=
  U01C2.sieveCoeffs_exists G ℓ w v hwt

/-- Graded coefficients at zero weight exist for every graph. -/
theorem tourSieve_exists_zero (G : SimpleGraph (Fin n)) (v : ℕ) :
    ∃ p : Coeff n v, TourSieve G (fun _ _ => 0) 0 p :=
  tourSieve_exists G _ 0 v (fun e _ => by simp [tourWt])

/-- A chosen coefficient family for a graph with all tours of weight at most `w`. -/
def tourCoeff (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w v : ℕ)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) : Coeff n v :=
  Classical.choose (tourSieve_exists G ℓ w v hwt)

theorem tourCoeff_sieve (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w v : ℕ)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) :
    TourSieve G ℓ w (tourCoeff G ℓ w v hwt) :=
  Classical.choose_spec (tourSieve_exists G ℓ w v hwt)

/-- A chosen zero-weight coefficient family. -/
def hamCoeff (G : SimpleGraph (Fin n)) (v : ℕ) : Coeff n v :=
  tourCoeff G (fun _ _ => 0) 0 v (fun e _ => by simp [tourWt])

theorem hamCoeff_sieve (G : SimpleGraph (Fin n)) (v : ℕ) :
    TourSieve G (fun _ _ => 0) 0 (hamCoeff G v) :=
  tourCoeff_sieve _ _ _ _ _

/-- Concrete instance: the complete graph on six vertices with unit lengths and bound six. -/
theorem tourSieve_k6 (v : ℕ) :
    ∃ p : Coeff 6 v, TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 p :=
  tourSieve_exists _ _ 6 v (fun e _ => (k6_weight e).le)

/-- The weight bound cannot be dropped: on the complete graph on six vertices with unit lengths
and bound five, every tour weighs six and no coefficient family exists. -/
theorem tourSieve_needs_bound (v : ℕ) :
    ¬ ∃ p : Coeff 6 v, TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 5 p := by
  rintro ⟨p, hp⟩
  have hs : SieveCoeffs (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 5 v p := hp
  have hadm : Admissible (Equiv.refl (Fin 6)) ({0, 1, 3} : Finset (Fin 6)) := by
    unfold Admissible nOne mLab; constructor <;> decide
  have h1 := hs.complete {0, 1, 3} 6 ⟨Equiv.refl _, k6_tour, k6_weight _, hadm⟩
  exact h1 (hs.support _ _ (by norm_num))

end
end U01ZA
