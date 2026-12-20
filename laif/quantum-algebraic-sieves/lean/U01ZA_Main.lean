import U01ZA_Sieve

/-!
The Hamiltonicity and minimum tour weight theorems without a sieve hypothesis.

The coefficient family is the chosen family of `U01ZA_Sieve`, so the graded sieve property is a
proved fact for every graph.
-/

namespace U01ZA
noncomputable section
open Finset U01Y U01CM U01C2 U01C8
open scoped Classical

variable {n v : ℕ} [NeZero n] {c : Parts}

/-- Undirected Hamiltonicity with balanced splits and three trials, with the sieve property of the
coefficients proved. -/
theorem C1_of_proved (a d : ℕ) (G : SimpleGraph (Fin n)) (h : Costs c (poly a d n)) :
    TourSieve G (fun _ _ => 0) 0 (hamCoeff G v) ∧
    Decision (hamTest G (hamCoeff G v)) (cycle n).P (∃ e, IsTour G e) ∧
    queries (cycle n).P 3 ≤ (hamCost (allowance c) n).queries ∧
    Fits (hamCost (allowance c) n) (poly a d n) 3 (cycle n).P
      (grid n * (cycleFactor n * newBase ^ n)) :=
  ⟨hamCoeff_sieve G v, U01Q1.C1_free a d G (hamCoeff G v) (hamCoeff_sieve G v) h⟩

/-- Minimum tour weight with one-sided threshold tests, with the sieve property of the
coefficients proved. -/
theorem C2_of_proved (a d : ℕ) (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ)
    (w : ℕ) (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w)
    (h : Costs c (poly a d (n + Nat.clog 2 (w + 1)))) :
    TourSieve G ℓ w (tourCoeff G ℓ w v hwt) ∧
    Optimum G ℓ w (threshold G ℓ w (tourCoeff G ℓ w v hwt)) ∧
    queries (cycle n).P (tspTrials w) ≤ (tsp (allowance c) n w).queries ∧
    ThresholdBudget w ∧ Fits (tsp (allowance c) n w) (poly a d (n + Nat.clog 2 (w + 1)))
      (tspTrials w) (cycle n).P (tspFactor n * U01C9.tspCost (max 1 (w : ℝ)) n) :=
  ⟨tourCoeff_sieve G ℓ w v hwt,
    U01Q1.C2_free a d G ℓ w hwt (tourCoeff G ℓ w v hwt) (tourCoeff_sieve G ℓ w v hwt) h⟩

/-- Concrete instance: the six-vertex complete graph with unit lengths, bound six, unit costs. -/
theorem C2_of_proved_k6 (h : Costs unitCosts (poly 0 0 (6 + Nat.clog 2 (6 + 1)))) :
    TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6
      (tourCoeff (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 0 (fun e _ => (k6_weight e).le)) :=
  (C2_of_proved (v := 0) 0 0 (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6
    (fun e _ => (k6_weight e).le) h).1

/-- Concrete instance of the Hamiltonicity statement on the empty graph on six vertices. -/
theorem C1_of_proved_empty (h : Costs unitCosts (poly 0 0 6)) :
    Decision (hamTest (⊥ : SimpleGraph (Fin 6)) (hamCoeff (⊥ : SimpleGraph (Fin 6)) 0))
      (cycle 6).P (∃ e, IsTour (⊥ : SimpleGraph (Fin 6)) e) :=
  (C1_of_proved (v := 0) 0 0 (⊥ : SimpleGraph (Fin 6)) h).2.1

end
end U01ZA
