import U01Y_Main
import U01C2_NonVac

/-!
Hamiltonian cycle and unit-weight tour realizations on six vertices,
together with the six-vertex path graph and zero-coefficient counterexamples.
-/

namespace U01Q2
noncomputable section
open Finset U01Y U01CM U01C2 U01C8
open scoped Classical

/-- Sieve coefficients exist for unweighted Hamiltonicity on the complete graph on six vertices. -/
theorem hamCoeffK6_exists :
    ∃ p : Coeff 6 0, TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 p :=
  sieveCoeffs_exists (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 0 (fun e _ => by simp [tourWt])

/-- Chosen zero-weight sieve coefficients for the complete graph on six vertices. -/
def hamCoeffK6 : Coeff 6 0 := Classical.choose hamCoeffK6_exists

/-- The chosen zero-weight coefficients for the complete graph on six vertices satisfy
`TourSieve`. -/
theorem hamCoeffK6_sieve :
    TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 hamCoeffK6 :=
  Classical.choose_spec hamCoeffK6_exists

/-- Sieve coefficients exist for unit edge weights on the complete graph on six vertices. -/
theorem tspCoeffK6_exists :
    ∃ p : Coeff 6 0, TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 p :=
  sieveCoeffs_exists (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 0 (fun e _ => (k6_weight e).le)

/-- Chosen unit-weight sieve coefficients for the complete graph on six vertices. -/
def tspCoeffK6 : Coeff 6 0 := Classical.choose tspCoeffK6_exists

/-- The chosen unit-weight coefficients for the complete graph on six vertices satisfy
`TourSieve`. -/
theorem tspCoeffK6_sieve :
    TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6 :=
  Classical.choose_spec tspCoeffK6_exists

/-- Sieve coefficients exist for unweighted Hamiltonicity on the path graph on six vertices. -/
theorem pathCoeff6_exists :
    ∃ p : Coeff 6 0, TourSieve (SimpleGraph.pathGraph 6) (fun _ _ => 0) 0 p :=
  sieveCoeffs_exists (SimpleGraph.pathGraph 6) (fun _ _ => 0) 0 0 (fun e _ => by simp [tourWt])

/-- Chosen zero-weight sieve coefficients for the path graph on six vertices. -/
def pathCoeff6 : Coeff 6 0 := Classical.choose pathCoeff6_exists

/-- The chosen zero-weight coefficients for the path graph on six vertices satisfy
`TourSieve`. -/
theorem pathCoeff6_sieve :
    TourSieve (SimpleGraph.pathGraph 6) (fun _ _ => 0) 0 pathCoeff6 :=
  Classical.choose_spec pathCoeff6_exists

/-- On the complete graph on six vertices, a tour exists, the three-trial Hamiltonicity test
accepts with probability at least 2/3 under [3, Lemma 2], and the query and circuit bounds hold
at unit primitive cost. -/
theorem ham_instance_K6
    (hb : U01Y.BBHT (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P) :
    Decision (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P
      (∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e) ∧
    2 / 3 ≤ accept (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P 3 ∧
    queries (cycle 6).P 3 ≤ (hamCost (allowance unitCosts) 6).queries ∧
    Fits (hamCost (allowance unitCosts) 6) 1 3 (cycle 6).P
      (grid 6 * (cycleFactor 6 * newBase ^ 6)) := by
  have hc1 := U01Y.C1 0 0 (⊤ : SimpleGraph (Fin 6)) hamCoeffK6 hamCoeffK6_sieve unit_costs hb
  exact ⟨hc1.1, hc1.1.2.2 ⟨Equiv.refl _, k6_tour⟩, hc1.2.1, hc1.2.2⟩

/-- On the complete graph on six vertices, a Hamiltonian cycle exists, the three-trial test
accepts with probability at least 2/3 under [3, Lemma 2], and increasing the scratch pool from
one to two qubits violates the qubit bound. -/
theorem C1_nonvacuity_K6
    (hb : U01Y.BBHT (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P) :
    TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 hamCoeffK6 ∧
    Costs unitCosts (poly 0 0 6) ∧
    (∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e) ∧
    2 / 3 ≤ accept (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P 3 ∧
    Witness (fun c =>
      Decision (hamTest (⊤ : SimpleGraph (Fin 6)) hamCoeffK6) (cycle 6).P
        (∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e) ∧
      queries (cycle 6).P 3 ≤ (hamCost (allowance c) 6).queries ∧
      Fits (hamCost (allowance c) 6) 1 3 (cycle 6).P
        (grid 6 * (cycleFactor 6 * newBase ^ 6))) := by
  have hi := ham_instance_K6 hb
  refine ⟨hamCoeffK6_sieve, unit_costs, ⟨Equiv.refl _, k6_tour⟩, hi.2.1, witness ?_ ?_⟩
  · exact ⟨hi.1, hi.2.2⟩
  · exact fun h => too_wide h.2.2

/-- On the complete graph on six vertices with unit edge weights, every tour has weight 6,
the threshold search finds optimum 6 with probability at least 2/3 under [3, Lemma 2], and
increasing the scratch pool from one to two qubits violates the qubit bound. -/
theorem tsp_instance_K6
    (hb : ThresholdSearch (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6) :
    (∀ e, IsTour (⊤ : SimpleGraph (Fin 6)) e → tourWt (fun _ _ => 1) e ≤ 6) ∧
    TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6 ∧
    Costs unitCosts (poly 0 0 (6 + Nat.clog 2 (6 + 1))) ∧
    Optimum (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6
      (threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6) ∧
    (∃ opt : ℕ, opt = 6 ∧
      (∃ e, IsTour (⊤ : SimpleGraph (Fin 6)) e ∧ tourWt (fun _ _ => 1) e = opt) ∧
      (∀ e, IsTour (⊤ : SimpleGraph (Fin 6)) e → opt ≤ tourWt (fun _ _ => 1) e) ∧
      OneSided (threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6) opt
        (1 / (3 * numTests 6)) ∧
      searchE (threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6)
        (fun x => if (opt : ℤ) ≤ x then 1 else 0) (Nat.clog 2 (6 + 1)) (-1) 6 = 1 ∧
      2 / 3 ≤ threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6 6 *
        searchE (threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6)
          (fun x => if x = (opt : ℤ) then 1 else 0) (Nat.clog 2 (6 + 1)) (-1) 6) ∧
    Witness (fun c =>
      Optimum (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6
        (threshold (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 tspCoeffK6) ∧
      queries (cycle 6).P (tspTrials 6) ≤ (tsp (allowance c) 6 6).queries ∧
      ThresholdBudget 6 ∧ Fits (tsp (allowance c) 6 6) 1 (tspTrials 6) (cycle 6).P
        (tspFactor 6 * U01C9.tspCost (max 1 ((6 : ℕ) : ℝ)) 6)) := by
  have hw : ∀ e, IsTour (⊤ : SimpleGraph (Fin 6)) e → tourWt (fun _ _ => 1) e ≤ 6 :=
    fun e _ => (k6_weight e).le
  have hc2 := U01Y.C2 0 0 (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) 6 hw tspCoeffK6
    tspCoeffK6_sieve unit_costs hb
  obtain ⟨opt, ⟨e, he, heq⟩, hmin, hos, hge, hsucc⟩ := hc2.1.2 ⟨Equiv.refl _, k6_tour⟩
  have hopt : opt = 6 := heq.symm.trans (k6_weight e)
  refine ⟨hw, tspCoeffK6_sieve, unit_costs, hc2.1,
    ⟨opt, hopt, ⟨e, he, heq⟩, hmin, hos, hge, hsucc⟩, witness hc2 ?_⟩
  exact fun h => too_wide h.2.2.2

/-- The path graph on six vertices has no Hamiltonian cycle because vertex 0 has degree one
while a cyclic ordering requires two distinct neighbors. -/
theorem pathGraph_no_tour : ¬ ∃ e, IsTour (SimpleGraph.pathGraph 6) e := by
  rintro ⟨e, he⟩
  let i : Fin 6 := e.symm 0
  have hi : e i = 0 := e.apply_symm_apply 0
  have h1 := he i
  rw [hi, SimpleGraph.pathGraph_adj] at h1
  have h2 := he ((finRotate 6).symm i)
  rw [(finRotate 6).apply_symm_apply i, hi, SimpleGraph.pathGraph_adj] at h2
  simp only [Fin.val_zero] at h1 h2
  have heq : e (finRotate 6 i) = e ((finRotate 6).symm i) :=
    Fin.ext (by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
  have hrot : finRotate 6 i = (finRotate 6).symm i := e.injective heq
  have hstep : finRotate 6 (finRotate 6 i) = i := by
    rw [hrot, (finRotate 6).apply_symm_apply i]
  have hne : ∀ k : Fin 6, finRotate 6 (finRotate 6 k) ≠ k := by decide
  exact hne i hstep

/-- On the path graph on six vertices the marked set of the Hamiltonicity test is empty, so
[3, Lemma 2] holds vacuously. -/
theorem pathGraph_bbht :
    U01Y.BBHT (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P := by
  have h := (tour_promise pathCoeff6_sieve 0 le_rfl).1
    (fun ⟨e, he, _⟩ => pathGraph_no_tour ⟨e, he⟩)
  exact (empty_test _ h).1 _

/-- On the path graph on six vertices, no tour exists, the three-trial Hamiltonicity test
accepts with probability 0, and the lower bound 2/3 does not hold. -/
theorem ham_failing_pathGraph
    (hb : U01Y.BBHT (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P) :
    TourSieve (SimpleGraph.pathGraph 6) (fun _ _ => 0) 0 pathCoeff6 ∧
    ¬ (∃ e, IsTour (SimpleGraph.pathGraph 6) e) ∧
    Decision (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P
      (∃ e, IsTour (SimpleGraph.pathGraph 6) e) ∧
    accept (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P 3 = 0 ∧
    ¬ (2 / 3 ≤ accept (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P 3) := by
  have hc1 := U01Y.C1 0 0 (SimpleGraph.pathGraph 6) pathCoeff6 pathCoeff6_sieve unit_costs hb
  have hacc : accept (hamTest (SimpleGraph.pathGraph 6) pathCoeff6) (cycle 6).P 3 = 0 :=
    hc1.1.2.1 pathGraph_no_tour
  refine ⟨pathCoeff6_sieve, pathGraph_no_tour, hc1.1, hacc, ?_⟩
  rw [hacc]
  norm_num

/-- The identically zero coefficients do not satisfy `TourSieve` for unweighted Hamiltonicity
on the complete graph on six vertices because an admissible tour exists. -/
theorem zero_not_sieve_ham (v : ℕ) :
    ¬ TourSieve (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 (fun _ _ => 0 : Coeff 6 v) := by
  intro h
  have hs : SieveCoeffs (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 0) 0 v (fun _ _ => 0) := h
  have hS : Admissible (Equiv.refl (Fin 6)) ({0, 1, 3} : Finset (Fin 6)) := by
    unfold Admissible
    refine ⟨by decide, ?_⟩
    decide
  exact hs.complete {0, 1, 3} 0 ⟨Equiv.refl _, k6_tour, by simp [tourWt], hS⟩ rfl

end
end U01Q2
