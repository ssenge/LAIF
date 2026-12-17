import U01Y_Layers
import U01Y_Paths
import U01Y_Bridges
import U01CM_Instances
import U01C3_NonVacuity

/-!
Lean: cost model with named primitive costs.
The primitives are summand evaluation, addition, testing, partition
decoding, reflection, input wires, work wires and counters.
-/

namespace U01Y
noncomputable section
open Finset U01CM U01C8 U01C2
open scoped Classical

def emptyGraph : SimpleGraph (Fin 6) := ⊥
def zeroCoeff : Coeff 6 0 := fun _ _ => 0

theorem no_tour : ¬ ∃ e, IsTour emptyGraph e := by
  rintro ⟨e, he⟩
  have h := he 0
  simp [emptyGraph] at h

theorem empty_coeff (ℓ : Fin 6 → Fin 6 → ℕ) (w : ℕ) :
    TourSieve emptyGraph ℓ w zeroCoeff := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩
  · rintro _ _ ⟨e, he, _⟩
    exact (no_tour ⟨e, he⟩).elim
  · intros; simp [zeroCoeff]

theorem empty_search (ℓ : Fin 6 → Fin 6 → ℕ) (w : ℕ) :
    ThresholdSearch emptyGraph ℓ w zeroCoeff := by
  intro W hW
  have h := (tour_promise (empty_coeff ℓ w) W hW).1
    (fun ⟨e, he, _⟩ => no_tour ⟨e, he⟩)
  exact (empty_test _ h).1 _

theorem unit_costs : Costs unitCosts 1 :=
  ⟨le_rfl, le_rfl, unit_arithmetic, unit_counting⟩

/-- At six vertices the empty graph rejects every tour.
A scratch pool of size two exceeds the unit allowance. -/
theorem C1_nonvacuity :
    TourSieve emptyGraph (fun _ _ => 0) 0 zeroCoeff ∧
    U01Y.BBHT (hamTest emptyGraph zeroCoeff) (cycle 6).P ∧
    Costs unitCosts (poly 0 0 6) ∧
    Witness (fun c =>
      Decision (hamTest emptyGraph zeroCoeff) (cycle 6).P (∃ e, IsTour emptyGraph e) ∧
      queries (cycle 6).P 3 ≤ (hamCost (allowance c) 6).queries ∧
      Fits (hamCost (allowance c) 6) 1 3 (cycle 6).P (grid 6 * (cycleFactor 6 * newBase ^ 6))) := by
  have hb := empty_search (fun _ _ => 0) 0 0 le_rfl
  refine ⟨empty_coeff _ _, hb, unit_costs, witness ?_ ?_⟩
  · exact U01Y.C1 0 0 emptyGraph zeroCoeff (empty_coeff _ _) unit_costs hb
  · exact fun h => too_wide h.2.2

/-- Unit edge weights on six vertices with no edges.
Increasing the scratch width alone violates the qubit bound. -/
theorem C2_nonvacuity :
    (∀ e, IsTour emptyGraph e → tourWt (fun _ _ => 1) e ≤ 6) ∧
    TourSieve emptyGraph (fun _ _ => 1) 6 zeroCoeff ∧
    ThresholdSearch emptyGraph (fun _ _ => 1) 6 zeroCoeff ∧
    Costs unitCosts (poly 0 0 (6 + Nat.clog 2 (6 + 1))) ∧
    Witness (fun c =>
      Optimum emptyGraph (fun _ _ => 1) 6 (threshold emptyGraph (fun _ _ => 1) 6 zeroCoeff) ∧
      queries (cycle 6).P (tspTrials 6) ≤ (tsp (allowance c) 6 6).queries ∧
      ThresholdBudget 6 ∧ Fits (tsp (allowance c) 6 6) 1 (tspTrials 6) (cycle 6).P
        (tspFactor 6 * U01C9.tspCost (max 1 ((6 : ℕ) : ℝ)) 6)) := by
  have hw : ∀ e, IsTour emptyGraph e → tourWt (fun _ _ => 1) e ≤ 6 :=
    fun e he => (no_tour ⟨e, he⟩).elim
  refine ⟨hw, empty_coeff _ _, empty_search _ _, unit_costs, witness ?_ ?_⟩
  · exact U01Y.C2 0 0 emptyGraph (fun _ _ => 1) 6 hw zeroCoeff
      (empty_coeff _ _) unit_costs (empty_search _ _)
  · exact fun h => too_wide h.2.2.2

/-- Six vertices, six positions and the empty edge set.
The enlarged scratch pool requires four qubits instead of three. -/
theorem C3_nonvacuity :
    U01Y.BBHT (pathTest emptyGraph 6) (U01CM.path 6 6).P ∧
    Costs unitCosts (poly 0 0 6) ∧
    Witness (fun c =>
      Decision (pathTest emptyGraph 6) (U01CM.path 6 6).P (U01C3.HasKPath emptyGraph 6) ∧
      queries (U01CM.path 6 6).P 3 ≤ (pathCost (allowance c) 6 6).queries ∧
      Fits (pathCost (allowance c) 6 6) 1 3 (U01CM.path 6 6).P
        (pathFactor 6 6 * newBase ^ 6)) := by
  have he := (path_promise emptyGraph 6).1 U01C3.noKPath_ex
  have hb := (empty_test _ he).1 (U01CM.path 6 6).P
  refine ⟨hb, unit_costs, witness ?_ ?_⟩
  · exact U01Y.C3 0 0 emptyGraph 6 unit_costs hb
  · exact fun h => too_wide h.2.2

def halfTest : Test := ⟨1, {zeroWord 1}⟩

/-- One of the two outcomes is marked. Without the density lower
bound an empty marked set gives success probability zero. -/
theorem C11_nonvacuity :
    Costs unitCosts 1 ∧ Promise halfTest 1 True ∧ U01Y.BBHT halfTest 1 ∧
    (let K := ⌈Real.logb 2 (2 / (1 / 3))⌉₊
     1 - (1 / 3) / 2 ≤ accept halfTest 1 K ∧
     queries 1 K ≤ calls (allowance unitCosts) 1 K ∧
     Single (run (allowance unitCosts) 2 1) 1 2 1 ∧
     Fits (search (allowance unitCosts) 2 1 1 K) 1 K 1 (2 ^ 2 / Real.sqrt 1)) ∧
    U01Y.BBHT (direct False) 1 ∧ ¬ Promise (direct False) 1 True ∧
    ∀ K, ¬ 1 - (1 / 3) / 2 ≤ accept (direct False) 1 K := by
  have hh : sample halfTest = 1 / 2 := by simp [sample, hit_zero, halfTest]
  have hr : Promise halfTest 1 True :=
    ⟨fun hn => (hn trivial).elim, fun _ => by linarith⟩
  have hb : U01Y.BBHT halfTest 1 := by
    intro _ _ _
    have htwo : rounds 1 = 2 := by norm_num [rounds]
    rw [htwo, average, sum_range_succ, sum_range_one]
    change hit halfTest.marks 0 = 1 / 2 at hh
    push_cast
    linarith [(hit_range halfTest.marks 1).1]
  have hd := U01Y.C11 unit_costs halfTest True 2 1 (1 / 3) one_pos le_rfl (by norm_num) hr hb
  have hm : (direct False).marks = ∅ := direct_empty id
  have hz := empty_test (direct False) hm
  refine ⟨unit_costs, hr, hb, ⟨hd.2.1 trivial, hd.2.2⟩, hz.1 _, ?_, ?_⟩
  · intro h
    have := h.2 trivial
    rw [sample, hit_zero, hm, card_empty, Nat.cast_zero, zero_div] at this
    norm_num at this
  · intro K
    rw [hz.2]
    norm_num

end
end U01Y
