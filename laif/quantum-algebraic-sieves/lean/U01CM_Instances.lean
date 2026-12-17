import U01CM_Main

/-!
Unit costs saturate the three wire allowances. Increasing just the scratch
pool from one to two qubits violates the space bound for every schedule.
-/

namespace U01CM
noncomputable section

open U01C8

def unitCosts : Parts := ⟨fun x => 10 / Real.sqrt x, 1, 1, 1, 1, 1, 1, 1, 1, 0⟩
def inflated : Parts := { unitCosts with work := 2 }

theorem unit_search : BBHT unitCosts 1 :=
  ⟨fun x _ _ => ⟨by change 0 ≤ 10 / Real.sqrt x; positivity, le_rfl⟩, le_rfl, le_rfl⟩

theorem unit_arithmetic : Reversible unitCosts 1 :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl⟩

theorem unit_counting : Counting unitCosts 1 := ⟨le_rfl, le_rfl⟩

def Witness (claim : Parts → Prop) : Prop :=
  BBHT unitCosts 1 ∧ Reversible unitCosts 1 ∧ Counting unitCosts 1 ∧ claim unitCosts ∧
  BBHT inflated 1 ∧ ¬ Reversible inflated 1 ∧ Counting inflated 1 ∧ ¬ claim inflated

theorem witness {claim : Parts → Prop} (yes : claim unitCosts) (no : ¬ claim inflated) :
    Witness claim :=
  ⟨unit_search, unit_arithmetic, unit_counting, yes, unit_search,
    fun h => (by decide : ¬ (2 : ℕ) ≤ 1) h.2.2.2.1, unit_counting, no⟩

theorem too_wide {L D K : ℕ} {P X : ℝ} :
    ¬ Fits (search inflated L D P K) 1 K P X :=
  fun h => (by decide : ¬ (4 : ℕ) ≤ 3) h.2.2.1

theorem run_too_wide {L D : ℕ} : ¬ Single (run inflated L D) 1 L D :=
  fun h => (by decide : ¬ (4 : ℕ) ≤ 3) h.2.2.1

theorem packing_too_wide {q n f p cutoff : ℕ} {base coeff : ℝ} {valid : Profile → Prop} :
    ¬ PackingBound inflated 1 q n f p cutoff base coeff valid := by
  simp only [PackingBound]
  split
  · rintro ⟨_, _, _, _, h⟩
    exact too_wide h
  · exact too_wide

theorem C1_instance :
    Witness (fun c => Fits (hamCost c 7) 1 3 (cycle 7).P
      (grid 7 * (cycleFactor 7 * newBase ^ 7))) := by
  apply witness
  · exact C1 0 0 7 unit_search unit_arithmetic unit_counting
  · exact too_wide

theorem C2_instance :
    Witness (fun c => ThresholdBudget 6 ∧ Fits (tsp c 6 6) 1 (tspTrials 6) (cycle 6).P
      (tspFactor 6 * U01C9.tspCost (max 1 ((6 : ℕ) : ℝ)) 6)) := by
  apply witness
  · exact C2 0 0 6 6 unit_search unit_arithmetic unit_counting
  · exact fun h => too_wide h.2

theorem C3_instance :
    Witness (fun c => Fits (pathCost c 9 7) 1 3 (path 9 7).P (pathFactor 9 7 * newBase ^ 7)) := by
  apply witness
  · exact C3 0 0 9 7 unit_search unit_arithmetic unit_counting
  · exact too_wide

theorem C4_instance :
    Witness (fun c => PackingBound c 1 3 3 1 1 1 2.804 (tripleFactor 1) (triples 3 1)) := by
  apply witness
  · exact C4 0 0 3 1 1 unit_search unit_arithmetic unit_counting
  · exact packing_too_wide

theorem C5_instance :
    Witness (fun c => PackingBound c 1 4 5200 1300 1300 1300 5.976
      (Real.sqrt (9 * ((1300 : ℕ) : ℝ) ^ 3)) (· = four 1300)) := by
  apply witness
  · exact C5 0 0 5200 1300 1300 unit_search unit_arithmetic unit_counting
  · exact packing_too_wide

theorem C7_instance :
    Witness (fun c => PackingBound c 1 6 600 100 100 100 25.08
      (7000 * (((600 : ℕ) : ℝ) + 1) ^ 2) (six 600 100)) := by
  apply witness
  · exact C7 0 0 600 100 100 unit_search unit_arithmetic unit_counting
  · exact packing_too_wide

theorem C8_instance :
    Witness (fun c =>
      Fits (hamCost c 6) 1 3 (cycle 6).P
        (grid 6 * (cycleFactor 6 * (classicalBase ^ 6 / 1.0146 ^ 6))) ∧
      Fits (pathCost c 6 6) 1 3 (path 6 6).P
        (pathFactor 6 6 * (classicalBase ^ 6 / 1.0146 ^ 6))) := by
  apply witness
  · exact C8 0 0 6 6 unit_search unit_arithmetic unit_counting
  · exact fun h => too_wide h.1

theorem C9_instance :
    Witness (fun c => U01C9.tspCost 1 6 < 1.728 ^ 6 ∧
      Fits (tsp c 6 1) 1 (tspTrials 1) (cycle 6).P (tspFactor 6 * 1.728 ^ 6)) := by
  apply witness
  · simpa only [Nat.cast_one, poly, pow_zero, zero_add, one_mul] using
      C9 0 0 6 1 unit_search unit_arithmetic unit_counting (by norm_num)
  · exact fun h => too_wide h.2

open U01C10 in
theorem C10_instance :
    Witness (fun c => Single (run c 0 1) 1 0 1 ∧
      Fintype.card (ZMod 2) ^ Fintype.card Unit ≤
        2 * (Finset.univ.filter (fun p : Unit → ZMod 2 =>
          sieveVal (∅ : Finset Unit) {()} (fun _ => ∅) (fun _ => 0) p ≠ 0)).card) := by
  apply witness
  · have h := C10 (F := ZMod 2) (σ := Unit) unit_search unit_arithmetic unit_counting
      (∅ : Finset Unit) {()} (fun _ => ∅) (by simp) (fun _ => 0) (fun _ => True) id
      (by simp) (by simp) (by simp) (by simp)
      (by intro a _ b _ _; exact Subsingleton.elim a b) 0 (by simp)
    exact ⟨h.1, h.2.2 (by simp [goodSet]) (by simp)⟩
  · exact fun h => run_too_wide h.1

theorem C11_instance :
    Witness (fun c =>
      let K := ⌈Real.logb 2 (2 / (1 / 3))⌉₊
      (1 / 2 : ℝ) ^ K ≤ (1 / 3) / 2 ∧ Single (run c 2 1) 1 2 1 ∧
      Fits (search c 2 1 1 K) 1 K 1 (2 ^ 2 / Real.sqrt 1)) := by
  apply witness
  · exact C11 unit_search unit_arithmetic unit_counting 2 1 (1 / 3) one_pos le_rfl (by norm_num)
  · exact fun h => run_too_wide h.2.1

open U01C12 in
theorem C12_instance :
    Witness (fun c =>
      Single (run c 1 (Fintype.card (Fin 2) + 1)) 1 1 (Fintype.card (Fin 2) + 1) ∧
      ∑ s : Fin 2, startSum G2 ∅ 1 0 1 (fun _ => (1 : ZMod 2)) (fun _ _ => 1)
        (fun _ _ => 1) s = 0) := by
  apply witness
  · exact C12 unit_search unit_arithmetic unit_counting G2 ∅ (m := 1) le_rfl 0 1
      (fun _ => (1 : ZMod 2)) (fun _ _ => 1) (fun _ _ => 1)
  · exact fun h => run_too_wide h.1

end
end U01CM
