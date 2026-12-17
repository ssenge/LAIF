import Targets.Circuit

/-!
# Input measurement under controlled gates

For each fixed input, a controlled bit flip permutes the output basis.
The sum of squared amplitudes over that basis is invariant.
-/

open SimonHCTR.Simon Targets.Circuit

namespace U07X

variable {D m : ℕ}

/-- A circuit of controlled bit flips preserves the input distribution. -/
theorem cnot_preserves_input (c : Circ D m)
    (hc : ∀ g ∈ c, ∃ i j, g = Gate.cnot i j) (ψ : St D m) (y : Vec D) :
    gateProb ψ c y = gateProb ψ [] y := by
  revert hc ψ
  induction c with
  | nil => intros; rfl
  | cons g c ih =>
    intro hc ψ
    obtain ⟨i, j, rfl⟩ := hc g List.mem_cons_self
    change gateProb (cnotOp i j ψ) c y = gateProb ψ [] y
    refine (ih (fun g hg => hc g (List.mem_cons_of_mem _ hg)) (cnotOp i j ψ)).trans ?_
    exact Equiv.sum_comp (Equiv.addRight (Pi.single j (y i) : Vec m))
      (fun z : Vec m => ‖ψ (y, z)‖ ^ 2)

/-- Every gate in a parallel layer connects equal input and output positions. -/
theorem cnotLayer_gates (D : ℕ) :
    ∀ g ∈ cnotLayer D, ∃ i, g = Gate.cnot i i := by
  intro g hg
  unfold cnotLayer at hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  exact ⟨i, rfl⟩

/-- The parallel layer preserves the input marginal at every register width. -/
theorem cnotLayer_preserves_input (ψ : St D D) (y : Vec D) :
    gateProb ψ (cnotLayer D) y = gateProb ψ [] y := by
  apply cnot_preserves_input
  intro g hg
  obtain ⟨i, rfl⟩ := cnotLayer_gates D g hg
  exact ⟨i, i, rfl⟩

/-- On the uniform two-qubit state a controlled bit flip preserves the probability
of input one, while a Hadamard gate on the input sends that probability to zero. -/
theorem cnot_preserves_input_content :
    ∃ ψ : St 1 1, (∀ g ∈ cnotLayer 1, ∃ i j, g = Gate.cnot i j) ∧
      gateProb ψ (cnotLayer 1) 1 = gateProb ψ [] 1 ∧
      gateProb ψ [Gate.had 0] 1 ≠ gateProb ψ [] 1 := by
  let ψ : St 1 1 := fun _ => (2 : ℂ)⁻¹
  refine ⟨ψ, ?_, cnotLayer_preserves_input ψ 1, ?_⟩
  · intro g hg
    obtain ⟨i, rfl⟩ := cnotLayer_gates 1 g hg
    exact ⟨i, i, rfl⟩
  · have hz : gateProb ψ [Gate.had 0] 1 = 0 := by
      simp [gateProb, run, Gate.apply, hadOp, ψ]
    have hp : 0 < gateProb ψ [] 1 := by
      unfold gateProb
      apply Finset.sum_pos
      · intro z _
        change 0 < ‖(2 : ℂ)⁻¹‖ ^ 2
        exact pow_pos (norm_pos_iff.mpr (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))) 2
      · exact Finset.univ_nonempty
    rw [hz]
    exact ne_of_lt hp

end U07X
