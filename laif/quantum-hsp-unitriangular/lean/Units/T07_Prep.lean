import Mathlib
import UnitriHSPMain
import Targets.QModel
import Targets.Hyp
import Units.T07_PrepF

/-!
# T07_Prep: uniform superposition over the candidate ratios

A circuit prepares from the zero state the superposition `(p-1)^{-1/2} ∑_{r=1}^{p-1} |r⟩` on a register of
`w = wid p` qubits with all other qubits returned to zero. The circuit rotates the data qubits one at a
time, each rotation controlled by a ladder of Toffoli gates that tests the prefix already prepared;
the rotation angle splits the number of admissible values below the prefix between the two values of
the next bit. The proof is in README Section 3 (amplification over the `p - 1` candidates).
The size bound is stated with a constant `c₁` depending on `p`.
-/

namespace Targets
open scoped Classical

theorem prep_uniform (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ∃ (c₁ : ℕ) (n : ℕ) (C : Circ n 0 0)
    (reg : Fin (wid p) → Fin n), (∀ i ∈ C, i.WF) ∧ Function.Injective reg ∧
      C.length ≤ c₁ * (wid p) ^ 2 + c₁ ∧
      run noOracle C (basis (fun _ => false)) = fun b =>
        if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
            1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < p
        then (((Real.sqrt (p - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  have hp0 : 0 < p := by omega
  set w := wid p with hw
  have hcard : (Sset p).card = p - 1 := card_Sset p hp0
  have hS : 0 < (Sset p).card := by omega
  refine ⟨([Instr.x (dq w w)] ++ stagesC w (Sset p) w ++ [Instr.x (dq w w)]).length, 2 * w + 1,
    [Instr.x (dq w w)] ++ stagesC w (Sset p) w ++ [Instr.x (dq w w)], fun j => dq w j.val,
    ?_, ?_, Nat.le_add_left _ _, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | hg) | rfl
    · trivial
    · exact stagesC_wf w (Sset p) w le_rfl g hg
    · trivial
  · intro j j' h
    exact Fin.ext (dq_inj w (by omega) (by omega) h)
  · rw [run_append, run_append, init_state w noOracle (Sset p) hS, stages_run w noOracle (Sset p) hS w le_rfl, final_state]
    funext b
    have hA : (∀ q, (∀ j : Fin (wid p), dq w j.val ≠ q) → b q = false) ↔
        ∀ i, i ≤ w → b (dq w (w + i)) = false := anc_iff b
    have hM : data w b ∈ Sset p ↔
        1 ≤ natOfBits (readReg (fun j : Fin (wid p) => dq w j.val) b) ∧
          natOfBits (readReg (fun j : Fin (wid p) => dq w j.val) b) < p := by
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have key : Real.sqrt (((1 : ℕ) : ℝ) / (((Sset p).card : ℕ) : ℝ)) =
        (Real.sqrt (p - 1 : ℝ))⁻¹ := by
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ p)]
      rw [Nat.cast_one, one_div, Real.sqrt_inv]
    by_cases h1 : ∀ i, i ≤ w → b (dq w (w + i)) = false
    · by_cases h2 : data w b ∈ Sset p
      · rw [if_pos h1, if_pos h2, if_pos ⟨hA.mpr h1, hM.mp h2⟩, key]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hM.mpr h.2))]
        simp
    · rw [if_neg h1, if_neg (fun h => h1 (hA.mp h.1))]

/-- Non-vacuity: for `p = 5` the vector is a unit vector (norm one, four equal amplitudes). -/
theorem prep_normalized_five : normSq (n := 3) (fun b : Bits 3 =>
    if (∀ q : Fin 3, b q = b q) ∧ 1 ≤ natOfBits b ∧ natOfBits b < 5
    then (((Real.sqrt (5 - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0) = 1 := by
  have h2 : Real.sqrt (5 - 1 : ℝ) = 2 := by
    rw [show (5 - 1 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold normSq
  have hterm : ∀ b : Bits 3, ‖(if (∀ q : Fin 3, b q = b q) ∧ 1 ≤ natOfBits b ∧ natOfBits b < 5
      then (((Real.sqrt (5 - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
      if (1 ≤ natOfBits b ∧ natOfBits b < 5) then (1 / 4 : ℝ) else 0 := by
    intro b
    by_cases h : 1 ≤ natOfBits b ∧ natOfBits b < 5
    · simp [h, h2]
      norm_num
    · simp [h]
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter (fun b : Bits 3 => 1 ≤ natOfBits b ∧ natOfBits b < 5)).card = 4 := by
    decide
  rw [this]
  norm_num

/-- The empty circuit does not prepare it. -/
theorem fails_empty (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ¬ ∃ (reg : Fin (wid p) → Fin (wid p)),
    run noOracle ([] : Circ (wid p) 0 0) (basis (fun _ => false)) = fun b =>
        if 1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < p
        then (((Real.sqrt (p - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  rintro ⟨reg, h⟩
  have := congrFun h (fun _ => false)
  simp [run, basis, natOfBits, readReg] at this

end Targets
