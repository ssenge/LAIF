import Mathlib
import Targets.QModel
import Targets.Hyp
import U03W3P_F

/-!
# The preparation of the uniform superposition on the ratio register

The preparation circuit of the uniform superposition over the nonzero residues acts on `2 w + 1` qubits.
It has no oracle instruction that touches a nonempty register, so it is also a circuit for any oracle.
-/

namespace Targets
open scoped Classical

theorem prep_uniform_n (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : ∃ (c₁ : ℕ) (C : Circ (2 * wid p + 1) 0 0)
    (reg : Fin (wid p) → Fin (2 * wid p + 1)), (∀ i ∈ C, i.WF) ∧ Function.Injective reg ∧
      C.length ≤ c₁ * (wid p) ^ 2 + c₁ ∧
      run noOracle C (basis (fun _ => false)) = fun b =>
        if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
            1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < p
        then (((Real.sqrt (p - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  have hp0 : 0 < p := by omega
  set w := wid p with hw
  have hcard : (Sset p).card = p - 1 := card_Sset p hp0
  have hS : 0 < (Sset p).card := by omega
  refine ⟨([Instr.x (dq w w)] ++ stagesC w (Sset p) w ++ [Instr.x (dq w w)]).length,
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

end Targets
