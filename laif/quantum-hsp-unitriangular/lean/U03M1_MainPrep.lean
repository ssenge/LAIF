import Units.T07_Prep

/-!
Non-vacuity and a failing case for the uniform superposition preparation.
-/

namespace U03M1
open Targets

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Instance `p = 5` of the uniform preparation statement. -/
theorem prep_uniform_nonvac :
    ∃ (c₁ : ℕ) (n : ℕ) (C : Circ n 0 0) (reg : Fin (wid 5) → Fin n),
      (∀ i ∈ C, i.WF) ∧ Function.Injective reg ∧ C.length ≤ c₁ * (wid 5) ^ 2 + c₁ ∧
        run noOracle C (basis (fun _ => false)) = fun b =>
          if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
              1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < 5
          then (((Real.sqrt (5 - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0 :=
  prep_uniform 5 (by norm_num)

/-- Failing case: the prepared state has amplitude zero on the all-zero string, so it is not the
initial basis state; the statement cannot be satisfied with the initial state in place of the
uniform one. -/
theorem prep_uniform_not_initial {n : ℕ} (C : Circ n 0 0) (reg : Fin (wid 5) → Fin n)
    (h : run noOracle C (basis (fun _ => false)) = fun b =>
        if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
            1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < 5
        then (((Real.sqrt (5 - 1 : ℝ))⁻¹ : ℝ) : ℂ) else 0) :
    run noOracle C (basis (fun _ => false)) ≠ basis (fun _ => false) := by
  intro h2
  have := congrFun h (fun _ => false)
  rw [h2] at this
  have h0 : natOfBits (readReg reg (fun _ : Fin n => false)) = 0 := by
    simp [natOfBits, readReg]
  simp [basis, h0] at this

end U03M1
