import Mathlib
import U10R1_Main
import U10R1_Machines

/-!
# The step simulation applied to the bit adder
-/

namespace U10R1
open U10T1 U10R

/-- The cells visited by the heads of the adder during `n + 1` steps. -/
def addCells (n : ℕ) : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ Finset.Icc (0 : ℤ) (n + 1)

/-- The step simulation applies to the adder: a register program of size at most
`stepConst 2 2 2 * (n + 1)` whose semantics agrees with the encoding of the run of the adder. -/
theorem addT_stepsim (n : ℕ) :
    ∃ P : List (Step (Reg 2 Bool Bool)),
      progSize P ≤ stepConst 2 2 2 * (n + 1) ∧
      ∀ (x : ℕ → Bool) (V : Reg 2 Bool Bool → Bool),
        AgreeOn (CellRegs (addCells n)) V (encCfg (addT.init n x) x) →
        AgreeOn (CellRegs (addCells n)) (progSem P V) (encCfg (runCfg addT n x (n + 1)) x) := by
  have h := stepsim (d := 2) (Q := Bool) (Γ := Bool) addT n (n + 1) (addCells n) (addT_oblivious n)
    (by
      intro x t ht i
      rw [addT_head]
      simp only [addCells, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor <;> omega)
  obtain ⟨P, hP, _, hsem⟩ := h
  refine ⟨P, ?_, hsem⟩
  simpa using hP

/-- Non-vacuity of the hypothesis: the adder is oblivious, and a machine that is not oblivious
exists, so the hypothesis cannot be dropped. -/
theorem nonvac_oblivious : (∀ n, Oblivious addT n (n + 1)) ∧ ¬ Oblivious leakT 1 1 :=
  ⟨addT_oblivious, leakT_not_oblivious⟩

end U10R1
