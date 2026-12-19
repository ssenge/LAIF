import Mathlib
import U10R0_Iface
import U10R1_MultiFn
import U10R1_StepSim

/-!
# Step simulation of an oblivious machine by a register program
-/

namespace U10R1
open U10T1 U10R

lemma progSem_snoc {ι : Type} [DecidableEq ι] (P : List (Step ι)) (s : Step ι) (V : ι → Bool) :
    progSem (P ++ [s]) V = s.sem (progSem P V) := by
  simp [progSem, List.foldl_append]

/-- Step simulation: an oblivious machine is a register program with one local step per machine
step. -/
theorem stepsim : I_StepSim := by
  intro d Q Γ _ _ _ _ T n τ Cells hobl hCells
  set pos : ℕ → Fin d → ℤ := fun t => (runCfg T n (fun _ => false) t).head with hpos
  have hhead : ∀ x t, t ≤ τ → ∀ i, (runCfg T n x t).head i = pos t i := by
    intro x t ht i
    exact congrFun (hobl x (fun _ => false) t ht) i
  have hcell : ∀ t ≤ τ, ∀ i, (i, pos t i) ∈ Cells := by
    intro t ht i
    have := hCells (fun _ => false) t ht i
    simpa [hpos] using this
  refine ⟨(List.range τ).map (fun t => stepAt T.M (pos t)), ?_, ?_, ?_⟩
  · unfold progSize
    rw [List.map_map]
    refine le_trans (List.sum_le_card_nsmul _ (stepConst (Fintype.card Q) (Fintype.card Γ) d) ?_) ?_
    · intro y hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact stepAt_size T.M (pos t)
    · simp [mul_comm]
  · intro s hs r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have ht' : t < τ := List.mem_range.mp ht
    have hr' : r ∈ (winL (pos t) : List (Reg d Q Γ)) := by
      rcases List.mem_append.mp hr with h | h <;> exact h
    rcases mem_winL.mp hr' with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨i, pos t i, a, rfl, hcell t ht'.le i⟩
  · intro x V hV
    have key : ∀ t ≤ τ, AgreeOn (CellRegs Cells)
        (progSem ((List.range t).map (fun t => stepAt T.M (pos t))) V)
        (encCfg (runCfg T n x t) x) := by
      intro t
      induction t with
      | zero => intro _; simpa [progSem, runCfg] using hV
      | succ t ih =>
        intro ht
        rw [List.range_succ, List.map_append, List.map_singleton, progSem_snoc]
        have hrun : runCfg T n x (t + 1) = T.M.step (runCfg T n x t) := by
          simp only [runCfg, Function.iterate_succ_apply']
        rw [hrun]
        exact stepAt_agree T.M Cells (runCfg T n x t) x (pos t) (hhead x t (by omega))
          (hcell t (by omega)) _ (ih (by omega))
    exact key τ le_rfl

end U10R1
