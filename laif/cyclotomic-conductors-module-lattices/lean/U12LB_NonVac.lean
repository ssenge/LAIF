import U12LB_Choice

namespace U12LB
open CycG

/-- Identity guarantee on the natural numbers. -/
def D0 : TowerData where
  Inst := fun _ => ℕ
  Out := fun _ => ℕ
  Good := fun _ x y => y = x
  Sz := fun _ x => x + 1

theorem D0_total : D0.Total := fun _ x => ⟨x, rfl⟩

theorem D0_pos : D0.Pos := fun _ x => Nat.succ_le_succ (Nat.zero_le x)

/-- The unsatisfiable guarantee. -/
def D1 : TowerData where
  Inst := fun _ => ℕ
  Out := fun _ => ℕ
  Good := fun _ _ _ => False
  Sz := fun _ x => x + 1

theorem D1_not_total : ¬ D1.Total := by
  intro h
  obtain ⟨y, hy⟩ := h 0 (0 : ℕ)
  exact hy

theorem choice_solve_D0_level3 (x : ℕ) :
    ((choiceTower D0 D0_total).solve 3 x).1 = x ∧ ((choiceTower D0 D0_total).solve 3 x).2 ≤ 1 :=
  choice_solve D0 D0_total 3 x

end U12LB
