import Mathlib
import CycB
import CycD
import CycE
import CycG
import CycM

namespace U12LB
open CycG

/-- Data of a tower without the programs. -/
structure TowerData where
  Inst : ℕ → Type
  Out  : ℕ → Type
  Good : (i : ℕ) → Inst i → Out i → Prop
  Sz   : (i : ℕ) → Inst i → ℕ

/-- Every instance has a good output. -/
def TowerData.Total (D : TowerData) : Prop := ∀ i (x : D.Inst i), ∃ y, D.Good i x y
/-- Every instance has size at least one. -/
def TowerData.Pos (D : TowerData) : Prop := ∀ i (x : D.Inst i), 1 ≤ D.Sz i x

/-- The tower that returns a good output by choice: base level 0 steps, every higher level one own step, no query. -/
noncomputable def choiceTower (D : TowerData) (h : D.Total) : Tower where
  Inst := D.Inst
  Out := D.Out
  Good := D.Good
  Sz := D.Sz
  base := fun x => ((h 0 x).choose, 0)
  step := fun i x => Prog.tick 1 (Prog.ret (h (i + 1) x).choose)

theorem choice_baseSpec (D : TowerData) (h : D.Total) (M : ℕ) (hM : 1 ≤ M) (hp : D.Pos) :
    BaseSpec (choiceTower D h) M := by
  intro x
  exact ⟨(h 0 x).choose_spec, Nat.zero_le _⟩

theorem choice_stepSpec (D : TowerData) (h : D.Total) (hp : D.Pos) (i q g b : ℕ) (hb : 1 ≤ b) :
    StepSpec (choiceTower D h) i q g b := by
  intro x o _
  refine ⟨(h (i + 1) x).choose_spec, ?_, ?_, ?_⟩
  · simp [choiceTower, Prog.trace]
  · have := hp (i + 1) x
    simp only [choiceTower, Prog.trace]
    show 0 + 1 ≤ b * D.Sz (i + 1) x
    calc 0 + 1 ≤ 1 * 1 := by norm_num
      _ ≤ b * D.Sz (i + 1) x := Nat.mul_le_mul hb this
  · intro y hy
    simp [choiceTower, Prog.trace] at hy
    exact absurd hy (List.not_mem_nil)

/-- Every composed level costs at most one step and is correct. -/
theorem choice_solve (D : TowerData) (h : D.Total) (i : ℕ) (x : D.Inst i) :
    D.Good i x ((choiceTower D h).solve i x).1 ∧ ((choiceTower D h).solve i x).2 ≤ 1 := by
  cases i with
  | zero => exact ⟨(h 0 x).choose_spec, by simp [Tower.solve, choiceTower]⟩
  | succ j =>
    refine ⟨(h (j + 1) x).choose_spec, ?_⟩
    simp [Tower.solve, choiceTower, Prog.trace, Trace.out]

theorem famThm3_choice (G : ℕ → ℕ → TowerData) (h : ∀ c k, (G c k).Total) (hp : ∀ c k, (G c k).Pos)
    (C C1 : ℕ) : CycM.FamilyThm3 (fun c k => choiceTower (G c k) (h c k)) C C1 := by
  intro c k hc
  have hn : 1 ≤ c.totient := Nat.totient_pos.2 (by omega)
  have p1 : 1 ≤ CycB.mStar C c.totient 0 (CycE.bigP c) ^ C1 :=
    Nat.one_le_pow _ _ (CycB.mStar_pos _ _ _ _ hn)
  have p2 : 1 ≤ CycB.mStar C c.totient k (CycE.bigP c) ^ C1 :=
    Nat.one_le_pow _ _ (CycB.mStar_pos _ _ _ _ hn)
  exact ⟨choice_baseSpec _ _ _ p1 (hp c k), fun i _ => choice_stepSpec _ _ (hp c k) _ _ _ _ p1,
    choice_stepSpec _ _ (hp c k) _ _ _ _ p2⟩

theorem famPrim_choice (G : ℕ → ℕ → TowerData) (h : ∀ p k, (G p k).Total) (hp : ∀ p k, (G p k).Pos)
    (C : ℝ) (C1 : ℕ) : CycG.FamilyPrim (fun p k => choiceTower (G p k) (h p k)) C C1 := by
  intro p k r hpr h5 _
  have pos : ∀ k' : ℕ, 1 ≤ CycD.mstar C (p - 1) k' r ^ C1 := by
    intro k'
    refine Nat.one_le_pow _ _ ?_
    unfold CycD.mstar CycD.mstarReal
    apply Nat.ceil_pos.2
    have : (0 : ℝ) < 2 * ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      have : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    positivity
  exact ⟨choice_baseSpec _ _ _ (pos 0) (hp p k), fun i _ => choice_stepSpec _ _ (hp p k) _ _ _ _ (pos 0),
    choice_stepSpec _ _ (hp p k) _ _ _ _ (pos k)⟩

end U12LB
