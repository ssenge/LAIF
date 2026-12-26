import WeightedEdit.EDLemmas

/-!
# Time budget of the recursion

A node of the recursion has a distance `d` and two children whose distances add up to at most `d`. If a node costs
`C * d ^ p` with `p ≥ 1`, then every level costs at most `C * d ^ p` for the distance `d` of the root.

* `level_le`: one level of the recursion.
* `total_le`: the first `L` levels together.
* `valid_example`, `level_example`: a valid tree on which the bound is strict.
-/

namespace WeightedEdit.Budget

inductive Tree
  | leaf (d : ℝ)
  | node (d : ℝ) (l r : Tree)

def Tree.root : Tree → ℝ
  | .leaf d => d
  | .node d _ _ => d

/-- Distances are nonnegative, and those of the children add up to at most the distance of the node. -/
def Tree.Valid : Tree → Prop
  | .leaf d => 0 ≤ d
  | .node d l r => l.root + r.root ≤ d ∧ l.Valid ∧ r.Valid

/-- Sum of `d ^ p` over the nodes of level `t`. -/
noncomputable def level (p : ℝ) : ℕ → Tree → ℝ
  | 0, T => T.root ^ p
  | _ + 1, .leaf _ => 0
  | t + 1, .node _ l r => level p t l + level p t r

theorem root_nonneg : ∀ T : Tree, T.Valid → 0 ≤ T.root
  | .leaf _, h => h
  | .node _ l r, h => le_trans (add_nonneg (root_nonneg l h.2.1) (root_nonneg r h.2.2)) h.1

theorem level_le {p : ℝ} (hp : 1 ≤ p) :
    ∀ (t : ℕ) (T : Tree), T.Valid → level p t T ≤ T.root ^ p := by
  intro t
  induction t with
  | zero => intro T _; simp [level]
  | succ t ih =>
    intro T hT
    cases T with
    | leaf d => simp only [level, Tree.root]; exact Real.rpow_nonneg hT p
    | node d l r =>
      have hl := root_nonneg l hT.2.1
      have hr := root_nonneg r hT.2.2
      simp only [level]
      calc level p t l + level p t r ≤ l.root ^ p + r.root ^ p :=
            add_le_add (ih l hT.2.1) (ih r hT.2.2)
        _ ≤ (l.root + r.root) ^ p := power_split hl hr hp
        _ ≤ d ^ p := Real.rpow_le_rpow (add_nonneg hl hr) hT.1 (by linarith)

/-- The first `L` levels cost at most `L * C * d ^ p`, where `d` is the distance of the root. -/
theorem total_le {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (L : ℕ) (T : Tree) (hT : T.Valid) :
    ∑ t ∈ Finset.range L, C * level p t T ≤ L * (C * T.root ^ p) := by
  calc ∑ t ∈ Finset.range L, C * level p t T
      ≤ ∑ _t ∈ Finset.range L, C * T.root ^ p :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (level_le hp t T hT) hC
    _ = L * (C * T.root ^ p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem valid_example : (Tree.node 2 (.leaf 1) (.leaf 1)).Valid := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Tree.Valid, Tree.root]

/-- With exponent `3`, level `1` of the example costs `2`, below the bound `2 ^ 3`. -/
theorem level_example :
    level 3 1 (.node 2 (.leaf 1) (.leaf 1)) = 2 ∧
      level 3 1 (.node 2 (.leaf 1) (.leaf 1)) < (2 : ℝ) ^ (3 : ℝ) := by
  have h : level 3 1 (.node 2 (.leaf 1) (.leaf 1)) = 2 := by
    simp only [level, Tree.root, Real.one_rpow]; norm_num
  refine ⟨h, ?_⟩
  rw [h]; norm_num

end WeightedEdit.Budget
