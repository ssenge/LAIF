import U05Z_Proved

/-!
# Instances of the recursion, the trace and the depth bound

A concrete state with a recursion of three generations, the same state as a run with a trace, and the
statements that fail without the conditions: a degree not above the threshold gives a tree that is not well
formed, and without fuel the recursion leaves an order greater than one unsplit.
-/

namespace U05Z.Rec
open PolyFactor U05T1 U05CM

/-- The recursion on the degrees `4, 2, 2` has the levels `[4,2,2]`, then `[2,2]` and `[4]`, then `[2,2]`. -/
theorem buildTree_levels : recLevels (buildTree 8 [4, 2, 2]) 10 = [[[4, 2, 2]], [[2, 2], [4]], [[2, 2]]] := by
  decide +kernel

/-- The instance of the well-formedness statement, the depth bound and the validity of the levels. -/
theorem buildTree_content :
    Wf 8 0 (buildTree 8 [4, 2, 2]) ∧ (recLevels (buildTree 8 [4, 2, 2]) 10).length = 3 ∧
      (recLevels (buildTree 8 [4, 2, 2]) 10).length ≤ 2 * Nat.log 2 8 + 1 ∧
      (∀ lv ∈ recLevels (buildTree 8 [4, 2, 2]) 10, ValidLevel 8 0 lv) := by
  have hw : Wf 8 0 (buildTree 8 [4, 2, 2]) :=
    buildTree_wf (by norm_num) (by simp) (by decide) (by decide)
  have hr : (buildTree 8 [4, 2, 2]).degs.sum ≤ 8 := by simp [buildTree, build_degs]
  have hlen : (recLevels (buildTree 8 [4, 2, 2]) 10).length = 3 := by rw [buildTree_levels]; rfl
  refine ⟨hw, hlen, recLevels_length_le hw hr 10, recLevels_valid hw hr 10⟩

/-- The pieces of an instance of a run: two squarefree pieces with irreducible degrees `4, 2, 2` and `3`. -/
def exInput : RunInput 11 where
  pieces := [[4, 2, 2], [3]]
  ne := by decide
  pos := by decide
  sum_le := by decide

/-- The trace of the instance run, for the order bound `12` and the threshold `2`. -/
def exTrace : Trace 11 2 12 :=
  runTrace 11 2 12 exInput (by norm_num) (by decide)

theorem exTrace_content :
    exTrace.pieces = [8, 3] ∧ exTrace.fast.roots.map RT.degs = [[4, 2, 2], [3]] ∧
      exTrace.slow.roots.map RT.degs = [[4], [3]] ∧ (exTrace.fast.roots.map RT.d) = [4, 3] ∧
      ∀ k, 2 * Nat.log 2 11 + 1 ≤ k → levelAt k exTrace.fast.roots = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun k hk => forest_complete exTrace.fast k hk⟩

/-- A degree not above the threshold: the tree is not well formed. -/
theorem buildTree_not_wf_small : ¬ Wf 3 1 (buildTree 3 [1, 2]) := by
  intro h
  have := h.degs_gt 1 (by simp [buildTree, build_degs])
  omega

/-- Without fuel the recursion does not split a state whose order is greater than one. -/
theorem build_zero_unsplit : (build 8 0 1 [4, 2, 2]).kids = [] ∧ (build 8 0 1 [4, 2, 2]).d = 4 := by
  refine ⟨rfl, by decide +kernel⟩

/-- With the fuel of `buildTree` the same state is split. -/
theorem buildTree_splits : (buildTree 8 [4, 2, 2]).kids ≠ [] := by
  decide +kernel

end U05Z.Rec
