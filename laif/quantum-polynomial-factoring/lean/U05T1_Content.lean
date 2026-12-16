import Mathlib
import U05T1_Main
/-!
# Non-vacuity of the recursion tree, the depth bound and the total cost

A concrete well-formed recursion tree, a chain that violates the step condition and is deeper than the bound
allows, an instance of every hypothesis of `theorem1_tree`, and a cost that exceeds the bound when the gcd
hypothesis is dropped.
-/
namespace U05T1
open PolyFactor Polynomial

theorem edgeOk_one {d s : ℕ} (hd : 1 < d) : EdgeOk d s 1 s := by
  refine ⟨hd, one_dvd _, Or.inl ⟨rfl, ?_⟩⟩
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have := Nat.Prime.factorization_pos_of_dvd hpp (by omega) (Nat.dvd_of_mem_primeFactors hp)
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- A tree with root order `6`, irreducible degrees `2` and `3`, and two children. -/
def treeEx : RT := RT.mk 6 1 [2, 3] [RT.mk 1 1 [3] [], RT.mk 1 1 [2] []]

theorem treeEx_wf : Wf 5 1 treeEx := by
  refine Wf.mk (by norm_num) (by norm_num) (by simp) (by simp) ?_ ?_ ?_ ?_
  · simp [lcmList]; decide
  · decide
  · intro K hK
    simp only [treeEx, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl <;> exact edgeOk_one (by norm_num)
  · intro K hK
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl <;>
      exact Wf.mk (by norm_num) (by norm_num) (by simp) (by simp) (by simp [lcmList]) (by simp)
        (by simp) (by simp)

/-- The tree has two children at depth one and none below, and its degrees fit in `n = 5`. -/
theorem tree_content :
    Wf 5 1 treeEx ∧ treeEx.degs.sum ≤ 5 ∧ (levelAt 1 [treeEx]).length = 2 ∧
      levelAt (2 * Nat.log 2 5 + 1) [treeEx] = [] ∧
      ∀ lv ∈ levels treeEx 5, ValidLevel 5 1 lv := by
  refine ⟨treeEx_wf, by simp [treeEx, RT.degs], by simp [levelAt, treeEx, RT.kids], depth_le treeEx_wf (by simp [treeEx, RT.degs]),
    levels_valid treeEx_wf (by simp [treeEx, RT.degs]) 5⟩

/-- A chain of four nodes, each with order `2` and multiplier `1`. -/
def chain3 : RT := RT.mk 2 1 [2] [RT.mk 2 1 [2] [RT.mk 2 1 [2] [RT.mk 2 1 [2] []]]]

/-- Without the step condition the depth bound fails: the chain reaches generation `3 = 2 * log2 2 + 1`, so it is
not a well-formed tree for `n = 2`. -/
theorem chain_not_wf : levelAt (2 * Nat.log 2 2 + 1) [chain3] ≠ [] ∧ ¬ Wf 2 1 chain3 := by
  have h1 : levelAt (2 * Nat.log 2 2 + 1) [chain3] ≠ [] := by
    have hl : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hl]
    simp [chain3, levelAt, RT.kids]
  refine ⟨h1, fun hw => h1 (depth_le hw ?_)⟩
  simp [chain3, RT.degs]

/-- The cost conclusion fails without the gcd hypothesis: with a gcd cost larger than the bound the tree cost of a
single node exceeds the bound. -/
theorem treeCost_needs_gcd (B : ℝ) (hB : 0 ≤ B) :
    ∃ gcdc : ℕ → ℕ → ℝ, (∀ n m, 0 ≤ gcdc n m) ∧
      B < treeCost (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) gcdc 5 1 treeEx 1 := by
  refine ⟨fun _ _ => B + 1, fun _ _ => by positivity, ?_⟩
  simp only [treeCost, nodeCostN, nodeGcd, treeEx, levelAt, RT.kids, List.range_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.flatMap_cons, List.flatMap_nil, zero_add]
  have : (1 : ℝ) ≤ ((Nat.primeFactors 6).card + 2 : ℕ) := by exact_mod_cast (by omega)
  simp only [RT.d, RT.degs]
  norm_num
  nlinarith

/-- All hypotheses of `theorem1_tree` hold together: `γ = 1`, constants `1`, cost functions equal to their bounds,
`f = X` over `F_2`, `n = 2`, `t = 2`, `S = {3}`, `T = {1}`. -/
theorem theorem1_tree_content :
    ∃ h : (ZMod 2)[X], h.Monic ∧ Squarefree h ∧ (UniqueFactorizationMonoid.normalizedFactors h).card ≤ 2 / 2 := by
  have h2 : ⌈((2 : ℕ) : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have hs : ((2 : ℕ) : ℝ) ^ (1 / (1 + (1 : ℝ))) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hs]
    have h1 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h0 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    constructor <;> push_cast <;> linarith
  have hcov := divisorCover_factorial 2
  have hcov' : DivisorCover 2 (({3} : Finset ℕ).image (fun s : ℕ => (s : ℤ)))
      (({1} : Finset ℕ).image (fun s : ℕ => (s : ℤ))) := by
    simpa [Finset.image_singleton, Nat.factorial] using hcov
  have hf : (X : (ZMod 2)[X]).Monic := monic_X
  have hsq : Squarefree (X : (ZMod 2)[X]) := (irreducible_X).squarefree
  obtain ⟨h, -, hm, hs, -, hc, -, -⟩ := theorem1_tree (γ := 1) (Cx := 1) (Co := 1) (Cg := 1) (Cf := 1) (Cs := 1)
    (Ce := 1) (lam := fun _ => 1) (ext := fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ))
    (ordf := fun _ ℓ m => (ℓ : ℝ) * m) (fac := fun n => (n : ℝ)) (gcdc := fun _ m => (m : ℝ))
    (sqf := fun n => (n : ℝ)) (edf := fun n => (n : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun n t => by positivity)
    (fun _ _ => by positivity) (fun n t _ _ => by simp) (fun n ℓ m _ => by simp) (fun n => by simp)
    (fun n m _ => by simp) (fun n => by simp) (fun n => by simp)
    (X : (ZMod 2)[X]) hf hsq (n := 2) (t := 2) le_rfl (by simp) h2.symm {3} {1}
    (by simp) (by simp) hcov'
  exact ⟨h, hm, hs, hc⟩

end U05T1
