import U05V2_Full
import U05CM_Content

namespace U05V2
open scoped ENNReal
open U05W3 U05CM PolyFactor U05C2 U05T1

/-- Two squarefree pieces of degree one; the fast forest has two single-node trees. -/
def twoTrace : Trace 2 0 1 where
  pieces := [1, 1]
  positive := by simp
  sum_le := by simp
  fast := {
    roots := [RT.mk 1 1 [1] [], RT.mk 1 1 [1] []]
    valid := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        exact Wf.mk zero_lt_one (by norm_num) (by simp) (by simp) (one_dvd _) (by simp) (by simp) (by simp)
    total := by simp [degSum, RT.degs] }
  slow := ⟨[], by simp, by simp [degSum]⟩
  order_pos := zero_lt_one
  divides := by simp [RT.d]

/-- Primitives with order success probability `1/2`, unit squarefree cost and no other cost. -/
noncomputable def P2 : Prims := { P0 with pc1 := 1 / 2, Csq := fun _ _ => 1 }

theorem log_two : Nat.log 2 2 = 1 := by decide

theorem depth_two : depth 2 = 3 := by simp [depth, log_two]

theorem twoTrace_level0 : levelAt 0 twoTrace.fast.roots = [RT.mk 1 1 [1] [], RT.mk 1 1 [1] []] := rfl
theorem twoTrace_level1 : levelAt 1 twoTrace.fast.roots = [] := rfl
theorem twoTrace_level2 : levelAt 2 twoTrace.fast.roots = [] := rfl

theorem twoTrace_nodes : nodes twoTrace.fast = 2 := by
  simp [nodes, depth_two, List.range_succ, degrees, twoTrace_level0, twoTrace_level1, twoTrace_level2,
    RT.degs]

theorem twoTrace_costList (L : ℝ) :
    costList P2 twoTrace L = [ENNReal.ofReal 40, ENNReal.ofReal 40] := by
  simp [costList, depth_two, List.range_succ, degrees, twoTrace_level0, twoTrace_level1,
    twoTrace_level2, RT.degs, node, P2, P0, bits, trials, log_two]
  norm_num

theorem levelAt_nil (k : ℕ) : levelAt k ([] : List RT) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [levelAt] using ih

theorem twoTrace_slow (L : ℝ) : slowCost P2 linear twoTrace L = 9 := by
  have hp : (0 : ℝ) < linear.p := by norm_num [linear]
  have hp1 : linear.p ≤ 1 := by norm_num [linear]
  have hc : charge twoTrace.slow (node P2 2 (ell 2 0) (repeatCost P2.pc1 1) L) = 0 := by
    simp [charge, degrees, twoTrace, levelAt_nil]
  have hpc : piece linear P2 0 L 1 = 4 := by
    have h := repeatCost_eq hp hp1 (linear.attempt 1 (min 0 1) L + linear.check 1 (min 0 1) L)
    simp only [piece, checked, h]
    simp [linear, P2, P0]
    norm_num
  unfold slowCost
  rw [hc]
  simp only [twoTrace, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hpc]
  norm_num [P2]

theorem twoTrace_small : 1 < 2  ^ bits 2 := by
  simp [bits, log_two]

theorem twoTrace_pc1 : P2.pc1 ≤ 1 := by norm_num [P2]

theorem sum_fin_two (s a b : ℝ≥0∞) (l : List ℝ≥0∞) (h : l = [a, b]) :
    (∑ i : Fin l.length, s ^ (i : ℕ) * l[i]) = a + s * b := by
  subst h
  simp [Fin.sum_univ_succ]

theorem twoTrace_ert (L : ℝ) :
    ert (fullProg P2 linear twoTrace L twoTrace_pc1) =
      ENNReal.ofReal (1 + (40 + 63 / 64 * 40 + 127 / 4096 * 9)) := by
  have hm := miss_eq (p := P2.pc1) (by norm_num [P2]) twoTrace_pc1 (trials 2) 2
  unfold fullProg
  rw [if_pos twoTrace_small]
  simp only [ert]
  rw [ert_chainProg]
  have hl : (costList P2 twoTrace L).length = 2 := by rw [costList_length, twoTrace_nodes]
  have e : ∀ x : ℝ≥0∞, (1 - blockProb P2.pc1 (trials 2) ^ (costList P2 twoTrace L).length) * x =
      ENNReal.ofReal (127 / 4096) * x := by
    intro x
    rw [hl, hm]
    congr 2
    simp [miss, P2, trials, log_two]
    norm_num
  rw [e, twoTrace_slow]
  rw [sum_fin_two _ _ _ _ (twoTrace_costList L)]
  have hs : blockProb P2.pc1 (trials 2) = ENNReal.ofReal (63 / 64) := by
    simp only [blockProb, P2, trials, log_two]
    congr 1
    norm_num
  rw [hs]
  have h1 : P2.Csq 2 L = 1 := rfl
  rw [h1, ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]

theorem twoTrace_charge (L : ℝ) :
    charge twoTrace.fast (node P2 2 (bits 2) (trials 2) L) = 80 := by
  simp [charge, depth_two, List.range_succ, degrees, twoTrace_level0, twoTrace_level1,
    twoTrace_level2, RT.degs, node, P2, P0, bits, trials, log_two]
  norm_num

theorem twoTrace_miss : miss P2.pc1 (trials 2) 2 = 127 / 4096 := by
  simp [miss, P2, trials, log_two]
  norm_num

theorem twoTrace_expected (L : ℝ) : expected P2 linear twoTrace L = 81 + 127 / 4096 * 9 := by
  unfold expected fastCost weight
  rw [if_pos twoTrace_small, twoTrace_nodes, twoTrace_miss, twoTrace_slow, twoTrace_charge]
  simp [P2]
  norm_num

theorem twoTrace_nonneg (L : ℝ) : CostsNonneg P2 linear twoTrace L := by
  refine ⟨fun m => by simp [P2, P0], fun m => by simp [P2, P0], by simp [P2], ?_⟩
  rw [twoTrace_slow]; norm_num

/-- Non-vacuity: for two blocks of six trials with success probability `1/2`, the hypotheses hold,
the program has an explicit expected cost, and it is strictly below the accounting formula,
because the formula charges the fast stage in full. -/
theorem nonvacuity (L : ℝ) :
    (1 / 2 : ℝ) ≤ P2.pc1 ∧ P2.pc1 ≤ 1 ∧ CostsNonneg P2 linear twoTrace L ∧
    ert (fullProg P2 linear twoTrace L twoTrace_pc1) =
      ENNReal.ofReal (1 + (40 + 63 / 64 * 40 + 127 / 4096 * 9)) ∧
    ert (fullProg P2 linear twoTrace L twoTrace_pc1) < ENNReal.ofReal (expected P2 linear twoTrace L) := by
  refine ⟨by norm_num [P2], twoTrace_pc1, twoTrace_nonneg L, twoTrace_ert L, ?_⟩
  rw [twoTrace_ert, twoTrace_expected, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Failing case: if the block success probability is replaced by `1`, the fallback never runs and
the expected charge is `81`, strictly below the formula. -/
theorem failing_sure_success (L : ℝ) :
    ert (.seq (.charge (ENNReal.ofReal (P2.Csq 2 L)))
      (chainProg 1 le_rfl (ENNReal.ofReal (slowCost P2 linear twoTrace L)) (costList P2 twoTrace L))) <
        ENNReal.ofReal (expected P2 linear twoTrace L) := by
  simp only [ert]
  rw [ert_chainProg, sum_fin_two _ _ _ _ (twoTrace_costList L)]
  simp only [one_pow, one_mul, tsub_self, zero_mul, add_zero, twoTrace_expected]
  have h1 : P2.Csq 2 L = 1 := rfl
  rw [h1, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Failing case: with order success probability `1/4` the hypothesis `1/2 ≤ pc1` fails. -/
theorem failing_low_probability : ¬ ((1 / 2 : ℝ) ≤ 1 / 4) := by norm_num

end U05V2
