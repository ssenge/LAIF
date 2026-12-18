import Mathlib
import U05X_Main
import U05CM_Content

/-!
# Non-vacuity of Corollary 2 with the extraction cost

* `wired_content`: the divisor hypothesis `D(2, 0)` and the cited costs of the zero cost functions satisfy the
  hypotheses of `corollary2_wired`; for a linear cost of ring operations the cost of every call is positive, so
  the inequality of the conclusion is not between zero and a bound.
* `wired_needs_arith`: the cost statement on arithmetic cannot be dropped. With a cubic cost of ring operations
  and all other cost functions as before, the conclusion fails for the input `X ^ n` over `F_2` viewed as one
  piece of degree `n`.
-/

namespace U05X
open U05C2 U05CM Polynomial Filter Topology

/-- Linear cost of ring operations, all other costs zero. -/
noncomputable def P1 : Prims := { P0 with Cmul := fun d _ => (d : ℝ) }

theorem cited_P1 : Cited P1 := by
  have h := cited_zero
  refine ⟨?_, h.frob, h.multi, h.ddf, h.order, h.step, h.facord, h.sqedf, h.fallback⟩
  refine ⟨fun _ _ => 1, bnd_const 1 zero_le_one, ?_⟩
  intro n d L h1 h2 h3
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [P1, P0]
  · simp only [P1, P0]; positivity
  · simp only [P1]; positivity
  · simp only [P1]; nlinarith

/-- For the linear cost of ring operations, a call of degree `d` costs at least `2 d`. -/
theorem callCostFixed_P1 {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (t d : ℕ) (L : ℝ) :
    2 * (d : ℝ) ≤ callCostFixed P1 D t d L := by
  unfold callCostFixed prepFixed nodeFixed
  simp only [P1, P0, mul_zero, zero_add]
  have : (0 : ℝ) ≤ (4 * (sizeProg D t : ℝ) + 4) * d := by positivity
  nlinarith

/-- Hypotheses and conclusion of the corollary for `D(2, 0)`. -/
theorem wired_content :
    DivisorHyp 2 0 (fun _ _ => 0) ∧ DivisorCosts P0 ∧ DivisorCosts P1 ∧
    DivisorTimeWired.{0} 2 0 (fun _ _ => 0) P0 3 ∧ DivisorTimeWired.{0} 2 0 (fun _ _ => 0) P1 3 :=
  ⟨divisorHyp_two_zero, cited_zero, cited_P1,
    corollary2_wired (by norm_num) le_rfl P0 cited_zero divisorHyp_two_zero 3,
    corollary2_wired (by norm_num) le_rfl P1 cited_P1 divisorHyp_two_zero 3⟩

/-- Cubic cost of ring operations and of the fallback, all other costs zero. -/
noncomputable def inflM : Prims :=
  { P0 with Cmul := fun d _ => (d : ℝ) ^ 3, Cfb := fun n _ => (n : ℝ) ^ 3 }

/-- Only the arithmetic cost statement fails for `inflM`: the other cited statements hold. -/
theorem inflM_rest : Cited { inflM with Cmul := P0.Cmul } := by
  have h := cited_zero
  refine ⟨h.arith, h.frob, h.multi, h.ddf, h.order, h.step, h.facord, h.sqedf, 3, 0, ?_⟩
  intro n L _
  change 0 ≤ (n : ℝ) ^ 3 ∧ (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 * L ^ 0
  rw [pow_zero, mul_one]
  exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (by linarith) _⟩

/-- The input `X ^ n` over `F_2` as one piece of degree `n`, with no further levels. -/
noncomputable def pieceRun (n t G c7 : ℕ) (hn : 1 ≤ n) : Run (ZMod 2) n t G c7 where
  f := X ^ n
  hf := monic_X_pow _
  hdeg := natDegree_X_pow_le _
  gs := [X ^ n]
  rs := []
  hgs := by simp
  hrs := by simp
  hgmon := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    refine ⟨monic_X_pow _, ?_⟩
    intro h
    have := congrArg natDegree h
    simp at this
    omega
  hrmon := by simp
  hbig := by
    intro p hp h
    simp only [List.prod_nil] at h
    exact (hp.not_isUnit (isUnit_of_dvd_one h)).elim
  lvsS := []
  lvsL := []
  chainS := by simp [ChainFrom]
  chainL := by simp [ChainFrom]
  monS := by simp
  monL := by simp
  depthS := by simp
  depthL := by simp

theorem inflM_piece (D : DivisorData 2 0 (fun _ _ => 0)) (n0 c7 n : ℕ) (hn : 1 ≤ n) (L : ℝ) :
    (n : ℝ) ^ 3 ≤ algCostFixed inflM D n0 c7 n L (pieceRun n _ _ c7 hn) := by
  unfold algCostFixed
  split_ifs
  · exact le_rfl
  · simp only [mainCostFixed, pieceRun, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
      callCostFixed, prepFixed, nodeFixed, inflM, P0, mul_zero, zero_mul, add_zero, zero_add,
      Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    have h0 : 0 ≤ preCost D (tpar (max (2 : ℝ) 0) n) n := by unfold preCost; positivity
    have h1 : (0 : ℝ) ≤ (4 * (sizeProg D (tpar (max (2 : ℝ) 0) n) : ℝ) + 4) * (n : ℝ) ^ 3 := by positivity
    have h2 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith

/-- The cost statement on arithmetic cannot be dropped: with a cubic cost of ring operations the conclusion
of the corollary fails for every cutoff and every vanishing exponent. -/
theorem wired_needs_arith :
    Cited { inflM with Cmul := P0.Cmul } ∧ ¬ DivisorTimeWired.{0} 2 0 (fun _ _ => 0) inflM 3 := by
  refine ⟨inflM_rest, ?_⟩
  rintro ⟨D, n0, ε, C, hε, hb⟩
  obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog (Fintype.card (ZMod 2)))
    (by norm_num : (1 : ℝ) + max 2 0 / (1 + max 2 0) ≤ 5 / 3) hε C
  have hn1 : 1 ≤ n := by omega
  have hle := (hb (ZMod 2) n hn1 (pieceRun n _ _ 3 hn1)).1
  exact hbad.not_ge ((inflM_piece D n0 3 n hn1 _).trans hle)

end U05X
