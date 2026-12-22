import Expectiminimax.Lower

/-!
# Non-vacuity of Theorem 1

A concrete instance (`d = 2`, `m = 1`, a maximum layer, `ε = 1/8`, so `a = 1`): the numerical hypotheses
hold, the layer parameters are admissible and the gap is `1/2 = 4ε`, the tree takes the two root values
`0` and `1/2` on two Boolean inputs of the domain, and the estimate of a zero-query algorithm has root mean
square error `1/2`, so the conclusion fails once `ε ≤ 1/8` is dropped.
-/

namespace Expectiminimax

open Finset Matrix
open Classical

/-- The numerical hypotheses of Theorem 1 hold for `d = 2`, `m = 1`, `ε = 1/8`, `a = 1`. -/
theorem content_params :
    ((2 : ℝ) ^ 1)⁻¹ / 4 ≤ 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 8 ∧
      IsLeast {a : ℕ | 1 ≤ 4 * (1 / 8 : ℝ) * (2 : ℝ) ^ a} 1 := by
  refine ⟨by norm_num, le_rfl, ⟨by norm_num, fun a ha => ?_⟩⟩
  by_contra h
  have : a = 0 := by omega
  subst this
  norm_num at ha

/-- The instance parameters are admissible, and the gap `1/2` is at least `4ε`. -/
theorem content_valid :
    ValidKP 2 (treeKinds [true]) (hardPs 2 1 1 1) ∧
      gapOf 2 (treeKinds [true]) (hardPs 2 1 1 1) = 1 / 2 ∧
      4 * (1 / 8 : ℝ) ≤ gapOf 2 (treeKinds [true]) (hardPs 2 1 1 1) := by
  have hv : ValidKP 2 (treeKinds [true]) (hardPs 2 1 1 1) := by
    simp [treeKinds, hardPs, ValidKP, ValidLayer, layerFor, restPs]
  have hg : gapOf 2 (treeKinds [true]) (hardPs 2 1 1 1) = 1 / 2 := by
    simp [treeKinds, hardPs, gapOf, layerFor, restPs]
  exact ⟨hv, hg, by rw [hg]; norm_num⟩

/-- The two root values on two inputs of the domain: leaves all `0` give `0`, one high leaf below the first
child gives `1/2`. -/
theorem content_values :
    treeVal 2 (treeKinds [true]) (fun _ => 0) = 0 ∧
    treeVal 2 (treeKinds [true])
      (fun p : Fin 2 × Fin 2 × Unit => if p.1 = 0 ∧ p.2.1 = 0 then (1 : ℝ) else 0) = 1 / 2 := by
  have e : ∀ c : Fin 2 → ℝ, (⨆ i, c i) = max (c 0) (c 1) := by
    intro c
    exact le_antisymm (ciSup_le fun i => by fin_cases i <;> simp)
      (max_le (le_ciSup (Set.finite_range c).bddAbove 0) (le_ciSup (Set.finite_range c).bddAbove 1))
  constructor
  · show treeVal 2 [Kind.chance, Kind.max] (fun _ => (0 : ℝ)) = 0
    simp [treeVal, e, Fin.sum_univ_two]
  · show treeVal 2 [Kind.chance, Kind.max]
      (fun p : Fin 2 × Fin 2 × Unit => if p.1 = 0 ∧ p.2.1 = 0 then (1 : ℝ) else 0) = 1 / 2
    simp [treeVal, e, Fin.sum_univ_two]

/-- Values of the tree lie in `[0, 1]` for leaf values in `[0, 1]`. -/
theorem treeVal_mem (d : ℕ) (hd : 0 < d) : ∀ (ks : List Kind) (x : Idx d ks → ℝ),
    (∀ p, 0 ≤ x p ∧ x p ≤ 1) → 0 ≤ treeVal d ks x ∧ treeVal d ks x ≤ 1
  | [], x, hx => by
    have := hx ()
    simpa [treeVal] using this
  | k :: r, x, hx => by
    have IH := fun i => treeVal_mem d hd r (fun p => x (i, p)) (fun p => hx (i, p))
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    cases k with
    | chance =>
      simp only [treeVal]
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      constructor
      · apply div_nonneg (Finset.sum_nonneg fun i _ => (IH i).1) hd'.le
      · rw [div_le_one hd']
        calc ∑ i, treeVal d r (fun p => x (i, p)) ≤ ∑ _i : Fin d, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (IH i).2
          _ = d := by simp
    | max =>
      simp only [treeVal]
      exact ⟨le_trans (IH ⟨0, hd⟩).1 (le_ciSup (Set.finite_range (fun i : Fin d => treeVal d r (fun p => x (i, p)))).bddAbove (⟨0, hd⟩ : Fin d)),
        ciSup_le fun i => (IH i).2⟩
    | min =>
      simp only [treeVal]
      exact ⟨le_ciInf fun i => (IH i).1,
        le_trans (ciInf_le (Set.finite_range (fun i : Fin d => treeVal d r (fun p => x (i, p)))).bddBelow (⟨0, hd⟩ : Fin d)) (IH ⟨0, hd⟩).2⟩

/-- A zero-query algorithm that outputs `1/2` has root mean square error at most `1/2` on the tree with
`d = 2`, `m = 1`; the bound `√2 / (128 · 2^a · ε)` of Theorem 1 is positive for `ε = 1/2` and `a = 0`, so it
fails for this algorithm: the range `ε ≤ 1/8` cannot be dropped. -/
theorem content_wrong_epsilon :
    ∃ (alg : QAlg (Idx 2 (treeKinds [true])) (Set.Icc (0 : ℝ) 1) Unit Unit)
      (out : St (Idx 2 (treeKinds [true])) Unit Unit → ℝ),
      RMSEle alg out 0 (fun x => treeVal 2 (treeKinds [true]) (fun p => (x p : ℝ))) (1 / 2) ∧
      ¬ (Real.sqrt 2 ^ 1 / (128 * 2 ^ 0 * (1 / 2)) ≤ ((0 : ℕ) : ℝ)) := by
  let s0 : St (Idx 2 (treeKinds [true])) Unit Unit := (((0 : Fin 2), (0 : Fin 2), ()), (), ())
  let alg : QAlg (Idx 2 (treeKinds [true])) (Set.Icc (0 : ℝ) 1) Unit Unit :=
    ⟨fun _ => 1, fun _ => (by convert (Matrix.unitaryGroup Unit ℂ).one_mem), fun _ => 1,
      fun _ => (by convert (Matrix.unitaryGroup (St (Idx 2 (treeKinds [true])) Unit Unit) ℂ).one_mem),
      Pi.single s0 1, by
        rw [Finset.sum_eq_single s0 (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
        simp⟩
  refine ⟨alg, fun _ => 1 / 2, ?_, ?_⟩
  · intro x
    have hv := treeVal_mem 2 (by norm_num) (treeKinds [true]) (fun p => (x p : ℝ))
      (fun p => (x p).2)
    have : ∀ s, ‖alg.state x 0 s‖ ^ 2 = if s = s0 then 1 else 0 := by
      intro s
      simp only [QAlg.state, alg, Matrix.one_mulVec, Pi.single_apply]
      split_ifs <;> simp
    simp only [this]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    nlinarith [hv.1, hv.2]
  · have : (0 : ℝ) < Real.sqrt 2 ^ 1 / (128 * 2 ^ 0 * (1 / 2)) := by positivity
    simpa using this

end Expectiminimax
