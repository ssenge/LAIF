import CollListFix

/-!
# Corollary 2, upper bound: the listing cost with the promise that every class has two elements

With the promise that every class has exactly two elements, the stage that finds a class already holds both
preimages, so the recovery of the remaining preimages costs nothing (it is the program that returns its state).
This is the instance `c u = 2` of the cost accounting `listing_cost` with recovery constant `B = 0`.
For `12 ≤ N` and `1 ≤ K ≤ N^(2/5)` the two stage terms add up to at most `4 N^(2/3) K^(1/3)`, so the expected
cost of the whole run is at most a constant times `N^(2/3) K^(1/3)`.

The statement covers the expected cost of the classical-control program over the oracle queries, with the same
hypotheses as `listing_cost` (cost of the set-ups and of the walk stages, and the shape of the guesses).
-/

namespace CollListMain

open CollList QueryModel QueryModel.Prog Real
open scoped ENNReal

section Up

variable {Q : Type} {R : Q → Type} {σ : Type}
variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

/-- Corollary 2, upper bound: with the promise that all classes have two elements and `1 ≤ K ≤ N^(2/5)`, the
expected cost of the stages is at most `4 · 56 · 96000 · 5 C · N^(2/3) K^(1/3)`. -/
theorem cor2_listing_cost (setup walk : ℕ → σ → Prog Q R σ) (x : σ)
    (N K C : ℝ) (hN : 12 ≤ N) (hK : 1 ≤ K) (hKN : K ≤ N ^ ((2:ℝ)/5)) (hC : 0 ≤ C)
    (I L : ℕ) (k : ℕ → ℕ) (hI : (2:ℝ)^I < N ^ ((2:ℝ)/3))
    (hprev : ∀ i < I, (2:ℝ)^i ≤ 32*K/(1/1500) ∨ 2*(2:ℝ)^i ≤ K)
    (hk : ∀ i ≤ I, (k i:ℝ) ≤ 2*(2:ℝ)^i)
    (hsetup : RadixCost ans cost setup N C I)
    (hwalk : ∀ i ≤ I, ∀ y, expCost ans cost (walk i y) ≤
      ENNReal.ofReal (C * walkBudget N (2^i) (k i))) :
    expCost ans cost ((chain (fun i y => (setup i y).bind (walk i)) x (I+1)).bind
      (fun y => chain (fun _ z => (Prog.pure z : Prog Q R σ)) y L)) ≤
      ENNReal.ofReal (4 * (56 * 96000 * (5*C)) * (N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3))) := by
  have hgr : GroverCost ans cost (fun _ z => (Prog.pure z : Prog Q R σ)) N 0 (fun _ => 2) L := by
    intro u _ z
    rw [expCost_pure]
    exact bot_le
  have h := listing_cost ans cost setup walk (fun _ z => (Prog.pure z : Prog Q R σ)) x N K C 0 hN
    (by linarith) hC le_rfl I L k (fun _ => 2) hI hprev hk hsetup hwalk hgr
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := cor2_stage_sum (N := N) (K := K) (by linarith) hK hKN
  have hc : 0 ≤ 56 * 96000 * (5*C) := by positivity
  simp only [zero_mul, add_zero]
  calc 56 * 96000 * (5 * C) * (N ^ ((2:ℝ)/3) * (K+1) ^ ((1:ℝ)/3) + √N * (K+1) ^ ((3:ℝ)/4))
      ≤ 56 * 96000 * (5 * C) * (4 * (N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3))) :=
        mul_le_mul_of_nonneg_left hs hc
    _ = _ := by ring

end Up

end CollListMain
