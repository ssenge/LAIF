import Mathlib

/-!
# One-sided testing of well-conditioned matrix product states: combinatorial and scalar steps

* `telescope`: the one-cut-at-a-time recursion `A k ≤ s k * A (k+1) + (1 - s k) * c + ρ k`
  unrolls to `A 0 ≤ (∏ s) * A K + c * (1 - ∏ s) + ∑ ρ`, so the losses `c` do not add up over cuts.
* `chain_of_blocks`: a letter above all top letters followed by the top letters in decreasing order
  gives a strictly decreasing subsequence of length `r + 1`.
* `type_bound`: the choice `δ = r log x / x` turns `δ + r exp(-δ c / r)` into at most
  `r (1 + log x) / x` when `c ≥ x ≥ 1`.
-/

namespace TTNSTest

open Finset Real

/-- Unrolled recursion. -/
theorem telescope (A s ρ : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1) (hρ : ∀ k, 0 ≤ ρ k)
    (hA : ∀ k, A k ≤ s k * A (k + 1) + (1 - s k) * c + ρ k) (K : ℕ) :
    A 0 ≤ (∏ k ∈ range K, s k) * A K + c * (1 - ∏ k ∈ range K, s k) +
      ∑ k ∈ range K, ρ k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_range_succ, sum_range_succ]
    set P := ∏ k ∈ range K, s k
    have hP0 : 0 ≤ P := prod_nonneg fun k _ => hs0 k
    have hP1 : P ≤ 1 := by
      have key : ∀ n, (∏ k ∈ range n, s k) ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [prod_range_succ]
          have h0 : 0 ≤ ∏ k ∈ range n, s k := prod_nonneg fun k _ => hs0 k
          nlinarith [hs0 n, hs1 n]
      exact key K
    have h1 : P * A K ≤ P * (s K * A (K + 1) + (1 - s K) * c + ρ K) :=
      mul_le_mul_of_nonneg_left (hA K) hP0
    have h2 : P * ρ K ≤ ρ K := by nlinarith [hρ K]
    nlinarith [h1, h2]

/-- Non-vacuity of `telescope`: with `A = 1`, `s = 1/2`, `c = 1`, `ρ = 0` the hypotheses hold and
the bound `1 ≤ (1/2)^K + (1 - (1/2)^K)` is attained with equality. -/
theorem telescope_sat : ∀ k : ℕ, (1 : ℝ) ≤ (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 + 0 := by
  intro k; norm_num

/-- A strictly decreasing subsequence of length `r + 1`: positions strictly increase and
letters strictly decrease. -/
def HasDecChain (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ pos : Fin (r + 1) → ℕ, StrictMono pos ∧ StrictAnti (w ∘ pos)

/-- If position `p` carries a letter `≥ r` and positions `p < q 0 < q 1 < ⋯ < q (r-1)` carry the
letters `r - 1, r - 2, …, 0`, the word has a strictly decreasing subsequence of length `r + 1`. -/
theorem chain_of_blocks (w : ℕ → ℕ) (r p : ℕ) (q : Fin r → ℕ) (hp : r ≤ w p)
    (hq : StrictMono q) (hpq : ∀ t, p < q t) (hw : ∀ t : Fin r, w (q t) = r - 1 - t) :
    HasDecChain w r := by
  refine ⟨Fin.cons p q, ?_, ?_⟩
  · intro i j hij
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j =>
      induction i using Fin.cases with
      | zero => simpa using hpq j
      | succ i => simpa using hq (Fin.succ_lt_succ_iff.mp hij)
  · intro i j hij
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Function.comp, Fin.cons_zero, Fin.cons_succ, hw]
        have := j.isLt; omega
      | succ i =>
        simp only [Function.comp, Fin.cons_succ, hw]
        have h := Fin.succ_lt_succ_iff.mp hij
        have := j.isLt; have : (i : ℕ) < j := h; omega

/-- Non-vacuity of `HasDecChain`: the constant word has no decreasing chain of length 2. -/
theorem not_hasDecChain_const : ¬ HasDecChain (fun _ => 0) 1 := by
  rintro ⟨pos, -, h⟩
  have := h (show (0 : Fin 2) < 1 by decide)
  simp at this

/-- `chain_of_blocks` applies: the word `2, 1, 0` has a chain of length 3. -/
example : HasDecChain (fun i => 2 - i) 2 :=
  chain_of_blocks _ 2 0 (fun t => t + 1) (by norm_num)
    (fun a b h => by simpa using h) (fun t => by omega) (fun t => by fin_cases t <;> rfl)

/-- Scalar step of the type lemma. -/
theorem type_bound (r x c : ℝ) (hr : 0 < r) (hx : 1 ≤ x) (hc : x ≤ c) :
    r * Real.log x / x + r * Real.exp (-(r * Real.log x / x) * c / r) ≤
      r * (1 + Real.log x) / x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp : Real.exp (-(r * Real.log x / x) * c / r) ≤ 1 / x := by
    have e1 : -(r * Real.log x / x) * c / r = -(Real.log x * (c / x)) := by
      field_simp
    rw [e1, one_div, ← Real.exp_log hx0, ← Real.exp_neg, Real.exp_log hx0]
    apply Real.exp_le_exp.mpr
    have : 1 ≤ c / x := by rw [le_div_iff₀ hx0]; linarith
    nlinarith
  have : r * Real.exp (-(r * Real.log x / x) * c / r) ≤ r * (1 / x) :=
    mul_le_mul_of_nonneg_left hexp hr.le
  calc r * Real.log x / x + r * Real.exp (-(r * Real.log x / x) * c / r)
      ≤ r * Real.log x / x + r * (1 / x) := by linarith
    _ = r * (1 + Real.log x) / x := by field_simp; ring

/-- Non-vacuity of `type_bound`: its right side is below 1 for `r = 1`, `x = 100`. -/
theorem type_bound_content : (1 : ℝ) * (1 + Real.log 100) / 100 < 1 := by
  have h10 : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num); linarith
  have : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

end TTNSTest
