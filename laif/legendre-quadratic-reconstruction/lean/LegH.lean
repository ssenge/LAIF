import Mathlib
import LegFix
import LegHPost
import LegHQuadric

/-! # Running time of the classical post-processing and total cost of Theorem 2

The cost model is the counted register machine of `LegHCore`: a program is a list of instructions, each an
addition, subtraction, multiplication, inversion, constant or Legendre symbol evaluation over the field, with unit
cost, and the cost of a program is its length.

* Theorem 2: `thm2Post k` halves the shift found by the hidden subgroup step and confirms the candidate monic quadratic
  at `k` points; its cost is `3 + 5 k` (`cost_thm2Post`), and its output registers are the differences between the
  Legendre symbol of the candidate and the oracle values (`thm2Post_correct`).
* Theorem 1: `nestedBlocks d k` confirms a candidate constant term for a polynomial of degree `d` at `k` points with
  cost `k (2 d + 3)` (`cost_nestedBlocks`, `nestedBlocks_correct`).
* Theorem 3: `thm3Post N n` builds and solves the linear system for the shift and the quadratic part, inverts the
  matrix and computes the character of the constant term; its cost is at most `2000 (n + 1)^6 (ℓ + 1)` when the
  number of samples is at most `8 d + 16 ℓ`, with `d = n + n (n + 1) / 2` unknowns (`thm3Post_cost_poly`).  The
  linear solve is proved correct (`elimProg_solves`).
* `theorem2_total_cost` combines the cost statement `LegFix.theorem2_cost_model` with the post-processing: the
  expected number of rounds times the sum of the cost of one round (`2 m N` oracle calls, `Q1` further operations,
  the decoder cost `T`) and the post-processing cost is at most `2^{C' √(log₂ p)}`.

The Weil bound and the dihedral hidden subgroup algorithm with decoder cost remain hypotheses.
-/

open LegG LegModel LegFix

namespace LegH

instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- **Theorem 2, total cost.**  From the Weil bound and the dihedral hidden subgroup hypothesis with decoder cost,
for primes `p ≥ 17` and `k ≤ 60 (ln p + 1)` confirmation points, there are `m`, `N`, `T` and a decoder `Dec` with
`K.impl p N Dec T`, with the success and failure bounds of `LegFix.theorem2_cost_model`, and the expected number of
rounds times (`2 m N + Q1 + T` plus the cost of the post-processing program `thm2Post k` over `ZMod p`) is at most
`2^{C' √(log₂ p)}`. -/
theorem theorem2_total_cost (K : CostModel) (hW : WeilBound) (hK : KuperbergCostDHSP K) (C1 : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime], 17 ≤ p → ∀ (s D : ZMod p), D ≠ 0 →
      ∀ (Q1 : ℕ) (θ : ℝ), (Q1 : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) →
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ θ → θ ≤ 1 →
        ∀ k : ℕ, (k : ℝ) ≤ 60 * (Real.log p + 1) →
        ∃ (m N T : ℕ) (Dec : Decoder p N), K.impl p N Dec T ∧
          (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
          2 * ((Finset.univ : Finset (Fin m → ZMod p)).filter fun A =>
            ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
          (∀ A : Fin m → ZMod p,
            Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
            1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
          1 / 16 ≤ roundSuccess s D m Dec θ ∧ roundSuccess s D m Dec θ ≤ 1 ∧
          expectedRounds (roundSuccess s D m Dec θ) *
              (2 * (m : ℝ) * N + Q1 + T + (cost (thm2Post (F := ZMod p) k) : ℝ)) ≤
            (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨C', hC', h⟩ := theorem2_cost_model K hW hK C1
  refine ⟨max C' 11 + 1, by positivity, ?_⟩
  intro p _ hp17 s D hD Q1 θ hQ1 hθ hθ1 k hk
  obtain ⟨m, N, T, Dec, hI, hm, hbad, hgood, hρ1, hρ2, hcost⟩ := h p hp17 s D hD Q1 θ hQ1 hθ hθ1
  refine ⟨m, N, T, Dec, hI, hm, hbad, hgood, hρ1, hρ2, ?_⟩
  set ρ := roundSuccess s D m Dec θ with hρ
  have hρ0 : 0 < ρ := by linarith
  have hE : expectedRounds ρ = 1 / ρ := expectedRounds_eq hρ0 hρ2
  have hE16 : expectedRounds ρ ≤ 16 := by
    rw [hE, div_le_iff₀ hρ0]; linarith
  have hE0 : 0 ≤ expectedRounds ρ := by rw [hE]; positivity
  obtain ⟨hL4, -⟩ := logb_facts p (by omega)
  set L := Real.logb 2 p with hL
  have hP : (cost (thm2Post (F := ZMod p) k) : ℝ) = 3 + 5 * (k : ℝ) := by
    rw [cost_thm2Post]; push_cast; ring
  have hlog : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hpoly := cost_poly_le p (by omega) (3 * k + 1) (by push_cast; nlinarith)
  have h16P : 16 * (3 + 5 * (k : ℝ)) ≤ (2 : ℝ) ^ (11 * Real.sqrt L) := by
    refine le_trans ?_ hpoly
    push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsL : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt L := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ Real.sqrt L := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  set X := (2 : ℝ) ^ (max C' 11 * Real.sqrt L) with hX
  have hX1 : (2 : ℝ) ^ (C' * Real.sqrt L) ≤ X :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq0)
  have hX2 : (2 : ℝ) ^ (11 * Real.sqrt L) ≤ X :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq0)
  have hX0 : 0 ≤ X := by positivity
  have hfin : (2 : ℝ) ^ ((max C' 11 + 1) * Real.sqrt L) = X * (2 : ℝ) ^ Real.sqrt L := by
    rw [hX, ← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hP, mul_add]
  calc expectedRounds ρ * (2 * (m : ℝ) * N + Q1 + T) + expectedRounds ρ * (3 + 5 * (k : ℝ))
      ≤ (2 : ℝ) ^ (C' * Real.sqrt L) + 16 * (3 + 5 * (k : ℝ)) := by
        refine add_le_add hcost ?_
        exact mul_le_mul_of_nonneg_right hE16 (by positivity)
    _ ≤ X + X := add_le_add hX1 (h16P.trans hX2)
    _ ≤ X * (2 : ℝ) ^ Real.sqrt L := by nlinarith
    _ = _ := hfin.symm

/-! ### Non-vacuity -/

/-- **Concrete instance of `theorem2_total_cost`** at `p = 17`, `s = 0`, `D = 1`, `Q1 = 0`, `θ = 1`, `k = 1`
confirmation point: the total cost of a round, including the post-processing, is bounded. -/
theorem theorem2_total_instance_17 (K : CostModel) (hW : WeilBound) (hK : KuperbergCostDHSP K) :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ C' : ℝ, 0 < C' ∧ ∃ (m N T : ℕ) (Dec : Decoder 17 N), K.impl 17 N Dec T ∧
      1 / 16 ≤ roundSuccess 0 1 m Dec 1 ∧
      expectedRounds (roundSuccess 0 1 m Dec 1) *
          (2 * (m : ℝ) * N + (0 : ℕ) + T + (cost (thm2Post (F := ZMod 17) 1) : ℝ)) ≤
        (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 (17 : ℕ))) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨C', hC', h⟩ := theorem2_total_cost K hW hK 0
  obtain ⟨h1, h2, h3⟩ := theorem2_cost_side_hyps 0 17 (by norm_num)
  have hk : ((1 : ℕ) : ℝ) ≤ 60 * (Real.log (17 : ℕ) + 1) := by
    have : (0 : ℝ) ≤ Real.log (17 : ℕ) := Real.log_nonneg (by norm_num)
    push_cast at this ⊢; linarith
  obtain ⟨m, N, T, Dec, hi, -, -, -, h6, -, h8⟩ := h 17 le_rfl 0 1 one_ne_zero 0 1 (by simpa using h1) h2 h3 1 hk
  exact ⟨C', hC', m, N, T, Dec, hi, h6, h8⟩

/-- The post-processing cost is not bounded without a bound on the number of confirmation points. -/
theorem thm2Post_cost_unbounded (B : ℕ) : ∃ k : ℕ, B < cost (thm2Post (F := ZMod 17) k) :=
  ⟨B, by rw [cost_thm2Post]; omega⟩

/-- Halving: over `ZMod 17`, `t = 5` gives `s = 11`, and `2 s = t`. -/
example (r : Reg → ZMod 17) (h : r (0, 0) = 5) : run (halfProg (F := ZMod 17)) r (1, 2) = 11 := by
  have h2 := halfProg_correct (F := ZMod 17) (by decide) r
  rw [h] at h2
  generalize run (halfProg (F := ZMod 17)) r (1, 2) = x at h2 ⊢
  revert x; decide

/-- Without the hypothesis that two is invertible, halving fails: over `ZMod 2`, no `s` has `2 s = 1`. -/
theorem halfProg_fails_char_two : ∃ r : Reg → ZMod 2,
    2 * run (halfProg (F := ZMod 2)) r (1, 2) ≠ r (0, 0) :=
  ⟨fun _ => 1, by
    rw [halfProg_value]
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]⟩

/-- The cost of the confirmation of Theorem 1, `d = 2`, three points. -/
example : cost (nestedBlocks (F := ZMod 17) 2 3) = 21 := by rw [cost_nestedBlocks]

/-- The elimination program needs the trivial kernel: with `A = 0` over `ZMod 3` (`N = d = r = 1`), the arrays for
`X = 0` and `X = 1` coincide, so no program output can equal `X` in both cases. -/
theorem elimProg_needs_kernel :
    ¬ ∀ X : Matrix (Fin 1) (Fin 1) (ZMod 3),
      run (elimProg 1 1 1) (loadArr (0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) ((0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) * X))
        (0, 1 + 0) = X 0 0 := by
  intro h
  have h0 := h 0
  have h1 := h 1
  simp only [Matrix.zero_mul] at h0 h1
  have h2 := h0.symm.trans h1
  simp at h2

/-- Instance of the solve: `A = 1`, `X = 1` over `ZMod 3`. -/
example : run (elimProg 1 1 1) (loadArr (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    ((1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) * (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)))) (0, 1 + 0) = 1 := by
  have := elimProg_solves (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
    (fun v hv => by simpa using hv) 0 0
  simpa using this

/-- The post-processing cost of Theorem 3 grows at least linearly in the number of samples, so the bound
`thm3Post_cost_poly` needs its hypothesis on `N`. -/
theorem thm3Post_cost_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] (N n : ℕ) :
    N ≤ cost (thm3Post (F := F) N n) := by
  simp only [thm3Post, cost_append, cost_rowsProg]
  nlinarith [Nat.zero_le (2 * n + npairs n), Nat.zero_le (cost (elimProg (F := F) N (dimU n) 1))]

/-- For `n = 2` and `ℓ = 0` the number of unknowns is `5` and `N = 40` samples satisfy the hypothesis of
`thm3Post_cost_poly`. -/
example : dimU 2 = 5 ∧ 40 ≤ 8 * dimU 2 + 16 * 0 := by decide

example : cost (thm3Post (F := ZMod 17) 40 2) ≤ 2000 * 3 ^ 6 * 1 :=
  thm3Post_cost_poly 40 2 0 (by decide)

end LegH
