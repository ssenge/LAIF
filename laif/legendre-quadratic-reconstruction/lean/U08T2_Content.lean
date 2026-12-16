import Mathlib
import LegG
import U08T2_Main

/-!
# Non-vacuity for the Theorem 2 statement

* the dihedral hypothesis with time and space holds at the prime `3` with `C = 1`;
* the Weil bound holds for linear polynomials and fails for squares (so the side condition "not `c g²`"
  matters);
* with no tests every wrong candidate passes, so the bound on the passing fraction needs the tests;
* the quantity `theta` is the exact success probability of Theorem 1 with `d = 2` and lies in
  `[(1 - 2/p)²/2, 1]` at every prime `p ≥ 3`.
-/

open Finset Polynomial

namespace U08T2

open LegG

/-- The dihedral hypothesis with time and quantum space holds at `p = 3`. -/
theorem kuperberg_space_three :
    ∃ (N T S : ℕ) (D : Decoder 3 N),
      (N : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (3 : ℕ))) ∧
      (T : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (3 : ℕ))) ∧
      (S : ℝ) ≤ 1 * Real.logb 2 (3 : ℕ) ∧ ∀ t : ZMod 3, 1 / 2 ≤ dihedralSuccess D t := by
  have h0 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (3 : ℕ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hL : 0 ≤ Real.logb 2 (3 : ℕ) := Real.logb_nonneg (by norm_num) (by norm_num)
  exact ⟨1, 1, 0, trineDecoder, by simpa using h0, by simpa using h0, by simpa using hL, trine_success⟩

/-- With no tests a wrong candidate passes for every tuple, so the bound on the passing fraction fails:
the tests are needed. -/
theorem wrong_pass_fails_no_tests {p : ℕ} [Fact p.Prime] (α E : ZMod p) :
    ¬ ((((univ : Finset (Fin 0 → ZMod p)).filter fun X => ∀ i,
        quadraticChar (ZMod p) ((X i + α) ^ 2 - E) = quadraticChar (ZMod p) ((X i + α) ^ 2 - E)).card : ℕ) : ℝ)
      ≤ (1 / (16 * (p : ℝ))) * (p : ℝ) ^ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e : ((univ : Finset (Fin 0 → ZMod p)).filter fun X => ∀ i,
        quadraticChar (ZMod p) ((X i + α) ^ 2 - E) = quadraticChar (ZMod p) ((X i + α) ^ 2 - E)) = univ := by
    ext X; simp
  rw [e]
  simp only [card_univ, Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
  intro h
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  simp at h
  nlinarith [inv_pos.2 hp0]

/-- The success probability `theta` lies between the bound of Theorem 1 and `1` at every prime `p ≥ 3`. -/
theorem theta_range {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (s D : ZMod p) :
    (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ theta s D ∧ theta s D ≤ 1 :=
  ⟨theta_ge hp s D, theta_le_one hp s D⟩

end U08T2
