import Arborescence.Upper
import Arborescence.Lower

/-!
# Main theorems

The theorems of the README, in one place, with the README numbers.

* **Theorem 1** (`thm1_array`, `thm1_matrix`): the query program of `Arborescence/Program.lean`, with the explicit constants
  `48 c₀ √(n m) L³` and `48 c₀ n √n L³`, `L = ⌊log₂ n⌋ + 1`, and success probability at least `2/3`.
  Hypotheses: Theorem 6 of quant-ph/0401091 as an answer law `TopKSpec` and as a cost law.
* **Theorem 2** (`thm2_matrix`, `thm2_array`, `thm2_classical_matrix`, `thm2_classical_array`): the lower bounds, from the
  cited bounds `DHHMThm23`, `DHHMThm24` and `RandOR`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Finset QueryModel ENNReal

namespace Arborescence

/-- **Theorem 1 (README), array model.** See `theorem1_array`. -/
alias thm1_array := theorem1_array

/-- **Theorem 1 (README), matrix model.** See `theorem1_matrix`. -/
alias thm1_matrix := theorem1_matrix

/-- **Theorem 2 (README), quantum, matrix model.** See `quantum_matrix_lb`. -/
alias thm2_matrix := quantum_matrix_lb

/-! ## Theorem 2 in the array model, in terms of `n` and `m` -/

/-- The arithmetic of the family `K_{n₀+1,k}`: for `4n ≤ m ≤ n²/2` there are `n₀, k` with `n₀ + k + 1 = n` vertices and
between `m/6` and `m` edges, with `√(n m) ≤ 4 n₀ √k`. -/
theorem array_family_arith (n m : ℕ) (hn0 : 0 < n) (h1 : 4 * n ≤ m) (h2 : 2 * m ≤ n ^ 2) :
    ∃ n₀ k : ℕ, 2 ≤ k ∧ n₀ + k + 1 = n ∧ k * (n₀ + 1) ≤ m ∧ m ≤ 6 * (k * (n₀ + 1)) ∧
      Real.sqrt ((n : ℝ) * m) ≤ 4 * ((n₀ : ℝ) * Real.sqrt k) := by
  have hn : 8 ≤ n := by
    by_contra hlt
    push Not at hlt
    nlinarith
  set k := m / (2 * n) with hk
  have hk1 : 2 * n * k ≤ m := Nat.mul_div_le m (2 * n)
  have hk2 : m < 2 * n * (k + 1) := by
    have := Nat.lt_mul_div_succ m (show 0 < 2 * n by omega)
    simpa [hk, mul_comm] using this
  have hk3 : 2 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hk4 : 4 * k ≤ n := by
    by_contra hlt
    push Not at hlt
    nlinarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ + k + 1 = n := ⟨n - k - 1, by omega⟩
  have hn₀2 : n ≤ 2 * n₀ := by omega
  have e1 : n₀ + 1 = n - k := by omega
  refine ⟨n₀, k, hk3, hn₀, ?_, ?_, ?_⟩
  · rw [e1]
    calc k * (n - k) ≤ k * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ m := by nlinarith
  · rw [e1]
    have : 3 * n ≤ 4 * (n - k) := by omega
    have a1 : m ≤ 3 * n * k := by nlinarith [Nat.mul_le_mul_left n hk3]
    nlinarith
  · have a1 : m ≤ 3 * n * k := by nlinarith [Nat.mul_le_mul_left n hk3]
    have a2 : n ^ 2 ≤ 4 * n₀ ^ 2 := by nlinarith
    have h4 : n * m ≤ 16 * (n₀ ^ 2 * k) := by nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_right k a2]
    have h5 : ((n : ℝ) * m) ≤ 16 * ((n₀ : ℝ) ^ 2 * k) := by exact_mod_cast h4
    have e2 : Real.sqrt (16 * ((n₀ : ℝ) ^ 2 * k)) = 4 * ((n₀ : ℝ) * Real.sqrt k) := by
      rw [show (16 : ℝ) * ((n₀ : ℝ) ^ 2 * k) = (4 * n₀) ^ 2 * k by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      ring
    exact (Real.sqrt_le_sqrt h5).trans e2.le

/-- **Theorem 2 (README), quantum, array model.** From `DHHMThm24`: for `4n ≤ m ≤ n²/2` there is a family of
weightings of `K_{n₀+1,k}` with `n` vertices and between `m/6` and `m` edges on which every quantum algorithm that outputs a
minimum arborescence with probability at least `2/3` makes at least `c √(n m)` queries. -/
theorem thm2_array (h : DHHMThm24) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 0 < n → 4 * n ≤ m → 2 * m ≤ n ^ 2 →
      ∃ n₀ k : ℕ, 2 ≤ k ∧ n₀ + k + 1 = n ∧ k * (n₀ + 1) ≤ m ∧ m ≤ 6 * (k * (n₀ + 1)) ∧
        ∀ (W : Type) [Fintype W] [DecidableEq W]
          (A : QAlg (BIdx n₀ k) (ZMod 3) W (Option (BV n₀ k → BV n₀ k))),
          (∀ ω, 2 / 3 ≤ A.probIn (bipInput ω) (ArbCorrect (bipDigraph ω))) →
            c * Real.sqrt ((n : ℝ) * m) ≤ A.T := by
  obtain ⟨c₀, hc₀, h⟩ := quantum_array_lb h
  refine ⟨c₀ / 4, by positivity, fun n m hn h1 h2 => ?_⟩
  obtain ⟨n₀, k, hk, hn₀, he1, he2, hsq⟩ := array_family_arith n m hn h1 h2
  refine ⟨n₀, k, hk, hn₀, he1, he2, fun W _ _ A hA => ?_⟩
  have := h n₀ k hk W A hA
  calc c₀ / 4 * Real.sqrt ((n : ℝ) * m) ≤ c₀ / 4 * (4 * ((n₀ : ℝ) * Real.sqrt k)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c₀ * (n₀ : ℝ) * Real.sqrt k := by ring
    _ ≤ A.T := this

/-- **Theorem 2 (README), classical, matrix model.** From `RandOR`: a randomized algorithm that outputs a minimum
arborescence, or the correct report that none exists, with probability at least `2/3` on every instance of the family,
makes at least `c (n - 1)(n - 2)` queries on some path. -/
theorem thm2_classical_matrix (h : RandOR) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (r : V)
      (A : RandAlg (V × V) (fun _ => Option ℤ) (Option (V → V))),
      (∀ b : OJ r (fun _ _ => true) → Bool,
        2 / 3 ≤ A.prob (fun q => orMatrix r (fun _ _ => true) b q.1 q.2)
          (ArbCorrect (matGraph r (orMatrix r (fun _ _ => true) b)))) →
        c * (((Fintype.card V - 1) * (Fintype.card V - 1) - (Fintype.card V - 1) : ℕ) : ℝ) ≤ A.T := by
  obtain ⟨c, hc, h⟩ := classical_lb h
  refine ⟨c, hc, fun V _ _ r A hA => ?_⟩
  have := h V r (fun _ _ => true) A hA
  rwa [card_OJ_matrix] at this

/-- **Theorem 2 (README), classical, array model.** The family has `m' = m - (n - 1)` hidden bits; for `m ≥ 2n` this is
at least `m/2`. -/
theorem thm2_classical_array (h : RandOR) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (r : V) (present : V → V → Bool) (m : ℕ),
      Fintype.card (OJ r present) + (Fintype.card V - 1) = m → 2 * Fintype.card V ≤ m →
      ∀ (A : RandAlg (V × V) (fun _ => Option ℤ) (Option (V → V))),
      (∀ b : OJ r present → Bool,
        2 / 3 ≤ A.prob (fun q => orMatrix r present b q.1 q.2)
          (ArbCorrect (matGraph r (orMatrix r present b)))) → c * (m : ℝ) ≤ 2 * A.T := by
  obtain ⟨c, hc, h⟩ := classical_lb h
  refine ⟨c, hc, fun V _ _ r present m hm h2 A hA => ?_⟩
  have h3 := h V r present A hA
  have h4 : (m : ℝ) ≤ 2 * (Fintype.card (OJ r present) : ℝ) := by
    have : m ≤ 2 * Fintype.card (OJ r present) := by omega
    exact_mod_cast this
  nlinarith

/-- **Theorem 2 (README), hidden parents, quantum, `m < 4n`.** See `quantum_hidden_lb`. -/
alias thm2_hidden_quantum := quantum_hidden_lb

/-- **Theorem 2 (README), hidden parents, classical, `m < 2n`.** See `classical_hidden_lb`. -/
alias thm2_hidden_classical := classical_hidden_lb

/-- For `2 ≤ n` and `m ≤ 4 n`: `n - 1 ≥ √(n m) / 4` and `n - 1 ≥ m / 8`, so `Ω(n)` is `Ω(√(n m))` and `Ω(m)`. -/
theorem hidden_arith (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ 4 * n) :
    Real.sqrt ((n : ℝ) * m) ≤ 4 * ((n - 1 : ℕ) : ℝ) ∧ (m : ℝ) ≤ 8 * ((n - 1 : ℕ) : ℝ) := by
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ 4 * n := by exact_mod_cast hm
  rw [h1]
  refine ⟨?_, by linarith⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

end Arborescence
