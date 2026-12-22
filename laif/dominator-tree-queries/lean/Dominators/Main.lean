import Dominators.Upper
import Dominators.Lower

/-!
# The results of the row, collected

Each statement carries its number in the README. Hypotheses that are results of the cited papers are named
`Prop`s: `DHHM_Thm23`, `ClassicalConnectivity`, and the specifications `SearchSpec` and `MinSpec` of quantum
search and minimum finding, on the laws of the answers. Nothing else is assumed.
-/

open scoped ENNReal
open QueryModel QueryModel.Prog

namespace Dominators

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop} {ans : (q : DQ V) → PMF (DR q)}

/-- **Lemma 1 (array model), search part of Theorem 1**: `O(√(nm) log n)` queries. See `lemma1_array_program`. -/
alias lemma1_program_array := lemma1_array_program

/-- **Lemma 1 (matrix model), search part of Theorem 1**: `O(n^{3/2} log n)` queries. See
`lemma1_matrix_program`. -/
alias lemma1_program_matrix := lemma1_matrix_program

/-- **Theorem 2, upper bound, array model**: `O(√(nm) log n)` queries. See `theorem2_array`. -/
alias theorem2_upper_array := theorem2_array

/-- **Theorem 2, upper bound, matrix model**: `O(n^{3/2} log n)` queries. See `theorem2_matrix`. -/
alias theorem2_upper_matrix := theorem2_matrix

/-- **Theorem 3, bridges of a flow graph, upper bound, array model**: `O(√(nm) log n)` queries. See
`theorem3_bridges_array`. -/
alias theorem3_upper_bridges_array := theorem3_bridges_array

/-- **Theorem 3, bridges of a flow graph, upper bound, matrix model**: `O(n^{3/2} log n)` queries. See
`theorem3_bridges_matrix`. -/
alias theorem3_upper_bridges_matrix := theorem3_bridges_matrix

/-- **Theorem 2, matrix model, both bounds.** Assuming `DHHM_Thm23`, a quantum algorithm for the dominator tree
needs `c n^{3/2}` queries on `n` vertices, for large `n`; and the explicit program makes `O(n^{3/2} log n)`, with
the constants of `theorem2_matrix`. -/
theorem theorem2_matrix_both (h : DHHM_Thm23) :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (r : Fin n) (S : Type) [Fintype S] [DecidableEq S] (T : ℕ)
      (A : QAlg (Fin n × Fin n) Bool S (Fin n → Option (Fin n)) T), A.Solves (IdomAnswer r) →
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ T) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop) (ans : (q : DQ V) → PMF (DR q)),
      1 ≤ Fintype.card V → ∀ (root : V) (Cs Cm : ℝ), 0 ≤ Cs → 0 ≤ Cm →
      SearchSpec E (fun _ => (Fintype.card V : ℝ)) Cs ans →
      MinSpec E (1 / (12 * (Fintype.card V : ℝ))) ans →
      exp ans (domProg Cm (1 / (12 * (Fintype.card V : ℝ))) (fun _ => (Fintype.card V : ℝ))
          (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
        (fun o => by classical exact
          if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧ (o.2 : ℝ) ≤ thetaMatrix V Cs Cm then 0 else 1)
        ≤ 1 / 3) :=
  ⟨theorem2_lower_quantum h, fun V _ _ E ans hn root Cs Cm hCs hCm hS hM =>
    theorem2_matrix hn root hCs hCm hS hM⟩

end Dominators
