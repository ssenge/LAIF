import CycA

/-!
# Proposition 2: work at standard parameter sets

General form for every ring degree `n` and rank `k`, and the table for the standard parameter sets.
The Gaussian sampler lower bound of [1, Remark 23.9] and the cost of writing a vector are taken as
named hypotheses (`CycA.Remark239`, `CycA.WriteCost`).
-/

namespace U12P2

open CycA

/-- Proposition 2, general form: every terminating execution on a module lattice of ring degree `n`
and rank `k` takes more than `n^(52 k^2)` steps. -/
theorem prop2_general (Term : Run → Prop) (h1 : Remark239 Term) (h2 : WriteCost Term)
    (r : Run) (hr : Term r) : r.n ^ (52 * r.k ^ 2) < r.steps :=
  lt_of_lt_of_le (h1 r hr) (h2 r hr)

/-- Proposition 2 for powers of two: at least `2^(52 k^2 e)` steps when `n = 2^e`. -/
theorem prop2_pow_two (Term : Run → Prop) (h1 : Remark239 Term) (h2 : WriteCost Term)
    (e : ℕ) (r : Run) (hr : Term r) (hn : r.n = 2 ^ e) :
    2 ^ (52 * r.k ^ 2 * e) ≤ r.steps := by
  have := prop2_general Term h1 h2 r hr
  rw [hn, ← pow_mul, mul_comm e] at this
  exact this.le

/-- The parameter sets of the table: (n, k) with n the ring degree and k the module rank. -/
def params : List (ℕ × ℕ × ℕ) :=
  [(256, 5, 10400), (256, 7, 20384), (256, 9, 33696), (256, 9, 33696), (256, 12, 59904),
   (256, 16, 106496), (512, 2, 1872), (1024, 2, 2080)]

/-- Each lower bound of the table is `2^(52 k^2 log2 n)`. -/
theorem params_arith : ∀ x ∈ params, 52 * x.2.1 ^ 2 * Nat.log 2 x.1 = x.2.2 ∧
    2 ^ Nat.log 2 x.1 = x.1 := by decide

/-- Proposition 2, table: for every row `(n, k, E)`, every terminating execution on a module
lattice of ring degree `n` and rank `k` takes at least `2^E` steps. -/
theorem prop2 (Term : Run → Prop) (h1 : Remark239 Term) (h2 : WriteCost Term) :
    ∀ x ∈ params, ∀ r : Run, Term r → r.n = x.1 → r.k = x.2.1 → 2 ^ x.2.2 ≤ r.steps := by
  intro x hx r hr hn hk
  obtain ⟨ha, hb⟩ := params_arith x hx
  have := prop2_pow_two Term h1 h2 (Nat.log 2 x.1) r hr (by rw [hn, hb])
  rwa [hk, ha] at this

/-- Non-vacuity: a run satisfying both hypotheses exists for the ML-KEM-512 row, and with the
hypotheses dropped the conclusion fails. -/
theorem prop2_nonvacuous :
    (∃ r : Run, r.n = 256 ∧ r.k = 5 ∧ 2 ^ 10400 ≤ r.steps ∧
      Remark239 (fun r' => r' = r) ∧ WriteCost (fun r' => r' = r)) ∧
    (∃ (Term : Run → Prop) (r : Run), Term r ∧ r.n = 256 ∧ r.k = 5 ∧ ¬ 2 ^ 10400 ≤ r.steps) := by
  have h := CycA.prop2_content 8 5
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · obtain ⟨T, r, a, b, c, d⟩ := h.2
    exact ⟨T, r, a, by simpa using b, by simpa using c, d⟩

end U12P2
