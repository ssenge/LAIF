import Mathlib
import U10C2_Main

/-!
Non-vacuity of Corollary 2.

The parameter range of part (b) is nonempty, and the conclusion of part (b) really needs
the hypothesis `gcd(a, N) = 1`: for `n = 2`, `N = 3`, `a = 0` no reversible circuit whatsoever
(over any number of wires) realises `|c, y, 0^n, 0^s⟩ ↦ |c, a^c y mod N, 0^n, 0^s⟩`, because the map
`y ↦ 0` is not injective while reversible circuits are bijections.
Part (a) is not trivially true either: the empty circuit does not compute a product.
-/

namespace U10C2

/-- Without coprimality the conclusion of part (b) fails (`n = 2`, `N = 3`, `a = 0`). -/
theorem partB_fails_without_coprime :
    ∀ (C : List RG) (m : ℕ), (∀ g ∈ C, g.Wf m) →
      ¬ (∀ (c : Bool) (y : ℕ), y < 3 →
        runR C (regsB 2 c y 0) = regsB 2 c (bif c then 0 * y % 3 else y) 0) := by
  intro C m hw h
  have h0 := h true 0 (by norm_num)
  have h1 := h true 1 (by norm_num)
  have e : runR C (regsB 2 true 0 0) = runR C (regsB 2 true 1 0) := by
    rw [h0, h1]; simp
  have := (runR_bijective C hw).1 e
  have := congrFun this 1
  simp [regsB] at this

/-- The empty circuit does not compute a product, so the conclusion of part (a) is not trivial. -/
theorem partA_nontrivial :
    ¬ (∀ x y z : ℕ, x < 2 ^ 1 → y < 2 ^ 1 → z < 2 ^ (2 * 1) →
        runR [] (regsA 1 x y z) = regsA 1 x y (z ^^^ (x * y))) := by
  intro h
  have := congrFun (h 1 1 0 (by norm_num) (by norm_num) (by norm_num)) 2
  simp [regsA, runR] at this

/-- Both parts of Corollary 2 are non-vacuous: admissible parameters exist
(`ε = 1/4`, `n = 6`, `N = 33`, `a = 1`), part (a) has a nontrivial conclusion, and the conclusion of
part (b) fails when `gcd(a, N) ≠ 1`. -/
theorem corollary2_nonvacuous :
    (∃ (ε : ℝ) (n N a : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ n ∧ 2 ^ (n - 1) ≤ N ∧ N < 2 ^ n ∧
        Nat.Coprime a N) ∧
    (∀ (C : List RG) (m : ℕ), (∀ g ∈ C, g.Wf m) →
      ¬ (∀ (c : Bool) (y : ℕ), y < 3 →
        runR C (regsB 2 c y 0) = regsB 2 c (bif c then 0 * y % 3 else y) 0)) ∧
    ¬ (∀ x y z : ℕ, x < 2 ^ 1 → y < 2 ^ 1 → z < 2 ^ (2 * 1) →
        runR [] (regsA 1 x y z) = regsA 1 x y (z ^^^ (x * y))) :=
  ⟨⟨1 / 4, 6, 33, 1, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num⟩,
    partB_fails_without_coprime, partA_nontrivial⟩

end U10C2
