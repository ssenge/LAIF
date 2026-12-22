import Mathlib
import U05W2_Main
import U05M3_Main

/-!
# Non-vacuity of the restated premise

The zero cost satisfies `CitedPoly`, the corollary holds at `(α, β) = (1, 0)`, and a cost `2 ^ B` for the
distinct-degree factorization violates `DdfBoundPoly`.
-/

universe u

namespace U05C2
open Filter Topology

/-- The corollary at `(1, 0)` for the zero cost, from the restated premise. -/
theorem corollary2_poly_one_zero (c7 : ℕ) :
    ∃ (D : DivisorData 1 0 (fun _ _ => 0)) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max (1 : ℝ) 0) n) (GC D (max (1 : ℝ) 0) n) c7,
          algCost P0 D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max (1 : ℝ) 0 / (1 + max (1 : ℝ) 0) + ε n) *
              (Real.logb 2 (Fintype.card K) + 2) ^ C0 :=
  corollary2_poly (by norm_num) le_rfl P0 citedPoly_zero U05M3.divisorHyp_one_zero c7

/-- A cost of `2 ^ B` for the distinct-degree factorization violates the restated premise. -/
theorem not_ddfBoundPoly_exp : ¬ DdfBoundPoly Pexp := by
  rintro ⟨h, -, -⟩
  obtain ⟨U, ⟨C, hC⟩, hU⟩ := h 2
  obtain ⟨K, hK0, hK⟩ := hC 1 one_pos
  set M : ℕ := max 4 (⌈K * 2 ^ C⌉₊ + 1) with hM
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMK : K * 2 ^ C < M := by
    have h1 : K * 2 ^ C ≤ ⌈K * 2 ^ C⌉₊ := Nat.le_ceil _
    have h2 : ⌈K * 2 ^ C⌉₊ + 1 ≤ M := le_max_right _ _
    have h2' : ((⌈K * 2 ^ C⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h2
    push_cast at h2'; linarith
  have hM1 : 1 ≤ M := by omega
  have h1 := (hU M 1 (M ^ 2) 2 le_rfl (by omega) (Nat.one_le_pow _ _ (by omega)) le_rfl le_rfl).2
  have h2 := (hK M hM1 2 le_rfl).2
  simp only [Pexp, P0, Nat.cast_one, one_mul, Nat.cast_pow] at h1
  -- 2 ^ (M^2) > M^4
  have hlt : (M : ℝ) ^ 4 < (2 : ℝ) ^ (M ^ 2) := by
    have h3 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : M ^ M < (2 ^ M) ^ M := Nat.pow_lt_pow_left h3 (by omega)
    have h5 : M ^ 4 ≤ M ^ M := Nat.pow_le_pow_right (by omega) hM4
    have h6 : M ^ 4 < 2 ^ (M ^ 2) := by
      calc M ^ 4 ≤ M ^ M := h5
        _ < (2 ^ M) ^ M := h4
        _ = 2 ^ (M ^ 2) := by rw [← pow_mul]; ring_nf
    exact_mod_cast h6
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have e1 : (M : ℝ) ^ (0 + (1 : ℝ)) = M := by simp
  rw [e1] at h2
  -- 2^(M^2) ≤ M^2 * U M 2 ≤ M^2 * (K * M * 2^C)
  have h7 : (2 : ℝ) ^ (M ^ 2) ≤ (M : ℝ) ^ 2 * (K * M * 2 ^ C) := by
    calc (2 : ℝ) ^ (M ^ 2) ≤ (M : ℝ) ^ 2 * U M 2 := by simpa using h1
      _ ≤ (M : ℝ) ^ 2 * (K * M * 2 ^ C) := by
        apply mul_le_mul_of_nonneg_left h2 (by positivity)
  have h8 : (M : ℝ) ^ 2 * (K * M * 2 ^ C) < (M : ℝ) ^ 4 := by
    have : (M : ℝ) ^ 2 * (K * M * 2 ^ C) = (M : ℝ) ^ 3 * (K * 2 ^ C) := by ring
    rw [this]
    have h3 : (M : ℝ) ^ 3 * (K * 2 ^ C) < (M : ℝ) ^ 3 * M := mul_lt_mul_of_pos_left hMK (by positivity)
    calc _ < (M : ℝ) ^ 3 * M := h3
      _ = _ := by ring
  linarith

/-- The cost `2 ^ B` has all other premises of the corollary but not the restated one. -/
theorem not_citedPoly_exp : ¬ CitedPoly Pexp := fun h => not_ddfBoundPoly_exp h.ddf

end U05C2
