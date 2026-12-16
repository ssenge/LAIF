import Mathlib

/-!
# Arithmetic of the parameters of the collision-listing lower bound

For `N ≥ 10^5`, `1 ≤ K`, `K^5 ≤ N^2` (that is `K ≤ N^(2/5)`), and `M = ⌈N^2/K⌉` (expressed as
`N^2 ≤ M K < N^2 + K`), the mean `μ = C(N,2)/M` of the number of colliding pairs satisfies
`K/4 ≤ μ ≤ K/2` and the expected number of triples with a common value is at most `1/60`.
-/

namespace U02C2

/-- The parameter regime of the random-function argument. -/
structure Reg (N M K : ℕ) : Prop where
  hN : 100000 ≤ N
  hK : 1 ≤ K
  hK5 : K ^ 5 ≤ N ^ 2
  hM1 : N ^ 2 ≤ M * K
  hM2 : M * K < N ^ 2 + K

namespace Reg
variable {N M K : ℕ} (h : Reg N M K)
include h

theorem K_le_N : K ≤ N := by
  by_contra hc
  push_neg at hc
  have h1 : N ^ 5 < K ^ 5 := Nat.pow_lt_pow_left hc (by norm_num)
  have h2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right (by have := h.hN; omega) (by norm_num)
  have := h.hK5
  omega

theorem tenK2_le_N : 10 * K ^ 2 ≤ N := by
  have h1 : (10 * K ^ 2) ^ 5 ≤ N ^ 5 := by
    have e : (10 * K ^ 2) ^ 5 = 10 ^ 5 * (K ^ 5) ^ 2 := by ring
    rw [e]
    calc 10 ^ 5 * (K ^ 5) ^ 2 ≤ 10 ^ 5 * (N ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.hK5 2)
      _ = 10 ^ 5 * N ^ 4 := by ring
      _ ≤ N * N ^ 4 := Nat.mul_le_mul_right _ (by have := h.hN; omega)
      _ = N ^ 5 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

theorem M_pos : 0 < M := by
  have h1 := h.hM1
  have h2 := h.hN
  rcases Nat.eq_zero_or_pos M with hm | hm
  · subst hm; simp at h1; have : 0 < N ^ 2 := by positivity
    omega
  · exact hm

theorem mu_le : ((N.choose 2 : ℕ) : ℝ) / M ≤ (K : ℝ) / 2 := by
  have hM : (0:ℝ) < M := by exact_mod_cast h.M_pos
  have h1 : (N : ℝ) ^ 2 ≤ M * K := by exact_mod_cast h.hM1
  rw [Nat.cast_choose_two, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hN : (0:ℝ) ≤ N := by positivity
  nlinarith

theorem mu_ge : (K : ℝ) / 4 ≤ ((N.choose 2 : ℕ) : ℝ) / M := by
  have hM : (0:ℝ) < M := by exact_mod_cast h.M_pos
  have h2 : (M : ℝ) * K < N ^ 2 + K := by exact_mod_cast h.hM2
  have hKN : (K : ℝ) ≤ N := by exact_mod_cast h.K_le_N
  have hN : (100000:ℝ) ≤ N := by exact_mod_cast h.hN
  rw [Nat.cast_choose_two, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem ET3_le : ((N.choose 3 : ℕ) : ℝ) / (M:ℝ) ^ 2 ≤ 1 / 60 := by
  have hM : (0:ℝ) < M := by exact_mod_cast h.M_pos
  have hK : (0:ℝ) < K := by exact_mod_cast h.hK
  have h1 : (N : ℝ) ^ 2 ≤ M * K := by exact_mod_cast h.hM1
  have h10 : (10:ℝ) * K ^ 2 ≤ N := by exact_mod_cast h.tenK2_le_N
  have hN : (0:ℝ) < N := by have : (100000:ℝ) ≤ N := by exact_mod_cast h.hN
                            linarith
  have hc : ((N.choose 3 : ℕ) : ℝ) ≤ (N:ℝ)^3 / 6 := by
    have := Nat.choose_le_pow_div (α := ℝ) 3 N
    simpa [Nat.factorial] using this
  have h4 : (N:ℝ)^4 ≤ ((M:ℝ)^2) * K^2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h5 : (10:ℝ) * N ^ 3 * K ^ 2 ≤ (M:ℝ)^2 * K^2 := by
    nlinarith [pow_pos hN 3]
  have h6 : (10:ℝ) * N ^ 3 ≤ (M:ℝ)^2 := le_of_mul_le_mul_right h5 (by positivity)
  nlinarith

end Reg

end U02C2
