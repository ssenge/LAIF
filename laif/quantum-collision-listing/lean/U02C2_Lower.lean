import U02C2_Model

/-!
# The lower bound of Corollary 2

Reduction to the cited lower bound for finding disjoint collisions of a random function, and the case of small
`N`.
-/

namespace U02C2

open Finset CollListMain

/-- [4, Theorem 12]: there is an absolute constant `c₀ > 0` such that for `N ≥ 10^5`,
`N ≤ M`, `1 ≤ j` and `j M ≤ 4 N^2`, every algorithm making at most `T` queries to a uniformly random function
`[N] → [M]` and outputting at least `j` pairwise disjoint colliding pairs with probability at least `1/42`
makes `T ≥ c₀ j^(2/3) M^(1/3)` queries. -/
def LiuZhandry (Adm : AlgModel) (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ (N M : ℕ) [NeZero M] (j T : ℕ) (law : (Fin N → Fin M) → PMF (Out N)),
    100000 ≤ N → 1 ≤ j → N ≤ M → j * M ≤ 4 * N ^ 2 → Adm N M T law → 1 / 42 ≤ succProb j law →
    c₀ * ((j:ℝ) ^ ((2:ℝ)/3) * (M:ℝ) ^ ((1:ℝ)/3)) ≤ T

section
variable {N M K : ℕ} [NeZero M]

theorem demand_pos (hK : 1 ≤ K) : 1 ≤ demand K := by
  unfold demand
  split_ifs with h
  · have : (0:ℝ) < (K:ℝ)/8 := by
      have : (0:ℝ) < K := by exact_mod_cast hK
      positivity
    exact Nat.ceil_pos.2 this
  · exact le_rfl

theorem N_le_M (h : Reg N M K) : N ≤ M := by
  have h1 := h.hM1
  have h2 := h.K_le_N
  have h3 : N * N ≤ M * N := by
    calc N * N = N ^ 2 := by ring
      _ ≤ M * K := h1
      _ ≤ M * N := Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_right h3 (by have := h.hN; omega)

theorem demand_mul_le (h : Reg N M K) : demand K * M ≤ 4 * N ^ 2 := by
  have h1 := h.hM2
  have hK := h.hK
  have hKN := h.K_le_N
  unfold demand
  split_ifs with h64
  · have hc : (⌈(K:ℝ)/8⌉₊ : ℝ) < (K:ℝ)/8 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h64' : (64:ℝ) ≤ K := by exact_mod_cast h64
    have hd : (⌈(K:ℝ)/8⌉₊ : ℝ) ≤ K / 4 := by linarith
    have hM : (0:ℝ) ≤ M := by positivity
    have h2 : (M:ℝ) * K < N ^ 2 + K := by exact_mod_cast h1
    have hKN' : (K:ℝ) ≤ N := by exact_mod_cast hKN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by have := h.hN; omega : 1 ≤ N)
    have : ((⌈(K:ℝ)/8⌉₊ * M : ℕ) : ℝ) ≤ 4 * (N:ℝ)^2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hd hM]
    exact_mod_cast this
  · have : M ≤ M * K := Nat.le_mul_of_pos_right _ hK
    simp only [one_mul]
    have := h.hN
    nlinarith

/-- Large `N`: the lower bound from the cited statement. -/
theorem lower_large {Adm : AlgModel} {c₀ : ℝ} (hLZ : LiuZhandry Adm c₀) (h : Reg N M K) {T : ℕ}
    (law : (Fin N → Fin M) → PMF (Out N)) (hA : Adm N M T law)
    (hcorr : ∀ f, Promised K f → (2:ℝ)/3 ≤ (law f (classes f)).toReal) :
    c₀ / 16 * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) ≤ T := by
  have hs := succProb_ge h law hcorr
  have hl := hLZ.2 N M (demand K) T law h.hN (demand_pos h.hK) (N_le_M h) (demand_mul_le h) hA hs
  have hN : (0:ℝ) < N := by have := h.hN; exact_mod_cast (by omega : 0 < N)
  have hM : (0:ℝ) < M := by exact_mod_cast h.M_pos
  have hsize : (N:ℝ)^2 ≤ M * K := by exact_mod_cast h.hM1
  have hsc := lower_scale hN hM h.hK hsize
  have := mul_le_mul_of_nonneg_left hsc hLZ.1.le
  linarith

end

end U02C2
