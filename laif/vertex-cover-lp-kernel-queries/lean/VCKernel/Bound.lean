import Mathlib

/-!
# The arithmetic of the cost bound

`costBound c n k` is the explicit worst-case cost of the algorithm. It is at most `143 c (√k n + k²)` for
`c, n, k ≥ 1`.
-/

namespace VCKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- Explicit worst-case cost bound of the algorithm on a graph with `n` vertices and parameter `k`. -/
def costBound (c n k : ℕ) : ℕ :=
  c * ((Nat.sqrt (2 * k + 1) + 1) * n + (2 * k + 1) ^ 2) +
    (c * ((Nat.sqrt (2 * k) + 1) * n + (2 * k) ^ 2) +
      (2 * k * (c * (Nat.sqrt n + 1) * (Nat.log 2 (120 * k + 1) + 1)) +
        ((c * (Nat.sqrt (2 * k) + 1) * (Nat.log 2 (120 * k + 1) + 1) * (2 * k) +
          c * (Nat.sqrt (2 * k) + 1) * (Nat.log 2 (120 * k + 1) + 1) * (2 * k)) +
          (2 * k) * (2 * k))))

theorem pow4_le_two_pow : ∀ L : ℕ, L ^ 4 ≤ 21 * 2 ^ L := by
  have h7 : ∀ L : ℕ, 7 ≤ L → L ^ 4 ≤ 21 * 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih =>
      calc (L + 1) ^ 4 ≤ 2 * L ^ 4 := by nlinarith [pow_pos (show 0 < L by omega) 3, pow_pos (show 0 < L by omega) 2]
        _ ≤ 2 * (21 * 2 ^ L) := by omega
        _ = 21 * 2 ^ (L + 1) := by ring
  intro L
  by_cases h : 7 ≤ L
  · exact h7 L h
  · interval_cases L <;> norm_num

theorem log_bound (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ^ 4 = k) :
    ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ) ≤ 9 * v := by
  have h1 : 2 ^ Nat.log 2 (120 * k + 1) ≤ 120 * k + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 := pow4_le_two_pow (Nat.log 2 (120 * k + 1) + 1)
  have h3 : (Nat.log 2 (120 * k + 1) + 1) ^ 4 ≤ 5082 * k := by
    have e : 2 ^ (Nat.log 2 (120 * k + 1) + 1) = 2 * 2 ^ Nat.log 2 (120 * k + 1) := by ring
    rw [e] at h2
    omega
  have h4 : ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ) ^ 4 ≤ (9 * v) ^ 4 := by
    have : (((Nat.log 2 (120 * k + 1) + 1) ^ 4 : ℕ) : ℝ) ≤ ((5082 * k : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this ⊢
    calc _ ≤ 5082 * (k : ℝ) := this
      _ ≤ 6561 * (k : ℝ) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ = (9 * v) ^ 4 := by rw [mul_pow, hv]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

theorem key (c v u A1 A2 A3 Lr : ℝ) (hc : 1 ≤ c) (hv : 1 ≤ v) (hu : 1 ≤ u) (hA1 : A1 + 1 ≤ 3 * v ^ 2)
    (hA2 : A2 + 1 ≤ 3 * v ^ 2) (hA3 : A3 + 1 ≤ 2 * u) (hL0 : 0 ≤ Lr) (hL : Lr ≤ 9 * v)
    (hA10 : 0 ≤ A1) (hA20 : 0 ≤ A2) (hA30 : 0 ≤ A3) :
    c * ((A1 + 1) * u ^ 2 + (2 * v ^ 4 + 1) ^ 2) + (c * ((A2 + 1) * u ^ 2 + (2 * v ^ 4) ^ 2) +
      (2 * v ^ 4 * (c * (A3 + 1) * Lr) + ((c * (A2 + 1) * Lr * (2 * v ^ 4) +
        c * (A2 + 1) * Lr * (2 * v ^ 4)) + 2 * v ^ 4 * (2 * v ^ 4))))
      ≤ 143 * c * (v ^ 2 * u ^ 2 + (v ^ 4) ^ 2) := by
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hv4 : 1 ≤ v ^ 4 := by nlinarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hc0 : 0 ≤ c := by linarith
  have hv8 : 1 ≤ (v ^ 4) ^ 2 := by nlinarith
  have h1 : c * ((A1 + 1) * u ^ 2 + (2 * v ^ 4 + 1) ^ 2) ≤ c * (3 * v ^ 2 * u ^ 2 + 9 * (v ^ 4) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have a : (A1 + 1) * u ^ 2 ≤ 3 * v ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hA1 hu2
    nlinarith
  have h2 : c * ((A2 + 1) * u ^ 2 + (2 * v ^ 4) ^ 2) ≤ c * (3 * v ^ 2 * u ^ 2 + 4 * (v ^ 4) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have a : (A2 + 1) * u ^ 2 ≤ 3 * v ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hA2 hu2
    nlinarith
  have h3 : 2 * v ^ 4 * (c * (A3 + 1) * Lr) ≤ 18 * c * (v ^ 2 * u ^ 2 + (v ^ 4) ^ 2) := by
    have a : c * (A3 + 1) * Lr ≤ c * (2 * u) * (9 * v) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hA3 hc0) hL hL0 (by positivity)
    have b : 2 * v ^ 4 * (c * (A3 + 1) * Lr) ≤ 2 * v ^ 4 * (c * (2 * u) * (9 * v)) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    have d : 36 * (v ^ 5 * u) ≤ 18 * (v ^ 2 * u ^ 2 + (v ^ 4) ^ 2) := by
      nlinarith [sq_nonneg (v * u - v ^ 4)]
    nlinarith
  have h4 : c * (A2 + 1) * Lr * (2 * v ^ 4) ≤ 54 * c * (v ^ 4) ^ 2 := by
    have a : c * (A2 + 1) * Lr ≤ c * (3 * v ^ 2) * (9 * v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA2 hc0) hL hL0 (by positivity)
    have b : c * (A2 + 1) * Lr * (2 * v ^ 4) ≤ c * (3 * v ^ 2) * (9 * v) * (2 * v ^ 4) :=
      mul_le_mul_of_nonneg_right a (by positivity)
    have d : 54 * c * v ^ 7 ≤ 54 * c * (v ^ 4) ^ 2 := by
      have : v ^ 7 ≤ (v ^ 4) ^ 2 := by
        have : (v ^ 4) ^ 2 = v ^ 7 * v := by ring
        rw [this]; nlinarith [pow_pos (show 0 < v by linarith) 7]
      nlinarith
    nlinarith
  have h5 : 2 * v ^ 4 * (2 * v ^ 4) ≤ 4 * c * (v ^ 4) ^ 2 := by
    nlinarith
  have hp : 0 ≤ c * (v ^ 2 * u ^ 2) := by positivity
  have hq : 0 ≤ c * (v ^ 4) ^ 2 := by positivity
  nlinarith

theorem costBound_le (c n k : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (costBound c n k : ℝ) ≤ 143 * c * (Real.sqrt k * n + (k : ℝ) ^ 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set s := Real.sqrt k with hs
  set v := Real.sqrt s with hv
  set u := Real.sqrt n with hu
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = k := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = s := Real.sq_sqrt hs0
  have hu2 : u ^ 2 = n := Real.sq_sqrt (by linarith)
  have hv4 : v ^ 4 = k := by rw [← hs2, ← hv2]; ring
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hk'
  have hv1 : 1 ≤ v := Real.one_le_sqrt.2 hs1
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 hn'
  -- square-root bounds
  have sq_le : ∀ (x : ℕ) (y : ℝ), 0 ≤ y → (x : ℝ) ≤ y ^ 2 → (Nat.sqrt x : ℝ) ≤ y := by
    intro x y hy hxy
    have h1 : ((Nat.sqrt x : ℕ) : ℝ) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
    by_contra hlt
    push_neg at hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt x)]
  have hA1 : (Nat.sqrt (2 * k + 1) : ℝ) ≤ 2 * s := by
    apply sq_le _ _ (by linarith)
    push_cast; nlinarith
  have hA2 : (Nat.sqrt (2 * k) : ℝ) ≤ 2 * s := by
    apply sq_le _ _ (by linarith)
    push_cast; nlinarith
  have hA3 : (Nat.sqrt n : ℝ) ≤ u := by
    apply sq_le _ _ (by linarith)
    nlinarith
  have hL := log_bound k hk v hv0 hv4
  have := key c v u (Nat.sqrt (2 * k + 1)) (Nat.sqrt (2 * k)) (Nat.sqrt n)
    ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ) hc' hv1 hu1 (by nlinarith) (by nlinarith) (by linarith)
    (Nat.cast_nonneg _) hL (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hv4, hu2, hv2] at this
  have e : (costBound c n k : ℝ) = c * (((Nat.sqrt (2 * k + 1) : ℝ) + 1) * n + (2 * (k : ℝ) + 1) ^ 2) +
    (c * (((Nat.sqrt (2 * k) : ℝ) + 1) * n + (2 * (k : ℝ)) ^ 2) +
      (2 * k * (c * ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ)) +
        ((c * ((Nat.sqrt (2 * k) : ℝ) + 1) * ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ) * (2 * k) +
          c * ((Nat.sqrt (2 * k) : ℝ) + 1) * ((Nat.log 2 (120 * k + 1) + 1 : ℕ) : ℝ) * (2 * k)) +
          (2 * k) * (2 * k)))) := by
    unfold costBound; push_cast; ring
  rw [e]
  nlinarith [this]

end VCKernel
