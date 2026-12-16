import Mathlib
/-!
# Mode bounds for binomial coefficients

For `b N k = C(N,k) 2^(N-k)` the terms sum to `3^N`, the sequence is unimodal with mode
`κ(N) = ⌊(N+1)/3⌋`, hence `3^N ≤ (N+1) b N κ(N)` and `b N k ≤ 3^N`.
-/
namespace U01C1
open Finset

/-- The weighted binomial term `C(N,k) 2^(N-k)`. -/
def bt (N k : ℕ) : ℕ := N.choose k * 2 ^ (N - k)

theorem bt_sum (N : ℕ) : ∑ k ∈ range (N + 1), bt N k = 3 ^ N := by
  have := (add_pow (1 : ℕ) 2 N).symm
  rw [show (1 + 2 : ℕ) = 3 by norm_num] at this
  rw [← this]
  refine sum_congr rfl fun k _ => ?_
  simp [bt, mul_comm]

theorem bt_le_pow (N k : ℕ) : bt N k ≤ 3 ^ N := by
  by_cases hk : k ≤ N
  · rw [← bt_sum N]
    exact single_le_sum (f := fun k => bt N k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  · simp [bt, Nat.choose_eq_zero_of_lt (by omega : N < k)]

/-- Ratio relation between consecutive terms. -/
theorem bt_succ (N k : ℕ) (hk : k < N) :
    bt N (k + 1) * (2 * (k + 1)) = (N - k) * bt N k := by
  unfold bt
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2]
  calc N.choose (k + 1) * 2 ^ (N - (k + 1)) * (2 * (k + 1))
      = (N.choose (k + 1) * (k + 1)) * (2 * 2 ^ (N - (k + 1))) := by ring
    _ = _ := by rw [h1]; ring

/-- The mode index. -/
def kap (N : ℕ) : ℕ := (N + 1) / 3

theorem bt_mono_up (N k : ℕ) (h : k + 1 ≤ kap N) : bt N k ≤ bt N (k + 1) := by
  have hkN : k < N := by unfold kap at h; omega
  have := bt_succ N k hkN
  have h3 : 2 * (k + 1) ≤ N - k := by unfold kap at h; omega
  by_contra hc
  rw [not_le] at hc
  have : (N - k) * bt N k ≥ bt N (k+1) * (2 * (k+1)) := by omega
  have h4 : bt N (k + 1) * (2 * (k + 1)) ≤ bt N (k + 1) * (N - k) :=
    Nat.mul_le_mul_left _ h3
  nlinarith [Nat.zero_le (bt N k), Nat.zero_le (N - k)]

theorem bt_mono_down (N k : ℕ) (h : kap N ≤ k) : bt N (k + 1) ≤ bt N k := by
  by_cases hkN : k < N
  · have := bt_succ N k hkN
    have h3 : N - k ≤ 2 * (k + 1) := by unfold kap at h; omega
    have h4 : (N - k) * bt N k ≤ (2 * (k + 1)) * bt N k := Nat.mul_le_mul_right _ h3
    have hp : 0 < 2 * (k + 1) := by omega
    nlinarith
  · simp [bt, Nat.choose_eq_zero_of_lt (by omega : N < k + 1)]

theorem bt_le_mode (N k : ℕ) : bt N k ≤ bt N (kap N) := by
  rcases le_total k (kap N) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    induction d generalizing k with
    | zero => simp at hd; subst hd; exact le_rfl
    | succ d ih =>
      have h1 := bt_mono_up N k (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      exact h1.trans h2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    subst hd
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have := bt_mono_down N (kap N + d) (by omega)
      rw [← add_assoc]; exact this.trans (ih (by omega))

/-- Mode bound: `3^N ≤ (N+1) C(N,κ) 2^(N-κ)`. -/
theorem mode_lower (N : ℕ) : 3 ^ N ≤ (N + 1) * bt N (kap N) := by
  rw [← bt_sum N]
  calc ∑ k ∈ range (N + 1), bt N k ≤ ∑ _k ∈ range (N + 1), bt N (kap N) :=
        sum_le_sum fun k _ => bt_le_mode N k
    _ = _ := by simp

/-- Neighbouring terms: `C(N,k+1) ≥ C(N,k)/N`. -/
theorem choose_succ_ge (N k : ℕ) (hk : k < N) : N.choose k ≤ N * N.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : N - k ≤ N * (k + 1) := by nlinarith [Nat.sub_le N k]
  calc N.choose k ≤ N.choose k * (N - k) := Nat.le_mul_of_pos_right _ (by omega)
    _ = N.choose (k+1) * (k+1) := h1.symm
    _ ≤ N * N.choose (k + 1) := by nlinarith [Nat.zero_le (N.choose (k+1))]

end U01C1
