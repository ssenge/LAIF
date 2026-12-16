import Mathlib

/-!
Binomial bounds in multiplicative form. For `N = K + M`, the term `C(N,K) K^K M^M` is at most
`N^N` and at least `N^N / (N+1)`.
-/

namespace U01C7

open Finset

/-- The weighted binomial term `C(K+M,k) K^k M^(K+M-k)`. -/
noncomputable def wt (K M k : ℕ) : ℝ :=
  ((K + M).choose k : ℝ) * (K : ℝ) ^ k * (M : ℝ) ^ (K + M - k)

lemma wt_nonneg (K M k : ℕ) : 0 ≤ wt K M k := by unfold wt; positivity

lemma wt_step (K M k : ℕ) (hk : k < K + M) :
    ((k : ℝ) + 1) * (M : ℝ) * wt K M (k + 1) = wt K M k * ((K + M - k : ℕ) : ℝ) * K := by
  unfold wt
  have h := Nat.choose_succ_right_eq (K + M) k
  have h' : (((K + M).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)
      = ((K + M).choose k : ℝ) * ((K + M - k : ℕ) : ℝ) := by exact_mod_cast h
  have e : (M : ℝ) ^ (K + M - k) = (M : ℝ) ^ (K + M - (k + 1)) * M := by
    rw [← pow_succ]; congr 1; omega
  rw [e, pow_succ (K : ℝ) k]
  linear_combination ((K : ℝ) ^ k * K * (M : ℝ) ^ (K + M - (k + 1)) * M) * h'

lemma wt_up (K M : ℕ) (hM : 0 < M) (hK : 0 < K) (j : ℕ) (hj : j ≤ K) :
    wt K M (K - j) ≤ wt K M K := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    refine le_trans ?_ ih
    have hk : K - (j + 1) < K + M := by omega
    have h := wt_step K M (K - (j + 1)) hk
    have e : K - (j + 1) + 1 = K - j := by omega
    rw [e] at h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hk1 : (((K - (j + 1) : ℕ) : ℝ) + 1) * M > 0 := by positivity
    have hle : (((K - (j + 1) : ℕ) : ℝ) + 1) * M ≤ ((K + M - (K - (j + 1)) : ℕ) : ℝ) * K := by
      have a1 : ((K - (j + 1) : ℕ) : ℝ) + 1 ≤ K := by
        have : K - (j + 1) + 1 ≤ K := by omega
        exact_mod_cast this
      have a2 : ((K + M - (K - (j + 1)) : ℕ) : ℝ) = (K : ℝ) + M - ((K - (j + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [a2]
      have hk0 : (0 : ℝ) ≤ ((K - (j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hM'.le (sub_nonneg.2 a1)]
    have hw := wt_nonneg K M (K - (j + 1))
    have : (((K - (j + 1) : ℕ) : ℝ) + 1) * M * wt K M (K - (j + 1))
        ≤ (((K - (j + 1) : ℕ) : ℝ) + 1) * M * wt K M (K - j) := by
      rw [h]; nlinarith [mul_le_mul_of_nonneg_left hle hw]
    exact le_of_mul_le_mul_left this hk1

lemma wt_down (K M : ℕ) (hM : 0 < M) (hK : 0 < K) (j : ℕ) (hj : j ≤ M) :
    wt K M (K + j) ≤ wt K M K := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    refine le_trans ?_ ih
    have hk : K + j < K + M := by omega
    have h := wt_step K M (K + j) hk
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hk1 : (((K + j : ℕ) : ℝ) + 1) * M > 0 := by positivity
    have a2 : ((K + M - (K + j) : ℕ) : ℝ) = (M : ℝ) - j := by
      rw [show K + M - (K + j) = M - j by omega, Nat.cast_sub (by omega)]
    have hle : ((K + M - (K + j) : ℕ) : ℝ) * K ≤ (((K + j : ℕ) : ℝ) + 1) * M := by
      rw [a2]; push_cast
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith [mul_nonneg hj0 hK0, mul_nonneg hj0 hM'.le]
    have hw := wt_nonneg K M (K + j)
    have : (((K + j : ℕ) : ℝ) + 1) * M * wt K M (K + j + 1)
        ≤ (((K + j : ℕ) : ℝ) + 1) * M * wt K M (K + j) := by
      rw [h]; nlinarith [mul_le_mul_of_nonneg_left hle hw]
    rw [← add_assoc]
    exact le_of_mul_le_mul_left this hk1

lemma wt_le (K M : ℕ) (hM : 0 < M) (hK : 0 < K) (k : ℕ) : wt K M k ≤ wt K M K := by
  rcases le_total k K with h | h
  · have := wt_up K M hM hK (K - k) (by omega)
    rwa [show K - (K - k) = k by omega] at this
  · by_cases hkN : k ≤ K + M
    · have := wt_down K M hM hK (k - K) (by omega)
      rwa [show K + (k - K) = k by omega] at this
    · have : (K + M).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      unfold wt; rw [this]; simp; positivity

lemma sum_wt (K M : ℕ) : ∑ k ∈ range (K + M + 1), wt K M k = ((K + M : ℕ) : ℝ) ^ (K + M) := by
  rw [show ((K + M : ℕ) : ℝ) = K + M by push_cast; ring, add_pow]
  refine sum_congr rfl fun k _ => ?_
  unfold wt; ring

/-- Upper bound: `C(K+M,K) K^K M^M ≤ (K+M)^(K+M)`. -/
theorem choose_mul_le (K M : ℕ) :
    ((K + M).choose K : ℝ) * (K : ℝ) ^ K * (M : ℝ) ^ M ≤ ((K + M : ℕ) : ℝ) ^ (K + M) := by
  have h := sum_wt K M
  have h1 : wt K M K ≤ ∑ k ∈ range (K + M + 1), wt K M k :=
    single_le_sum (f := wt K M) (fun k _ => wt_nonneg K M k) (by simp)
  have : wt K M K = ((K + M).choose K : ℝ) * (K : ℝ) ^ K * (M : ℝ) ^ M := by
    unfold wt; rw [show K + M - K = M by omega]
  linarith

/-- Lower bound: `(K+M)^(K+M) ≤ (K+M+1) C(K+M,K) K^K M^M`. -/
theorem le_choose_mul (K M : ℕ) :
    ((K + M : ℕ) : ℝ) ^ (K + M) ≤ ((K + M : ℕ) + 1 : ℝ) * (((K + M).choose K : ℝ) * (K : ℝ) ^ K * (M : ℝ) ^ M) := by
  have e : wt K M K = ((K + M).choose K : ℝ) * (K : ℝ) ^ K * (M : ℝ) ^ M := by
    unfold wt; rw [show K + M - K = M by omega]
  rw [← e]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [wt]
    have : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have h0 : (0 : ℝ) ≤ (K : ℝ) ^ K := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [wt]
    have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h0 : (0 : ℝ) ≤ (M : ℝ) ^ M := by positivity
    nlinarith
  have h := sum_wt K M
  have : ∑ k ∈ range (K + M + 1), wt K M k ≤ ∑ k ∈ range (K + M + 1), wt K M K :=
    sum_le_sum fun k _ => wt_le K M hM hK k
  simp at this
  push_cast at *
  nlinarith

end U01C7
