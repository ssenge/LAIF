import Mathlib

/-!
# Claim C4, the choice of the split size `n1`

For `X ≤ N ≤ n` there is `n1` with `X ≤ n1`, `n1 - X ≤ n - N` and
`C(n, n1) ≤ (N+1) * C(N, X) * C(n - N, n1 - X)`.
-/

namespace U01C4
open Finset

/-- Convolution of binomial coefficients along `k`. -/
theorem sum_choose_mul_choose (X : ℕ) :
    ∀ Y n : ℕ, ∑ k ∈ range (n + 1), k.choose X * (n - k).choose Y = (n + 1).choose (X + Y + 1) := by
  intro Y
  induction Y with
  | zero =>
    intro n
    have h := Nat.sum_Icc_choose n X
    simp only [Nat.choose_zero_right, mul_one]
    rw [← h, range_eq_Ico]
    have : Ico 0 (n + 1) = Icc 0 n := by ext; simp [Nat.lt_succ_iff]
    rw [this]
    symm
    apply Finset.sum_subset
    · intro a; simp only [mem_Icc, mem_Ico]; omega
    · intro a ha hn
      simp at ha hn
      exact Nat.choose_eq_zero_of_lt (by omega)
  | succ Y ih =>
    intro n
    induction n with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ n ihn =>
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_eq_zero_of_lt (Nat.succ_pos Y), mul_zero, add_zero]
      have h1 : ∀ k ∈ range (n + 1),
          k.choose X * (n + 1 - k).choose (Y + 1) =
            k.choose X * (n - k).choose (Y + 1) + k.choose X * (n - k).choose Y := by
        intro k hk
        have : n + 1 - k = (n - k) + 1 := by simp at hk; omega
        rw [this, Nat.choose_succ_succ', mul_add]; ring
      rw [sum_congr rfl h1, sum_add_distrib, ihn, ih n]
      have h2 := Nat.choose_succ_succ' (n + 1) (X + Y + 1)
      rw [show X + (Y + 1) + 1 = X + Y + 1 + 1 by ring]
      omega

/-- Double counting identity in terms of four blocks. -/
theorem choose_four (a b c d : ℕ) :
    (a + b + c + d).choose (a + b) * (a + b).choose a * (c + d).choose c =
      (a + b + c + d).choose (a + c) * (a + c).choose a * (b + d).choose b := by
  have key : ∀ a b c d : ℕ, ((a + b + c + d).choose (a + b) * (a + b).choose a * (c + d).choose c : ℚ)
      = ((a + b + c + d).factorial : ℚ) / (a.factorial * b.factorial * c.factorial * d.factorial) := by
    intro a b c d
    have h1 := Nat.add_choose_mul_factorial_mul_factorial (a + b) (c + d)
    have h2 := Nat.add_choose_mul_factorial_mul_factorial a b
    have h3 := Nat.add_choose_mul_factorial_mul_factorial c d
    have e : a + b + (c + d) = a + b + c + d := by ring
    rw [e] at h1
    have s1 := Nat.choose_symm_add (a := a + b) (b := c + d)
    rw [e] at s1
    have s2 := Nat.choose_symm_add (a := a) (b := b)
    have s3 := Nat.choose_symm_add (a := c) (b := d)
    have hq1 : ((a + b + c + d).choose (a + b) : ℚ) * (a + b).factorial * (c + d).factorial
        = (a + b + c + d).factorial := by
      rw [s1]; exact_mod_cast h1
    have hq2 : ((a + b).choose a : ℚ) * a.factorial * b.factorial = (a + b).factorial := by
      rw [s2]; exact_mod_cast h2
    have hq3 : ((c + d).choose c : ℚ) * c.factorial * d.factorial = (c + d).factorial := by
      rw [s3]; exact_mod_cast h3
    have : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by positivity
    rw [eq_div_iff (by positivity)]
    rw [← hq1, ← hq2, ← hq3]; ring
  have k1 := key a b c d
  have k2 := key a c b d
  have e1 : a + c + b + d = a + b + c + d := by ring
  rw [e1] at k2
  have : ((a + b + c + d).choose (a + b) * (a + b).choose a * (c + d).choose c : ℚ) =
      (a + b + c + d).choose (a + c) * (a + c).choose a * (b + d).choose b := by
    rw [k1, k2]; field_simp
  exact_mod_cast this

/-- The existence statement of the choice lemma. -/
theorem exists_split {n N X : ℕ} (hXN : X ≤ N) (hNn : N ≤ n) :
    ∃ n1, X ≤ n1 ∧ n1 - X ≤ n - N ∧
      n.choose n1 ≤ (N + 1) * (N.choose X * (n - N).choose (n1 - X)) := by
  set T : ℕ → ℕ := fun k => k.choose X * (n - k).choose (N - X) with hT
  have hsum : ∑ k ∈ range (n + 1), T k = (n + 1).choose (N + 1) := by
    have := sum_choose_mul_choose X (N - X) n
    rw [show X + (N - X) + 1 = N + 1 by omega] at this; exact this
  -- support
  set S := Icc X (n - N + X) with hS
  have hsupp : ∀ k ∈ range (n + 1), k ∉ S → T k = 0 := by
    intro k hk hkS
    simp only [hS, mem_Icc, not_and_or, not_le] at hkS
    simp only [hT]
    rcases hkS with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [Nat.choose_eq_zero_of_lt (n := n - k) (k := N - X) (by simp at hk; omega)]; simp
  have hSsub : S ⊆ range (n + 1) := by
    intro k hk; simp [hS] at hk ⊢; omega
  have hsumS : ∑ k ∈ S, T k = (n + 1).choose (N + 1) := by
    rw [← hsum]; exact Finset.sum_subset hSsub (fun k hk hn => hsupp k hk hn)
  have hSne : S.Nonempty := ⟨X, by simp [hS]⟩
  obtain ⟨k0, hk0S, hk0⟩ := Finset.exists_max_image S T hSne
  have hcard : S.card = n - N + 1 := by simp [hS]; omega
  have hle : (n + 1).choose (N + 1) ≤ (n - N + 1) * T k0 := by
    rw [← hsumS]
    calc ∑ k ∈ S, T k ≤ ∑ k ∈ S, T k0 := Finset.sum_le_sum hk0
      _ = (n - N + 1) * T k0 := by rw [sum_const, hcard, smul_eq_mul]
  have hk0' : X ≤ k0 ∧ k0 ≤ n - N + X := by simpa [hS] using hk0S
  refine ⟨k0, hk0'.1, by omega, ?_⟩
  -- (n+1) C(n,N) = (N+1) C(n+1,N+1)
  have hid : (N + 1) * (n + 1).choose (N + 1) = (n + 1) * n.choose N := by
    have := Nat.add_one_mul_choose_eq n N
    rw [this, mul_comm]
  have h4 := choose_four X (N - X) (k0 - X) (n - N - (k0 - X))
  have e1 : X + (N - X) = N := by omega
  have e2 : X + (N - X) + (k0 - X) + (n - N - (k0 - X)) = n := by omega
  have e3 : X + (k0 - X) = k0 := by omega
  have e4 : (N - X) + (n - N - (k0 - X)) = n - k0 := by omega
  have e5 : (k0 - X) + (n - N - (k0 - X)) = n - N := by omega
  rw [e2, e1, e3, e4, e5] at h4
  -- h4 : C(n,N) C(N,X) C(n-N,k0-X) = C(n,k0) C(k0,X) C(n-k0,N-X)
  have hTk : T k0 = k0.choose X * (n - k0).choose (N - X) := rfl
  have hpos : 0 < n.choose N := Nat.choose_pos hNn
  have hB : n.choose N ≤ (N + 1) * T k0 := by
    have h6 : (n + 1) * n.choose N ≤ (N + 1) * ((n - N + 1) * T k0) := by
      have := Nat.mul_le_mul_left (N + 1) hle
      rw [hid] at this; exact this
    have h7 : (N + 1) * ((n - N + 1) * T k0) ≤ (n + 1) * ((N + 1) * T k0) := by
      have : (n - N + 1) ≤ (n + 1) := by omega
      calc (N + 1) * ((n - N + 1) * T k0) = ((n - N + 1) * ((N + 1) * T k0)) := by ring
        _ ≤ (n + 1) * ((N + 1) * T k0) := Nat.mul_le_mul_right _ this
    exact Nat.le_of_mul_le_mul_left (h6.trans h7) (Nat.succ_pos n)
  have hnum : n.choose N * n.choose k0 ≤ n.choose N * ((N + 1) * (N.choose X * (n - N).choose (k0 - X))) := by
    have : n.choose N * ((N + 1) * (N.choose X * (n - N).choose (k0 - X))) =
        (N + 1) * (n.choose k0 * T k0) := by
      calc _ = (N + 1) * (n.choose N * N.choose X * (n - N).choose (k0 - X)) := by ring
        _ = _ := by rw [h4, hTk]; ring
    rw [this]
    calc n.choose N * n.choose k0 = n.choose k0 * n.choose N := by ring
      _ ≤ n.choose k0 * ((N + 1) * T k0) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hnum hpos

end U01C4
