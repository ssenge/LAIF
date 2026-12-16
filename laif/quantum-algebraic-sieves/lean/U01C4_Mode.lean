import Mathlib

/-!
# Claim C4, the largest binomial term

For `0 < X < N` and `u = X / (N - X)`, the term `C(N, j) u^j` is largest at `j = X`, hence
`(1+u)^N ≤ (N+1) C(N, X) u^X`.
-/

namespace U01C4
open Finset

theorem mode_bound {N X : ℕ} (h0 : 0 < X) (hXN : X < N) :
    (1 + (X : ℝ) / (N - X)) ^ N ≤ (N + 1) * ((N.choose X : ℝ) * ((X : ℝ) / (N - X)) ^ X) := by
  set u : ℝ := (X : ℝ) / (N - X) with hu
  have hNX : (0 : ℝ) < N - X := by
    have : (X : ℝ) < N := by exact_mod_cast hXN
    linarith
  have hupos : 0 < u := by rw [hu]; positivity
  have hux : u * (N - X) = X := by rw [hu]; field_simp
  set t : ℕ → ℝ := fun j => (N.choose j : ℝ) * u ^ j with ht
  -- ratio identity
  have hstep : ∀ j, j < N → (N.choose (j + 1) : ℝ) * (j + 1) = (N.choose j : ℝ) * (N - j) := by
    intro j hj
    have := Nat.choose_succ_right_eq N j
    have h2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := by rw [Nat.cast_sub hj.le]
    rw [← h2]; exact_mod_cast this
  have hup : ∀ j, j + 1 ≤ X → t j ≤ t (j + 1) := by
    intro j hj
    have hjN : j < N := by omega
    have hs := hstep j hjN
    have hc0 : 0 < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjN.le
    have hj' : (j : ℝ) + 1 ≤ X := by exact_mod_cast hj
    have hjn : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    simp only [ht]
    have : (N.choose j : ℝ) ≤ (N.choose (j + 1) : ℝ) * u := by
      have h3 : ((j : ℝ) + 1) * ((N.choose j : ℝ)) ≤ ((j : ℝ) + 1) * ((N.choose (j + 1) : ℝ) * u) := by
        have e : ((j : ℝ) + 1) * ((N.choose (j + 1) : ℝ) * u) =
            (N.choose j : ℝ) * ((N - j) * u) := by
          have := hs; calc _ = ((N.choose (j + 1) : ℝ) * (j + 1)) * u := by ring
            _ = _ := by rw [this]; ring
        rw [e]
        have : ((j : ℝ) + 1) ≤ (N - j) * u := by
          have h5 : ((j : ℝ) + 1) * (N - X) ≤ (N - j) * X := by nlinarith
          have : ((j : ℝ) + 1) = ((j : ℝ) + 1) * (N - X) / (N - X) := by field_simp
          rw [this, hu]
          calc ((j : ℝ) + 1) * (N - X) / (N - X) ≤ (N - j) * X / (N - X) :=
                div_le_div_of_nonneg_right h5 hNX.le
            _ = _ := by ring
        nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    calc (N.choose j : ℝ) * u ^ j ≤ ((N.choose (j + 1) : ℝ) * u) * u ^ j :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hdown : ∀ j, X ≤ j → j < N → t (j + 1) ≤ t j := by
    intro j hXj hjN
    have hs := hstep j hjN
    have hc0 : 0 < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjN.le
    have hXj' : (X : ℝ) ≤ j := by exact_mod_cast hXj
    have hjn : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    simp only [ht]
    have hc1 : 0 < (N.choose (j + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hjN
    have : (N.choose (j + 1) : ℝ) * u ≤ (N.choose j : ℝ) := by
      have h3 : ((j : ℝ) + 1) * ((N.choose (j + 1) : ℝ) * u) ≤ ((j : ℝ) + 1) * ((N.choose j : ℝ)) := by
        have e : ((j : ℝ) + 1) * ((N.choose (j + 1) : ℝ) * u) =
            (N.choose j : ℝ) * ((N - j) * u) := by
          calc _ = ((N.choose (j + 1) : ℝ) * (j + 1)) * u := by ring
            _ = _ := by rw [hs]; ring
        rw [e]
        have h5 : (N - j) * u ≤ (j : ℝ) + 1 := by
          have : (N - j) * u * (N - X) = (N - j) * X := by rw [mul_assoc, hux]
          have h6 : (N - j) * X ≤ ((j : ℝ) + 1) * (N - X) := by nlinarith
          by_contra hcon; push Not at hcon
          nlinarith
        nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    calc (N.choose (j + 1) : ℝ) * u ^ (j + 1) = ((N.choose (j + 1) : ℝ) * u) * u ^ j := by ring
      _ ≤ (N.choose j : ℝ) * u ^ j := mul_le_mul_of_nonneg_right this (by positivity)
  have hall : ∀ j, j ≤ N → t j ≤ t X := by
    intro j hj
    rcases le_total j X with h | h
    · have : ∀ d j, j + d = X → t j ≤ t X := by
        intro d
        induction d with
        | zero => intro j hj; rw [show j = X by omega]
        | succ d ih =>
          intro j hj
          exact (hup j (by omega)).trans (ih (j + 1) (by omega))
      exact this (X - j) j (by omega)
    · have : ∀ d j, X + d = j → j ≤ N → t j ≤ t X := by
        intro d
        induction d with
        | zero => intro j hj _; rw [show j = X by omega]
        | succ d ih =>
          intro j hj hjN
          have := hdown (X + d) (by omega) (by omega)
          rw [show X + d + 1 = j by omega] at this
          exact this.trans (ih (X + d) rfl (by omega))
      exact this (j - X) j (by omega) hj
  have hsum : (1 + u) ^ N = ∑ j ∈ range (N + 1), t j := by
    rw [add_comm, add_pow]; simp only [ht, one_pow, mul_one]; exact sum_congr rfl (fun j _ => mul_comm _ _)
  rw [hsum]
  calc ∑ j ∈ range (N + 1), t j ≤ ∑ j ∈ range (N + 1), t X :=
        sum_le_sum (fun j hj => hall j (by simp at hj; omega))
    _ = (N + 1) * t X := by simp
    _ = _ := by simp only [ht]

end U01C4
